module
public import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Algebra
public import OAI.NumberTheory.BSD.RADCOM.HMat.Borel
public import OAI.NumberTheory.BSD.RADCOM.QMat.Borel
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Instances.CantorSet

/-!
# Measurable blockwise frame selection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Frames

open C12 QMat MeasureTheory Topology
open scoped Quaternion ENNReal

/-- Choose preimages measurably for a continuous map from a
compact metric space. -/
theorem compact_inverse {A B : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [T2Space B]
    [MeasurableSpace B] [BorelSpace B]
    {f : A → B} (hf : Continuous f) :
    ∃ g : B → A, Measurable g ∧ ∀ x, f (g (f x)) = f x := by
  classical
  have := isCompact_iff_compactSpace.mp isCompact_cantorSet
  obtain ⟨u,hu,hu'⟩ := exists_nat_bool_continuous_surjective_of_compact A
  let v := u ∘ cantorSetHomeomorphNatToBool
  have hv : Continuous v := hu.comp cantorSetHomeomorphNatToBool.continuous
  let p : cantorSet → Set.range f := Set.rangeFactorization f ∘ v
  have hp : Continuous p := (hf.subtype_mk _).comp hv
  have hp' : Function.Surjective p :=
    Set.rangeFactorization_surjective.comp (hu'.comp cantorSetHomeomorphNatToBool.surjective)
  choose k hk hk' using fun y =>
    (isClosed_singleton (x := y) |>.preimage hp).isCompact.exists_isMinOn
      (hp' y) continuous_subtype_val.continuousOn
  have mk : Measurable k := by
    suffices m : Measurable fun y => (k y).val from m.subtype_mk
    refine measurable_of_Iic fun t => ?_
    have e : (fun y => (k y).val) ⁻¹' Set.Iic t = p '' (Subtype.val ⁻¹' Set.Iic t) := by
      ext y
      constructor
      · exact fun h => ⟨k y,h,hk y⟩
      · rintro ⟨x,hx,rfl⟩
        show (k (p x)).val ≤ t
        exact le_trans (b := x.val) (hk' (p x) (show p x = p x from rfl)) hx
    rw [e]
    exact (hp.isClosedMap _ (isClosed_Iic.preimage continuous_subtype_val)).measurableSet
  refine ⟨_, (hv.measurable.comp mk).dite (measurable_const (a := Classical.ofNonempty))
    (isCompact_range hf).measurableSet, fun x => ?_⟩
  rw [dite_eq_left (Set.mem_range_self _)]
  exact congrArg Subtype.val (show p (k _) = Set.rangeFactorization f x from hk _)

structure Selector (a : ℕ) (I : Type) [Finite I] where
  S : FrameSet a I
  unary : HMat I → Bool × S.Val
  rel : HMat (I ⊕ I) → Rot a
  measurable_unary : Measurable unary
  measurable_rel : Measurable rel
  factor {H} : (unary H).1 = true → (unary H).2.val.sq = H
  relative {H R} : link (unary (H.select Sum.inl)).2 (unary (H.select Sum.inr)).2 R =
      span H → rel H = R


attribute [fun_prop] Selector.measurable_unary Selector.measurable_rel

namespace Selector

variable {a : ℕ} {I : Type} [Finite I]

theorem of_frameSet (S : FrameSet a I) :
    ∃ s : Selector a I, ∀ X ∈ S.carrier, (s.unary X.sq).1 = true := by
  classical
  let f (x : S.Val) := x.val.sq
  have hf : Continuous f := continuous_sq.comp continuous_subtype_val
  obtain ⟨g,mg,hg⟩ := compact_inverse hf
  let good := (Set.range f).piecewise (fun _ => true) (fun _ => false)
  have mgood : Measurable good :=
    measurable_const.piecewise (isCompact_range hf).measurableSet measurable_const
  have gm H : good H = true ↔ H ∈ Set.range f := by
    simp [good, Set.piecewise]
  let k (p : S.PairVal) := (p.1, link p.1.1 p.1.2 p.2)
  have hk : Continuous k := by unfold k link; fun_prop
  have k_inj : Function.Injective k := by
    rintro ⟨x,U⟩ ⟨y,V⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    exact Prod.ext rfl (link_injective _ _ e)
  obtain ⟨l,ml,hl⟩ := compact_inverse hk
  let point (H : HMat (I ⊕ I)) := ((g (H.select Sum.inl),g (H.select Sum.inr)),span H)
  have mp : Measurable point :=
    ((mg.comp (HMat.continuous_select _).measurable).prodMk
      (mg.comp (HMat.continuous_select _).measurable)).prodMk
        (Continuous.measurable (by unfold span; fun_prop))
  refine ⟨⟨S, _, _, mgood.prodMk mg, measurable_snd.comp (ml.comp mp),
    fun {H} h => ?_, fun {H R} h => ?_⟩, fun X hX => (gm _).mpr ⟨⟨X,hX⟩,rfl⟩⟩
  · obtain ⟨x,rfl⟩ := (gm H).mp h
    exact hg x
  · have he : k ((point H).1,R) = point H := Prod.ext rfl h
    have h₁ := k_inj (hl ((point H).1,R))
    rw [he] at h₁
    exact congrArg Prod.snd h₁



theorem positive
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    {G : α → HMat I} {H : β → HMat (I ⊕ I)}
    (hc : Nat.card I = 4*a)
    (ho : IsOpen {g : HMat I | g.rePart.PosDef})
    (marg : ∀ s t : Set (HMat I), MeasurableSet s → MeasurableSet t →
      ν {x | (H x).select Sum.inl ∈ s ∧ (H x).select Sum.inr ∈ t} =
        μ (G ⁻¹' s) * μ (G ⁻¹' t))
    (hp : 0 < μ {x | (G x).rePart.PosDef})
    (h : ∀ᵐ x ∂ν, Thin a (H x)) :
    ∃ s : Selector a I, 0 < μ {x | (s.unary (G x)).1 = true} := by
  let U := {g : HMat I | g.rePart.PosDef}
  have so : IsOpen ((sq : QMat (Fin a) I → _) ⁻¹' U) := ho.preimage continuous_sq
  have := so.locallyCompactSpace
  obtain ⟨K,hK,eK⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : (SigmaCompactSpace ↥((sq : QMat (Fin a) I → _) ⁻¹' U)))
  have hex : ∃ n, μ (G ⁻¹' (sq '' K n)) ≠ 0 := by
    by_contra! hh
    let B (s : Set (HMat I)) := {x | (H x).select Sum.inl ∈ s ∧ (H x).select Sum.inr ∈ U}
    have hpos : 0 < ν (B U) := (marg U U ho.measurableSet ho.measurableSet).symm ▸
      pos_iff_ne_zero.mpr (mul_ne_zero hp.ne' hp.ne')
    have hzero : ν (⋃ n, B (sq '' K n)) = 0 := by
      apply measure_iUnion_null
      intro n
      dsimp only [B]
      rw [marg _ _ ((hK n).image continuous_sq).measurableSet ho.measurableSet, hh, MulZeroClass.zero_mul]
    refine hpos.not_ge ((measure_mono_ae ?_).trans_eq hzero)
    filter_upwards [h] with x hx
    rintro ⟨hp₁,hp₂⟩
    obtain ⟨X,hX⟩ := hx.compress hc (fun _ _ => Sum.inl_ne_inr) hp₁ hp₂
    have he := block_sq X (Sum.inl : I → _)
    rw [hX] at he
    have : block X Sum.inl ∈ ⋃ n, K n := by
      rw [eK, Set.mem_preimage, he]
      exact hp₁
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp this
    exact Set.mem_iUnion.mpr ⟨n,⟨_,hn,he⟩,hp₂⟩
  obtain ⟨n,hn⟩ := hex
  have hne : (K n).Nonempty := Set.nonempty_iff_ne_empty.mpr fun e => hn (by simp [e])
  have hs := Set.subset_iUnion K n
  rw [eK] at hs
  obtain ⟨s,hg⟩ := of_frameSet (a := a) ⟨K n,hK n,hne,fun hX => bijective_vec hc (hs hX)⟩
  refine ⟨s,(pos_iff_ne_zero.mpr hn).trans_le <| measure_mono ?_⟩
  rintro x ⟨Y,hY,e⟩
  show (s.unary (G x)).1 = true
  rw [← e]
  exact hg Y hY


variable (s : Selector a I) {J : Type}

theorem wide {G : HMat I} (h : (s.unary G).1 = true) : G.rePart.PosDef := by
  rw [← s.factor h, ← injective_vec_iff]
  exact (s.S.bijective (s.unary G).2.property).1

private theorem aligns {X : QMat (Fin a) J} {f : I → J}
    (hf : (s.unary (X.sq.select f)).1 = true) :
    ∃ U : Rot a, block X f = U.val * (s.unary (X.sq.select f)).2.val :=
  exists_unitary (by rw [s.factor hf, block_sq])

private theorem rel_eq {X : QMat (Fin a) J} {f g : I → J}
    {U V : Rot a}
    (hf : block X f = U.val * (s.unary (X.sq.select f)).2.val)
    (hg : block X g = V.val * (s.unary (X.sq.select g)).2.val) :
    s.rel (X.sq.select (Sum.elim f g)) = U⁻¹ * V := by
  have hl : (X.sq.select (Sum.elim f g)).select Sum.inl = X.sq.select f :=
    HMat.ext_apply (by simp)
  have hr : (X.sq.select (Sum.elim f g)).select Sum.inr = X.sq.select g :=
    HMat.ext_apply (by simp)
  apply s.relative
  rw [hl, hr]
  exact link_eq_span hf hg

/-- Cocycle on successful triples. -/
theorem triangle [Finite J] (hc : Nat.card I = 4*a)
    {H : HMat J} (h : Thin a H)
    {f g k : I → J} (hfg : ∀ i j, f i ≠ g j)
    (hf : (s.unary (H.select f)).1 = true)
    (hg : (s.unary (H.select g)).1 = true)
    (hk : (s.unary (H.select k)).1 = true) :
    s.rel (H.select (Sum.elim f g)) * s.rel (H.select (Sum.elim g k)) =
      s.rel (H.select (Sum.elim f k)) := by
  obtain ⟨X,rfl⟩ := h.compress hc hfg (s.wide hf) (s.wide hg)
  obtain ⟨U,hU⟩ := s.aligns hf
  obtain ⟨V,hV⟩ := s.aligns hg
  obtain ⟨W,hW⟩ := s.aligns hk
  rw [s.rel_eq hU hV, s.rel_eq hV hW, s.rel_eq hU hW, _root_.mul_assoc, mul_inv_cancel_left]

/-- Reading on successful pairs. -/
theorem read (hc : Nat.card I = 4*a)
    {H : HMat (I ⊕ I)} (h : Thin a H)
    (hl : (s.unary (H.select Sum.inl)).1 = true)
    (hr : (s.unary (H.select Sum.inr)).1 = true)
    {v : QCol (I ⊕ I)} {x y : I → ℝ} {z w : ℍ}
    (hx : ∀ i, v (.inl i) () = (x i : ℍ) * z)
    (hy : ∀ i, v (.inr i) () = (y i : ℍ) * w) :
    H.quad v = ‖s.S.pairRead z w
      (((s.unary (H.select Sum.inl)).2,(s.unary (H.select Sum.inr)).2),s.rel H) x y‖^2 := by
  obtain ⟨X,rfl⟩ := h.compress hc (fun _ _ => Sum.inl_ne_inr) (s.wide hl) (s.wide hr)
  obtain ⟨U,hU⟩ := s.aligns hl
  obtain ⟨V,hV⟩ := s.aligns hr
  have he : X.sq.select (Sum.elim Sum.inl Sum.inr) = X.sq := HMat.ext_apply (by simp)
  have her := s.rel_eq hU hV
  rw [he] at her
  rw [her]
  exact norm_pairRead hU hV hx hy

end Selector
end OAI.NumberTheory.BSD.RADCOM.C11.Frames
