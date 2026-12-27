module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Spark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PhaseActions.Turn

/-!
# Rephasing the sharpened identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Refinement

open Common.Hodge SharedCat _root_.MeasureTheory MeasureTheory Filter Marker P2
variable {p : Nat.Primes} {n : ℕ} {S : Type*} [Ring S]

structure Gleam (n : ℕ) (E : Events (Phase p) S) (A : WindowActions p S)
    (t : AInf p →+* S) : Prop where
  pow : (p : S) ^ n = 0
  ae : ∀ {s u}, MeasurableSet s → MeasurableSet u → s =ᵐ[volume] u → E s = E u
  cent : ∀ (s) (k), Commute (E s) (A.eval k)
  twist (x : AInf p) : ∀ᶠ c in cells p, t x * E c.s = A.t (c.q.adjust • x) * E c.s


namespace Gleam

lemma factor (g : Gp p) (n : ℕ) (j : ℤ) (z : TiltInt p) :
    jumpFactor n j (g • z) = g • jumpFactor n j z := by
  simp only [jumpFactor,AInf.teich_smul,AInf.phi_zpow_smul]
  change _ = (MulSemiringAction.toRingHom _ _ g) _
  simp only [map_sum,map_mul,map_pow,map_natCast]
  rfl

private lemma replace {O : Ops Qbar S} {u a I J r} {x x' y e : S}
    (h : O.Jump u a I J r x' (y*e)) (hx : x*e = x'*e)
    (c : Commute e y) (p : Commute e (O.proj u I)) (q : Commute e (O.repl u 1 J)) :
    O.Jump u a I J r x (y*e) := by
  obtain ⟨f,b⟩ := h
  constructor
  · rw [← c.eq] at *
    rw [mul_assoc,p.symm.left_comm,mul_assoc,←mul_assoc (_-_),sub_mul,hx,←sub_mul]
    rwa [mul_assoc,p.left_comm,←mul_assoc,←mul_assoc]
  · rw [← c.eq] at *
    rw [mul_assoc,p.symm.left_comm,mul_assoc,←mul_assoc (_-_),sub_mul,
      mul_assoc x,←q.eq,←mul_assoc x,hx,mul_assoc x',q.eq,←mul_assoc x',←sub_mul]
    rwa [mul_assoc,p.left_comm,←mul_assoc,←mul_assoc]


lemma cell_lc {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X]
    {f : Phase p → X} (m : Measurable f) {g : X → Y} (lc : IsLocallyConstant g) :
    ∀ᶠ c in cells p, ∀ q ∈ c.s, g (f q) = g (f c.q) := by
  filter_upwards [cell_open isCompact_univ m (by simp) (fun y => g ⁻¹' {y})
    (fun _ => lc _) (fun x _ => Set.mem_iUnion.mpr ⟨g x,rfl⟩)]
  rintro c ⟨y,h⟩ q hq
  exact (show g (f q) = y from h hq).trans (show g (f c.q) = y from h c.mem).symm

variable {E : Events (Phase p) S} {A : WindowActions p S} {t : AInf p →+* S}

lemma glue (G : Gleam n E A t)
    (P : S → Prop) (z : P 0) (add : ∀ x y, P x → P y → P (x+y))
    {s} (h : ∀ᶠ c in cells p, c.s ⊆ s → P (E c.s)) : P (E s) := by
  by_cases hs : MeasurableSet s
  · exact cell_glue E G.ae z add hs h
  · rwa [E.not_measurable hs]

lemma stamp (G : Gleam n E A t) {d κ} (B : Blaze n d E A κ) :
    A.marker.StampPhase t E n d where
  killed := G.pow
  depth a s h := by
    refine G.glue (fun e => t (AInf.teich a)*e = 0) (mul_zero _)
      (fun _ _ x y => by rw [mul_add,x,y,add_zero]) ?_
    filter_upwards [G.twist (AInf.teich a)] with c hc sub

    rw [hc,← AInf.teich_smul]
    exact B.depth _ _ (h.mono (fun q h hq => by rw [PhaseActions.v_tilt_smul]; exact h (sub hq)))
  jump {u I J a s j r b z} ha hb hz hi hj h := by
    refine G.glue (fun e => A.marker.Jump _ _ _ _ _ _ (_ * e)) ?_ ?_ ?_
    · constructor <;> simp
    · intro _ _ x y; constructor
      · rw [mul_add,mul_add,x.fwd,y.fwd,add_zero]
      · rw [mul_add,mul_add,x.bwd,y.bwd,add_zero]
    filter_upwards [G.twist ((AInf.phi ^ j) (AInf.teich b)), G.twist (jumpFactor n j z),
      cell_lc (Phase.measurable_place (p := p)) (PhasePlace.isLocallyConstant_read a),cell_ae hb]
        with c x y rd hb sub
    rw [y]
    refine replace ?_ x (G.cent _ (.t _)) (G.cent _ (.proj _ _)) (G.cent _ (.repl _ _ _))
    rw [← AInf.phi_zpow_smul,← AInf.teich_smul, ←factor]
    apply B.jump ha _ _ hi hj (h.mono (fun _ h hq => h (sub hq)))
    · exact Eventually.of_forall (fun q hq => by
        rw [rd q hq,← Phase.adjust_readRep, hb _ c.mem (sub c.mem),TiltInt.sharp_smul]; rfl)
    · rw [TiltInt.sharp_smul,hz]
      exact map_natCast (MulSemiringAction.toRingHom _ _ _) _


lemma smul_tag (g : Gp p) (b : k0 p) :
    g • Mirror.tag b = Mirror.tag (g • b) := by
  simp only [Mirror.tag,← AInf.teich_wk0,← AInf.teich_smul,TiltInt.smul_algebraMap]

private lemma wk0_ext (φ ψ : Wk0 p →+* S) (hp : (p : S)^n = 0)
    (h : ∀ x, φ (WittVector.teichmuller p x) = ψ (WittVector.teichmuller p x))
    (x : Wk0 p) : φ x = ψ x := by
  obtain ⟨y,e⟩ := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
  rw [sub_eq_iff_eq_add] at e
  rw [e]
  simp only [map_add,map_mul,map_pow,map_natCast,map_sum,h,pow_succ,hp,zero_mul]

lemma residue (G : Gleam n E A t) (κ : AInf p →+* S)
    (lit : ∀ (a b : k0 p) s, MeasurableSet s → (∀ᵐ q, q ∈ s → q.adjust • b = a) →
      A.t (Mirror.tag a) * E s = κ (Mirror.tag b) * E s) (x : Wk0 p) :
    t (algebraMap _ _ x) = κ (algebraMap _ _ x) := by
  refine wk0_ext (t.comp (algebraMap _ _)) (κ.comp (algebraMap _ _)) G.pow ?_ x
  intro b
  change t (Mirror.tag b) = κ (Mirror.tag b)
  rw [← mul_one (t _), ← mul_one (κ _), ← E.univ]
  refine G.glue (fun e => _ * e = _ * e) (by simp)
    (fun _ _ x y => by rw [mul_add,mul_add,x,y]) ?_

  have l : IsLocallyConstant (fun g : Gp p => g • b) :=
    IsLocallyConstant.iff_isOpen_fiber.mpr (fun _ => (SpinTuple.isClopen_smul b _).isOpen)
  filter_upwards [G.twist (Mirror.tag b),cell_lc Phase.measurable_adjust l] with c t h _
  rw [t,smul_tag]
  exact lit _ _ _ c.meas (Eventually.of_forall h)

lemma cell_twist (x : AInf p) (n k : ℕ) :
    ∀ᶠ c in cells p, ∀ q ∈ c.s, WInt.z p n ^ k ∣
      q.adjust • WInt.map p n x - WInt.map p n (c.q.adjust • x) := by
  obtain ⟨b,h⟩ := WInt.exists_simple_smul Phase.measurable_adjust k
    (SimpleFunc.const _ (WInt.map p n x))
  filter_upwards [cell_simple b] with c e q hq
  have hc := h q
  rw [e q hq] at hc
  rw [← WInt.smul_map]
  simpa using dvd_sub hc (h c.q)

end Gleam
end BSD.P3.Refinement

namespace BSD.P3.Refinement

open _root_.CategoryTheory CategoryTheory Limits _root_.MeasureTheory MeasureTheory Filter
open Common.Hodge SharedCat QSlot P2
open scoped ENNReal NNReal Cut
variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I)
local notation "Q[" n "," B "]" => R.apply _ (M.palettePlus n (AxBlock.s B))
set_option quotPrecheck false in
local notation "X[" n "," B "]" => ((M.fplus n).mat B)
local notation "T" => Twist I (RefinedPole p) Seam
def radiant : PhaseActions p n X[n,B] :=
  (M.raw n B).turn Phase.measurable_adjust

lemma radiant_rephased : (M.radiant n B).Rephased (M.windowActs n B) :=
  (M.raw n B).turn_rephased _ (M.glow_map n B)


open TowerEnd

lemma gleam (i : I) (qs) (l : Live X[n,B] [expPin p i 1] qs) :
    Gleam n (((M.flame n B).event i).map (slot qs l))
      ((M.flick n B i).map (slot qs l))
      ((slot qs l).comp ((M.radiant n B).scalar i)) where
  pow := by
    simpa only [map_pow, map_natCast, _root_.map_zero] using
      congrArg (slot qs l) (M.charFlick n B i)
  ae := fun hs ht e => congrArg (slot qs l) ((M.flame n B).event_ae i hs ht e)
  cent s k := by
    have e := (M.center n B i s ((M.flick n B i).eval k)).map (slot qs l)
    cases k <;> exact e
  twist x := by
    obtain ⟨k,hk⟩ := PhaseActions.exists_exp i _ l
    filter_upwards [Gleam.cell_twist x n k] with c h
    exact M.radiant_rephased n B i qs l k hk (SimpleFunc.const _ (WInt.map p n x))
      (c.q.adjust • x) c.s (Eventually.of_forall h)

private lemma shiftMarker {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    {C : Type*} [Category* C] [Preadditive C] [HasCokernels C] {X : V ⥤ C} {ps rs}
    (A : WindowActions p (TowerEnd X ps)) (h : ∀ qs, Live X rs qs → Live X ps qs)
    (qs) (l : Live X rs qs) :
    A.marker.map (slot qs (h qs l)) = ((A.map (restrict h)).map (slot qs l)).marker := rfl

lemma radiant_fits : (M.radiant n B).Fits (M.windowActs n B) where
  stamp i qs l d k := by
    rw [shiftMarker _ (fun _ => live_expPin_iff.mp) qs l]
    exact (M.gleam n B i qs l).stamp (M.blaze n B i d l k)
  act_comm i j _ k := (M.raw n B).actC_centralize i _
    (fun b => M.glow_window n B i j b k) _
  joint_comm a j s _ := (M.phaseSetting n B).comm_axes_single
    ((M.flame_measured n B).joint_interlock a s) j (fun _ => live_expPin_iff.symm) _
  place i := (M.lit n B i).place
  time i s hs := by
    exact (Events.push_apply _ _ _ hs).symm.trans
      (congrArg (· s) (M.time_flick n B i))


lemma radiant_wk0 (i : I) (x : Wk0 p) :
    (M.radiant n B).scalar i (algebraMap _ _ x) =
      CatCenter.tower _ _ (M.kappa n B (algebraMap _ _ x)) := by
  apply slot_ext
  intro qs l
  refine (M.gleam n B i qs l).residue ((slot qs l).comp (M.cap n B i)) ?_ x
  intro a b s hs h
  have e := (M.lit n B i).tag_on a b hs h
  conv_lhs at e => rw [(M.center n B i s _).eq]
  conv_rhs at e => rw [(M.center n B i s _).eq]
  have z := congrArg (slot qs l) e
  rw [_root_.map_mul,_root_.map_mul] at z
  exact z
end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
