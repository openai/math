import OAI.Geometry.ExoticSphere.Pages.ParallelCircles
import OAI.Geometry.ExoticSphere.Pages.SignedFunctions

/-!
Alternating signs on the regions between parallel circles give a defining function transverse to
each circle.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.PlanarCurves
open Set Function Filter _root_.Topology
open Manifold.PlanarMulticurve Manifold.Gluing Manifold.TangentOrientation Skein
open AnnularWords Skein.TangleCategory Skein.EnhancedSewing
open Real (pi)
open scoped Real

variable {n : ℕ}

open Skein.FramedFamily Manifold.PlanarIsotopy TopologicalSpace

namespace SignedFunction

variable {γ : Set ℂ}

private local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
private local instance : SecondCountableTopology ComplexPlane.X :=
  inferInstanceAs (SecondCountableTopology ℂ)

def HasCheckerSign (γ : Set ℂ) (x : ℂ) (r : ℝ) :=
  (r = 0 ↔ x ∈ γ) ∧ (x ∉ γ → (r < 0 ↔ insideParity γ x = 1))

lemma blend {x : ℂ} {a b t : ℝ} (ha : HasCheckerSign γ x a) (hb : HasCheckerSign γ x b)
    (ht : t ∈ Icc 0 1) : HasCheckerSign γ x ((1-t)*a+t*b) := by
  by_cases h : x ∈ γ
  · simp [HasCheckerSign, ha.1.mpr h, hb.1.mpr h, h]
  have xa := ha.2 h
  have xb := hb.2 h
  obtain ⟨l, u⟩ := ht
  have btw : (a ≤ (1-t)*a+t*b ∧ (1-t)*a+t*b ≤ b) ∨
      (b ≤ (1-t)*a+t*b ∧ (1-t)*a+t*b ≤ a) := by
    rcases le_total a b with e|e
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  have := ha.1; have := hb.1
  unfold HasCheckerSign; grind

lemma patch (P : SignedFunction n γ) (f : ℂ → ℝ)
    (hf : ∀ x ∈ γ, SmoothAt ComplexPlane R f x ∧ Surjective (derivAt ComplexPlane R f x) ∧
      ∀ᶠ y in 𝓝 x, HasCheckerSign γ y (f y)) :
    ∃ Q : SignedFunction n γ, ∀ x ∈ γ, Q.f =ᶠ[𝓝 x] f := by
  obtain ⟨K, hK, k⟩ := exists_compact_superset P.isCompact_zeroSet
  let u := interior {y : ℂ | SmoothAt ComplexPlane R f y ∧ HasCheckerSign γ y (f y)}
  let v := (interior K ∩ puncturedPlane n) ∩ u
  have ov : IsOpen v := (isOpen_interior.inter (open_puncturedPlane n)).inter isOpen_interior
  have gv : γ ⊆ v := fun x hx =>
    ⟨⟨k hx, P.sub hx⟩,
      mem_interior_iff_mem_nhds.mpr ((hf x hx).1.near.and (hf x hx).2.2)⟩
  obtain ⟨t, st, ht, c, g⟩ := bump ComplexPlane ov.isClosed_compl P.isCompact_zeroSet.isClosed
    (disjoint_left.mpr (fun x hx h => hx (gv h)))
  let F : ℂ → ℝ := fun x => (1 - t x)*P.f x + t x*f x
  have off (x) (hx : x ∉ v) : F =ᶠ[𝓝 x] P.f := by
    filter_upwards [c.filter_mono (nhds_le_nhdsSet (show x ∈ vᶜ from hx))] with y hy
    change t y = 0 at hy; simp [F, hy]
  have glued (x) (hx : x ∈ γ) : F =ᶠ[𝓝 x] f := by
    filter_upwards [g.filter_mono (nhds_le_nhdsSet hx)] with y hy
    change t y = 1 at hy; simp [F, hy]
  have p0 (x) : HasCheckerSign γ x (P.f x) := ⟨P.cut x, P.color x⟩
  have localF (x) : SmoothAt ComplexPlane R F x ∧ HasCheckerSign γ x (F x) := by
    by_cases hx : x ∈ v
    · obtain ⟨a, b⟩ := interior_subset hx.2
      exact ⟨(((smoothAt_const _).sub (st x)).mul (P.smoothAt x)).add ((st x).mul a),
        blend (p0 x) b (ht x)⟩
    · rw [(off x hx).eq_of_nhds]
      exact ⟨(P.smoothAt x).congr (off x hx).symm, p0 x⟩
  have eye (i : Fin n) : F =ᶠ[𝓝 (i.val : ℂ)] P.f :=
    off _ (fun h => h.1.2 ⟨i, rfl⟩)
  refine ⟨⟨⟨F, fun x => (localF x).1, fun x => (localF x).2.1, ?_, ?_, ?_, ?_⟩,
    fun x => (localF x).2.2⟩, glued⟩
  · intro x hx
    rw [d_congr (glued x hx)]
    exact (hf x hx).2.1
  · intro i; rw [(eye i).eq_of_nhds]; exact P.holes i
  · intro i; rw [(eye i).eq_of_nhds]
    exact fun h => (eye i).trans (P.locally_one i h)
  · refine EventuallyEq.trans ?_ P.one_at_infinity
    exact mem_of_superset hK.compl_mem_cocompact fun x hx =>
      (off x (fun h => hx (interior_subset h.1.1))).eq_of_nhds

end SignedFunction

namespace Heights

variable {ι : Type} {C : DisjointAnnuli n ι} {b : ClassMultiplicity}
  (D : Heights C b) (bit : ∀ i, Fin (b (C i).curveClass) → Bool)

structure TransverseGerms : Prop where
  left (i j) : ∀ᶠ t in 𝓝[<] (D.height i j).val, ∀ θ,
    C i (θ, t) ∉ D.draw ∧ insideParity D.draw (C i (θ, t)) = if bit i j then 0 else 1
  right (i j) : ∀ᶠ t in 𝓝[>] (D.height i j).val, ∀ θ,
    C i (θ, t) ∉ D.draw ∧ insideParity D.draw (C i (θ, t)) = if bit i j then 1 else 0

theorem transverseGerms [Finite ι] (L : ParityLaw n) (hs : Spans C b) (hq : EvenAtPunctures n b) :
    D.TransverseGerms (fun i => (alternatingWord n b (C i).curveClass).sign) :=
  ⟨D.black_left L hs hq, D.black_right L hs hq⟩

private lemma mem_curve (i j θ) : C i (θ, (D.height i j).val) ∈ D.draw :=
  (C.union_iff _).mpr ⟨_, rfl⟩

private lemma exists_coordinate {x} (hx : x ∈ D.draw) :
    ∃ i j θ, C i (θ, (D.height i j).val) = x := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨_, ⟨j, rfl⟩, θ, e⟩ := (C i).mem_circleFamily.mp hi
  exact ⟨_, _, _, e⟩

private def line (bit : Bool) (u t : ℝ) : ℝ :=
  if bit then u - t else t - u

private def Voronoi (x : ℂ) (a : ℝ) : Prop :=
  ∀ i θ t, C i (θ, t) = x → ∀ j,
    (∀ k, k ≠ j → |t - (D.height i j).val| < |t - (D.height i k).val|) →
      a = line (bit i j) (D.height i j).val t

private lemma voronoi (x : ℂ) : ∃ a, D.Voronoi bit x a := by
  by_cases h : ∃ i θ t, C i (θ, t) = x ∧ ∃ j,
    ∀ k, k ≠ j → |t - (D.height i j).val| < |t - (D.height i k).val|
  · obtain ⟨i, θ, t, rfl, j, h⟩ := h
    refine ⟨line (bit i j) (D.height i j).val t, ?_⟩
    intro i' θ' t' e j' k
    have : i = i' :=
      by_contradiction fun he => disjoint_left.mp (C.sep he) (mem_range_self _) ⟨_, e⟩
    subst i'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((C i).inj e)
    have : j = j' :=
      by_contradiction fun he => (k j he).not_gt (h _ (Ne.symm he))
    subst j'
    rfl
  exact ⟨0, fun i θ t e j k => (h ⟨i, θ, t, e, j, k⟩).elim⟩

/-- Exact radial germs. -/
def LinearAtHeights (f : ℂ → ℝ) : Prop :=
  ∀ i j θ,
    f ∘ C i =ᶠ[𝓝 (θ, (D.height i j).val)] line (bit i j) (D.height i j).val ∘ Prod.snd

private lemma exists_linearAtHeights : ∃ f, D.LinearAtHeights bit f := by
  choose f h using D.voronoi bit
  refine ⟨f, ?_⟩
  intro i j θ
  have e : ∀ᶠ t in 𝓝 (D.height i j).val,
      ∀ k, k ≠ j → |t - (D.height i j).val| < |t - (D.height i k).val| := by
    rw [eventually_all]
    intro k
    rw [eventually_imp_distrib_left]
    intro ne
    apply (isOpen_lt (continuous_id.sub continuous_const).abs
      (continuous_id.sub continuous_const).abs).mem_nhds
    simp only [mem_ofPred_eq, Pi.sub_apply, id_eq, sub_self, abs_zero, abs_pos, sub_ne_zero]
    exact ((Subtype.val_injective.comp (D.mono i).injective).ne ne).symm
  filter_upwards [continuous_snd.continuousAt.eventually e] with y hy
  exact h _ i y.1 y.2 rfl j hy

private lemma smoothAt_line (b : Bool) (u t : ℝ) : SmoothAt R R (line b u) t := by
  cases b
  · exact smoothAt_id.sub (smoothAt_const _)
  · exact (smoothAt_const _).sub smoothAt_id

private lemma d_line (b : Bool) (u t v : ℝ) :
    derivAt R R (line b u) t v = if b then -v else v := by
  cases b
  · change derivAt R R (fun y : ℝ => id y - u) t v = v
    erw [smoothAt_id.d_sub (smoothAt_const _), d_id, d_const, sub_zero]; rfl
  · change derivAt R R (fun y : ℝ => u - id y) t v = -v
    erw [(smoothAt_const _).d_sub smoothAt_id, d_id, d_const, zero_sub]; rfl

private lemma surj_line (b : Bool) (u t : ℝ) :
    Surjective (derivAt R R (line b u) t) := by
  intro (w : ℝ)
  refine ⟨if b then -w else w, ?_⟩
  rw [d_line]; split <;> simp

open Manifold.Surface

private abbrev BeltModel := smoothCircle.prod R

private lemma belt_here (i) (p) : FramedFamily.LocalDiffeoAt BeltModel ComplexPlane (C i) p :=
  (C i).oriented.regular _

lemma aligned (hp : D.TransverseGerms bit) (h : Multicurve n D.draw) :
    ∃ P : SignedFunction n D.draw, D.LinearAtHeights bit P.f := by
  obtain ⟨f, hf⟩ := D.exists_linearAtHeights bit
  suffices ∃ P : SignedFunction n D.draw, ∀ x ∈ D.draw, P.f =ᶠ[𝓝 x] f by
    obtain ⟨P, hP⟩ := this
    exact ⟨P, fun i j θ => ((hP _ (D.mem_curve i j θ)).comp_tendsto
          (belt_here i _).continuous).trans
      (hf i j θ)⟩
  apply (signedFunctionOfCurve h).patch
  intro x hx
  obtain ⟨i, j, θ, rfl⟩ := D.exists_coordinate hx
  let u := (D.height i j).val
  have B := belt_here (C := C) i (θ, u)
  have e := hf i j θ
  have st := Heights.smoothAt_line (bit i j) u
  have st' := (st u).comp (A := BeltModel) (x := (θ, u)) smoothAt_snd
  have s := st'.congr e.symm
  have q : SmoothAt ComplexPlane R f (C i (θ, u)) :=
    have s' : SmoothAt BeltModel R (f ∘ C i) (B.inv (C i (θ, u))) :=
      B.at_inv.symm ▸ s
    (s'.comp B.localDiffeoAt_inv.smoothAt).congr (B.right.mono fun _ => congrArg f)
  refine ⟨q, ?_, ?_⟩
  · have a := d_congr (A := BeltModel) (B := R) e
    erw [q.d_comp B.smoothAt, (st u).d_comp smoothAt_snd, d_snd] at a
    intro y
    obtain ⟨w, rfl⟩ := surj_line (bit i j) u u y
    exact ⟨_, DFunLike.congr_fun a (0, w)⟩
  apply B.lift
  filter_upwards [e,
      continuous_snd.continuousAt.eventually (eventually_nhdsWithin_iff.mp (hp.left i j)),
      continuous_snd.continuousAt.eventually (eventually_nhdsWithin_iff.mp (hp.right i j))]
  rintro ⟨z, t⟩ ht l r
  dsimp only [Function.comp_apply] at *
  rw [ht]
  change ℝ at t
  rcases lt_trichotomy t (D.height i j).val with v|v|v
  · obtain ⟨a, b⟩ := l v z
    cases g : bit i j <;> simp [SignedFunction.HasCheckerSign, line, a, b, g] <;> grind
  · subst t
    simp [SignedFunction.HasCheckerSign, line, D.mem_curve]
  · obtain ⟨a, b⟩ := r v z
    cases g : bit i j <;> simp [SignedFunction.HasCheckerSign, line, a, b, g] <;> grind

private lemma d_thin (r : ℝ) :
    derivAt openBand openBand thin 0 r = 2 / π * r := by
  have tv : SmoothAt openBand R Subtype.val (thin 0) :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)
  let m : ℝ → ℝ := fun y => 2 / π * y
  have tm : SmoothAt R R m ((0 : Band).val) := (smoothAt_const _).mul smoothAt_id
  have e : derivAt R R m ((0 : Band).val) r = 2 / π * r := by
    erw [show derivAt R R m _ = fderiv ℝ m ((0 : Band).val) from d_self ..]
    change (fderiv ℝ m ((0 : Band).val)) r = 2 / π * r
    rw [fderiv_eq_smul_deriv]
    change r • deriv (fun y => 2 / π * id y) ((0 : Band).val) = _
    rw [deriv_const_mul_field, deriv_id, mul_one]
    exact mul_comm ..
  have k := tv.d_comp (LocalDiffeoAt.smoothAt (thin_pos.regular _))
  rw [show Subtype.val ∘ thin = m ∘ Subtype.val from rfl] at k
  erw [tm.d_comp (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)),
      d_band_val, d_band_val] at k
  exact (DFunLike.congr_fun k r).symm.trans e

def word (i : ι) : Signs := ⟨_, bit i⟩

private abbrev ambientEmbeddingB (p : smoothAnnulus.X) : BeltModel.X := (p.1.1⁻¹, p.2.val)

private lemma ct_ambientEmbeddingB : Continuous ambientEmbeddingB :=
  (((show Continuous (Inv.inv : Circle → Circle) from continuous_inv).comp
    (continuous_fst.comp continuous_fst))).prodMk
    (continuous_subtype_val.comp continuous_snd)

variable (P : SignedFunction n D.draw)

lemma ribbon_support (i) (p : smoothAnnulus.X) :
    (ribbon (C i)).f p ∈ TangleCategory.support P.frame ↔ ∃ j z, p = ((z, 0), D.height i j) := by
  obtain ⟨⟨x, y⟩, w⟩ := p
  rw [P.frame_mem, P.definingPair_zero]
  change C i _ ∈ C.union D.levels ∧ thin y = 0 ↔ _
  rw [C.union_iff, ← thin_zero, thin_inj.eq_iff, thin_zero]
  constructor
  · rintro ⟨⟨j, e⟩, rfl⟩; exact ⟨j, x, by rw [Subtype.ext e]⟩
  · rintro ⟨j, z, k⟩; obtain ⟨k1, rfl⟩ := Prod.mk.inj k
    exact ⟨⟨_, rfl⟩, congrArg Prod.snd k1⟩

lemma range_cover : TangleCategory.support P.frame ⊆ ⋃ i, range (ribbon (C i)).f := by
  rintro ⟨x, z⟩ h
  obtain ⟨u, hz⟩ := (P.definingPair_zero _).mp ((P.frame_mem _).mp h)
  obtain ⟨i, j, θ, e⟩ := D.exists_coordinate u
  refine mem_iUnion.mpr ⟨i, ((θ⁻¹, 0), D.height i j), Prod.ext (Subtype.ext ?_)
      (thin_zero.trans hz.symm)⟩
  change C i (θ⁻¹⁻¹, _) = _
  rw [inv_inv]
  exact e

lemma turn_back (hp : D.LinearAtHeights bit P.f) (i) :
    RotatedCircles (word bit i) (D.height i)
      (pullFrame smoothAnnulus (B := smoothSlab n) (ribbon (C i)).f P.frame) := by
  let E := ribbon (C i)
  have he (p) : FramedFamily.LocalDiffeoAt smoothAnnulus (smoothSlab n) E.f p :=
    E.preservesOrientation.regular _
  refine ⟨D.mono i, Set.ext (fun p =>
    (he p).supp_iff.trans (D.ribbon_support P i _)), ?_⟩
  intro j θ v
  let p : smoothAnnulus.X := ((θ, 0), D.height i j)
  let x := (E.f p).1
  let dE := derivAt smoothAnnulus (smoothSlab n) E.f p
  have h0 : E.f p = (x, 0) := Prod.ext rfl thin_zero
  have hx : x.val ∈ D.draw := D.mem_curve i j _
  let dEy : ℝ := (dE v).2
  let vy : ℝ := v.1.2
  have a : P.frame (E.f p) (dE v) = zip2
      (dEy * (π / 2), derivAt (smoothPage n) R P.scalar x (dE v).1) := by
    rw [h0]; exact P.frame_apply x hx ..
  have s0 : SmoothAt smoothAnnulus openBand (Prod.snd ∘ Prod.fst) p :=
    smoothAt_snd.comp smoothAt_fst
  have d0 := (smoothAt_snd (A := smoothPage n) (B := openBand)).d_comp (he p).smoothAt
  have dz : dEy = 2 / π * vy := by
    have f : SmoothAt openBand openBand thin ((Prod.snd ∘ Prod.fst) p) :=
      LocalDiffeoAt.smoothAt (thin_pos.regular _)
    erw [show Prod.snd ∘ E.f = thin ∘ (Prod.snd ∘ Prod.fst) from rfl,
      f.d_comp s0, smoothAt_snd.d_comp smoothAt_fst, d_snd, d_fst, d_snd] at d0
    exact (DFunLike.congr_fun d0 v).symm.trans (d_thin _)
  let u := (D.height i j).val
  have ea : (P.scalar ∘ Prod.fst) ∘ E.f =ᶠ[𝓝 p]
      line (bit i j) u ∘ (Subtype.val ∘ Prod.snd) :=
    (hp i j θ⁻¹).comp_tendsto (ct_ambientEmbeddingB.continuousAt (x := p))
  have df := d_congr (A := smoothAnnulus) (B := R) ea
  have sp := P.scalar_smoothAt (E.f p).1
  have sv : SmoothAt openBand R Subtype.val p.2 :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)
  erw [(sp.comp smoothAt_fst).d_comp (he p).smoothAt, sp.d_comp smoothAt_fst,
    (Heights.smoothAt_line _ _ _).d_comp (sv.comp smoothAt_snd), sv.d_comp smoothAt_snd,
    d_fst, d_snd, d_band_val] at df
  have dq : derivAt (smoothPage n) R P.scalar x (dE v).1 = if bit i j then -v.2 else v.2 :=
    (DFunLike.congr_fun df v).trans (d_line ..)
  have nz : (2 / π * vy) * (π / 2) = vy := by
    field_simp [Real.pi_ne_zero]
  rw [dz, nz, dq] at a
  exact ⟨(congrArg (fun z => z 0) a).trans (zip2_fst ..),
    (congrArg (fun z => z 1) a).trans (zip2_snd ..)⟩

theorem rotatedCircles_signedFunction [Finite ι] (L : ParityLaw n) (hs : Spans C b)
    (hq : EvenAtPunctures n b)
    (hd : Multicurve n D.draw) :
    ∃ P : SignedFunction n D.draw, ∀ i,
      RotatedCircles (alternatingWord n b (C i).curveClass).toSigns (D.height i)
        (pullFrame smoothAnnulus (B := smoothSlab n) (ribbon (C i)).f P.frame) := by
  obtain ⟨P, hp⟩ := D.aligned _ (D.transverseGerms L hs hq) hd
  exact ⟨P, D.turn_back _ P hp⟩

end Heights

lemma RotatedCircles.unique {x : Signs} {s} {v w} (hv : RotatedCircles x s v)
    (hw : RotatedCircles x s w) :
    v = w := by
  funext p
  have e : TangleCategory.support v = TangleCategory.support w := hv.axis.trans hw.axis.symm
  by_cases h : p ∈ TangleCategory.support v
  · obtain ⟨i, z, rfl⟩ := hv.axis ▸ h
    apply ContinuousLinearMap.ext
    intro u
    ext j; fin_cases j
    · exact (hv.form _ _ _).1.trans (hw.form _ _ _).1.symm
    · exact (hv.form _ _ _).2.trans (hw.form _ _ _).2.symm
  · have a : v p = 0 := not_not.mp h
    rw [e] at h
    exact a.trans (not_not.mp h).symm

end Pages.PlanarCurves

end

end OAI.Geometry.ExoticSphere
