module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.CellarModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.FoldApprox
import OAI.NumberTheory.Langlands.Profile.StepApprox

/-!
# Aperture formula

Assembly after passing to the limit from step profiles.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
lemma Palette.sp_le_of_ge {R : Arith} {F : GField} (A : Palette R F)
    (v : FinPlace F) {s t : ℝ} (h : t ≤ s) (X : R.Bundle) (x y : X.Cut) :
    A.sp v s t X x ≤ A.sp v s t X y := by
  rw [← (A.place v).grow_le_grow s t X]
  exact ((A.spec v).strip_of_ge _ _ X _ h).le.trans
    ((A.spec v).strip_of_ge _ _ X _ h).ge
end OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
open Filter Topology
variable {F : GField} {v : FinPlace F}
  {f a b : Profile F.G} {D H : ℝ}

private lemma step_majorant (f : Profile F.G) : ∃ m : Profile F.G, m.Step ∧ f ≤ m := by
  obtain ⟨x,y,c,-,-,hle⟩ := f.exists_slab
  exact ⟨Profile.slab x y c, Profile.step_bar .., hle⟩

namespace Setup

variable {C : Cellar F}

lemma formula (R : Setup C v)
    (hab : (a ⊓ b).mass = 0) (hD : DepthBound v a b D) (h : D ≤ H)
    {m : Profile F.G} (hm : m.Step) (hle : f+a+b ≤ m)
    (hw : ∀ u : Profile F.G, u ≤ m → u.mass ≤ (f+a+b).mass → R.ok u)
    (e : C.E) :
    C.excess e H f a b = C.r * overlap v a b := by
  obtain ⟨S, p,q,r,-,hp,hq,hr,hbound,hd⟩ := fold_triple v hm hle
  have hl := C.excess_tendsto e (hD.nonneg.trans h) hp.limit hq.limit hr.limit
  have hq' (n) : q n ≤ m :=
    le_trans (le_add_of_nonneg_left bot_le)
      ((le_add_of_nonneg_right bot_le).trans (hbound n))
  have hu := (overlap_tendsto v hq.limit hr.limit (Eventually.of_forall hq')).const_mul C.r

  refine tendsto_nhds_unique (hl.congr ?_) hu
  intro n
  refine (R.paid_step (hq.step n) (hr.step n) (hd hab n)
    ((S n).depth (hq.has n) (hr.has n) hD)).eq (hp.step n) (hw _ (hbound n) ?_) h e
  simp only [Profile.mass_add]
  exact add_le_add (add_le_add (hp.mass n) (hq.mass n)) (hr.mass n)

end Setup

namespace Cellar

variable (C : Cellar F) (hx : PairApex C.r (logPrime v.p) (coeff v) (Fits C.w) C.m)
include hx

lemma formula (hab : (a ⊓ b).mass = 0) (hw : (f+a+b).mass ≤ C.w)
    (hD : DepthBound v a b D) (h : D ≤ H) (e : C.E) :
    C.excess e H f a b = C.r * overlap v a b := by
  obtain ⟨m,hm,hle⟩ := step_majorant (f+a+b)
  exact (Setup.full hx).formula hab hD h hm hle (fun _ _ h => h.trans hw) e

lemma through (ha : (f+a).mass ≤ C.w) (hb : (f+b).mass ≤ C.w)
    (ht : ThinOrbits v a) (hm : MatchedThrough v a b H) (h : 0 < H) :
    C.S H (f+a) ≤ C.S H (f+b) := by
  obtain ⟨m,hm',hle⟩ := step_majorant (f+a+b)
  obtain ⟨S,p,q,r,hc,hp,hq,hr,-⟩ := fold_triple v hm' hle
  let Hn (n) := (S n).c*(S n).c*H
  have hH : Tendsto Hn atTop (𝓝 H) := by
    simpa using! (hc.mul hc).mul_const H
  have hn (n) : 0 ≤ Hn n := mul_nonneg (mul_self_nonneg _) h.le

  refine C.S_le_of_tendsto h.le hH (Eventually.of_forall hn)
    (hp.limit.add hq.limit) (hp.limit.add hr.limit) (Eventually.of_forall fun n =>
      (Setup.full hx).through_step (hp.step n) (hn n) (hq.step n) (hr.step n)
        ((S n).thin (hq.has n) ht) ((S n).matched (hq.has n) (hr.has n) hm h) ?_ ?_)
  · refine le_trans ?_ ha
    rw [Profile.mass_add,Profile.mass_add]
    exact add_le_add (hp.mass n) (hq.mass n)
  · refine le_trans ?_ hb
    rw [Profile.mass_add,Profile.mass_add]
    exact add_le_add (hp.mass n) (hr.mass n)

lemma formula_le (hab : (a ⊓ b).mass = 0) (hw : (f+a+b).mass ≤ C.w)
    (h : 0 ≤ H) (e : C.E) :
    C.excess e H f a b ≤ C.r * overlap v a b := by
  obtain ⟨D,hD⟩ := exists_depthBound v a b
  exact (C.excess_mono e h (le_max_left H D) _ _ _).trans_eq
    (C.formula hx hab hw hD (le_max_right ..) e)

end Cellar

namespace IsSlots

variable [Arith.EvalRank] {R : Arith} {A : Palette R F} {X : R.Bundle} {r w : ℝ}
  {P : Profile F.G → X.Cut}

theorem aperture_of_apex (h : IsSlots X r w P) (hs : (A.spec v).Good)
    (ha : PairApex r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v)) :
    Aperture A X r w P v := by
  let C := h.cellar A v
  rw [← h.cellar_m] at ha
  refine ⟨?_,?_,?_,?_⟩
  · intro e f a b s t hab hw hst
    rw [h.eval_spCross_eq A v hst _ _ _ _ ((Setup.full (C := C) ha).base hw)]
    exact add_le_add le_rfl (C.formula_le ha hab hw (sub_nonneg.mpr hst) (some e))
  · intro e f a b s t D hab hw hD hst
    have h' := le_sub_iff_add_le'.mpr hst
    have h'' := sub_nonneg.mp (hD.nonneg.trans h')
    rw [h.eval_spCross_eq A v h'' _ _ _ _ ((Setup.full (C := C) ha).base hw)]
    exact congrArg (_ + ·) (C.formula ha hab hw hD h' (some e))
  · intro f a b s t D hab hw hD hst
    exact h.bottom_cellar A v hD.nonneg hst f a b
      ((C.formula ha hab hw hD (le_sub_iff_add_le'.mpr hst) C.sector).trans
        (C.formula ha hab hw hD le_rfl C.sector).symm).le

  · intro f a b s t hu hw ht hm
    rcases le_or_gt t s with he|he
    · exact A.sp_le_of_ge v he X _ _
    exact (h.sp_le_cellar A v _ _ _ _).mpr (C.through ha hu hw ht hm (sub_pos.mpr he))

theorem aperture_thin (h : IsSlots X r w P) (hs : (A.spec v).Good)
    {x D M : ℝ} (hM : 0 < M)
    (ha : PairApex r (logPrime v.p) (coeff v) (FitsThin w x D M) (crossLen A X P v))
    (hab : (a ⊓ b).mass = 0) (hw : FitsThin w x D (M/4) (f+a+b)) :
    ∀ᶠ H in atTop, crossLen A X P v H (f+a) (f+b) = H*(r*f.mass) + r*overlap v a b := by
  rw [← h.cellar_m] at ha
  let S := Setup.thin (C := h.cellar A v) hM ha
  obtain ⟨t,ht⟩ := exists_depthBound v a b
  filter_upwards [eventually_ge_atTop t] with H hH
  rw [h.crossLen_eq A v (ht.nonneg.trans hH) _ _ _ (S.base hw)]
  have hle : f+a+b ≤ Profile.slab x (x+D) (M/4) :=
    Profile.le_slab (fun z => (hw.2 z).1) (fun z => (hw.2 z).2)

  refine congrArg (_ + ·) (S.formula hab ht hH (Profile.step_bar ..) hle ?_ _)
  intro u hu hu'
  exact ⟨hu'.trans_lt hw.1, fun z =>
    ⟨(hu z).trans (Profile.slab_le (by positivity) _), Profile.in_slab hu z⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {F : GField} {C : Cellar F} {v : FinPlace F}

/-- Further gates for the non-Galois aperture law. -/
lemma Setup.full_gate (ha : PairApex C.r (logPrime v.p) (coeff v) (Fits C.w) C.m)
    (hb : BlocksMatch C.r (logPrime v.p) (coeff v) (Fits C.w) C.m)
    (S : Subgroup F.G) : (full ha).Gate S where
  depth {p q x y a b} hxy hl hd hu hw := by
    have h := hb.multiMatch S (p.time x) (y-x) p.g q.g (q.j-p.j) a b
      (sub_pos.mpr hxy) hl (p.apart_shift S q hd) hu hw
    rw [Lane.time_shift,
      show p.time x + (y-x) = p.time y by rw [← p.time_sub,add_sub_cancel],
      show q.time x + (y-x) = q.time y by rw [← q.time_sub,add_sub_cancel]] at h
    exact h
  upper {p q x y a b} hxy hl hd hu hw f _ hok H h := by
    refine le_trans (C.formula_le ha
      (by rw [p.band_inf S q hl hd, Profile.mass_zero]) hok h C.sector) ?_
    rw [p.overlap_band S q hxy.le hl hu hw, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (p.diff_touch_le S q x y)
      (mul_nonneg C.hr (mul_nonneg (mul_nonneg (Lane.share_pos S).le hu) hw))

theorem IsActive.pool_depths [Arith.EvalRank]
    {R : Arith} {A : Palette R F} {X : R.Bundle} {r w : ℝ}
    {P : Profile F.G → X.Cut} (h : IsActive A X r w P) (hs : (A.spec v).Good)
    {S : Subgroup F.G} {p q : Lane v} {x y a b : ℝ}
    (hxy : x < y) (hl : y-x ≤ logPrime v.p) (hd : p.Apart S q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : Profile F.G} (hf : f.Step)
    (hw : (f + p.band S x y a + q.band S x y b).mass ≤ w) (s t : ℝ) :
    let g := f + p.band S x y a
    let k := f + q.band S x y b
    let D := (a+b)*p.touch S q y
    (t-s ≤ max 0 (b-a) * p.touch S q x →
      A.sp v s t X (P g) ≤ A.sp v s t X (P k)) ∧
    (s+D ≤ t →
      ((A.place v).slide s t (s+D) t X.obj).push (spCross A X P v s t g k) ≤
        A.sp v (s+D) t X (P f)) := by
  let h' := h.toIsSlots
  let C := h'.cellar A v
  have h₁ := h.apex v
  have h₂ := h.blocks v
  rw [← h'.cellar_m] at h₁ h₂
  have hg := Setup.full_gate (C := C) h₁ h₂ S
  dsimp only

  constructor
  · intro ht
    rcases le_or_gt t s with he|he
    · exact A.sp_le_of_ge v he X _ _
    have hab : a ≤ b := by
      by_contra! h
      rw [max_eq_left (sub_nonpos.mpr h.le),zero_mul] at ht
      exact he.not_ge (sub_nonpos.mp ht)
    rw [max_eq_right (sub_nonneg.mpr hab)] at ht
    apply (h'.sp_le_cellar A v _ _ _ _).mpr
    exact hg.through hxy hl hd ha hab hf
      ((Profile.mass_le_mass (le_add_of_nonneg_right bot_le)).trans hw)
      ((Profile.mass_le_mass (add_le_add (le_add_of_nonneg_right bot_le) le_rfl)).trans hw)
      (sub_nonneg.mpr he.le) ht
  · intro ht
    have hp := hg.paid hxy hl hd ha hb
    exact h'.bottom_cellar A v hp.nonneg ht _ _ _
      ((hp.eq hf hw (le_sub_iff_add_le'.mpr ht) C.sector).trans
        (hp.eq hf hw le_rfl C.sector).symm).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
