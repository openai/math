module

public import OAI.NumberTheory.Langlands.BUP.UltraHom
public import OAI.NumberTheory.Langlands.DSeries.DSeriesPhase
public import OAI.NumberTheory.Langlands.VerdierDef
import OAI.NumberTheory.Langlands.UltraFunctional
import OAI.NumberTheory.Langlands.DSeries

/-!
# Descending the ultralimit price along Verdier localization
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP

open CategoryTheory Limits DG Filter

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} [Stable K.pre] {D : TriCat.{0}}

structure Setup (s : Series U C) (F : K.pre.triCat ⥤ D) : Prop where
  mat : K.Matches s
  frac : Fractions K.kernel F
  exact : TriCat.Exact F

namespace Setup

variable {s : Series U C} {F : K.pre.triCat ⥤ D} (h : Setup s F)
  {x y : K.pre.Obj} {X Y : D}
include h

lemma bulk (x : K.pre.Obj) : s.Bulk x.1 := h.mat.bulk.mp x.2

lemma zero_iff (x : K.pre.Obj) : IsZero (F.obj x) ↔ s.Neg x.1 :=
  h.frac.isZero_iff.trans (h.mat.neg x.2)

lemma event : K.EventuallyExact F where
  stable := inferInstance
  exact := h.exact
  kills x e := (h.zero_iff x).mpr (s.neg_isZero e)

lemma surj (X : D) : ∃ x, Nonempty (F.obj x ≅ X) :=
  h.frac.essSurj.mem_essImage X

def rep (X : D) : K.pre.Obj := (h.surj X).choose

def iso (X : D) : F.obj (h.rep X) ≅ X := (h.surj X).choose_spec.some

lemma tau_map {f : x ⟶ y} (hf : IsIso (F.map f)) : s.τ y.1 = s.τ x.1 := by
  obtain ⟨c, _, t⟩ := K.pre.triCat.cone f
  refine s.τ_of_neg (Eventually.of_forall (K.ext_iff.mp t.ext)) (h.bulk _) (h.bulk _) ?_
  exact (h.zero_iff c).mp ((h.exact t).iso₁_iff.mp hf)

lemma tau_iso (e : F.obj x ≅ F.obj y) : s.τ x.1 = s.τ y.1 := by
  obtain ⟨_, f, g, hf, w⟩ := h.frac.roof e.hom
  exact (h.tau_map hf).trans (h.tau_map (f := g) (by rw [← w]; infer_instance)).symm

lemma charge_rep (e : F.obj x ≅ X) : s.Z (h.rep X).1 = s.Z x.1 := by
  rw [← (h.bulk _).phaseLaw.charge, ← (h.bulk x).phaseLaw.charge,
    h.tau_iso (h.iso _ ≪≫ e.symm)]

lemma high_rep (e : F.obj x ≅ X) (p : ℝ) :
    s.High p (h.rep X).1 ↔ s.High p x.1 := by
  unfold DSeries.High
  rw [h.tau_iso (h.iso _ ≪≫ e.symm)]

lemma low_rep (e : F.obj x ≅ X) (p : ℝ) :
    s.Low p (h.rep X).1 ↔ s.Low p x.1 := by
  unfold DSeries.Low
  rw [h.tau_iso (h.iso _ ≪≫ e.symm)]

lemma lift_susp (t : D.susp X Y) :
    ∃ y, Nonempty (F.obj y ≅ Y) ∧ ∀ᶠ i in U.f, (C i).triCat.susp ((h.rep X).1 i) (y.1 i) := by
  obtain ⟨y, r⟩ := K.pre.triCat.exists_susp (h.rep X)
  exact ⟨y, ((r.map h.exact).of_iso (h.iso X) (.refl _)).iso t,
    Eventually.of_forall fun i => r.map (K.eval i).exact⟩

variable [U.CI]

lemma map_zero {p : ℝ} (a : s.High p x.1) (b : s.Low p y.1)
    (f : x ⟶ y) : F.map f = 0 := by
  obtain ⟨A, A', B', B, ha, hb, za, zb, t, u, z⟩ := s.orth (h.bulk x) (h.bulk y) a b
  let a₀ : K.pre.Obj := ⟨A, h.mat.bulk.mpr ha⟩
  let b₀ : K.pre.Obj := ⟨B, h.mat.bulk.mpr hb⟩
  let a' : K.pre.Obj := ⟨A', h.mat.bulk.mpr (s.bulk_right (Eventually.of_forall t) ha (h.bulk x))⟩
  let b' : K.pre.Obj := ⟨B', h.mat.bulk.mpr (s.bulk_left (Eventually.of_forall u) (h.bulk y) hb)⟩
  obtain ⟨g, _, tg⟩ : K.pre.triCat.ext a₀ x a' := K.ext_iff.mpr t
  obtain ⟨_, j, tj⟩ : K.pre.triCat.ext b' y b₀ := K.ext_iff.mpr u
  have := (h.exact tg).iso₁ ((h.zero_iff a').mpr za)
  have := (h.exact tj).iso₂ ((h.zero_iff b').mpr zb)
  rw [← cancel_mono (F.map j), ← cancel_epi (F.map g), zero_comp, comp_zero,
    ← F.map_comp, ← F.map_comp, ← h.exact.map_zero]
  congr 1
  exact K.pre_hom_ext fun i => (z i _).trans (z i _).symm

lemma orth {p : ℝ} (a : s.High p x.1) (b : s.Low p y.1)
    (f : F.obj x ⟶ F.obj y) : f = 0 := by
  obtain ⟨z, d, g, den, eq⟩ := h.frac.roof f
  rw [← cancel_epi (F.map d), comp_zero, eq]
  exact h.map_zero (p := p) (by rwa [DSeries.High, ← h.tau_map den]) b g

lemma precut (p : ℝ) (x : K.pre.Obj) :
    ∃ a b : K.pre.Obj, s.High p a.1 ∧ s.Low p b.1 ∧ D.ext (F.obj a) (F.obj x) (F.obj b) ∧
      s.τ x.1 = s.τ a.1 + s.τ b.1 := by
  obtain ⟨A, B, a, b, hi, lo, t, τ⟩ := s.cut p (h.bulk x)
  exact ⟨⟨A, h.mat.bulk.mpr a⟩, ⟨B, h.mat.bulk.mpr b⟩, hi, lo,
    (K.ext_iff.mpr t).map h.exact, τ⟩

def price : Price D where
  High p X := s.High p (h.rep X).1
  Low p X := s.Low p (h.rep X).1
  high_iso a e := (h.high_rep (h.iso _ ≪≫ e) _).mpr a
  low_iso a e := (h.low_rep (h.iso _ ≪≫ e) _).mpr a
  high_susp t :=
    let ⟨_, ⟨e⟩, u⟩ := h.lift_susp t
    (h.high_rep e _).trans (s.high_susp u (h.bulk _))
  low_susp t :=
    let ⟨_, ⟨e⟩, u⟩ := h.lift_susp t
    (h.low_rep e _).trans (s.low_susp u (h.bulk _))
  high_mono := s.high_mono
  low_mono := s.low_mono
  orth {X Y} _ a b f := by
    rw [← cancel_mono (h.iso Y).inv, ← cancel_epi (h.iso X).hom, zero_comp, comp_zero]
    exact h.orth a b _
  bounded _ := (h.bulk _).bounded
  exists_cut p X := by
    obtain ⟨a, b, hi, lo, t, _⟩ := h.precut p (h.rep X)
    exact ⟨_, _, (h.high_rep (.refl (F.obj a)) _).mpr hi, (h.low_rep (.refl (F.obj b)) _).mpr lo,
      t.of_iso (.refl _) (h.iso X) (.refl _)⟩
  Z X := s.Z (h.rep X).1
  add := by
    rintro X Y Z ⟨_, _, t⟩
    obtain ⟨_, _, _, _, _, i, j, k, u, _⟩ := h.frac.triangleLift h.exact t
    rw [h.charge_rep i, h.charge_rep j, h.charge_rep k]
    exact s.add (Eventually.of_forall (K.ext_iff.mp u.ext)) (h.bulk _) (h.bulk _)
  sector ab w a b n :=
    (h.bulk _).phaseLaw.sector ab w (Eventually.and a b) fun z =>
      n (((h.zero_iff _).mpr ((h.bulk _).neg_iff.mpr z)).of_iso (h.iso _).symm)

lemma charge (x : K.pre.Obj) : h.price.Z (F.obj x) = s.Z x.1 :=
  h.charge_rep (.refl _)

lemma high (p : ℝ) (x : K.pre.Obj) : h.price.High p (F.obj x) ↔ s.High p x.1 :=
  h.high_rep (.refl _) _

lemma low (p : ℝ) (x : K.pre.Obj) : h.price.Low p (F.obj x) ↔ s.Low p x.1 :=
  h.low_rep (.refl _) _

lemma cut (p : ℝ) (x : K.pre.Obj) :
    ∃ a b, h.price.IsCut p (F.obj a) (F.obj x) (F.obj b) ∧
      ∀ q, s.r q x.1 = s.r q a.1 + s.r q b.1 := by
  obtain ⟨a, b, hi, lo, t, u⟩ := h.precut p x
  refine ⟨a, b, ⟨(h.high ..).mpr hi, (h.low ..).mpr lo, t⟩, fun q => ?_⟩
  rw [← (h.bulk x).phaseLaw.test, u]
  exact ((h.bulk a).phaseLaw.add (h.bulk b).phaseLaw).test q

lemma r (p : ℝ) (x : K.pre.Obj) : h.price.r p (F.obj x) = s.r p x.1 := by
  obtain ⟨a, b, t, u⟩ := h.cut p x
  obtain ⟨c, d, t', u'⟩ := h.cut (p+1) a
  have hd := t'.high_B t.high
  rw [h.price.r_split p t, u, h.price.r_split p t', u']
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [h.price.r_ge (h.price.high_ge t'.high)]
    refine ((h.bulk c).phaseLaw.r_eq_zero_iff.mpr ?_).symm
    filter_upwards [(h.high ..).mp t'.high] with y hy
    exact fun k => hy.not_gt k.2
  · rw [h.price.r_of_icc ⟨h.price.high_ge hd, t'.low⟩, h.charge]
    refine ((h.bulk d).phaseLaw.r_eq_im ?_).symm
    filter_upwards [(h.high ..).mp hd, (h.low ..).mp t'.low] with y i j
    exact ⟨i.le,j⟩
  · rw [h.price.r_low t.low]
    refine ((h.bulk b).phaseLaw.r_eq_zero_iff.mpr ?_).symm
    filter_upwards [(h.low ..).mp t.low] with y hy
    exact fun k => hy.not_gt k.1

lemma mass (x : K.pre.Obj) : h.price.mass (F.obj x) = s.mass x.1 := by
  rw [← (h.price.phaseLaw _).mass, ← (h.bulk x).phaseLaw.mass,
    (h.price.phaseLaw _).unique (h.bulk x).phaseLaw (fun p => h.r p x)]

end Setup
end OAI.NumberTheory.Langlands.BUP
