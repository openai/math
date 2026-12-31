module

public import OAI.NumberTheory.Langlands.Cloud.Widen
public import OAI.NumberTheory.Langlands.Cloud.CloudScalar
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Drawer

/-!
# Projection shortfall

Narrowing of cuts (`pmDown` is `pmReduce`); in particular,
a deficit bound for subcuts viewed after specialization.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
variable (A : Cloud)
variable {l g : {x : ℝ // 0 < x}} (w : l ≤ g)

abbrev pmSpout := A.W.down (show l.val ≤ g.val from w)

def pmDown {X} (q : Sb (A.W.aperture g X)) :=
  (A.spread l X).symm ((A.pmSpout w X).push (A.spread g X q))

def pmBack {X} (q : Sb (A.W.aperture l X)) :=
  (A.spread g X).symm ((A.pmSpout w X).pull (A.spread l X q))

variable {X Y : A.N}

lemma spread_pmDown (q) :
    A.spread l X (A.pmDown w q) = (A.pmSpout w X).push (A.spread g X q) :=
  OrderIso.apply_symm_apply _ _

lemma spread_pmBack (q) :
    A.spread g X (A.pmBack w q) = (A.pmSpout w X).pull (A.spread l X q) :=
  OrderIso.apply_symm_apply _ _

lemma pmDown_le {p : Sb (A.W.aperture g X)} {q} :
    A.pmDown w p ≤ q ↔ p ≤ A.pmBack w q := by
  rw [← (A.spread l _).le_iff_le, spread_pmDown, Mor.push_le_iff, ← spread_pmBack,
    OrderIso.le_iff_le]

lemma pmDown_mono : Monotone (A.pmDown (X := X) w) :=
  (show GaloisConnection _ _ from fun _ _ => A.pmDown_le w).monotone_l

lemma pmDown_push {f : Mor (A.W.aperture g X) (A.W.aperture g Y)}
    {h : Mor (A.W.aperture l X) (A.W.aperture l Y)}
    (e : long f ≫ₐ A.pmSpout w Y = A.pmSpout w X ≫ₐ long h) (q) :
    A.pmDown w (f.push q) = h.push (A.pmDown w q) := by
  apply (A.spread l _).injective
  rw [spread_pmDown, spread_push, spread_push, spread_pmDown,
    ← Mor.seq_push, ← Mor.seq_push, e]

lemma pmDown_range {f : Mor (A.W.aperture g X) (A.W.aperture g Y)}
    {h : Mor (A.W.aperture l X) (A.W.aperture l Y)}
    (e : long f ≫ₐ A.pmSpout w Y = A.pmSpout w X ≫ₐ long h) :
    A.pmDown w f.range = h.range := by
  apply (A.spread l _).injective
  rw [spread_pmDown, spread_range, spread_range, ← Mor.range_seq, e, Mor.range_seq]
  rw [pmSpout, (A.W.down_epic _ _).range, Mor.push_top]

lemma pmGap (p q : Sb (A.W.aperture l X)) :
    gap p q = gap (A.spread l X p) (A.spread l X q) / l := by
  rw [gap, gap, aperture_rk, aperture_rk, map_inf, sub_div]
  rfl

namespace Spree

variable {A} {B : Cloud} {F : AF A.N B.N} (s : A.Spree B F)

lemma pmDown_tint {q : Sb (A.W.aperture g X)} {p} (h : A.pmDown w q ≤ p) :
    B.pmDown w (s.tintWash g X q) ≤ s.tintWash l X p := by
  rw [← (A.spread l _).le_iff_le, spread_pmDown] at h
  rw [← (B.spread l _).le_iff_le, spread_pmDown, spread_tintWash, spread_tintWash]
  exact s.inc_down _ h

omit [Wires.ExtensionKit] in
private lemma raw_deficit {c d : ℝ} (w : c ≤ d)
    (j : Sb (A.W.eval d X)) {p : Sb (A.W.eval c X)}
    (hp : p ≤ (A.W.down w X).push j) :
    gap (s.sp p) ((B.W.down w (F X)).push (s.sp (j ⊓ (A.W.down w X).pull p))) ≤
      gap (s.sp ((A.W.down w X).push j)) ((B.W.down w (F X)).push (s.sp j)) := by
  let k := (A.W.down w X).push j
  let q := j ⊓ (A.W.down w X).pull p
  let u := B.W.down w (F X)
  have j' : u.push (s.sp j) ≤ s.sp k := s.inc_down _ le_rfl
  have p' : u.push (s.sp q) ≤ s.sp p :=
    s.inc_down w (Mor.push_le_iff.mpr inf_le_right)
  have split : rk k - rk p = rk j - rk q := by
    rw [← inf_of_le_right hp, ← gap, (A.W.down w X).gap_gc]
    rfl
  have scale (d : ℝ) (r : Sb (A.W.eval d X)) : rk (s.sp r) = s.scale * rk r :=
    s.len_sp r
  have split' : rk (s.sp k) - rk (s.sp p) = rk (s.sp j) - rk (s.sp q) := by
    rw [scale, scale, scale, scale, ← mul_sub, ← mul_sub, split]
  have pair : s.sp q ≤ s.sp j := s.mono inf_le_left
  have t := u.gap_push (s.sp j) (s.sp q)
  rw [gap, gap, inf_of_le_right pair, inf_of_le_right (u.push_mono pair), ← split'] at t
  change gap (s.sp p) (u.push (s.sp q)) ≤ gap (s.sp k) (u.push (s.sp j))
  rw [gap, gap, inf_of_le_right p', inf_of_le_right j']
  linarith only [t]

/-- Given a pair of exactly projecting regions, lifting a narrower subregion to
the wide one does not increase projection deficit under specialization. -/
lemma tint_deficit (j : Sb (A.W.aperture g X)) {p} (hp : p ≤ A.pmDown w j) :
    gap (s.tintWash l X p) (B.pmDown w (s.tintWash g X (j ⊓ A.pmBack w p))) ≤
      gap (s.tintWash l X (A.pmDown w j)) (B.pmDown w (s.tintWash g X j)) := by
  rw [← (A.spread l _).le_iff_le, spread_pmDown] at hp
  rw [pmGap, pmGap B (s.tintWash l X (A.pmDown w j))]
  simp only [spread_pmDown, spread_tintWash, map_inf, spread_pmBack]
  exact div_le_div_of_nonneg_right (raw_deficit s _ _ hp) l.property.le

end Spree
end OAI.NumberTheory.Langlands.Cloud

end
end

/-! Drawer lifts against narrowing. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
variable (A : Cloud)
variable {l g : {x : ℝ // 0 < x}} (w : l ≤ g)

open LatticeModifications PIT
variable [QLinear A.C]
variable {X Y : A.armor.B.N}

abbrev pmSun (e : {x : ℝ // 0 < x}) : Lamp A.armor.B where
  H := (A.armor.socket e).H
  eye := A.armor.eye e
  τ := 0
  factor := 1
  pos := zero_lt_one

lemma pmDown_eye (f : A.armor.B.Arr X Y) :
    A.pmDown (X := Y) w ((A.armor.eye g).map f).range = ((A.armor.eye l).map f).range :=
  A.pmDown_range w (A.W.coeff_down f _)

variable [A.Central]

lemma pmBack_pmDown (p : Sb ((A.armor.eye g).eval X)) :
    A.pmBack (X := X) w (A.pmDown (X := X) w p) =
      p ⊔ ((A.armor.eye g).eval.map (A.tick l X)).range := by
  apply (A.spread g X).injective
  erw [spread_pmBack, spread_pmDown, Mor.pull_push, A.eval_tick,
    ← A.ker_reduce w]
  have e (u v : Sb ((A.W.aperture g) X)) :
      A.spread g X u ⊔ A.spread g X v = A.spread g X (u ⊔ v) := by rw [map_sup]
  refine Eq.trans ?_ (e p _)
  exact congrArg (_ ⊔ ·) ((Depths.Aperture.exact A.C g).sub_ker (A.reduce w X)).symm

lemma pmBack_drawer {p : (A.pmSun l).Cut X} {r} (h : Drawer r p) :
    Drawer r (p := A.pmSun g) (X := X) (A.pmBack (X := X) w p) := by
  obtain ⟨Y,f,t,rfl⟩ := h
  change Drawer (p := A.pmSun g) (X := X) _ (A.pmBack (X := X) w ((A.armor.eye l).map f).range)
  rw [← A.pmDown_eye w f, pmBack_pmDown]
  exact Drawer.sup ⟨_,_,t,rfl⟩ ⟨_,_, A.armor.B.s.supports_passive r (A.tick l X), rfl⟩

/-- Drawer predicate with eye, avoiding lamp coherence. -/
def pmDry (g : {x : ℝ // 0 < x}) (r : A.armor.B.S.Region)
    (p : Sb ((A.armor.eye g).eval X)) :=
  ∃ (Y : A.armor.B.N) (t : A.armor.B.Arr Y X),
    A.armor.B.s.Supports r t ∧ ((A.armor.eye g).map t).range = p

lemma pmBack_dry {p : Sb ((A.armor.eye l).eval X)} {r}
    (b : A.armor.B.S.Bank r) (h : A.pmDry l r p) (f : Mor X X) :
    A.pmDry g r
      (((A.armor.eye g).eval.map f).range ⊓ A.pmBack (X := X) w p) := by
  change Drawer (p := A.pmSun g) r (_ ⊓ _)
  exact Drawer.inf b (A.armor.rich _)
    ⟨_,_, A.armor.B.s.supports_passive r f, rfl⟩ (A.pmBack_drawer w (X := X) (p := p) h)

end OAI.NumberTheory.Langlands.Cloud
