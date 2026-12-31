module

public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueSite
import OAI.NumberTheory.Langlands.BlochKato.Price.Laws
import OAI.NumberTheory.Langlands.AcBasic

/-! # Rank on a site -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac NNReal
variable {O : Type} [CommRing O]

@[ext]
structure Site.Rate (D : Site O) where
  val : D.R → ℝ≥0
  zero : val 0 = 0
  left (x y) : val (x * y) ≤ val y
  right (x y) : val (x * y) ≤ val x
  add_le (x y) : val (x + y) ≤ val x + val y
  block (x y p q r s) (px : p * x = x) (py : p * y = 0) (qx : q * x = 0) (qy : q * y = y)
      (xr : x * r = x) (yr : y * r = 0) (xs : x * s = 0) (ys : y * s = y) :
    val (x + y) = val x + val y
  unit : val D.e = 1
  mul (x y) : val (D.t x y) = val x * val y

variable {D : Site O} {u : D.Frame}

namespace Corner

theorem double (v : D.Frame) (x y : D.R) :
    ∃ (X : D.venue v) (f g : Mor X X), stamp f = x ∧ stamp g = y := by
  obtain ⟨p, hp, hx, hy⟩ := D.units x y
  exact ⟨⟨p, hp⟩, ⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl⟩

end Corner

namespace Site.Rate
variable (t : D.Rate)

lemma sfx {x y z : D.venue u} (f : Mor x y) (g : Mor y z) (h : Mor z y)
    (gh : g ≫ₐ h = aid y) : t.val (stamp (f ≫ₐ g)) = t.val (stamp f) := by
  refine le_antisymm (t.left ..) ?_
  simpa only [← stamp_seq, Mor.seq_assoc, gh, Mor.seq_aid] using
    t.left (stamp h) (stamp (f ≫ₐ g))

lemma pfx {x y z : D.venue u} (f : Mor x y) (g : Mor y z) (h : Mor y x)
    (hf : h ≫ₐ f = aid y) : t.val (stamp (f ≫ₐ g)) = t.val (stamp g) := by
  refine le_antisymm (t.right ..) ?_
  simpa only [← stamp_seq, ← Mor.seq_assoc, hf, Mor.aid_seq] using
    t.right (stamp (f ≫ₐ g)) (stamp h)

def rank (t : D.Rate) (v : D.Frame) : Rank (D.venue v) where
  val f := t.val (stamp f)
  zero _ _ := t.zero
  seq_left f g := t.left (stamp g) (stamp f)
  seq_right f g := t.right (stamp g) (stamp f)
  mul f g := t.mul (stamp f) (stamp g)
  unit := t.unit
  block {x y x' y'} f g := by
    rw [bip.map, bip.lift, stamp_add]
    let e {a b : D.venue v} : Mor (bip a b) (bip a b) := bip.fst ≫ₐ bip.inl
    let d {a b : D.venue v} : Mor (bip a b) (bip a b) := bip.snd ≫ₐ bip.inr

    rw [t.block _ _ (stamp (@e y y')) (stamp (@d y y'))
      (stamp (@e x x')) (stamp (@d x x'))]
    · rw [t.sfx _ _ _ (bip.inl_fst ..), t.sfx _ _ _ (bip.inr_snd ..),
        t.pfx _ _ _ (bip.inl_fst ..), t.pfx _ _ _ (bip.inr_snd ..)]
    all_goals rw [← stamp_seq]; simp [e, d, -stamp_seq]

lemma scale (v : D.Frame) (a : O) (x) :
    t.val (a • x) = t.val (a • D.e) * t.val x := by
  obtain ⟨X, f, _, rfl, _⟩ := Corner.double v x x
  exact (t.rank v).scale a f

end Site.Rate

namespace Rank

lemma split_add {C : Ac} [Tensor C] (t : Rank C)
    {X Y : C} (f g : Mor X Y) (p q : Mor Y Y) (r s : Mor X X)
    (fp : f ≫ₐ p = f) (gp : g ≫ₐ p = 0) (fq : f ≫ₐ q = 0) (gq : g ≫ₐ q = g)
    (rf : r ≫ₐ f = f) (rg : r ≫ₐ g = 0) (sf : s ≫ₐ f = 0) (sg : s ≫ₐ g = g) :
    t.val (f + g) = t.val f + t.val g := by
  refine le_antisymm (t.add ..) ?_
  have h : bip.map f g = (bip.desc r s ≫ₐ (f + g)) ≫ₐ bip.lift p q := by
    apply bip.ext_out <;> apply bip.ext_in
    all_goals simp [Mor.add_seq, fp, gp, fq, gq, rf, rg, sf, sg]
  rw [← t.block, h]
  exact (t.seq_left ..).trans (t.seq_right ..)

variable (t : Rank (D.venue u)) {X Y Z W : D.venue u}

def pinch (X Y : D.venue u) (a : D.R) : Mor X Y :=
  ⟨spot Y * a * spot X, by
    change spot Y * _ = _
    rw [← mul_assoc, ← mul_assoc, spot_idem], by
    change _ * spot X = _
    rw [mul_assoc, spot_idem]⟩

theorem pinch_left (f : Mor X Y) (p) :
    stamp (f ≫ₐ pinch Y Y p) = spot Y * (p * stamp f) := by
  change spot Y * p * spot Y * stamp f = _
  rw [mul_assoc, spot_stamp, mul_assoc]

theorem pinch_right (f : Mor X Y) (p) :
    stamp (pinch X X p ≫ₐ f) = stamp f * p * spot X := by
  change stamp f * (spot X * p * spot X) = _
  rw [← mul_assoc, ← mul_assoc, stamp_spot]

def link (X Y : D.venue u) : Mor X Y :=
  ⟨spot Y * spot X, by
    change spot Y * _ = _
    rw [← mul_assoc, spot_idem], by
    change _ * spot X = _
    rw [mul_assoc, spot_idem]⟩

theorem stamp_le (f : Mor X Y) (g : Mor Z W) (h : stamp f = stamp g) :
    t.val f ≤ t.val g := by
  have e : link X Z ≫ₐ g ≫ₐ link W Y = f := by
    apply stamp_inj
    change spot Y * spot W * stamp g * (spot Z * spot X) = _
    rw [mul_assoc (spot Y), spot_stamp, mul_assoc, ← mul_assoc (stamp g),
      stamp_spot, ← h, stamp_spot, spot_stamp]
  rw [← e]
  exact (t.seq_right ..).trans (t.seq_left ..)

theorem stamp_eq (f : Mor X Y) (g : Mor Z W) (h : stamp f = stamp g) :
    t.val f = t.val g := le_antisymm (t.stamp_le f g h) (t.stamp_le g f h.symm)

theorem exists_pool (x : D.R) :
    ∃ c, ∀ {X Y : D.venue u} (f : Mor X Y), stamp f = x → t.val f = c := by
  obtain ⟨X, f, _, rfl, _⟩ := Corner.double u x x
  exact ⟨_, fun g => t.stamp_eq g f⟩

def pool (x) := (t.exists_pool x).choose

theorem pool_eq (f : Mor X Y) : t.pool (stamp f) = t.val f :=
  ((t.exists_pool _).choose_spec f rfl).symm

end Rank

namespace Rank

def rate (t : Rank (D.venue u)) : D.Rate where
  val := t.pool
  zero := (t.pool_eq _).trans (t.zero 0 0)
  unit := (t.pool_eq _).trans t.unit
  left x y := by
    obtain ⟨X, f, g, rfl, rfl⟩ := Corner.double u x y
    rw [← stamp_seq, pool_eq, pool_eq]
    exact t.seq_left ..
  right x y := by
    obtain ⟨X, f, g, rfl, rfl⟩ := Corner.double u x y
    rw [← stamp_seq, pool_eq, pool_eq]
    exact t.seq_right ..
  add_le x y := by
    obtain ⟨X, f, g, rfl, rfl⟩ := Corner.double u x y
    rw [← stamp_add, pool_eq, pool_eq, pool_eq]
    exact t.add ..
  mul x y := by
    obtain ⟨X, f, g, rfl, rfl⟩ := Corner.double u x y
    rw [← stamp_tMap, pool_eq, pool_eq, pool_eq]
    exact t.mul ..
  block x y p q r s px py qx qy xr yr xs ys := by
    obtain ⟨X, f, g, rfl, rfl⟩ := Corner.double u x y
    rw [← stamp_add, pool_eq, pool_eq, pool_eq]
    apply t.split_add f g (pinch _ _ p) (pinch _ _ q) (pinch _ _ r) (pinch _ _ s)
    all_goals apply stamp_inj
    all_goals simp [-stamp_seq, pinch_left, pinch_right, px, py, qx, qy, xr, yr, xs, ys]

end Rank

end OAI.NumberTheory.Langlands.BlochKato.Price
