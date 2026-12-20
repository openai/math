module
public import OAI.NumberTheory.EllipticRank.Gate.Contract

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open scoped BigOperators
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv Arrow

namespace Combo

/-- Convex mixture. Helpers for reading affine constraints. -/
structure Mix (a b : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  sum : a+b = 1

def Reading (a b x y z : ℝ) := z = a*x + b*y

variable {a b : ℝ} {x y z x' y' z' : ℝ}

namespace Reading

lemma add (h : Reading a b x y z) (h' : Reading a b x' y' z') :
    Reading a b (x+x') (y+y') (z+z') := by
  unfold Reading at *
  rw [h,h']
  ring

lemma sub (h : Reading a b x y z) (h' : Reading a b x' y' z') :
    Reading a b (x-x') (y-y') (z-z') := by
  unfold Reading at *
  rw [h,h']
  ring

lemma mul (h : Reading a b x y z) (c : ℝ) :
    Reading a b (c*x) (c*y) (c*z) := by
  unfold Reading at *
  rw [h]
  ring

lemma expect {ι : Type} [Fintype ι] {x y z : ι → ℝ}
    (h : ∀ i, Reading a b (x i) (y i) (z i)) :
    Reading a b (𝔼 i, x i) (𝔼 i, y i) (𝔼 i, z i) := by
  unfold Reading at *
  simp_rw [h, Finset.expect_add_distrib, Finset.mul_expect]

end Reading

namespace Mix

lemma const (w : Mix a b) : Reading a b x x x := by
  unfold Reading
  rw [← add_mul,w.sum,one_mul]

lemma le (w : Mix a b) (hx : x ≤ x') (hy : y ≤ y')
    (h : Reading a b x y z) (h' : Reading a b x' y' z') : z ≤ z' := by
  unfold Reading at *
  rw [h,h']
  exact add_le_add (mul_le_mul_of_nonneg_left hx w.ha) (mul_le_mul_of_nonneg_left hy w.hb)

end Mix
end Combo

open Combo

section direct
variable {a b : ℝ} {t : Script} {r : Shard} {x : Cast t r} {p q : t.Price r}

private theorem direct_mix (w : Combo.Mix a b) (hp : x.Direct p) (hq : x.Direct q) :
    x.Direct (a • p + b • q) where
  plain t h good := by
    change a * p _ + b * q _ = _
    rw [hp.plain _ h good,hq.plain _ h good, ← add_mul,w.sum,one_mul]
  winner j := by
    refine w.le (hp.winner j) (hq.winner j) w.const ?_
    apply Reading.add _ w.const
    apply Reading.sub
    · apply Reading.add w.const
      apply Reading.mul
      rfl
    · apply Reading.mul
      apply Reading.expect
      intro; rfl

end direct

private theorem echo_mix {a b : ℝ} {t : Script} {r : Shard} {p q : t.Price r}
    (w : Combo.Mix a b) {L : Lyric (t.S r)} {X Y A B C D : t.Mark} {i j k : ℝ}
    (hp : L.Echo (t.lyr r p) i X Y A B C D)
    (hq : L.Echo (t.lyr r q) j X Y A B C D) (h : Reading a b i j k) :
    L.Echo (t.lyr r (a • p + b • q)) k X Y A B C D := by
  unfold Lyric.Echo at *
  refine w.le hp hq ?_ ?_
  · rfl
  · apply Reading.add _ h
    apply Reading.add w.const
    rfl

private theorem voice_mix {a b : ℝ} {t : Script} {r : Shard} {p q : t.Price r}
    (w : Combo.Mix a b) (hp : t.Voice r p) (hq : t.Voice r q) :
    t.Voice r (a • p + b • q) where
  graph x hx := by
    constructor
    · refine w.le (hp.graph _ hx).1 (hq.graph _ hx).1 ?_ w.const
      rfl
    · refine w.le (hp.graph _ hx).2 (hq.graph _ hx).2 w.const ?_
      apply Reading.add _ w.const
      rfl
  playAdd x y hx hy h :=
    echo_mix w (hp.playAdd x y hx hy h)
      (hq.playAdd x y hx hy h) w.const
  lane x L hx :=
    echo_mix w (hp.lane x L hx)
      (hq.lane x L hx) w.const
  post s x hs hx h :=
    echo_mix w (hp.post s x hs hx h)
      (hq.post s x hs hx h) w.const
  pre s x hs hx h :=
    echo_mix w (hp.pre s x hs hx h)
      (hq.pre s x hs hx h) w.const
  missing x hx h :=
    echo_mix w (hp.missing x hx h)
      (hq.missing x hx h) w.const
  square x y z n hx hy hz hn h :=
    echo_mix w (hp.square x y z n hx hy hz hn h)
      (hq.square x y z n hx hy hz hn h) w.const
  keeps x hx u n h := by
    refine echo_mix w (hp.keeps x hx u n h) (hq.keeps x hx u n h) ?_
    apply Reading.add _ w.const
    apply Reading.sub w.const
    rfl
  keepsSlot s hs u n h := by
    refine w.le (hp.keepsSlot s hs u n h) (hq.keepsSlot s hs u n h) ?_ w.const
    rfl
  active x e nn h := by
    unfold Active
    refine w.le (hp.active x e nn h) (hq.active x e nn h) w.const ?_
    apply Reading.add _ w.const
    rfl

namespace Cast

variable {t : Script} {r : Shard} {x : Cast t r} {m : x.Meets}

theorem convex_extra (menu : (x.palette m).Menu) :
    Convex ℝ (x.extra m menu) := by
  rintro p ⟨A,C⟩ q ⟨a,c⟩ u v hu hv huv
  have w : Combo.Mix u v := ⟨hu,hv,huv⟩
  exact ⟨direct_mix w A a, voice_mix w C c⟩

/-- Menu guarantees give both Gate commitments. -/
theorem unwrap {menu : (x.palette m).Menu} {p : (x.palette m).Table}
    (h : Palette.Prices (x.extra m) menu p) :
    x.Direct p ∧ t.Voice r p :=
  convexHull_min (le_refl _) (convex_extra menu) h.extra
