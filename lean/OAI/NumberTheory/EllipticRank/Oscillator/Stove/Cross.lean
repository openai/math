module
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Haven
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Flat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Stove
open Arena.Pt

variable {A : Arena topS} {V : A.Obj} {I : Obj.{0}}

def Dry (T : V.Pt → V.Pt) := ∀ x y, (T x).d (T y) ≤ x.d y

def mix (S T : V.Pt → V.Pt) (x) := mid (S x) (T x)

theorem Dry.mix {S T : V.Pt → V.Pt} (s : Dry S) (t : Dry T) : Dry (mix S T) :=
  fun x y => le_trans (d_seg_diag _ _ _ _ (by cash) (by cash))
    (by cash [s x y,t x y])

theorem cross {S T : V.Pt → V.Pt} (s : Dry S) (t : Dry T)
    (x y) :
    (mix S T (mid x y)).d (mid (S x) (T y)) ^ 2 ≤
      x.d y ^ 2 - (mix S T x).d (mix S T y)^2 := by
  let a := mix S T x
  let d := mix S T y
  let b := mix S T (mid x y)
  let c := mid (S x) (T y)
  have e : a.d b ≤ x.d y / 2 := (s.mix t x _).trans (mid_start x y).le
  have g : b.d d ≤ x.d y / 2 := (s.mix t _ y).trans (mid_end x y).le
  have h : a.d c ≤ x.d y / 2 := (mid_share ..).trans (by gcongr; apply t)
  have j : c.d d ≤ x.d y / 2 := by
    unfold c d mix
    rw [mid_comm (S x),mid_comm (S y)]
    exact (mid_share ..).trans (by gcongr; apply s)

  have w := warp_nonneg a b c d
  unfold warp at w
  change b.d c ^ 2 ≤ x.d y ^ 2 - a.d d ^ 2
  linarith only [w,pow_le_pow_left₀ (d_nonneg ..) e 2,
    pow_le_pow_left₀ (d_nonneg ..) g 2,pow_le_pow_left₀ (d_nonneg ..) h 2,
    pow_le_pow_left₀ (d_nonneg ..) j 2]

/-- Horizontal chart within a stabilized spectator radius. -/
structure Chart (f : I → ℕˢ → V.Pt) : Prop where
  legal : Legal f
  close : ∃ z, Close z f

variable [Oven V] {f : I → ℕˢ → V.Pt}

theorem Chart.mod (h : Chart f) (p q) : stoveS.Mod ((map f p).d (map f q)).val := by
  obtain ⟨z,c⟩ := h.close
  rtrop [d_triangle (map f p) z (map f q),c.map_bound h.legal p,c.map_bound h.legal q,
    d_comm z (map f q),d_nonneg (map f p) (map f q)]

theorem Stable.loss {T} (h : Stable f T) (t : Dry T) (w : Chart f) (p q) :
    stoveS.Tiny ((map f p).d (map f q) ^ 2 -
      (T (map f p)).d (T (map f q)) ^ 2).val := by
  rw [sq_sub_sq]
  rtrop [h p q,t (map f p) (map f q), w.mod p q]

variable {S T : V.Pt → V.Pt}

theorem Stable.cross (h : Stable f (mix S T)) (s : Dry S) (t : Dry T)
    (w : Chart f) (p q) :
    (mix S T (mid (map f p) (map f q))).Near stoveS
      (mid (S (map f p)) (T (map f q))) := by
  rtrop [Stove.cross s t (map f p) (map f q), h.loss (s.mix t) w p q]

theorem Stable.plotter (h : Stable f (mix S T)) (s : Dry S) (t : Dry T)
    (w : Chart f) (p q)
    (m : stoveS.Mod ((S (map f p)).d (T (map f p))).val) :
    Plotter stoveS (S (map f p)) (T (map f p)) (S (map f q)) (T (map f q)) := by
  have e := h.loss (s.mix t) w p q
  have d := w.mod p q
  unfold mix at e
  generalize map f p = x at *
  generalize map f q = y at *
  refine Stove.plotter ?_ ?_ m
  · have n := dip_nonneg (S x) (T x) (S y) (T y)
    unfold dip at n ⊢
    rtrop [pow_le_pow_left₀ (d_nonneg ..) (s x y) 2,pow_le_pow_left₀ (d_nonneg ..) (t x y) 2]
  · rtrop [s x y,d_nonneg (S x) (S y)]
