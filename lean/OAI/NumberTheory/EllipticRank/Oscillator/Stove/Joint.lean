module
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Shear
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Register

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Stove
open Arena.Pt

variable {A : Arena topS} {V : A.Obj} {I : Obj.{0}}

variable [Oven V] {f : I → ℕˢ → V.Pt} {u v : ℕˢ → V.Pt}

theorem Ready.radius (r : Ready f u) (x : V.Pt) :
    (update short u x).d x ≤ cQ 938 := by
  have lu : Legal u := r.legal
  unfold update
  nth_rw 2 [← bake_const short_full x]
  apply d_bake short_full (by legal) (by legal)
  intro j hj
  have h := d_add_right (u j) 0 x
  rw [add_comm_pt (u j)] at h
  exact le_trans (by simpa using h) (r.small _ hj)

theorem rectangle (c : Chart f) (r : Ready f u) (s : Ready f v)
    (h : Stable f (mix (update short u) (update short v))) (i k) :
    Plotter stoveS (diagonal f i u) (diagonal f i v)
      (diagonal f k u) (diagonal f k v) := by
  let x := map f (root i)
  let y := map f (root k)
  let S := update short u; let T := update short v
  have ds : Dry S := dry_update r.legal short_full
  have dt : Dry T := dry_update s.legal short_full
  have m : stoveS.Mod ((S x).d (T x)).val := by
    have r' : (S x).d x ≤ _ := r.radius x
    have t' : (T x).d x ≤ _ := s.radius x
    rtrop [d_triangle (S x) x (T x),d_nonneg (S x) (T x),d_comm x (T x)]

  have n : stoveS.Mod ((S x).d (S y)).val := by
    have mx : stoveS.Mod (x.d y).val := c.mod _ _
    rtrop [ds x y,d_nonneg (S x) (S y)]
  exact (h.plotter ds dt c (root i) (root k) m).near
    (r.joint c i) (s.joint c i) (r.joint c k) (s.joint c k) m n

theorem mix_update (lu : Legal u) (lv : Legal v) :
    mix (update short u) (update short v) =
      update (short+1) (fun j => if lo 1 j = 0 then u (hi 1 j) else v (hi 1 j)) := by
  funext x
  have a : short+1 ≤ full := by
    exact_mod_cast (show (short:ℝˢ)+1 ≤ full by trop)
  unfold mix update mid
  rw [bake_succ a (by legal)]
  congr 2
  · funext i
    beta_reduce
    have p : (0:ℕˢ) < 2^(1:ℕˢ) := by standardize; decide
    rw [show 2*i = 0+2^(1:ℕˢ)*i by standardize; simp,lo_join p,hi_join p,ite_eq_left rfl]
  · funext i
    beta_reduce
    have p : (1:ℕˢ) < 2^(1:ℕˢ) := by standardize; decide
    rw [show 2*i+1 = 1+2^(1:ℕˢ)*i by standardize; simp [add_comm],lo_join p,hi_join p,
      ite_eq_right (show (1:ℕˢ) ≠ 0 by standardize; decide)]
