module
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.Tally.Tactic

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Flag.Rect

private theorem corner_leak {a b u v : V.Sub} (l : u ≤ a) (k : v ≤ b) :
    (a ⊓ b).leak (u ⊔ v) = a.leak v + u.leak b - u.leak v - a.leak b := by
  unfold Sub.leak
  rw [corner l k]
  have t := Sub.dim_inf_add_sup (u ⊓ b) (a ⊓ v)
  rw [inf_inf_inf_comm u b a v, inf_eq_left.mpr l, inf_eq_right.mpr k] at t
  linarith only [t]

variable {X Y : V.Flag} {s r : Grain G}

def cell (X Y : V.Flag) (p : grid s r) :=
  (lo X Y p).leak (high X Y p)

@[legal] theorem legal_cell : Legal (cell (V := V) (s := s) (r := r)) := by
  unfold cell; legal

theorem cell_mass (hx : X.On s) (hy : Y.On r) (p : grid s r) :
    cell X Y p = (frame hx hy).mass p := by
  change _ = (post X Y p).dim - (pre X Y p).dim
  rw [← meet hx hy, ← Sub.leak, cell, Sub.leak_eq, Sub.leak_eq, ← step,
    sup_comm (pre X Y p), sup_assoc, sup_eq_right.mpr pre_le_high]


/-- Statistic by two-score cell masses (for flags on the given grains). -/
def eval (s r : Grain G) (X Y : V.Flag) (f : G.R → G.R → G.R) :=
  Scale.sum fun p : grid s r =>
    f (G.res' _ (x_mod p)) (G.res' _ (y_mod p)) * cell X Y p

theorem cell_pair (hx : X.On s) (hy : Y.On r) :
    X.pair Y = eval s r X Y (· * ·) := by
  unfold eval
  simp_rw [cell_mass hx hy]
  exact (left hx hy).pair (right hx hy)

-- Adapted OAI.NumberTheory.RankCircuits/SQ/Meter/Strip (private tail)
theorem cell_tail (hx : X.On s) (hy : Y.On r) (t : G.R) :
    X.tail Y t ^ 2 = eval s r X Y (fun a b => (max (a + t) b - b) ^ 2) := by
  unfold eval
  simp_rw [cell_mass hx hy]
  let u := left hx hy
  let v := right hx hy
  change _ = Scale.sum (fun i => (max (u.res i + t) (v.res i) - v.res i)^2 * _)
  let p := (u.shift t t.mod).sup v
  rw [tail_eq_val,d_sq_pair,p.pair p,v.pair v,p.pair v]
  focus_sum
  intro i
  simp only [p,Frame.Code.res_sup,Frame.Code.res_shift,Scale.res_val]
  ring

theorem through {I : NSA.Obj.{0}} [Testable I] [HFinite I] [Nonempty I]
    (hx : X.On s) (hy : Y.On r) {u v : I → V.Flag}
    (hu : ∀ i, (u i).On s) (hv : ∀ i, (v i).On r)
    (lu : Legal u) (lv : Legal v)
    (h : ∀ a b, (X.cut a).leak (Y.cut b) = ravg fun i =>
      ((u i).cut a).leak ((v i).cut b)) :
    X.pair Y = ravg (fun i => (u i).pair (v i)) ∧
    ∀ t, X.tail Y t ^ 2 = ravg (fun i => (u i).tail (v i) t ^ 2) := by
  have c (p : grid s r) : cell X Y p = ravg fun i => cell (u i) (v i) p := by
    simp only [cell, lo, high, corner_leak after_le_cut after_le_cut]
    simp only [hx.after, hy.after, fun i => (hu i).after, fun i => (hv i).after,h]
    focus_sum
    intro; rfl
  have e (f) (lf : Legal f) :
      eval s r X Y f = ravg (fun i => eval s r (u i) (v i) f) := by
    unfold eval ravg rexpect Scale.sum
    rw [show reval _ (fun i => _) = _ from reval_comm _ _ (by legal)]
    congr 1
    funext p
    rw [c]
    focus_sum
    intro; rfl
  simp only [cell_pair hx hy, cell_tail hx hy, fun i => cell_pair (hu i) (hv i),
    fun i => cell_tail (hu i) (hv i)]
  exact ⟨e _ (by legal), fun t => e _ (by legal)⟩
