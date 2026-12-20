module
public import OAI.NumberTheory.EllipticRank.SAM.Deck
public import OAI.NumberTheory.EllipticRank.SAM.Gossip
public import OAI.NumberTheory.EllipticRank.SAM.Decay

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

variable {I J : NSA.Obj.{0}} {n : ℕˢ}

abbrev Hop (J : NSA.Obj.{0}) := J ×ᵢ Bit
abbrev Trail (n : ℕˢ) (J : NSA.Obj.{0}) := Deck n (Hop J)

namespace Path
open Deck

def follow {I J : Type} {n : ℕ} (p : J → Equiv.Perm I) (x : Fin n → J) : ℕ → Equiv.Perm I
  | 0 => .refl _
  | t+1 =>
    let g := follow p x t
    if h : t < n then g.trans (p (x ⟨t,h⟩)) else g

@[internal] def route (p : Net I J) (x : Deck n J) (t : ℕˢ) : HPerm I :=
  ★(follow p x t)

variable (p : Net I J)

@[simp] theorem route_zero (x : Deck n J) (i : I) : route p x 0 i = i := by standardize; rfl

theorem route_write (x : Deck n J) (s : ℕˢ) (j : J) {t} (h : t ≤ s) :
    route p (write x s j) t = route p x t := by
  standardize with h
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [follow,follow,ih (by omega)]
    have : t ≠ s := by omega
    simp [this]

theorem route_step (x : Deck n J) (t : ℕˢ) (h : t < n) (j : J) (i : I) :
    route p (write x t j) (t+1) i = p j (route p x t i) := by
  rw [←route_write p x t j (le_refl t)]
  standardize with h; simp [follow,h]

def stepK {I J : Type} (p : J → Equiv.Perm I) (j : J × Bool) : Equiv.Perm I :=
  if j.2 then p j.1 else .refl _

@[internal] def stay : Net I (Hop J) := ★(stepK p)

@[simp] theorem stay_false (j : J) (i : I) : stay p (ipair j (std false)) i = i := by
  standardize; rfl

@[simp] theorem stay_true (j : J) : stay p (ipair j (std true)) = p j := by
  standardize; rfl

end Path

open _root_.OAI.NumberTheory.EllipticRank.SAM.Path

/-- Lazy walk. -/
@[internal] def walk (p : Net I J) (x : Trail n J) (t : ℕˢ) : HPerm I :=
  route (stay p) x t

@[simp] theorem walk_zero (p : Net I J) (x : Trail n J) (i : I) :
    walk p x 0 i = i := route_zero _ _ _

theorem walk_step [Testable J] [Nonempty J] [Testable (Trail n J)]
    (p : Net I J) (i : I) (f : I → G.R) {t : ℕˢ} (h : t < n) (lf : Legal f := by legal) :
    ravg (fun x : Trail n J => f (walk p x (t+1) i)) =
      ravg fun x : Trail n J => ravg fun j =>
        (f (walk p x t i) + f (p j (walk p x t i))) / 2 := by
  rw [Deck.refresh t _]
  unfold walk
  congr; funext x; rw [ravg_pair _]
  congr; funext j; rw [ravg_bit _,route_step _ _ _ h,route_step _ _ _ h]
  simp

variable [Testable J] [Nonempty J] [Testable I] [Nonempty I]
variable {D : NSA.Obj.{0}} [Testable D] [Nonempty D]

/-- Distributional gossip evolution (law of starting and one-time
current fields tested by legal costs). -/
structure Wind (p : Net I J) (Y : ℕˢ → D → I → V.Flag) (n : ℕˢ) : Prop where
  lic : Legal Y
  law (t : ℕˢ) (tn : t < n) (q : (I → V.Flag) → (I → V.Flag) → G.R)
      (lq : Legal q) :
    ravg (fun d => q (Y 0 d) (Y (t+1) d)) =
      ravg fun d => ravg fun j => q (Y 0 d) (gossip (p j) (Y t d))

namespace Wind
variable {p : Net I J} {Y : ℕˢ → D → I → V.Flag} (w : Wind p Y n)
include w

theorem drop {t : ℕˢ} (tn : t < n) :
    ravg (fun d => variance (Y (t+1) d)) ≤
      ravg (fun d => variance (Y t d)) - ravg (fun d => edge p (Y t d)) / 2 := by
  have ly : Legal Y := w.lic
  rw [w.law t tn (fun _ f => variance f) (by legal)]
  focus_sum; intro d; unfold edge
  focus_sum; intro j; exact variance_gossip (p j) (Y t d)

omit [Testable I] [Nonempty I] in
/-- Expected convex payoff no higher on gossiped flag than starting field at
walk endpoint. -/
theorem compare [Testable (Trail n J)]
    (i : I) (Cst : (I → V.Flag) → V.Flag → G.R) (l : Legal Cst)
    (cv : ∀ x y z, Cst x (y.mid z) ≤ (Cst x y + Cst x z)/2)
    (k : ℕˢ) (kn : k ≤ n) (mk : G.Mod k) :
    ravg (fun d => Cst (Y 0 d) (Y k d i)) ≤
      ravg fun d => ravg fun x : Trail n J => Cst (Y 0 d) (Y 0 d (walk p x k i)) := by
  have ly : Legal Y := w.lic
  let f t := ravg fun d => ravg fun x : Trail n J => Cst (Y 0 d) (Y t d (walk p x (k-t) i))
  have lf : Legal f := by legal
  suffices f k ≤ f 0 by
    simpa [f,show k-k=0 by standardize; simp,show k-0=k by standardize; simp]
  apply lf.descend mk; intro t tk
  have u : k-(t+1) < n := by standardize with tk kn; omega
  unfold f
  rw [w.law t (tk.trans_le kn) (fun b a =>
    ravg fun x : Trail n J => Cst b (a (walk p x (k-(t+1)) i))) (by legal)]
  focus_sum; intro d
  rw [show k-t = k-(t+1)+1 by standardize with tk; omega,
    walk_step p i (fun b => Cst (Y 0 d) (Y t d b)) u]
  rw [ravg_swap _]
  focus_sum; intro x; focus_sum; intro j; exact cv ..

theorem range_drop [G.Small (HFin n)] [Nonempty (HFin n)] (pos : 0 < G.res n) :
    G.res n * ravg (fun t : HFin n => ravg fun d => edge p (Y (hval t) d)) ≤
      2 * ravg (fun d => variance (Y 0 d)) := by
  have ly : Legal Y := w.lic
  let f i := (-2 : G.R) * ravg (fun d => variance (Y i d))
  have lf : Legal f := by legal
  rw [ravg,rexpect_unif (by legal),hcard_hFin,mul_div_cancel₀ _ pos.ne']
  apply le_trans (b := f n - f 0)
  · rw [←lf.sum_step]; focus_sum; intro i
    have h := w.drop (t:=hval i) (by standardize; exact i.isLt)
    unfold f; linarith only [h]
  unfold f; focus_sum; intro d
  linarith only [variance_nonneg (Y n d)]

end Wind

abbrev TimeTrail (n : ℕˢ) (J : NSA.Obj.{0}) := HFin n ×ᵢ Trail n J

/-- Lazy walk to uniform time below n. -/
@[internal] def stroll (n : ℕˢ) (p : Net I J) : Net I (TimeTrail n J) :=
  ★(fun z => follow (stepK p) z.2 z.1.val)

omit [Testable J] [Nonempty J] [Testable I] [Nonempty I] in
@[simp] theorem stroll_apply (p : Net I J) (i : HFin n) (x : Trail n J) :
    stroll n p (ipair i x) = walk p x (hval i) := by standardize; rfl

theorem Wind.range_gap {p : Net I J} {Y : ℕˢ → D → I → V.Flag}
    (w : Wind p Y n)
    [G.Small (HFin n)] [Nonempty (HFin n)] [Testable (Trail n J)] :
    ravg (fun t : HFin n => ravg fun d => gap (Y (hval t) d) (Y 0 d)) ≤
      ravg (fun d => edge (stroll n p) (Y 0 d)) := by
  have ly : Legal Y := w.lic
  simp_rw [gap_comm _ (Y 0 _)]
  simp only [gap,edge]
  conv_rhs =>
    arg 1; ext d
    rw [ravg_pair _]
    simp only [stroll_apply]
  rw [ravg_swap (I:=D) _]
  focus_sum; intro t
  rw [ravg_swap _]
  conv_rhs =>
    arg 1; ext d; rw [ravg_swap _]
  rw [ravg_swap (I:=D) _]
  focus_sum; intro i
  apply w.compare i (fun a y => (a i).d y ^ 2) (by legal)
  · intro x y z
    simp only [Flag.d_comm (x i)]
    exact (y.d_mid_sq z _).trans (sub_le_self _ (by positivity))
  · standardize; exact t.isLt.le
  have r := G.small_mod (HFin n)
  rw [hcard_hFin] at r
  have u : (hval t:ℝˢ) ≤ n := by standardize; exact_mod_cast t.isLt.le
  trop

end OAI.NumberTheory.EllipticRank.SAM
