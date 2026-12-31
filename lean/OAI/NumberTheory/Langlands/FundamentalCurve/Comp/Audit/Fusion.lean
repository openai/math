module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit.Prism
public import OAI.NumberTheory.Langlands.Shutter.Persist
import OAI.NumberTheory.Langlands.Shutter.Curtain

/-!
# Adding durations in a triangle

At a fixed window suppose:

* horizontal source Y aligns in each lower subwindow [a,x] with
  an increasing horizontal target H(x);
* vertical source X aligns in upper subwindow [x,b] with
  a decreasing vertical target G(x), with slack;
* horizontal packets are shutters surviving specialization and
  preserving the vertical targets.

Then the source corner aligns with the triangle (sum H(x) ⊓ G(x))
through the whole window.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Filter ArithmeticIntersections
open Arith (Excess Coherent Complete)


namespace Audit
open Shutter

variable [NeedleAPI]
variable {R : Arith} {v : R.Place} (s : Arith.Specialization v) [s.Good] (A : R.Bundle)

lemma keeps_needle {a b x} (l : a ≤ x) (r : x ≤ b)
    {h : Shutter A.gen} (p : h.Persists (s.spMono a b A)) :
    p.after.Keeps (needle v A a b x) := by
  let N := needle v A a b x
  suffices N ⊓ s.sp a b A h.lit ⊔ N ⊓ s.sp a b A h.dim = N by
    apply keeps_of_split
    rw [inf_comm p.after.lit,inf_comm p.after.dim]
    exact this.ge
  have disj : (N ⊓ s.sp a b A h.lit) ⊓ (N ⊓ s.sp a b A h.dim) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf inf_le_right inf_le_right).trans p.after.lit_inf_dim.le)
  have eq := rk_sup_add_rk_inf (N ⊓ s.sp a b A h.lit) (N ⊓ s.sp a b A h.dim)
  have vol := NeedleAPI.vol _ s A l r

  rw [disj,Arith.rk_sb_bot,add_zero,vol,vol,←mul_add,←rk_sup_add_rk_inf,lit_sup_dim,lit_inf_dim,
    Sb.rk_bot,add_zero,← vol,Arith.Specialization.sp_top,inf_top_eq] at eq
  exact eq_of_le_of_rk_ge (sup_le inf_le_left inf_le_left) eq.ge

omit [NeedleAPI] in
private lemma dist {D : Ac} [Abel D] {W : D} {h : Shutter W}
    {N G : Sb W} (n : h.Keeps N) (g : h.Keeps G) :
    (N ⊔ G) ⊓ h.lit ≤ (N ⊓ h.lit) ⊔ G := by
  rw [inf_comm,← (n.sup g).cast_eq,cast_sup,n.cast_eq,inf_comm]
  exact sup_le_sup le_rfl g

/-- The generic horizontal cut Y can split against vertical G, surviving in a window. -/
def split (a b) (Y G : A.Cut) :=
  ∃ h : Shutter A.gen, Y = h.lit ∧ h.Persists (s.spMono a b A) ∧ h.Keeps G

lemma fusion {a b} (ab : a ≤ b)
    (X Y : A.Cut) (G H : ℝ → A.Cut) (mg : Antitone G) (mh : Monotone H)
    {δ} (d : 0 < δ)
    (vert : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y-x < δ →
      s.sp x b A X ≤ s.sp x b A (G y))
    (horiz : ∀ x, a ≤ x → x ≤ b → s.sp a x A Y ≤ s.sp a x A (H x))
    (sy : ∀ y, split s A a b Y (G y))
    (sh : ∀ x, split s A a b (H x) (G x))
    {V} (take : ∀ x, a ≤ x → x ≤ b → G x ⊓ H x ≤ V) :
    s.sp a b A (X ⊓ Y) ≤ s.sp a b A V := by
  have mono := s.sp_mono a b A
  refine curtain (fun x => s.sp a b A (H x)) (fun x => s.sp a b A (G x)) ab
    (fun _ k _ => mono (mh k)) (fun _ k _ => mono (mg k)) d ?_
    ((mono inf_le_left).trans (vert _ _ le_rfl le_rfl ab (by simpa)))
    ((mono inf_le_right).trans (horiz b ab le_rfl)) ?_
  · intro x y ax xy yb w
    have xb := xy.trans yb
    have u := NeedleAPI.transfer _ s A ax xb le_rfl (vert x y ax xy yb w)
    rw [NeedleAPI.top _ _ ab,top_inf_eq] at u
    have j := NeedleAPI.transfer _ s A le_rfl ax xb (horiz x ax xb)
    rw [NeedleAPI.bot _ _ ab,bot_sup_eq] at j
    obtain ⟨h,rfl,p,k⟩ := sy y
    have g := dist (keeps_needle s A ax xb p) (p.keeps k)
    exact le_trans (le_inf ((mono inf_le_left).trans u) (mono inf_le_right))
      (g.trans (sup_le_sup j le_rfl))
  · intro x l r
    obtain ⟨h,e,p,k⟩ := sh x
    have eq : s.sp a b A (h.lit ⊓ G x) = _ := p.map_inf k
    refine le_trans ?_ (mono (take x l r))
    rw [e,inf_comm (G x)]
    exact eq.ge

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit
