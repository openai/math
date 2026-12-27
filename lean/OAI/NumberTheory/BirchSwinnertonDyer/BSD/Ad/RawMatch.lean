module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Pattern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Template

/-!
Raw matched-cost estimates (before stabilization).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open H.Row _root_.Filter Filter Info

variable {e : Env}
variable {X G : Type} [Finite X] [Finite G] [Nonempty X] [Nonempty G]
variable {Y : Type}
variable {A : Slot} [Live A]

namespace Gate.HasPattern

variable {r : Reindex A (e.reg X)} {g : Gate e A A}

theorem dist_eq {u : ℕ → MatU X} (p : g.HasPattern r u) (x : Core e A) :
    dist x (x.act g) = dist (r ◂ₛ x.val) ((r ◂ₛ x.val).act (e.powered u)) := by
  have h : e.Ready (e.powered u) := by simpa [p.eq] using g.ready.reindex r
  rw [← Core.dist_val, p.val_act, Cloud.dist_act_reindex _ h]
  rfl

theorem dist_diag {d : ℕ → X → ℂˣ} (p : g.HasPattern r (fun i => MatU.diag (d i)))
    {x : Core e A} {c : ℝ}
    (hx : x.val.Lit (fun i a j => d i (r i a j)))
    (hd : ∀ i, avg (fun a => Real.log ‖(d i a : ℂ)‖ ^ 2) ≤ c) :
    dist x (x.act g) ^ 2 ≤ c := by
  rw [p.dist_eq]
  exact Cloud.dist_powered_diag_le (by simpa [Function.comp_def] using hx.reindex r)
    (Eventually.of_forall hd)

end Gate.HasPattern

namespace Core

theorem val_lit_of_fix {Y : ℕ → Type*} {f : ∀ i, A i → Y i}
    {x : Core e A} (h : ∀ g : Gate e A A, g.change.Unitary →
      (∀ i a b, a ≠ b → g.mat i a b = 0) →
      (∀ i, Determines (f i) (fun a => g.mat i a a)) →
      x.act g = x) :
    x.val.Lit f := by
  intro d hd hfd
  let g : Gate e A A := ⟨.diag d, .unitary (.diag hd)⟩
  have hg : g.change.Unitary := .diag hd
  change x.val.act g.change = _
  rw [← val_act_unitary g hg, h g hg]
  · intro i a b hab
    simp [Gate.mat, g, hab]
  · intro i a b hab
    simp [Gate.mat, g, hfd i hab]

variable {S : Ambient}

theorem Taps.lit {l u : ℝ} {x : Core S.env A} (hx : x.Taps l u)
    {Y : ℕ → Type} {f : ∀ i, A i → Y i} : x.val.Lit f :=
  val_lit_of_fix fun g hg hd _ => hx.diagonal g hg hd

private theorem q_fixed (t : ℝ) {b : BasisChange A A} (h : b.Unitary) :
    (S.q A t).val.act b = (S.q A t).val := by
  rw [← val_act_unitary ⟨b,.unitary h⟩ h (S.q A t), S.unitary_q _ h]

theorem dist_q_le {r : Reindex A (S.reg X)}
    {g : Gate S.env A A} {u : ℕ → MatU X} (p : g.HasPattern r u)
    (t : ℝ) {c : ℝ} (hu : ∀ i, (u i).charge ≤ c) :
    dist (S.q A t) ((S.q A t).act g) ^ 2 ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [p.dist_eq, ← val_perm, S.perm_q]
  choose s hs using fun i => (u i).exists_svd_charge hε
  apply Cloud.dist_powered_svd_le s
    (Eventually.of_forall fun i => (hs i).trans (by gcongr; apply hu))
  · exact q_fixed _ (S.powered_unitary (fun i => (s i).unitary_left))
  · exact q_fixed _ (S.powered_unitary (fun i => (s i).unitary_right))
  · exact fun d hd _ => q_fixed _ (.diag hd)

/-- A state interacts with the controlled gates determined by `f`: all
unitary controls (even joint entangled ones) are free. -/
def Matched (x : Core e (e.reg X * e.reg G)) (f : X → Y) : Prop :=
  ∀ g : Gate e (e.reg X * e.reg G) (e.reg X * e.reg G), g.change.Unitary →
    (∀ i (a b : (e.reg X * e.reg G) i), a.1 ≠ b.1 → g.mat i a b = 0) →
    (∀ i (x y : e.reg X i), (∀ j, f (x j) = f (y j)) →
      ∀ a b, g.mat i (x,a) (x,b) = g.mat i (y,a) (y,b)) →
    x.act g = x

theorem Taps.matched {l : ℝ} {x : Core S.env (S.reg X)} (hx : x.Taps l l)
    (hg : S.Rated (S.reg G)) (f : X → Y) :
    (x ⊗ₛ S.q (S.reg G) l).Matched f :=
  fun g hu hc _ => hx.wire hg g hu hc

namespace Matched

variable {x : Core e (e.reg X * e.reg G)} {f : X → Y}

theorem lit (hx : x.Matched f) :
    x.val.Lit (fun _ a => (fun j => f (a.1 j), a.2)) := by
  refine val_lit_of_fix fun g hu hd hf => hx g hu (fun i a b h => hd i a b (by rintro rfl; contradiction)) ?_
  intro i a b hab s t
  by_cases h : s = t
  · subst t
    exact hf i (Prod.ext (funext hab) rfl)
  · rw [hd _ _ _ (fun h' => h (congrArg Prod.snd h')), hd _ _ _ (fun h' => h (congrArg Prod.snd h'))]

private theorem blocks (hx : x.Matched f) {u : ℕ → X → MatU G} {g}
    (p : Gate.HasPattern (e:=e) (Block.join e.lam X G) (fun i => MatU.block (u i)) g)
    (hu : ∀ i y, (u i y).Unitary) (hf : ∀ i, Determines f (u i)) :
    x.act g = x := by
  have h i := MatU.Unitary.block (hu i)
  apply hx g (p.unitary h)
  · intro i a b hab
    rw [p.entry, (h i).center]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hab
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj]
  · intro i a b hab s t
    simp [p.entry, (h i).center, fun j => hf i (hab j)]

private theorem fix (hx : x.Matched f) {u : ℕ → X → MatU G}
    (hu : ∀ i y, (u i y).Unitary) (hf : ∀ i, Determines f (u i)) :
    (Block.join e.lam X G ◂ₛ x.val).act (e.powered (fun i => MatU.block (u i))) =
      Block.join e.lam X G ◂ₛ x.val := by
  have p := Gate.hasPattern (e:=e) (Block.join e.lam X G) (fun i => MatU.block (u i))
    ⟨0, fun i => (MatU.Unitary.block (hu i)).bound⟩
  symm
  rw [← dist_eq_zero, ← p.dist_eq, hx.blocks p hu hf, dist_self]

theorem dist_sq_le (hx : x.Matched f) {u : ℕ → X → MatU G} {g}
    (p : Gate.HasPattern (e:=e) (Block.join e.lam X G) (fun i => MatU.block (u i)) g)
    (hf : ∀ i, Determines f (u i))
    {c : ℝ} (hu : ∀ i, avg (fun y => (u i y).charge) ≤ c) :
    dist x (x.act g) ^ 2 ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  choose s hs using fun w : MatU G => w.exists_svd_charge hε
  rw [p.dist_eq]
  apply Cloud.dist_powered_svd_le (fun i => .ofBlock (fun y => s (u i y)))
  · refine Eventually.of_forall fun i => ?_
    rw [avg_prod]
    refine (avg_mono fun y => hs (u i y)).trans ?_
    rw [avg_add, avg_const]
    gcongr; apply hu
  · apply hx.fix (fun i y => (s (u i y)).unitary_left)
    exact fun i a b h => congrArg (fun w => (s w).left) (hf i h)

  · apply hx.fix (fun i y => (s (u i y)).unitary_right)
    exact fun i a b h => congrArg (fun w => (s w).right) (hf i h)
  · refine (hx.lit.reindex _).mono ?_
    intro i a b hab
    funext j
    change (s (u i (a j).1)).d (a j).2 = (s (u i (b j).1)).d (b j).2
    rw [show u i (a j).1 = u i (b j).1 from hf i (congrFun (congrArg Prod.fst hab) j),
        show (a j).2 = (b j).2 from congrFun (congrArg Prod.snd hab) j]

end Matched
end Core
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
