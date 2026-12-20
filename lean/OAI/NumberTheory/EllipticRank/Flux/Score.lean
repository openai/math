module
public import OAI.NumberTheory.EllipticRank.HX.Splice
public import OAI.NumberTheory.EllipticRank.Flux.Moves

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

abbrev Form (p : Job m) := ∀ a : p.Seat, a.X.Sub → z.G.R

/-- A normalized score is splice supermodular for compatible morphisms. -/
structure Score (v : Form p) : Prop where
  legal : Legal v
  bot (a) : v a ⊥ = 0
  splice {a b : p.Seat} {f : a.X ⟶ₕ b.X} :
    Moves a b f → ∀ U V, v a U + v b V ≤
      v a (U ⊓ f.preimage V) + v b (f.image U ⊔ V)

namespace Score

variable {u v : Form p} {a b : p.Seat} {f : a.X ⟶ₕ b.X}

/-- Image+kernel split. -/
theorem split (h : Score v) (k : Moves a b f) (U) :
    v a U ≤ v a (U ⊓ f.ker) + v b (f.image U) := by
  simpa [h.bot] using h.splice k U ⊥

theorem supermod (h : Score v) (U V : a.X.Sub) :
    v a U + v a V ≤ v a (U ⊓ V) + v a (U ⊔ V) := by
  simpa only [Hom.id_preimage,Hom.id_image] using h.splice (.id a) U V

theorem add (h : Score u) (k : Score v) :
    Score fun a U => u a U + v a U where
  legal := by have hu : Legal u := h.legal; have hv : Legal v := k.legal; legal
  bot a := by simp [h.bot,k.bot]
  splice g U V := by
    rw [add_add_add_comm]
    conv => rhs; rw [add_add_add_comm]
    exact add_le_add (h.splice g U V) (k.splice g U V)

theorem mul (h : Score v) {c : z.G.R} (hc : 0 ≤ c) :
    Score fun a U => c * v a U where
  legal := by have hv : Legal v := h.legal; legal
  bot a := by simp [h.bot]
  splice g U V := by rw [←mul_add,←mul_add]; exact mul_le_mul_of_nonneg_left (h.splice g _ _) hc

theorem div (h : Score v) {c : z.G.R} (hc : 0 ≤ c) :
    Score fun a U => v a U / c := by
  simpa only [←div_eq_inv_mul] using h.mul (inv_nonneg.mpr hc)

theorem sum {w : I → Form p} (h : ∀ i, Score (w i)) (hw : Legal w := by legal) :
    Score fun a U => Scale.sum fun i => w i a U where
  legal := by legal
  bot a := by simp [show ∀ i, w i a ⊥ = 0 from fun i => (h i).bot _]
  splice g U V := by
    rw [← Scale.sum_add, ← Scale.sum_add]
    · exact Scale.sum_mono (by legal) (by legal) (fun i => (h i).splice g U V)
    all_goals legal

theorem dim_rate (r : z.G.R) : Score (p := p) fun _ U => r * U.dim where
  legal := by legal
  bot a := by simp
  splice _ U V := by rw [←mul_add,←mul_add,Hom.splice_dim]

theorem minus_charge : Score (p := p) fun _ U => -charge m U where
  legal := by legal
  bot a := by rw [a.bare.charge_bot,neg_zero]
  splice g U V := by rw [←neg_add,←neg_add]; exact neg_le_neg (g.clean.splice ..)
