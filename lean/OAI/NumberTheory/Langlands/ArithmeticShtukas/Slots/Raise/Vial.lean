module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Gauge
public import OAI.NumberTheory.Langlands.Brew
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Some simple tools for matrices in a constant brew. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "Bs" => fun _ : I => B
local notation "E" => U.brew (fun _ => B)
local notation "av" => U.pass (fun _ => B)
local notation "Δ" => Wires.Delay (Cloud.W E)

variable {X Y : (U.brew (fun _ => B)).N}

def Raw (f : (E).W.Mat X Y) : Prop :=
  ∃ g, U.bmat Bs X Y g = f

lemma rank_of_ae {r : ℝ} (h : ∀ᶠ i in U.f, B.W.rank (av i X) = r) :
    (E).W.rank X = r :=
  tendsto_nhds_unique (U.tendsto_brew_rank ..)
    (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))

variable (f g : ∀ i, B.W.Mat (U.pass (fun _ => B) i X) (U.pass (fun _ => B) i Y))

lemma bmat_sub :
    U.bmat Bs X Y (fun i => f i - g i) = U.bmat Bs X Y f - U.bmat Bs X Y g := by
  rw [eq_sub_iff_add_eq, ← U.bmat_add]
  exact U.bmat_congr _ _ _ _ _ (fun _ => sub_add_cancel _ _)

lemma delay_bmat {d : ℝ} (h : ∀ᶠ i in U.f, B.W.Delay (f i) d) :
    Δ (U.bmat Bs X Y f) d := by
  have e (i : I) (hi : B.W.Delay (f i) d) : 0 = B.W.crk d (f i) := by
    unfold Wires.Delay at hi
    rw [Wires.crk, hi, Length.rk_zero]
  exact (len_faithful _).rk_eq_zero.mp
    (tendsto_nhds_unique (U.tendsto_crk_bmat _ _ _ _ _)
      (tendsto_const_nhds.congr' (h.mono e)))

lemma pure_bmat (h : ∀ᶠ i in U.f, B.R.stored.Supports ⊥ (f i)) :
    (E).R.stored.Supports ⊥ (U.bmat Bs X Y f) :=
  U.supports_bmat _ _ _ f (fun _ => ⊥) h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
