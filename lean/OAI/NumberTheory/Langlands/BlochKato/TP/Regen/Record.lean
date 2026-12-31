module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Feedback
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Globe.Radio

/-!
# Unary feedback record

One round as an element in Globe. Pay a short ∞ pin.
This integral operation dies on a short q-window with q-torsion coefficients.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Local Scale Filter

section
variable (g : Globe) (n : ℕ)

def load (j : ℕ) := g.leverFee (knob n j) (bit n j)
def gear (j : ℕ) := g.lever (knob n j) (bit n j)

def Audible : Prop :=
  ((List.range (count n)).map (load g n)).sum ≤ toll n

lemma load_nonneg (j : ℕ) : 0 ≤ load g n j := g.leverFee_nonneg ..

lemma pays_gear (j : ℕ) : g.pays (gear g n j) (load g n j • Pin.H) :=
  g.pays_lever ..

lemma ae_audible : ∀ᶠ n in uf.f, Audible g n := by
  obtain ⟨C,hC,h⟩ := g.leverFee_growth
  exact ae_toll (load g) hC.le (fun n hn j => h _ (freq_pos hn j) _)

open Classical in
def record : g.S :=
  if Audible g n then echo n (gear g n) else 0

def debit : Pin := toll n • Pin.H

lemma debit_nonneg : 0 ≤ debit n :=
  smul_nonneg (toll_nonneg n) Pin.H_nonneg


private lemma paid_two (k : ℕ) : g.pays (2^k) 0 := by
  induction k with
  | zero => simpa using g.pays_one
  | succ k ih =>
    rw [pow_succ,mul_two]
    exact g.pays_add ih ih

private lemma paid_list (js : List ℕ) :
    g.pays ((js.map (fun j => 2 ^ bit n j - gear g n j)).prod)
      ((js.map (load g n)).sum • Pin.H) := by
  induction js with
  | nil => simpa using g.pays_one
  | cons j js ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,add_smul]
    refine g.pays_mul (g.pays_sub ?_ (pays_gear ..)) ih
    exact g.pays_mono (paid_two ..) (smul_nonneg (load_nonneg ..) Pin.H_nonneg)

lemma record_cost : g.pays (record g n) (debit n) := by
  unfold record
  split
  next h =>
    exact g.pays_mono (paid_list ..)
      (smul_le_smul_of_nonneg_right h Pin.H_nonneg)
  exact g.pays_zero _

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
