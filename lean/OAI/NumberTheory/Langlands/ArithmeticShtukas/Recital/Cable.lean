module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Precision
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Cable.Circuit

import OAI.NumberTheory.Langlands.Fr.Span
import OAI.NumberTheory.Langlands.Digit.DAExact
import OAI.NumberTheory.Langlands.Cyc.CycloBasic

/-! Shallow-packet shape is the graph predicate of the cable calculus.
Deep cyclic digits computed via `Fr.shape_deep`. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open LatticeModifications
open Cyc Digit Fr Period

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "emb" => algebraMap A R

open Gauss Gauss.Cable

lemma meshPPower (p : ℕ) [Fact p.Prime] (m : ℕ) : PPower p (Period.Rel 1 (mesh p m)) :=
  PPower.of_injective (E := Duo p m) (rel p m) (rel p m).injective

lemma present_expansion (b : GL Ix ℚ_[p]) (x : Ix → A) :
    present 1 b x = x 0 • DA.ι p (digit 1 b (key p 1 0)) +
      x 1 • DA.ι p (digit 1 b (key p 0 1)) := by
  simp [present, Module.Basis.constr_apply_fintype, Fin.sum_univ_two, col₀, col₁]

variable (p) (m : ℕ)
local notation "π" => DA.loc p ((rel p m) : Period.Rel 1 (mesh p m) →+ Duo p m)
local notation "D" => Cell p m

lemma πdp (x : Ix → A) :
    π (dp 1 (mesh p m) x) = duo (x 0 • seed p m) (x 1 • seed p m) := by
  simp [dp, present_expansion, DA.loc_inc, rel_key, duo, seed]

lemma πstd : (std p _).map π = Cable.base p _ := DA.map_std p (rel p m).surjective

lemma seed_kill : ((p:A)^m) • seed p m = 0 := by
  rw [seed, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    ← map_nsmul, ← map_nsmul]
  simp

variable [ShapeAPI p]

lemma deep_duo {d : ℝ} (hd : 0 ≤ d) (u : DLoc p (Duo p m)) :
    u ∈ shift d (Cable.base p _) ↔ ∃ x : Ix → A, (∀ i : Ix, x i ∈ Cyc.ideal p d) ∧
      duo (x 0 • seed p m) (x 1 • seed p m) = u := by
  rw [← πstd, ← map_shift, ← shape_deep 1 (mesh p m) hd]
  simp [shape, show cols 1 = col (p:=p) from rfl, col_deep, πdp]

lemma deep_cell {t : ℝ} (ht : 0 ≤ t) (u : ℝ) (x : DLoc p D) :
    x ∈ Cable.deep p D t u ↔ ∃ a ∈ Cyc.ideal p (t*Real.exp (-u)), a • seed p m = x := by
  have e := deep_duo p m (mul_nonneg ht (Real.exp_pos (-u)).le) (duo x x)
  rw [← Cable.deep, Cable.deep_pair, one_duo, two_duo, and_self] at e
  rw [e]; constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨_,hy 0, by simpa using congrArg one he⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨fun _ => a, fun _ => ha, rfl⟩

lemma cable_row {t : ℝ} (ht : 0 ≤ t) {u : ℝ} {b : A} (hb : OK b) (c : A)
    (he : J (t*Real.exp (-u)) b = J (t*Real.exp (-u)) ((p:A)^m)) :
    (raw 1 (mesh p m) (tri c 1 b) (t*Real.exp (-u))).map π =
      line t u (Cable.scale p D c) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,hv,rfl⟩ := (row_raw hb _ _).mp hx
    rw [πdp, duo_line, deep_cell p m ht, cell_mem]
    rw [he] at hv
    obtain ⟨a,ha⟩ := mem_J.mp hv
    refine ⟨⟨_,rfl⟩, _, ha, ?_⟩
    rw [sub_smul, mul_comm _ a, mul_smul a, seed_kill, smul_zero, sub_zero,
      sub_smul, mul_smul]
    rfl
  · intro x hx
    rw [mem_line, deep_cell p m ht, cell_mem] at hx
    obtain ⟨⟨a,ha⟩,r,hr,hy⟩ := hx
    let v : Ix → A := ![a,r+c*a]
    refine ⟨_, (row_raw hb _ _).mpr ⟨v,?_,rfl⟩, ?_⟩
    · apply J_base
      simpa [v]
    · rw [πdp]
      simp [v, add_smul, mul_smul, hy, Cable.scale, ha]

lemma raw_one_recital (b : GL Ix ℚ_[p]) (d : ℝ) :
    raw 1 b 1 d = std p _ := by
  rw [raw, shape, map_one]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,-,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := present_surj 1 b x
    exact ⟨y, Submodule.mem_sup_left ⟨_, rfl⟩, rfl⟩

lemma Band.cable_packet (β : Band p) (n : ℕ) (I : Finset ℕ) {z : K p}
    (hz : Good z) (hc : I.card = m) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ I, t*p ≤ (p : ℝ)^i * v z) :
    Clear m I z t ∧
    project (rel p m) (path 1 (mesh p m) (β.packet n I z) t) =
      Cable.band t (fun _ _ => Cable.scale p D (coeff n z)) β.a β.b () := by
  have he (u) (hu : u ∈ slit p) :
      J (t*Real.exp (-u)) (modulus I z) = J (t*Real.exp (-u)) ((p:A)^m) := by
    rw [← hc]
    exact J_shallow _ hz (fun i hi =>
      (mul_le_mul_of_nonneg_left (exp_neg_bounds p hu).2.le ht).trans (h i hi))
  constructor
  · intro u hu; rw [he _ hu]; exact J_self
  · funext u
    unfold project path packet paint Cable.band
    split
    · exact cable_row p m ht (ok_modulus I hz.disk) _ (he _ (β.sub ‹_›))
    · rw [raw_one_recital, πstd]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
