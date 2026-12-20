module
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Layout
public import OAI.NumberTheory.BSD.RADCOM.HMat.Cross
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Hull

/-!
# Probes in the trial batch

A probe is a mixed pencil step between a field axis (eye or leg)
and one of the test pins. Probes come in pairs whose sum is pure.

We include both opposite probes among available turn generators
(although on leg side we will only read positive sign); hence the
combined budget is diagonal.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Eul

/-- Scope for expense payment on field widths. We'll build FlatCuts of
events using `tail`, common to all legal win queries. -/
def tail (s : Finset ℕ) (B : HMat ℕ) :=
  Pen.dpHull s (fun A => ∀ i ∈ s, B.diagonal i / 2 < A.diagonal i)

variable {s : Finset ℕ} {A : HMat ℕ} {D : Finset Draw}

theorem tail_domain (s B) : Pen.Domain s (tail s B) :=
  (Pen.PDOpen.forall_finset (fun i _ => Pen.PDOpen.lt_diag i _)).domain

theorem tail_reserve (ha : A.DP s) : (3/4 : ℚ) • A ∈ tail s A := by
  apply (ha.rat_smul (by norm_num)).mem_dpHull
  intro i hi
  rw [HMat.diagonal_rat_smul]
  push_cast
  linarith [ha.pos hi]

theorem tail_self (ha : A.DP s) : A ∈ tail s A :=
  ha.mem_dpHull fun _ hi => half_lt_self (ha.pos hi)

/-- Side (`true`=vertical, `false`=literal), quaternion basis index,
and probe sign. -/
abbrev Key := Bool × Fin 4 × Bool
abbrev Probe := Draw × Key

def probes (D : Finset Draw) : Finset Probe := D ×ˢ Finset.univ

namespace Probe
variable (p : Probe)

abbrev t := p.1
abbrev key := p.2
abbrev vert := p.key.1
abbrev i := p.key.2.1
abbrev sign := p.key.2.2

@[simp] theorem mem : p ∈ probes D ↔ p.t ∈ D := by simp [probes, t]

def flip : Probe := (p.t, p.vert, p.i, !p.sign)

def f : ℕ := if p.vert then p.t.y else p.t.z
def g : ℕ := if p.vert then (p.t.edge p.i).a else (p.t.edge p.i).b

/-- Root of field width. -/
def r : ℚ := if p.vert then p.t.w.y else p.t.w.z

def row : QRow ℕ :=
  if p.sign then p.r • QMat.unitRow p.f + QMat.unitRow p.g
  else p.r • QMat.unitRow p.f - QMat.unitRow p.g

def d : HMat ℕ := (1/100 : ℚ) • p.row.sq

def fd : HMat ℕ := ((1/50 : ℚ) * p.r^2) • HMat.diagId {p.f}
def gd : HMat ℕ := (1/50 : ℚ) • HMat.diagId {p.g}

theorem r_pos : 0 < p.r := by
  unfold r
  split
  · exact p.t.w.y_pos
  · exact p.t.w.z_pos

theorem f_in : p.f ∈ p.t.supp := by unfold f; split <;> simp

theorem g_test : p.g ∈ footprint p.t.tests := by
  unfold g
  split
  · exact p.t.a_mem _
  · exact p.t.b_mem _

theorem g_in : p.g ∈ p.t.supp := p.t.test_supp p.g_test

theorem ray : p.row.Ray .E := by
  have hf : (QMat.unitRow p.f).Ray .E := p.t.colors _ p.f_in ▸ QMat.Graded.unitRow _
  have hg : (QMat.unitRow p.g).Ray .E := p.t.colors _ p.g_in ▸ QMat.Graded.unitRow _
  unfold row
  split
  · exact (hf.rat_smul _).add hg
  · exact (hf.rat_smul _).sub hg

theorem step : p.d.Step := ⟨.E, _, _, p.ray, by norm_num, rfl⟩

theorem reflect : p.d + p.flip.d = p.fd + p.gd := by
  unfold d row fd gd
  rw [show p.flip.f = p.f from rfl, show p.flip.g = p.g from rfl,
    show p.flip.r = p.r from rfl, show p.flip.sign = !p.sign from rfl]
  cases p.sign
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [QMat.sq_add,QMat.sq_sub,QMat.sq_rat_smul,QMat.sq_unitRow,QMat.sq_unitRow]
    module
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [QMat.sq_add,QMat.sq_sub,QMat.sq_rat_smul,QMat.sq_unitRow,QMat.sq_unitRow]
    module

theorem fd_dp : p.fd.DP {p.f} :=
  (HMat.DP.diagId _).rat_smul (mul_pos (by norm_num) (pow_pos p.r_pos _))

theorem gd_dp : p.gd.DP {p.g} :=
  (HMat.DP.diagId _).rat_smul (by norm_num)

theorem supported (hf : p.f ∈ s) (hg : p.g ∈ s) : p.d.On s := by
  refine HMat.On.of_le
    ((p.fd_dp.on.mono (Finset.singleton_subset_iff.mpr hf)).add
      (p.gd_dp.on.mono (Finset.singleton_subset_iff.mpr hg)))
    p.step.nonneg ?_
  rw [← p.reflect]
  exact le_add_of_nonneg_right p.flip.step.nonneg

end Probe

namespace Plays
variable (h : Plays D s A) {p : Probe}
include h

theorem field (hp : p ∈ probes D) : p.f ∈ fieldAxes s D := by
  have ht := p.mem.mp hp
  unfold Probe.f
  split
  · exact vfield (h.each ht).y
  · exact hfield (in_legs ht)

theorem field_val (hp : p ∈ probes D) : (fieldBase A D).diagonal p.f = (p.r^2 : ℚ) := by
  have ht := p.mem.mp hp
  unfold Probe.f Probe.r
  split
  · exact h.field_y ht
  · exact h.field_z ht

omit h in
theorem pin (hp : p ∈ probes D) : p.g ∈ pins D :=
  in_pins (p.mem.mp hp) p.g_test

theorem probe_on (hp : p ∈ probes D) : p.d.On (allAxes s D) :=
  p.supported (field_all (h.field hp)) (pins_all (pin hp))

end Plays

/-- Probe and opposite probe together. -/
def Probe.both (p : Probe) := p.fd + p.gd

theorem Probe.both_diag (p : Probe) : p.both.Diagonal := p.fd_dp.diag.add p.gd_dp.diag
theorem Probe.both_on (p : Probe) : p.both.On p.t.supp :=
  (p.fd_dp.add_union p.gd_dp).on.mono (by simp [Finset.insert_subset_iff, p.f_in,p.g_in])

namespace Plays
variable (h : Plays D s A)
include h

theorem both_le {p : Probe} (hp : p ∈ probes D) (j) :
    p.both.diagonal j ≤ ((1/50 : ℚ) • batchBase A D).diagonal j := by
  rw [Probe.both, HMat.diagonal_add, HMat.diagonal_rat_smul]
  by_cases hj : j = p.f
  · rw [hj, h.base_field (h.field hp), h.field_val hp,
      p.gd_dp.on.diagonal_eq_zero (fun e =>
        Finset.disjoint_left.mp h.fresh.disjoint (h.field hp)
          (Finset.singleton_subset_iff.mpr (pin hp) e))]
    simp [Probe.fd, HMat.diagonal_rat_smul, HMat.diagonal_diagId]
  rw [p.fd_dp.on.diagonal_eq_zero (by simpa), zero_add]
  by_cases hk : j = p.g
  · rw [hk, h.base_pin (pin hp)]
    simp [Probe.gd, HMat.diagonal_rat_smul, HMat.diagonal_diagId]
  rw [p.gd_dp.on.diagonal_eq_zero (by simpa)]
  exact mul_nonneg (by norm_num) (HMat.diagonal_nonneg h.base_dp.nonneg _)

theorem sum_both_le (k : Key) :
    ∑ t ∈ D, Probe.both (t,k) ≤ (1/50 : ℚ) • batchBase A D := by
  rw [HMat.Diagonal.le_iff (.sum fun _ _ => Probe.both_diag _)
    (h.base_dp.diag.rat_smul _)]
  intro j
  rw [HMat.diagonal_sum]
  by_cases hx : j ∈ region D
  · obtain ⟨t,ht,hj⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.sum_eq_single_of_mem t ht]
    · exact h.both_le ((Probe.mem _).mpr ht) j
    · intro u hu ne
      apply (Probe.both_on _).diagonal_eq_zero
      change j ∉ u.supp
      exact fun e => ne (h.compatible.eq_touch hu ht e hj)
  rw [Finset.sum_eq_zero]
  · exact HMat.diagonal_nonneg (smul_nonneg (by norm_num) h.base_dp.nonneg) _
  · intro t ht
    apply (Probe.both_on _).diagonal_eq_zero
    exact fun e => hx (in_region ht e)

theorem sum_both :
    ∑ p ∈ probes D, p.both ≤ (1/2 : ℚ) • batchBase A D := by
  rw [probes, Finset.sum_product, Finset.sum_comm]
  refine (Finset.sum_le_sum (fun k _ => h.sum_both_le k)).trans ?_
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  exact smul_le_smul_of_nonneg_right (by norm_num [Key]) h.base_dp.nonneg

omit h in
theorem sum_flip : ∑ p ∈ probes D, p.flip.d = ∑ p ∈ probes D, p.d := by
  have m (p : Probe) (hp : p ∈ probes D) : p.flip ∈ probes D :=
    p.flip.mem.mpr (p.mem.mp hp)
  have f (p : Probe) (_ : p ∈ probes D) : p.flip.flip = p := by
    rcases p with ⟨_,_,_,b⟩
    cases b <;> rfl
  exact Finset.sum_nbij' Probe.flip Probe.flip m m f f (fun _ _ => rfl)

/-- The three-quarter width remains after paying for all probes. -/
theorem reserve :
    (3/4 : ℚ) • batchBase A D ≤ batchBase A D - ∑ p ∈ probes D, p.d := by
  have e : (∑ p ∈ probes D, p.d) + ∑ p ∈ probes D, p.flip.d ≤ (1/2 : ℚ) • batchBase A D := by
    rw [← Finset.sum_add_distrib]
    simpa only [Probe.reflect, Probe.both] using h.sum_both
  rw [sum_flip] at e
  rw [le_sub_comm]
  convert smul_le_smul_of_nonneg_left e (show (0:ℚ) ≤ 1/2 by norm_num) using 1 <;> module

end Plays

end OAI.NumberTheory.BSD.RADCOM.Trials
