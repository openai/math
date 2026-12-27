module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Carrier.Writer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.WSys.Roster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Recombine

/-!
# Splitting families

A lease matches slots to the roster on a carrier. It gives an actual split
(assuming bicommutant closure of the pair support ring), one loss bound and
a window recipe for recombination entries.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSDSpec.Timepiece.Comb
open scoped Classical

section
variable {A : Type*} [Ring A] {G : Grid A} {P : G.Pair}

theorem supported_of_loads {ι : Type} [Fintype ι] {r : ℝ} {s : ι → ℝ}
    {U : Slot P r} {D : ∀ j, Slot P (s j)} {p : ι → LM Bool A}
    (hc : Caged P) (h : Loads U D p) (j : ι) : P.Supported (p j) := by
  obtain ⟨S, hS⟩ := hc
  intro m n
  rw [hS]
  intro z hz
  have com {x : LM Bool A} (hx : P.Supported x) : Commute (diagonal fun _ ↦ z) x := by
    apply LM.ext
    intro i k
    rw [LM.entry_diagonal_mul, LM.entry_mul_diagonal]
    have hm := hx i k
    rw [hS] at hm
    exact hm z hz
  have e : Commute (diagonal fun _ ↦ z) (U.rep * p j) :=
    h.commute (RingHom.id _) _ false 0 (com (U.supported false 0))
      (fun i ↦ com ((D i).supported false 0)) j
  rw [h.output] at e
  have ee := congrArg (fun x ↦ x.entry m n) e.eq
  simpa [LM.entry_diagonal_mul, LM.entry_mul_diagonal] using ee

end

open FM Filter BSD.P3.Radial
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {W : C}
  {G : Grid (End W)} {P : G.Pair} {V : WSys C} (c : Carrier P V)

namespace Carrier
open Finset

lemma mem_watch {ι : Type} [Fintype ι] (L : V.Roster ι) {R : Quad} {t : ℝ} {x} :
    x ∈ L.watch univ R t ↔ ∀ j, x ∈ L.ink {j} R ⊔ V.F R t := by
  rw [WSys.Roster.watch, ← Finset.inf_eq_iInf, mem_finset_inf]
  simp only [mem_univ, true_implies]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℝ} {s : ι → ℝ}

/-- Match a roster and a family of slots on one grid pair. -/
structure Lease (U : Slot P r) (D : ∀ j, Slot P (s j)) (L : V.Roster ι) (M : ℝ) : Prop where
  rates (j) : L.rate j = s j
  total : L.width univ = r
  law : L.Law (density len P) M
  front : c.Match (L.ink univ) U
  branch (j) : c.Match (L.ink {j}) (D j)

namespace Lease

variable {U : Slot P r} {D : ∀ j, Slot P (s j)} {L : V.Roster ι} {M : ℝ} {c}
  (h : c.Lease U D L M)
include h

lemma restrict (j) : (D j).Restricts U :=
  h.front.restrict (h.branch j) (h.law.antitone (subset_univ _))

lemma thru (j i a) : (D j).rep * U.write i a = (D j).rep := by
  have h₁ : (D j).rep * U.rep = (D j).rep := h.restrict j
  have h₂ : U.rep * U.write i a = U.rep := U.common ..
  rw [← h₁, mul_assoc, h₂]

lemma joint_of_knot (j) {δ : ℝ}
    (k : V.Knot (L.ink {j}) (L.ink (univ.erase j)) (L.ink univ) r δ) :
    c.Joint (L.ink {j}) (L.ink (univ.erase j)) (L.ink univ) r δ :=
  ⟨k, ⟨_, h.law.single j⟩, ⟨_, h.law.strong _⟩, h.front.regular⟩

lemma knot (j) : V.Knot (L.ink {j}) (L.ink (univ.erase j))
    (L.ink univ) r ((M - 1) * r) := by
  let T := univ.erase j
  have hj : j ∉ T := notMem_erase _ _
  have he : insert j T = univ := insert_erase (mem_univ j)
  have k := (h.law.splice hj).toKnot
  rwa [← L.width_insert hj, he, h.total] at k

lemma joint (j) : c.Joint (L.ink {j}) (L.ink (univ.erase j))
    (L.ink univ) r ((M - 1) * r) :=
  h.joint_of_knot j (h.knot j)

lemma detect_near {u t}
    (hb : ∀ j, u ∈ c.near (L.ink {j}) (t + (M - 1) * r)) :
    u ∈ c.near (L.ink univ) t := by
  rw [near_def]
  filter_upwards [h.law.tight c.exact univ t, eventually_ortho P u] with R g hu
  apply FM.mem_of_le g
  rw [mem_watch, h.total]
  exact fun j ↦ c.test_of_near (h.branch j).regular hu (hb j)

lemma detect_series {u} (i a) (hb : ∀ j, (D j).rep.act u = 0) : (U.write i a).act u = 0 := by
  rw [h.front.write, ← mem_kernel_iff _ h.front.regular, kernel_def]
  intro t
  exact h.detect_near fun j ↦ c.kernel_def.mp ((h.branch j).mem_kernel.mpr (hb j)) _

private lemma detect (i a) {x y : LM Bool (End W)}
    (hx : U.write i a * x = x) (hy : U.write i a * y = y)
    (hb : ∀ j, (D j).rep * x = (D j).rep * y) : x = y := by
  rw [← hx, ← hy, ← sub_eq_zero, ← mul_sub]
  apply LM.act_ext
  intro u
  rw [LM.act_mul, LM.act_zero]
  exact h.detect_series i a fun j ↦ by
    rw [← LM.act_mul, mul_sub, hb, sub_self, LM.act_zero]

/-- Candidate recombination at any band. -/
def insertBand (_h : c.Lease U D L M) (i : Bool) (a : ℝ) (j : ι) : LM Bool (End W) :=
  c.mount (L.ink {j}) (L.ink (univ.erase j)) r i a

lemma output (i a j) : U.write i a * h.insertBand i a j = h.insertBand i a j := by
  rw [h.front.write]
  apply LM.act_ext
  intro u
  rw [LM.act_mul]
  exact c.write_eq h.front.regular ((h.joint j).mount i a u).1 (by simp)

lemma read (i a k j) :
    (D k).rep * h.insertBand i a j = if k = j then (D k).rep else 0 := by
  apply LM.act_ext
  intro u
  rw [LM.act_mul]
  obtain ⟨-, hl, hr⟩ := (h.joint j).mount i a u
  split
  · subst k
    rw [eq_comm, ← sub_eq_zero, ← map_sub]
    exact (h.branch j).mem_kernel.mp hl
  · rename_i hne
    rw [LM.act_zero, ← (h.branch k).mem_kernel]
    have le : ({k} : Finset ι) ⊆ univ.erase j := by simp [hne]
    exact c.kernel_le (h.law.antitone le) hr

lemma input (i a j) : h.insertBand i a j * (D j).rep = h.insertBand i a j := by
  apply h.detect i a
  · rw [← mul_assoc, h.output]
  · exact h.output ..
  intro k
  rw [← mul_assoc, h.read]
  split
  · subst k; exact (D j).common ..
  · exact zero_mul _

lemma surjective (i a) : ∑ j, h.insertBand i a j = U.write i a := by
  apply h.detect i a
  · simp only [Finset.mul_sum, h.output]
  · exact U.common ..
  · intro k
    simp [Finset.mul_sum, h.read, h.thru]

lemma loads : Loads U D (h.insertBand false 0) where
  projects := h.restrict
  output := h.output false 0
  input := h.input false 0
  read k j := by rw [h.read]; congr
  surjective := h.surjective false 0

/-- A lease gives a splitting. -/
def split (hc : Caged P) : Split U D where
  put := h.insertBand false 0
  supported := supported_of_loads hc h.loads
  projects := h.loads.projects
  output := h.loads.output
  input := h.loads.input
  read := h.loads.read
  surjective := h.loads.surjective

variable (S : Split U D)

lemma rewrite (j i a) : U.write i a * S.put j = h.insertBand i a j := by
  apply h.detect i a _ (h.output _ _ _)
  · intro k
    rw [← mul_assoc, h.thru, S.read, h.read]; congr
  · rw [← mul_assoc, U.common]

lemma put (j) : S.put j = h.insertBand false 0 j :=
  (S.output j).symm.trans (h.rewrite S j false 0)

/-- Insertion fee from an individual certificate, e.g. from a cable
against all the other branches (allowing different lags). -/
theorem discount (j) {δ : ℝ}
    (k : V.Knot (L.ink {j}) (L.ink (univ.erase j)) (L.ink univ) r δ) :
    Loss P (S.put j) δ := by
  rw [h.put S j]
  exact (h.joint_of_knot j k).loss false 0

/-- One loss, independently of the number of branches. -/
theorem cost : S.Cost ((M - 1) * r) :=
  fun j ↦ h.discount S j (h.knot j)

/-- Graph recipe for any recombination coefficient. -/
theorem recipe (j) {R : Quad} {i a m n} (l : R.Lens P.geo.c m n i a r ((M - 1) * r)) :
    c.Trace (L.ink {j}) (L.ink (univ.erase j)) R m n i a (a + r)
      ((U.write i a * S.put j).entry n m) := by
  rw [h.rewrite]
  exact (h.joint j).trace l

/-- Recipe even with the singleton ideals only. -/
theorem recipe_branch (j) {R : Quad} {i a m n} (l : R.Lens P.geo.c m n i a r ((M - 1) * r)) :
    c.Trace (L.ink {j}) (fun Q ↦ ⨅ k, ⨅ _ : k ≠ j, L.ink {k} Q) R m n i a (a + r)
      ((U.write i a * S.put j).entry n m) := by
  obtain ⟨⟨f, hi, hj, hb, he⟩, _⟩ := h.recipe S j l
  refine ⟨⟨f, hi, hj.trans ?_, hb, he⟩, ?_⟩
  · exact le_iInf₂ fun k hk ↦ h.law.antitone (by simp [hk]) R
  · rw [FM.le_iff]
    intro x hx
    rw [FM.mem_inf, FM.mem_inf, c.mem_band] at hx
    rw [mem_kernelSubobject, ← roll_apply]
    refine depth_cell_zero (P := P) (c.depth_of_near h.front.regular hx.2 (h.detect_near ?_))
    intro k
    rw [c.near_iff (h.branch k).regular l.tria (c.roll_ortho ..), crop_roll]
    apply FM.mem_of_le le_sup_left
    by_cases e : k = j
    · subst k; exact hx.1.1
    exact FM.mem_of_le (iInf₂_le k e) hx.1.2

end Lease
end Carrier

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
