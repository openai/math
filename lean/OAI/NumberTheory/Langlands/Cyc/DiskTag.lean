module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.DeformAPI
public import OAI.NumberTheory.Langlands.Cyc.Contact
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsFrob
import OAI.NumberTheory.Langlands.Cyc.CycloBase

/-!
# Moving tags on the cyclotomic disk
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cyc

open LatticeModifications FieldSetup

variable (p : Nat.Primes)

open Classical in
def tag (z : K p) : StringTag p :=
  if h : Disk z then ⟨B z, h.exists_tall⟩ else .residual ..

lemma tag_α {z : K p} (hz : Disk z) : (tag p z).α = B z := by
  simp [tag, hz]

lemma tag_base_assoc (n : ℤ) :
    Associated (tag p (base p n)).α (Tag.F n (Coil.beta p)).α := by
  rw [tag_α p (good_base _ n).1]
  exact B_base_assoc _ n

/-- Either a fixed tag, or disk tag shifted by an integer. -/
def Motif := StringTag p ⊕ ℤ

variable {p}

namespace Motif

def fixed (t : StringTag p) : Motif p := Sum.inl t

def moving (k : ℤ) : Motif p := Sum.inr k

def tag (m : Motif p) (z : K p) : StringTag p :=
  Sum.elim id (fun k => Tag.F k (Cyc.tag p z)) m

def base (m : Motif p) (n : ℤ) : StringTag p :=
  Sum.elim id (fun k => Tag.F (k + n) (Coil.beta p)) m

theorem assoc (m : Motif p) (n : ℤ) :
    Associated (m.tag (Cyc.base p n)).α (m.base n).α := by
  cases m with
  | inl _ => exact Associated.refl _
  | inr k =>
    change Associated (Tag.F k _).α (Tag.F (k+n) _).α
    rw [Tag.F_add]
    exact (tag_base_assoc p n).map (Witt.frob ^ k)

local notation "A" => AinfC p
local notation "ι" => algebraMap A (FrameC p)

/-- Lower bound on shift multiplier, vacuous for fixed tags. -/
def Supports (m : Motif p) (c : ℝ) : Prop :=
  Sum.elim (fun _ => True) (fun k => c ≤ (p : ℝ)^k) m

theorem contact {z z' : K p} (hz : Disk z) (hz' : Disk z') {q : ℝ} (h : Contact q z z')
    (hq : 0 ≤ q) {m : Motif p} {c : ℝ} (hc : m.Supports c) :
    ∃ u : Aˣ, (m.tag z).α - u.val * (m.tag z').α ∈ ideal p (c*q) := by
  cases m with
  | inl t =>
    refine ⟨1, ?_⟩
    change t.α - 1 * t.α ∈ _
    rw [one_mul, sub_self]
    exact zero_mem _
  | inr k =>
    obtain ⟨u, hu⟩ := h
    refine ⟨Units.map (Witt.frob ^ k).toRingHom.toMonoidHom u, ?_⟩
    let f : A ≃+* A := Witt.frob (R := O p) ^ k
    change f (Cyc.tag p z).α - f u.val * f (Cyc.tag p z').α ∈ _
    rw [tag_α p hz, tag_α p hz', ← map_mul, ← map_sub]
    apply ideal_anti (mul_le_mul_of_nonneg_right (show c ≤ (p : ℝ)^k from hc) hq)
    exact (Tags.frob_zpow_mem_integralDepth k).mpr hu

theorem sub_mem {z z' : K p} (hz : Disk z) (hz' : Disk z')
    {q : ℝ} (h : B z - B z' ∈ ideal p q)
    (hq : 0 ≤ q) {m : Motif p} {c : ℝ} (hc : m.Supports c) :
    (m.tag z).α - (m.tag z').α ∈ ideal p (c*q) := by
  cases m with
  | inl t => change t.α - t.α ∈ _; simp
  | inr k =>
    let f : A ≃+* A := Witt.frob ^ k
    change f (Cyc.tag p z).α - f (Cyc.tag p z').α ∈ _
    rw [tag_α p hz, tag_α p hz', ← map_sub]
    apply ideal_anti (mul_le_mul_of_nonneg_right (show c ≤ (p : ℝ)^k from hc) hq)
    exact (Tags.frob_zpow_mem_integralDepth k).mpr h

lemma regular (m : Motif p) {Z : Type} {r : Subring (Z → FrameC p)}
    (hr : Scope.UniformRing r) {x : Z → K p}
    (hx : ∀ z, Disk (x z)) (hB : (fun z => ι (B (x z))) ∈ r) :
    (fun z => ι (m.tag (x z)).α) ∈ r := by
  cases m with
  | inl t => exact hr.const (ι t.α)
  | inr k =>
    change (fun z => ι ((Witt.frob ^ k) (Cyc.tag p (x z)).α)) ∈ _
    simp only [tag_α p (hx _), ← Witt.Frame.frob_zpow_algebraMap]
    exact hr.turn hB k

lemma supports_pos (m : Motif p) : ∃ c > 0, m.Supports c := by
  cases m with
  | inl t => exact ⟨1, one_pos, trivial⟩
  | inr k => exact ⟨_, zpow_pos (Nat.cast_pos.mpr p.prop.pos) k, le_rfl⟩

lemma Supports.mono {m : Motif p} {c c' : ℝ} (h : m.Supports c) (hle : c' ≤ c) :
    m.Supports c' := by
  cases m with
  | inl t => trivial
  | inr k => exact hle.trans h

lemma supports_family {ι' : Type} [Finite ι'] (m : ι' → Motif p) :
    ∃ c > 0, ∀ i, (m i).Supports c := by
  let := Fintype.ofFinite ι'
  cases isEmpty_or_nonempty ι'
  · exact ⟨1, one_pos, isEmptyElim⟩
  choose c hc hc' using fun i => supports_pos (m i)
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  exact ⟨c j, hc j, fun i => (hc' i).mono (hj i (Finset.mem_univ i))⟩

open Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {m : S.clock.Panel → Motif p} {c : ℝ}

lemma tagContact (hc : ∀ i, (m i).Supports c)
    {z z' : K p} (hz : Disk z) (hz' : Disk z') {q : ℝ} (h : Contact q z z') (hq : 0 ≤ q) :
    TagContact (c*q) (fun i => (m i).tag z) (fun i => (m i).tag z') :=
  fun i => contact hz hz' h hq (hc i)

lemma regularTags {Z : Type} {r : Subring (Z → FrameC p)}
    (hr : Scope.UniformRing r) {x : Z → K p}
    (hx : ∀ z, Disk (x z)) (hB : (fun z => ι (B (x z))) ∈ r)
    (hc : ∀ i, (m i).Supports c) (hc' : 0 < c)
    {o : Z} {q : Z → ℝ} (hq : ∃ b > 0, ∀ z, b ≤ q z)
    (h : ∀ z, B (x o) - B (x z) ∈ ideal p (q z)) :
    RegularTags r (fun z i => (m i).tag (x z)) o (fun z => c*q z) := by
  obtain ⟨b, hb, hb'⟩ := hq
  exact ⟨fun i => regular (m i) hr hx hB,
    ⟨_, mul_pos hc' hb, fun z => mul_le_mul_of_nonneg_left (hb' z) hc'.le⟩,
    fun z i => sub_mem (hx o) (hx z) (h z) (hb.le.trans (hb' z)) (hc i)⟩

end Motif
end OAI.NumberTheory.Langlands.Cyc
