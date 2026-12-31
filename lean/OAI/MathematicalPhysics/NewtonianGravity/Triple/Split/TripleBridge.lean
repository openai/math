module

public import OAI.MathematicalPhysics.NewtonianGravity.Pass
public import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegMap

/-!
# Triple passage in particle coordinates

Between ordinary endpoints expressed as centered laboratory states of three bodies,
`Mass.Pass` agrees with passage in Jacobi variables in any split. The proof uses that writing a triple
state as particle data is a system morphism: in particular it intertwines all
regularized binary modes.

Also: identification of binary modes of a selected triple within an N-body system
(`pair`, `proj_pair`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Triple.Split

open scoped FastNormed FastBox FastBoxCLM

section
variable {ι : Type} [Fintype ι] {I : Fin 3 → ι} (hI : Function.Injective I)

/-- Unordered particle pair associated to a split of the chosen triple. -/
def pair (hI : Function.Injective I) (s : Split) : LabelPair ι :=
  LabelPair.of (I s.a) (I s.b) (hI.ne s.a_ne_b)

private lemma pair_eq (s) (p : LabelPair ι) :
    pair hI s = p ↔
      p.left = I s.a ∧ p.right = I s.b ∨ p.left = I s.b ∧ p.right = I s.a := by
  refine ⟨fun h => h ▸ ?_, ?_⟩
  · exact LabelPair.of_spec _ _ _
  · have hlt : Fintype.equivFin ι p.left < Fintype.equivFin ι p.right := p.property
    unfold pair LabelPair.of
    rintro (⟨a, b⟩|⟨a, b⟩) <;> rw [a, b] at hlt
    · rw [dite_eq_left hlt]
      exact Subtype.ext (Prod.ext a.symm b.symm)
    · rw [dite_eq_right hlt.not_gt]
      exact Subtype.ext (Prod.ext a.symm b.symm)

lemma pair_injective : Function.Injective (pair hI) := by
  intro s t h
  have hr (ha : I t.a = I s.b) (hb : I t.b = I s.a) : s = t :=
    (s.a_lt_b.not_gt (by rw [← hI ha, ← hI hb]; exact t.a_lt_b)).elim
  have he (ha : I t.a = I s.a) (hb : I t.b = I s.b) : s = t :=
    (pair_unique s.a_lt_b).unique ⟨rfl, rfl⟩ ⟨hI ha, hI hb⟩
  rcases (pair_eq hI _ _).mp h with ⟨a, b⟩|⟨a, b⟩ <;>
    rcases (pair_eq hI t _).mp rfl with ⟨c, d⟩|⟨c, d⟩
  · exact he (c.symm.trans a) (d.symm.trans b)
  · exact hr (d.symm.trans b) (c.symm.trans a)
  · exact hr (c.symm.trans a) (d.symm.trans b)
  · exact he (d.symm.trans b) (c.symm.trans a)

lemma mem_range_pair (p : LabelPair ι) :
    p ∈ Set.range (pair hI) ↔ p.left ∈ Set.range I ∧ p.right ∈ Set.range I := by
  constructor
  · rintro ⟨s, hs⟩
    rcases (pair_eq hI _ _).mp hs with ⟨a, b⟩|⟨a, b⟩ <;>
      exact ⟨⟨_, a.symm⟩, ⟨_, b.symm⟩⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rcases lt_trichotomy i j with h|rfl|h
    · obtain ⟨s, ⟨rfl, rfl⟩, _⟩ := pair_unique h
      exact ⟨s, (pair_eq hI _ _).mpr (.inl ⟨hi.symm, hj.symm⟩)⟩
    · exact (p.ne (hi.symm.trans hj)).elim
    · obtain ⟨s, ⟨rfl, rfl⟩, _⟩ := pair_unique h
      exact ⟨s, (pair_eq hI _ _).mpr (.inr ⟨hi.symm, hj.symm⟩)⟩

variable (d : ℕ) (s : Split)

lemma k_pair (m : Mass ι) :
    (m.reg d).k (pair hI s) = s.k (m ∘ I) := by
  let p := pair hI s
  change m p.left * m p.right * √(p.mode.red m) = _
  rw [LabelPair.mode, Mode.red_pair, k, yMode_red]
  rcases (pair_eq hI s p).mp rfl with ⟨a, b⟩|⟨a, b⟩ <;> rw [a, b]
  · rfl
  · rw [add_comm, mul_comm (m (I s.b))]; rfl

-- Compare either orientation of a binary mode.
private lemma orientation (m : Mass ι) (i j : ι) (h : i ≠ j) :
    ∃ U : V d →L[ℝ] V d, (∀ v, ‖U v‖ = ‖v‖) ∧
      (∀ x, (LabelPair.of i j h).mode.read m x = U ((Mode.pair i j h).read m x)) ∧
      ∀ v, (Mode.pair i j h).write m v = (LabelPair.of i j h).mode.write m (U v) := by
  unfold LabelPair.of
  split
  · exact ⟨1, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · let e := Mode.pair i j h
    refine ⟨-1, fun v => norm_neg v, fun x => ?_, fun v => ?_⟩
    · change e.flip.read m x = _
      rw [Mode.read_flip]; rfl
    · change _ = e.flip.write m (-v)
      rw [Mode.write_flip, map_neg, neg_apply, neg_neg]

lemma proj_pair {m : Mass ι} (hm : m.Pos) :
    ∃ U : V d →L[ℝ] V d, (∀ v, ‖U v‖ = ‖v‖) ∧ ∀ z,
      (m.reg d).proj (pair hI s) z =
        (let v := binary d (s.read (m ∘ I) (z.1 ∘ I, z.2 ∘ I)); (U v.1, U v.2)) := by
  obtain ⟨U, hU, hr, _⟩ := orientation d m _ _ (hI.ne s.a_ne_b)
  have hm' : Mass.Pos (m ∘ I) := fun _ => hm _
  have eq x : (pair hI s).mode.read m x = U (s.yMode.read (m ∘ I) (x ∘ I)) := by
    rw [pair, hr, yMode, Mode.read_pair hm, Mode.read_pair hm', Mode.red_pair, Mode.red_pair]
    rfl
  exact ⟨U, hU, fun z => Prod.ext (eq z.1) (eq z.2)⟩

end

variable (s : Split) {d : ℕ} {m : M} (hm : m.Pos) {z w : Pt d} {t : ℝ}
include hm

lemma pass_write_iff :
    m.Pass t (s.write m z) (s.write m w) ↔ s.Pass m t z w := by
  let ρ := pair Function.injective_id
  have hs : Function.Surjective ρ := fun p =>
    (mem_range_pair _ p).mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  suffices hf : (s.reg m d).Morphism (m.reg d) ρ 1 1 (s.write m) by
    have hi : Function.Injective (s.write m (d := d)) :=
      Function.LeftInverse.injective (s.read_write hm)
    have h := hf.passOrd_iff (z := z) (z' := w) (t := t) hs hi (fun _ _ => Set.mem_univ _)
    rw [div_one, one_mul] at h
    exact h
  refine ⟨⟨s.valid hm d, Mass.Pos.reg_valid hm d, pair_injective _, one_pos, one_ne_zero,
    ?_, ?_⟩, fun _ _ => ⟨Set.mem_univ _, fun p h => (h (hs p)).elim⟩, ?_, ?_⟩
  · intro i
    obtain ⟨U, hU, hr, hw⟩ := orientation d m _ _ i.a_ne_b
    refine ⟨U, hU, RegSys.put_map_of_linear (fun z => ?_) (fun q p => ?_)⟩
    · rw [one_smul, one_smul]
      exact Prod.ext (hr (s.write m z).1) (hr (s.write m z).2)
    · change s.write m (i.change s m ((0, q), (0, p))) = _
      rw [one_smul, one_smul, write_change _ _ hm]
      have eq v : i.writeQ m (0, v) = (ρ i).mode.write m (U v) := by
        rw [writeQ_apply, map_zero, zero_add]
        exact hw v
      exact Prod.ext (eq q) (eq p)
  · intro i
    rw [one_pow, one_mul, one_mul]
    exact k_pair _ _ _ _
  · intro z _
    rw [one_pow, one_mul, Mass.Pos.reg_H hm, reg_H, s.H_write hm]
  · intro z hz
    rw [reg_ordinary] at hz
    rw [div_one, one_smul, s.reg_vec hm hz,
      Mass.Pos.reg_vec hm ((s.write_mem_ordinary hm).mpr hz), s.vf_vec_write hm hz]

end OAI.MathematicalPhysics.NewtonianGravity.Triple.Split
