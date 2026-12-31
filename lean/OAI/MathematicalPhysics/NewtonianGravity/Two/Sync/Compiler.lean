module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Approx
import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Compiler.Game
import OAI.MathematicalPhysics.NewtonianGravity.Convergence

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Compiler

open Set Filter
open scoped Topology

variable {d : ℕ}

def Valid {ι : Type} (K : ι → Set (PC d)) (X : ι → Lift d) : Prop :=
  Pairwise fun i j => Disjoint ((X i).act '' K i) ((X j).act '' K j)

variable {τ σ : Type} {K : Role τ σ → Set (PC d)}

/-- Hypotheses throughout. -/
structure Hyp (K : Role τ σ → Set (PC d)) : Prop extends Setup K where
  kick : KickApprox

/-! ## Global separation -/

variable {X Y : Layout d τ σ} {S : Set (Role τ σ)}

theorem patches (h : Hyp K) (hx : Valid K X) :
    Symp.Patches (std d) K (fun i => (X i).act) := by
  refine ⟨fun i => ⟨h.compact i, h.convex i, ?_, (X i).injective.injOn, ?_⟩, hx⟩
  · obtain ⟨w, _, e, -⟩ := (X i).word
    rw [e]
    exact Eventually.of_forall fun _ => (w.contDiff_act.of_le le_top).contDiffAt
  · obtain ⟨w, _, e, -⟩ := (X i).word
    rw [e]
    exact Eventually.of_forall w.preserves

section
variable [Nontrivial (Fin d)] [Finite τ] [Finite σ]
variable (h : Hyp K)
include h

/-- Global word taking the roles into given blocks. -/
theorem into (hx : Valid K X) (hy : Valid K Y) {B : Role τ σ → Block d}
    (hb : ∀ i, (Y i).act '' K i ⊆ interior (B i).set) :
    ∃ a, ∀ i, (a * X i).act '' K i ⊆ interior (B i).set := by
  obtain ⟨w, hw, hw'⟩ := h.kick.approx (Fin.nontrivial_iff_two_le.mp inferInstance)
    (patches h hx) (patches h hy)
  have ok (i) : ∀ᶠ z in atTop ×ˢ 𝓝ˢ (K i), (w z.1).act ((X i).act z.2) ∈ interior (B i).set :=
    (h.compact i).mem_prod_nhdsSet_of_forall fun _ hu =>
      (hw' i _ hu).tendsto (isOpen_interior.mem_nhds (hb i ⟨_, hu, rfl⟩))
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun i => (ok i).curry).exists
  refine ⟨Lift.of _ (hw n), fun i => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hn i).self_of_nhdsSet z hz

/-- Common separated positions for all valid layouts. -/
theorem separate (hx : Valid K X) (S : Set (Role τ σ)) :
    ∃ B C : Block d, Disjoint B.set C.set ∧ ∀ Y, Valid K Y →
      ∃ a, Fits K (fun i => a * Y i) S B ∧ Fits K (fun i => a * Y i) Sᶜ C := by
  classical
  obtain ⟨C, hc⟩ := h.enclosing X
  obtain ⟨B, a, -, -, hb, hd⟩ := C.far C.compact
  let T := mask S a * X
  have hb' : Fits K T S B := Fits.move (fun i _ => hc i) hb
  have hc' : Fits K T Sᶜ C := Fits.other (fun i _ => hc i) _
  have ht : Valid K T := by
    intro i j hij
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [T, Pi.mul_apply, mask_of_mem hi, mask_of_mem hj, Lift.mul_act,
        image_comp, disjoint_image_iff a.injective]
      exact hx hij
    · exact hd.mono ((hb' i hi).trans interior_subset) ((hc' j hj).trans interior_subset)
    · exact hd.symm.mono ((hc' i hi).trans interior_subset) ((hb' j hj).trans interior_subset)
    · simp only [T, Pi.mul_apply, mask_of_notMem hi, mask_of_notMem hj, one_mul]
      exact hx hij
  have hf : ∀ i, (T i).act '' K i ⊆ interior (if i ∈ S then B else C).set := by
    intro i
    split
    · exact hb' i ‹_›
    · exact hc' i ‹i ∉ S›
  refine ⟨B, C, hd, fun Y hy => ?_⟩
  obtain ⟨b, hb⟩ := into h hy ht hf
  exact ⟨b, fun i hi => by simpa only [ite_eq_left hi] using hb i,
    fun i hi => by simpa only [ite_eq_right (show i ∉ S from hi)] using hb i⟩

/-- Applying one word to any selection of roles. The preservation of disjointness at
the end of this operation is all that's required. -/
theorem selection (hs : Selects S) (a : Lift d) (hx : Valid K X)
    (hy : Valid K (mask S a * X)) : Reach K X (mask S a * X) := by
  let Y := mask S a * X
  obtain ⟨B, C, hd, hb⟩ := separate h hx S
  obtain ⟨D, db, dc⟩ := hb X hx
  obtain ⟨E, eb, ec⟩ := hb Y hy
  -- First apply D globally. Now apply E a D⁻¹ on S.
  let Z := mask S (E * a * D⁻¹) * (fun i => D * X i)
  have z₁ i (hi : i ∈ S) : Z i = E * Y i := by
    simp only [Z, Y, Pi.mul_apply, mask_of_mem hi, mul_assoc, inv_mul_cancel_left]
  have zb : Fits K Z S B := eb.congr (fun i hi => (z₁ i hi).symm)
  have start : Reach K X Z :=
    (global_word h.toSetup D _).trans (standardized hs hd db dc zb)
  -- Now E D⁻¹ on the rest.
  have z₂ : mask Sᶜ (E * D⁻¹) * Z = fun i => E * Y i := by
    funext i
    rw [Pi.mul_apply]
    by_cases hi : i ∈ S
    · rw [mask_of_notMem (show i ∉ Sᶜ from not_not.mpr hi), one_mul, z₁ i hi]
    · rw [mask_of_mem (show i ∈ Sᶜ from hi)]
      simp only [Z, Y, Pi.mul_apply, mask_of_notMem hi, one_mul, mul_assoc, inv_mul_cancel_left]
  have mid : Reach K Z (fun i => E * Y i) := by
    rw [← z₂]
    exact standardized hs.compl hd.symm (dc.other _) (by rwa [compl_compl]) (z₂.symm ▸ ec)
  -- Finally apply E⁻¹ globally.
  apply (start.trans mid).trans
  simpa only [inv_mul_cancel_left] using global_word h.toSetup E⁻¹ (fun i => E * Y i)

end

/-! ## Isolation by commutators -/

def ValidOn (K : Role τ σ → Set (PC d)) (X : Layout d τ σ)
    (S : Set (Role τ σ)) : Prop :=
  S.Pairwise fun i j => Disjoint ((X i).act '' K i) ((X j).act '' K j)

theorem validOn_univ : ValidOn K X univ ↔ Valid K X :=
  pairwise_univ

theorem validOn_of_valid (hx : Valid K X) : ValidOn K X S :=
  fun _ _ _ _ e => hx e

/-- Conditionally playable: subject to collision tests among roles in `T`.
We always require the two endpoint layouts to be valid. -/
def Cond (K : Role τ σ → Set (PC d)) (A : Layout d τ σ) (T : Set (Role τ σ)) : Prop :=
  ∃ L : Set (Layout d τ σ), L.Finite ∧
    ∀ X, Valid K X → Valid K (A * X) →
      (∀ P ∈ L, ValidOn K (P * X) T) → Reach K X (A * X)

theorem Cond.one : Cond K 1 univ :=
  ⟨∅, finite_empty, fun _ _ _ _ => by rw [one_mul]; exact Reach.refl⟩

theorem Cond.mul {A B} (ha : Cond K A univ) (hb : Cond K B univ) : Cond K (A * B) univ := by
  obtain ⟨La, fa, ha⟩ := ha
  obtain ⟨Lb, fb, hb⟩ := hb
  refine ⟨_, (fb.insert B).union (fa.image (· * B)), fun X hx hy tests => ?_⟩
  rw [mul_assoc] at hy ⊢
  have hm := validOn_univ.mp (tests B (.inl (mem_insert ..)))
  refine (hb X hx hm (fun _ hz => tests _ (.inl (mem_insert_of_mem _ hz)))).trans
    (ha _ hm hy (fun z hz => ?_))
  rw [← mul_assoc]
  exact tests _ (.inr ⟨z, hz, rfl⟩)

theorem two_selections (i : Role τ σ) :
    ∃ S T, Selects S ∧ Selects T ∧ S ∩ T = {i} := by
  -- Choose the given role first; otherwise prefer left (resp. right).
  let pick (p : τ → Prop) : Set (Role τ σ) :=
    { j | Sum.elim (Sum.elim p (fun k => ¬p k)) (fun k => Sum.inr k = i) j }
  have sel p : Selects (pick p) := fun _ => not_not.symm
  refine ⟨_, _, sel (fun k => right k ≠ i), sel (fun k => left k = i), Set.ext fun j => ?_⟩
  have ne (k : τ) : left (σ := σ) k ≠ right k := by simp [left, right]
  rcases j with (k | k) | k
  · change (right k ≠ i ∧ left k = i) ↔ left k = i
    exact ⟨And.right, fun e => ⟨e ▸ (ne k).symm, e⟩⟩
  · change (¬right k ≠ i) ∧ left k ≠ i ↔ right k = i
    rw [not_ne_iff]
    exact ⟨And.left, fun e => ⟨e, e ▸ ne k⟩⟩
  · exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

theorem mask_comm (S T : Set (Role τ σ)) (a b : Lift d) :
    mask (S ∩ T) (a * b * a⁻¹ * b⁻¹) = mask S a * mask T b * mask S a⁻¹ * mask T b⁻¹ := by
  funext i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp only [Pi.mul_apply, mask_apply, mem_inter_iff, hs, ht, and_self, and_false, false_and,
      ↓reduceIte, one_mul, mul_one, mul_inv_cancel]

section

variable [Nontrivial (Fin d)] [Finite τ] [Finite σ] (h : Hyp K)
include h

theorem weak_selection (hs : Selects S) (a : Lift d) : Cond K (mask S a) univ :=
  ⟨∅, finite_empty, fun _ hx hy _ => selection h hs a hx hy⟩

/-- The commutator trick isolates any singleton, modulo possible collisions. -/
theorem weak_single (i : Role τ σ) (a : Lift d) : Cond K (mask {i} a) univ := by
  induction a using Lift.induction with
  | one => rw [map_one]; exact Cond.one
  | mul _ _ ha hb => rw [map_mul]; exact ha.mul hb
  | step g t ht =>
    obtain ⟨S, T, hs, ht', e⟩ := two_selections i
    obtain ⟨a, b, hc⟩ := Lift.step_comm g t ht
    rw [← e, hc, mask_comm]
    exact (((weak_selection h hs _).mul (weak_selection h ht' _)).mul
      (weak_selection h hs _)).mul (weak_selection h ht' _)

end

/-! ## Avoiding collisions

Given a finite set of future actions, park roles of our choice where they can have no
collisions after any of these actions. This uses global approximation, so the parking
move can be the *same* word for all the roles being parked.
-/

/-- Find many places for a block, disjoint and avoiding `s` after any of a given
finite family of transformations. We allow different
transformations on each copy, hence use the union of all transforms as a buffer. -/
theorem places {ι J : Type} [Finite ι] [Countable J] [Nontrivial (Fin d)]
    (f : ι → Lift d) (C : Block d) {s : Set (PC d)} (hs : IsCompact s) :
    let buf := fun B : Block d => ⋃ i, (f i).act '' B.set
    ∃ B : J → Block d,
      (∀ j, ∃ a : Lift d, a.act '' interior C.set ⊆ interior (B j).set) ∧
      (∀ j, Disjoint (buf (B j)) s) ∧
      Pairwise fun j k => Disjoint (buf (B j)) (buf (B k)) := by
  intro buf
  have hc B : IsCompact (buf B) := isCompact_iUnion fun i =>
    B.compact.image (f i).continuous
  let p B := (∃ a : Lift d, a.act '' interior C.set ⊆ interior B.set) ∧ Disjoint (buf B) s
  let r B D := Disjoint (buf B) (buf D)
  have hr : Std.Symm r := ⟨fun _ _ h => h.symm⟩
  have step (t : Finset (Block d)) (_ : ∀ B ∈ t, p B) : ∃ B, p B ∧ ∀ D ∈ t, r D B := by
    let S := s ∪ ⋃ D ∈ t, buf D
    have hS : IsCompact S := hs.union (t.finite_toSet.isCompact_biUnion fun D _ => hc D)
    obtain ⟨B, a, -, -, ha, hd⟩ := C.far (isCompact_iUnion fun i => hS.image (f i)⁻¹.continuous)
    have hb : Disjoint (buf B) S := by
      refine disjoint_iUnion_left.mpr fun i => disjoint_left.mpr ?_
      rintro _ ⟨z, hz, rfl⟩ hz'
      exact disjoint_left.mp hd hz (mem_iUnion.mpr ⟨i, _, hz', (f i).inv_act_act z⟩)
    exact ⟨B, ⟨⟨a, ha⟩, hb.mono_right subset_union_left⟩,
      fun D hD => hb.symm.mono_left ((subset_biUnion_of_mem hD).trans subset_union_right)⟩
  obtain ⟨B, hp, hd⟩ := exists_seq_of_forall_finset_exists' p r step
  obtain ⟨e, he⟩ := Countable.exists_injective_nat J
  exact ⟨B ∘ e, fun j => (hp (e j)).1, fun j => (hp (e j)).2, fun _ _ h => hd (he.ne h)⟩

section

variable [Nontrivial (Fin d)] [Finite τ] [Finite σ]
  {L : Set (Layout d τ σ)} (h : Hyp K)
include h

/-- Park the roles outside `S`. No future action in `L` will cause collisions, except
possibly among the roles in `S`. -/
theorem park (hx : Valid K X) (S : Set (Role τ σ)) (hL : L.Finite) (h₁ : 1 ∈ L) :
    ∃ a : Lift d, ∀ P ∈ L, ∀ T, ValidOn K (P * X) (T ∩ S) →
      ValidOn K (P * (mask Sᶜ a * X)) T := by
  have := hL.to_subtype
  obtain ⟨C, hc⟩ := h.enclosing X
  -- Everything the staying roles might hit.
  let obs := ⋃ P ∈ L, ⋃ i, ((P * X) i).act '' K i
  have ho : IsCompact obs := hL.isCompact_biUnion fun _ _ => isCompact_iUnion fun i =>
    (h.compact i).image (Lift.continuous _)
  let f (p : L × Role τ σ) := p.1.val p.2
  let buf (B : Block d) := ⋃ i, (f i).act '' B.set
  -- One private block per role; these are the parking places.
  obtain ⟨B, hb, havo, hd⟩ := places (J := Role τ σ) f C ho
  choose b hb using hb
  have cover (P) (hp : P ∈ L) (i) : (P i).act '' (B i).set ⊆ buf (B i) :=
    subset_iUnion (fun j => (f j).act '' (B i).set) (⟨P, hp⟩, i)
  have hy i : ((b * X) i).act '' K i ⊆ interior (B i).set := by
    rw [Pi.mul_apply, Lift.mul_act, image_comp]
    exact (image_mono (hc i)).trans (hb i)
  have hy' i : ((b * X) i).act '' K i ⊆ buf (B i) := by
    apply ((hy i).trans interior_subset).trans
    simpa only [Pi.one_apply, Lift.one_act, image_id] using cover 1 h₁ i
  have hv : Valid K (b * X) := fun i j hij => (hd hij).mono (hy' i) (hy' j)
  -- By approximation we can move into the blocks with one common word.
  obtain ⟨a, ha⟩ := into h hx hv hy
  refine ⟨a, fun P hp T hT => ?_⟩
  have stay (i) (hi : i ∈ S) : (P * (mask Sᶜ a * X)) i = (P * X) i := by
    rw [Pi.mul_apply, Pi.mul_apply, mask_of_notMem (show i ∉ Sᶜ from not_not.mpr hi),
      one_mul, Pi.mul_apply]
  have move (i) (hi : i ∉ S) :
      ((P * (mask Sᶜ a * X)) i).act '' K i ⊆ buf (B i) := by
    rw [Pi.mul_apply, Pi.mul_apply, mask_of_mem (show i ∈ Sᶜ from hi),
      Lift.mul_act, image_comp]
    exact (image_mono ((ha i).trans interior_subset)).trans (cover P hp i)
  have home (i) : ((P * X) i).act '' K i ⊆ obs :=
    fun _ hz => mem_biUnion hp (mem_iUnion.mpr ⟨i, hz⟩)
  intro i hi j hj hij
  by_cases u : i ∈ S <;> by_cases v : j ∈ S
  · rw [stay i u, stay j v]
    exact hT ⟨hi, u⟩ ⟨hj, v⟩ hij
  · rw [stay i u]
    exact (havo j).symm.mono (home i) (move j v)
  · rw [stay j v]
    exact (havo i).mono (move i u) (home j)
  · exact (hd hij).mono (move i u) (move j v)

/-- If `A` is supported on a selection `S`, it suffices to test for collisions among
roles in `S`: just park the others out of the way. -/
theorem shrink {A : Layout d τ σ} {T} (hc : Cond K A T) (hs : Selects S)
    (supp : ∀ i ∉ S, A i = 1) : Cond K A (T ∩ S) := by
  obtain ⟨L, hf, hc⟩ := hc
  refine ⟨L, hf, fun X hx hy ht => ?_⟩
  obtain ⟨a, ha⟩ := park h hx S ((hf.insert A).insert 1) (mem_insert ..)
  let Z := mask Sᶜ a * X
  have hz : Valid K Z := by
    have h₁ := ha 1 (mem_insert ..) univ
    rw [one_mul, one_mul, validOn_univ] at h₁
    exact h₁ (validOn_of_valid hx)
  have hz' : Valid K (A * Z) := validOn_univ.mp
    (ha A (mem_insert_of_mem _ (mem_insert ..)) univ (validOn_of_valid hy))
  have core := hc Z hz hz' fun P hp =>
    ha P (mem_insert_of_mem _ (mem_insert_of_mem _ hp)) T (ht P hp)
  have e : A * Z = mask Sᶜ a * (A * X) := by
    funext i
    simp only [Z, Pi.mul_apply]
    by_cases hi : i ∈ S
    · rw [mask_of_notMem (show i ∉ Sᶜ from not_not.mpr hi), one_mul, one_mul]
    · rw [supp i hi, one_mul, one_mul]
  have cancel : mask Sᶜ a⁻¹ * (A * Z) = A * X := by
    rw [e, map_inv, inv_mul_cancel_left]
  have back := selection h hs.compl a⁻¹ hz' (cancel.symm ▸ hy)
  rw [cancel] at back
  exact (selection h hs.compl a hx hz).trans (core.trans back)

/-- We can now isolate a singleton with *no* extra collision tests. -/
theorem single_role (i : Role τ σ) (a : Lift d) (hx : Valid K X)
    (hy : Valid K (mask {i} a * X)) : Reach K X (mask {i} a * X) := by
  have hc := weak_single h i a
  obtain ⟨S, T, hs, ht, e⟩ := two_selections i
  have hi : i ∈ S ∩ T := e.symm ▸ (mem_singleton i)
  have supp {R : Set (Role τ σ)} (hr : i ∈ R) (j) (hj : j ∉ R) : mask {i} a j = 1 :=
    mask_of_notMem (show j ≠ i from fun e => hj (e.symm ▸ hr)) _
  have hc' := shrink h (shrink h hc hs (supp hi.1)) ht (supp hi.2)
  rw [univ_inter, e] at hc'
  obtain ⟨_, -, hh⟩ := hc'
  exact hh X hx hy fun _ _ => pairwise_singleton ..

theorem compatible (hx : Valid K X) (hy : Valid K Y)
    (hd : ∀ i j, Disjoint ((X i).act '' K i) ((Y j).act '' K j)) :
    Reach K X Y := by
  classical
  let Z (s : Set (Role τ σ)) i := if i ∈ s then Y i else X i
  have hz s : Valid K (Z s) := by
    intro i j hij
    dsimp only [Z]
    split <;> split
    · exact hy hij
    · exact (hd ..).symm
    · exact hd ..
    · exact hx hij
  suffices hr : ∀ s : Set (Role τ σ), s.Finite → Reach K X (Z s) by
    simpa only [Z, mem_univ, ↓reduceIte] using hr univ finite_univ
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    simpa only [Z, notMem_empty, ↓reduceIte] using (Reach.refl (K := K) (X := X))
  | @insert i s hi _ ih =>
    let a := Y i * (X i)⁻¹
    have e : mask {i} a * Z s = Z (insert i s) := by
      funext j
      by_cases h : j = i
      · subst j
        simp only [Pi.mul_apply, mask_apply, mem_singleton_iff, ↓reduceIte, Z, a, hi, mem_insert,
          inv_mul_cancel_right]
      · simp only [Pi.mul_apply, mask_apply, mem_singleton_iff, h, ↓reduceIte, Z, mem_insert_iff,
          false_or, one_mul]
    rw [← e]
    exact ih.trans (single_role h i a (hz s) (e.symm ▸ hz _))

end

variable [Nontrivial (Fin d)]

/-- Place an entire layout in a single remote block. -/
theorem remote {ι : Type} [Finite ι] {P : ι → Set (PC d)} {R : ι → Lift d}
    (hc : ∀ i, IsCompact (P i)) (hv : Valid P R) {s : Set (PC d)} (hs : IsCompact s) :
    ∃ (B : Block d) (a : Lift d),
      Disjoint B.set s ∧ Valid P (fun i => a * R i) ∧
      ∀ i, (a * R i).act '' P i ⊆ interior B.set := by
  obtain ⟨C, hC⟩ := Block.enclosing (isCompact_iUnion fun i =>
    (hc i).image (R i).continuous)
  obtain ⟨B, a, -, -, ha, hd⟩ := C.far hs
  refine ⟨B, a, hd, ?_, fun i => ?_⟩
  · intro i j hij
    simpa only [Lift.mul_act, image_comp, disjoint_image_iff a.injective] using hv hij
  · rw [Lift.mul_act, image_comp]
    exact (image_mono (iUnion_subset_iff.mp hC i)).trans ha

/-- We can play between any two valid layouts. -/
theorem play [Finite τ] [Finite σ] (approx : KickApprox) (hs : Setup K)
    (hx : Valid K X) (hy : Valid K Y) : Reach K X Y := by
  -- Move the target away, change roles one at a time, then bring it back globally.
  obtain ⟨C, hc⟩ := hs.enclosing X
  obtain ⟨_, a, hd, hv, hb⟩ := remote hs.compact hy C.compact
  refine (compatible ⟨hs, approx⟩ hx hv (fun i j => hd.symm.mono
    ((hc i).trans interior_subset) ((hb j).trans interior_subset))).trans ?_
  simpa only [inv_mul_cancel_left] using global_word hs a⁻¹ (fun i => a * Y i)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Compiler

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Compiler

/-! ## Endpoint arrangements -/

open Set Metric Renewal Filter Topology

variable {d : ℕ}

theorem Valid.combine {ι J : Type} {K : ι → Set (PC d)} {L : J → Set (PC d)}
    {X : ι → Lift d} {Y : J → Lift d}
    (hx : Valid K X) (hy : Valid L Y)
    (hd : ∀ i j, Disjoint ((X i).act '' K i) ((Y j).act '' L j)) :
    Valid (Sum.elim K L) (Sum.elim X Y) := by
  rintro (i | i) (j | j) h
  · exact hx (ne_of_apply_ne _ h)
  · exact hd i j
  · exact (hd j i).symm
  · exact hy (ne_of_apply_ne _ h)

/-- Standard patches for one family (side). -/
def patchesOf (s : Set (SyncBranch d)) (b : s) := b.val.dom

def pairPatches (r : SyncReq d) := Sum.elim (patchesOf r.thru) (patchesOf r.thru)

def half (r : SyncReq d) (s : Set (SyncBranch d)) :=
  Sum.elim (pairPatches r) (patchesOf s)

variable {s : Set (SyncBranch d)}

def words (hs : SyncReq.Family s) (b : s) : Lift d :=
  Lift.of _ (hs.valid _ b.property).dyadic

theorem compact (hs : SyncReq.Family s) : ∀ i, IsCompact (patchesOf s i) :=
  fun i => (hs.valid _ i.property).compact

theorem valid_base (hs : SyncReq.Family s) : Valid (patchesOf s) 1 := by
  intro i j e
  simp only [Pi.one_apply, Lift.one_act, image_id]
  exact hs.dom i.property j.property (fun h => e (Subtype.ext h))

theorem valid_words (hs : SyncReq.Family s) : Valid (patchesOf s) (words hs) :=
  fun i j e => hs.image i.property j.property (fun h => e (Subtype.ext h))

variable {r : SyncReq d}

theorem compact_pair (hr : r.Valid) : ∀ i, IsCompact (pairPatches r i)
  | .inl i => compact hr.thru i
  | .inr i => compact hr.thru i

theorem setup (hr : r.Valid) (hs : SyncReq.Family s) : Setup (half r s) where
  compact
    | .inl i => compact_pair hr i
    | .inr i => compact hs i
  convex
    | .inl (.inl i) | .inl (.inr i) => (hr.thru.valid _ i.property).convex
    | .inr i => (hs.valid _ i.property).convex

/-- Working layout before one turn: through-pair firsts in input positions, seconds
in spare positions, plus sending legs. -/
def before (hr : r.Valid) (Z : r.thru → Lift d) : Layout d r.thru r.send :=
  Sum.elim (Sum.elim 1 Z) (words hr.send)

/-- After: firsts in spare, seconds in outputs, plus receiving legs. -/
def after (hr : r.Valid) (Z : r.thru → Lift d) : Layout d r.thru r.recv :=
  Sum.elim (Sum.elim Z (words hr.thru)) (words hr.recv)

def unionPatch {ι : Type} (K : ι → Set (PC d)) (X : ι → Lift d) :=
  ⋃ i, (X i).act '' K i

theorem compact_union (hs : SyncReq.Family s) (X : s → Lift d) :
    IsCompact (unionPatch (patchesOf s) X) :=
  have := hs.finite.to_subtype
  isCompact_iUnion fun i => (compact hs i).image (X i).continuous

/-- Set up the spare positions once to work on both sides. -/
theorem working [Nontrivial (Fin d)] (hr : r.Valid) :
    ∃ Z, Valid (half r r.send) (before hr Z) ∧ Valid (half r r.recv) (after hr Z) ∧
      Valid (pairPatches r) (Sum.elim 1 Z) := by
  have := hr.thru.finite.to_subtype
  have ho := ((compact_union hr.thru 1).union (compact_union hr.send (words hr.send))).union
    ((compact_union hr.thru (words hr.thru)).union (compact_union hr.recv (words hr.recv)))
  obtain ⟨B, a, hd, hz, hb⟩ := remote (compact hr.thru) (valid_base hr.thru) ho
  let Z : r.thru → Lift d := fun _ => a * 1
  have hb' i : (Z i).act '' patchesOf r.thru i ⊆ B.set := (hb i).trans interior_subset
  rcases disjoint_union_right.mp hd with ⟨hl, hr'⟩
  rcases disjoint_union_right.mp hl with ⟨hi, hs⟩
  rcases disjoint_union_right.mp hr' with ⟨hf, ha⟩
  have vl := (valid_base hr.thru).combine hz fun i j =>
    ((disjoint_iUnion_right.mp hi i).mono_left (hb' j)).symm
  have vr := hz.combine (valid_words hr.thru) fun i j =>
    (disjoint_iUnion_right.mp hf j).mono_left (hb' i)
  refine ⟨Z, vl.combine (valid_words hr.send) ?_, vr.combine (valid_words hr.recv) ?_, vl⟩
  · rintro (i | i) j
    · simp only [Sum.elim_inl, Pi.one_apply, Lift.one_act, image_id]
      exact (hr.send_sep _ j.property _ i.property).symm
    · exact (disjoint_iUnion_right.mp hs j).mono_left (hb' i)
  · rintro (i | i) j
    · exact (disjoint_iUnion_right.mp ha j).mono_left (hb' i)
    · exact (hr.recv_sep _ j.property _ i.property).symm

/-- Band patches can be enclosed by disjoint blocks still in the band domain. -/
theorem band_blocks (hs : SyncReq.Family s) (hb : ∀ i, patchesOf s i ⊆ r.band) :
    ∃ D : s → Block d, (∀ i, patchesOf s i ⊆ interior (D i).set) ∧
      (∀ i, (D i).set ⊆ r.band) ∧ Pairwise fun i j => Disjoint (D i).set (D j).set := by
  have := hs.finite.to_subtype
  have ho : IsOpen r.band :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_ne_fun continuous_fst continuous_const)
  have hd : Pairwise (Function.onFun Disjoint (fun i => 𝓝ˢ (patchesOf s i))) := fun i j e =>
    disjoint_nhdsSet_nhdsSet (compact hs i).isClosed (compact hs j).isClosed
      (hs.dom i.property j.property (fun h => e (Subtype.ext h)))
  obtain ⟨U, hu, hd⟩ := hd.exists_mem_filter_of_disjoint
  have aux i : ∃ B : Block d, patchesOf s i ⊆ interior B.set ∧ B.set ⊆ U i ∩ r.band := by
    have h := subset_interior_iff_mem_nhdsSet.mpr (inter_mem (hu i) (ho.mem_nhdsSet.mpr (hb i)))
    obtain ⟨δ, hp, ht⟩ := (compact hs i).exists_cthickening_subset_open isOpen_interior h
    have hin := (self_subset_thickening hp (patchesOf s i)).trans
      (thickening_subset_interior_cthickening ..)
    have hv := hs.valid _ i.property
    exact ⟨⟨_, (compact hs i).cthickening, hv.convex.cthickening _, hv.nonempty.mono hin⟩,
      hin, ht.trans interior_subset⟩
  choose B hi he using aux
  have he' i := subset_inter_iff.mp (he i)
  exact ⟨B, hi, fun i => (he' i).2, fun i j e => (hd e).mono (he' i).1 (he' j).1⟩

abbrev Stations (r : SyncReq d) := r.thru ⊕ r.thru → Lift d

def gate (s : Set (SyncBranch d)) (G : Stations r) : Layout d r.thru s :=
  Sum.elim G 1

def central (r : SyncReq d) : Set (PC d) := {z ∈ closedBall 0 r.radius | z.1 = 0}

structure AtGate (G : Stations r) (B : Block d) : Prop where
  valid : Valid (pairPatches r) G
  remote : Disjoint B.set (closedBall 0 r.radius)
  inside i : (G i).act '' pairPatches r i ⊆ interior B.set

section

variable [Nontrivial (Fin d)]

/-- Gate layout with one adjacent staging slot, just waits here
(the reserved vertical fiber already misses all these versions). -/
theorem staging {G : Stations r} {B : Block d} (hg : AtGate G B)
    (hs : SyncReq.Family s) (hb : ∀ i, patchesOf s i ⊆ r.band) :
    Valid (half r s) (gate s G) ∧
    ∃ S, Play (half r s) [S] (gate s G) (gate s G) ∧
      (∀ v ∈ S, Disjoint v.image (central r)) ∧ (∀ v ∈ S, Disjoint v.K (central r)) := by
  have hd : Disjoint B.set r.band :=
    hg.remote.mono_right fun _ hz => mem_closedBall_zero_iff.mpr hz.1.le
  refine ⟨hg.valid.combine (valid_base hs) (fun i j => ?_), ?_⟩
  · rw [Pi.one_apply, Lift.one_act, image_id]
    exact hd.mono ((hg.inside i).trans interior_subset) (hb j)
  obtain ⟨D, hi, ho, hp⟩ := band_blocks hs hb
  let A : Option s → Block d
    | none => B
    | some i => D i
  have he : Pairwise fun i j => Disjoint (A i).set (A j).set := by
    rintro (_ | i) (_ | j) hn
    · exact (hn rfl).elim
    · exact hd.mono_right (ho j)
    · exact hd.symm.mono_left (ho i)
    · exact hp (ne_of_apply_ne _ hn)
  have haxis i : Disjoint (A i).set (central r) := by
    cases i with
    | none => exact hg.remote.mono_right fun _ hz => hz.1
    | some i => exact disjoint_left.mpr fun _ hz hz' => (ho i hz).2 hz'.2
  have := hs.finite.to_subtype
  refine ⟨_, Play.single (good_wait he) (Sum.elim (fun _ => none) some)
    ⟨none, none, fun _ => .refl _⟩ ?_ (fun i => ⟨Word.dyadic_nil, one_mul _⟩),
    forall_mem_range.mpr (fun i => ?_), forall_mem_range.mpr haxis⟩
  · rintro (i | i)
    · exact hg.inside i
    · change (1 : Lift d).act '' patchesOf s i ⊆ interior (D i).set
      rw [Lift.one_act, image_id]
      exact hi i
  · simpa only [wait_image] using haxis i

/-! ## The cycle -/

/-- Slot request and arrangements for playing each part of a cycle. Data:
`q` slot request, `Z` spare positions at W, `G` through stations at the gate,
`B` a single far-away block hosting the stations for the wait at that slot. -/
structure Plan (hr : r.Valid) (bound : ℝ) (q : Request d)
    (Z : r.thru → Lift d) (G : Stations r) (B : Block d) : Prop where
  valid : q.Valid
  radius : q.radius = r.radius
  left : Play (half r r.send) q.left (before hr Z) (gate _ G)
  right : Play (half r r.recv) q.right (gate _ G) (after hr Z)
  wrap : Play (half r r.recv) [{q.wrap}] (after hr Z) (after hr Z)
  atGate : AtGate G B
  far : Disjoint B.set (closedBall 0 bound)
  air : wait B.set ∈ q.air

theorem good_one (B : Block d) : Good {wait B.set} := by
  simpa only [range_const] using good_wait (B := fun _ : Unit => B)
    (fun _ _ e => (e (Subsingleton.elim ..)).elim)

theorem wrap_radius {τ σ : Type} [Finite τ] [Finite σ] {K : Role τ σ → Set (PC d)}
    (hk : Setup K) (Y : Layout d τ σ) :
    ∃ R > 0, Play K [{wait (closedBall 0 R)}] Y Y := by
  obtain ⟨R, hp, hR⟩ := (isCompact_iUnion fun i =>
    (hk.compact i).image (Y i).continuous).isBounded.subset_ball_lt 0 0
  let B : Block d := Block.cube R hp
  have hw : Play K [range (fun _ : Unit => wait B.set)] Y Y := by
    refine Play.single ?_ (fun _ => ()) ⟨(), (), fun _ => .refl _⟩
      (fun i => (iUnion_subset_iff.mp hR i).trans ball_subset_interior_closedBall)
      (fun _ => ⟨Word.dyadic_nil, one_mul _⟩)
    rw [range_const]
    exact good_one B
  rw [range_const] at hw
  exact ⟨R, hp, hw⟩

theorem assemble (approx : KickApprox) (hr : r.Valid) (bound : ℝ) :
    ∃ q Z G B, Plan hr bound q Z G B := by
  have := hr.thru.finite.to_subtype
  have := hr.send.finite.to_subtype
  have := hr.recv.finite.to_subtype
  obtain ⟨Z, before_ok, after_ok, hv⟩ := working hr
  obtain ⟨B, a, hd, hg, hi⟩ := remote (compact_pair hr) hv
    ((isCompact_closedBall 0 r.radius).union (isCompact_closedBall 0 bound))
  let G : Stations r := fun i => a * Sum.elim (1 : r.thru → Lift d) Z i
  have hG : AtGate G B := ⟨hg, hd.mono_right subset_union_left, hi⟩
  obtain ⟨gate_left, SL, stage_left, hs, -⟩ :=
    staging hG hr.send fun i => hr.send_band _ i.property
  obtain ⟨gate_right, SR, stage_right, -, hr'⟩ :=
    staging hG hr.recv fun i => hr.recv_band _ i.property
  obtain ⟨l, to_gate⟩ := play approx (setup hr hr.send) before_ok gate_left
  obtain ⟨l', from_gate⟩ := play approx (setup hr hr.recv) gate_right after_ok
  obtain ⟨R, hp, wrap⟩ := wrap_radius (setup hr hr.recv) (after hr Z)
  let q : Request d := ⟨l ++ [SL], {wait B.set}, [SR] ++ l', r.radius, R⟩
  have hl := to_gate.append stage_left
  have ht := stage_right.append from_gate
  refine ⟨q, Z, G, B, ?_, rfl, hl, ht, wrap, hG, hd.mono_right subset_union_right, rfl⟩
  have good : ∀ S ∈ q.slots, Good S := List.forall_mem_append.mpr
    ⟨List.forall_mem_append.mpr ⟨hl.good, List.forall_mem_singleton.mpr (good_one B)⟩, ht.good⟩
  exact {
    pos := hr.pos, wrap_pos := hp
    regular := fun S h => (good S h).1
    hasAxis := fun S h => (good S h).2
    left := by simp [q]
    right := by simp [q]
    air v hv := mem_singleton_iff.mp hv ▸ ⟨rfl, hG.remote⟩
    send := by simpa only [q, List.getLast_concat] using! hs
    recv := hr' }

end

/-! ## Playing inside an enlarged machine -/

variable {m : Machine d}

theorem includes_end {l} {p q} (h : m.Includes p l q) : m.next^[l.length] p = q := by
  induction l generalizing p with
  | nil => rwa [Machine.Includes] at h
  | cons S l ih =>
    rw [Machine.Includes] at h
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih h.2

theorem ne_phase (h : m.Regular) {n} (hp : 0 < n) (hc : n < Nat.card m.Phase)
    {p q} (he : m.next^[n] p = q) : p ≠ q := by
  rintro rfl
  have hs : Function.Surjective (fun i : Fin n => m.next^[i.val] p) := by
    intro z
    obtain ⟨k, rfl⟩ := h.cyclic p z
    exact ⟨⟨_, Nat.mod_lt k hp⟩, Function.IsPeriodicPt.iterate_mod_apply he k⟩
  exact hc.not_ge ((Nat.card_le_card_of_surjective _ hs).trans (Nat.card_fin n).le)

theorem Play.replicate {τ σ : Type} {K : Role τ σ → Set (PC d)} {Y : Layout d τ σ}
    {S : Slot d} (h : Play K [S] Y Y) (n : ℕ) : Play K (List.replicate n S) Y Y := by
  induction n with
  | zero => exact Play.nil
  | succ n ih =>
    rw [List.replicate_succ]
    exact h.append ih

/-- Read the left and right schedules, plus an air slot in between. Wrapping slots
are harmless. Splice two whole cycles for through routes. -/
theorem Plan.routes {hr : r.Valid} {bound q Z G B} (hp : Plan hr bound q Z G B)
    (hm : m.Enlarges q) : bound < m.radius ∧ Nonempty (Routes m r) := by
  let e : m.Edge := ⟨wait B.set, m.gate, hm.air hp.air⟩
  constructor
  · obtain ⟨z, hz⟩ := B.nonempty
    have h := interior_subset hz
    have hi := mem_ball_zero_iff.mp (hm.input e h)
    exact lt_of_not_ge fun hle =>
      disjoint_left.mp hp.far h (mem_closedBall_zero_iff.mpr (hi.le.trans hle))
  obtain ⟨p, _, n, hlen, hleft, hright, hwrap⟩ := hm.schedule
  let l := q.right ++ List.replicate n {q.wrap}
  have hl : q.left.length + 1 + l.length = Nat.card m.Phase := by
    simpa only [Request.slots, l, List.length_append, List.length_singleton, List.length_replicate,
      add_assoc] using hlen
  have pos₁ := List.length_pos_iff.mpr hp.valid.left
  have pos₂ : 0 < l.length := by
    unfold l
    rw [List.length_append]
    exact Nat.add_pos_left (List.length_pos_iff.mpr hp.valid.right) _
  have hrgt : m.Includes (m.next m.gate) l p := includes_append.mpr ⟨_, hright, hwrap⟩
  obtain ⟨f, hf, pf⟩ := hp.left.paths hleft
  obtain ⟨g, hg, pg⟩ := (hp.right.append (hp.wrap.replicate n)).paths hrgt
  let cycle i := f (.inl i) ++ [e] ++ g (.inl i)
  have walk i : Segment (pairPatches r i) (before hr Z (.inl i)) (after hr Z (.inl i))
      p p (Nat.card m.Phase) (cycle i) := by
    have air : Segment (pairPatches r i) (G i) (G i) m.gate (m.next m.gate) 1 [e] :=
      Segment.singleton e (hp.atGate.inside i) ⟨Word.dyadic_nil, one_mul _⟩
    rw [← hl]
    exact ((hf (.inl i)).append air).append (hg (.inl i))
  have whole (i : r.thru) : Segment (patchesOf r.thru i) 1 (words hr.thru i) p p
      (2 * Nat.card m.Phase) (cycle (.inl i) ++ cycle (.inr i)) := by
    rw [two_mul]
    exact (walk (.inl i)).append (walk (.inr i))
  exact ⟨{
    W := p
    send_ne := ne_phase hm.toRegular pos₁ (by omega) (includes_end hleft)
    recv_ne := (ne_phase hm.toRegular pos₂ (by omega) (includes_end hrgt)).symm
    gate_ne := ne_phase hm.toRegular (n := 1) (by omega) (by omega) rfl
    thru i := cycle (.inl i) ++ cycle (.inr i)
    send i := f (.inr i)
    recv i := g (.inr i)
    thru_ok i := (whole i).realizes (by omega)
    send_ok i := (hf (.inr i)).realizes_rev (hw := (hr.send.valid _ i.property).dyadic) pos₁.ne'
    recv_ok i := (hg (.inr i)).realizes (hw := (hr.recv.valid _ i.property).dyadic) pos₂.ne'
    perm i j := interleave (interleave (pf i j) (.refl _)) (pg i j)
    length i := (whole i).len
  }⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Compiler

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sync

/-- Synchronized compilation into requests for reproduction. -/
public theorem spec : KickApprox → Spec := by
  intro approx d hd r hr B
  have := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨q, _, _, _, hp⟩ := Compiler.assemble approx hr B
  exact ⟨q, hp.valid, hp.radius, fun _ hm => hp.routes hm⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Sync
