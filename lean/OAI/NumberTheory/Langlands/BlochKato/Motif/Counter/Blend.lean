module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Ledger
public import OAI.NumberTheory.Langlands.BlochKato.Motif.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone

/-!
# Blending on one passive partition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space} {l : Lane G (Cut S)}

def mix (l : Lane G (Cut S)) (x : l.I → Cut S) : Cut S :=
  Finset.univ.sup fun i => x i ⊗ᵤ l.mark i

def Separate (l : Lane G (Cut S)) (x : Cut S) : Prop :=
  ∀ i, Apart (l.mark i) x

lemma Separate.sup {x y} (h : Separate l x) (g : Separate l y) : Separate l (x ⊔ y) :=
  fun i => (h i).supK (g i)

lemma mix_mono {x y} (h : ∀ i, x i ≤ y i) : mix l x ≤ mix l y :=
  Finset.sup_mono_fun fun i _ => Cut.tensor_mono (h i) le_rfl

private lemma marked (p : l.Partition) (i) : l.mark i ≤ Cut.unit := by
  rw [← p.cover]
  exact Finset.le_sup (Finset.mem_univ i)

lemma mix_le (p : l.Partition) {x z} (h : ∀ i, x i ≤ z) : mix l x ≤ z := by
  rw [← Cut.tensor_unit z]
  exact Finset.sup_le fun i _ => Cut.tensor_mono (h i) (marked p i)

private lemma bare (p : l.Partition) (i) : (l.mark i).Bare :=
  Cut.bare_unit.of_le (marked p i)

lemma mix_const (p : l.Partition) {x} (hx : Separate l x) :
    mix l (fun _ => x) = x := by
  classical
  have h (s : Finset l.I) :
      Apart x (s.sup l.mark) ∧
      x ⊗ᵤ s.sup l.mark = s.sup (fun i => x ⊗ᵤ l.mark i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x.supported.botK, Cut.tensor_bot _⟩
    | @insert i s _ ih =>
      have b := Cut.bare_unit.of_le (Finset.sup_le (s := s) (fun i _ => marked p i))
      rw [Finset.sup_insert, Finset.sup_insert,
        Cut.tensor_sup (bare p i) b (hx i).symm ih.1, ih.2]
      exact ⟨(hx i).symm.supK ih.1, rfl⟩
  rw [mix, ← (h _).2, p.cover, Cut.tensor_unit]

lemma le_mix (p : l.Partition) {x z} (hz : Separate l z)
    (h : ∀ i, z ≤ x i) : z ≤ mix l x :=
  (mix_const p hz).ge.trans (mix_mono h)

lemma mix_sup (p : l.Partition) {x y}
    (hx : ∀ i, Separate l (x i)) (hy : ∀ i, Separate l (y i)) :
    mix l (fun i => x i ⊔ y i) = mix l x ⊔ mix l y := by
  unfold mix
  rw [← Finset.sup_sup]
  exact Finset.sup_congr rfl fun i _ =>
    Cut.sup_tensor (bare p i) (hx i i) (hy i i)

lemma mix_rank (p : l.Partition) {x}
    (hx : ∀ i, Separate l (x i)) :
    (mix l x).rk = ∑ i, l.weight i * (x i).rk := by
  classical
  let y := Finset.univ.sup x
  have sy (s : Finset l.I) : Separate l (s.sup x) := by
    induction s using Finset.induction_on with
    | empty => exact fun i => (l.mark i).supported.botK
    | @insert i s _ ih => rw [Finset.sup_insert]; exact (hx i).sup ih
  have r (z : l.I → Cut S) (hz : ∀ i, Separate l (z i)) :
      ∑ i, (z i ⊗ᵤ l.mark i).rk = ∑ i, l.weight i * (z i).rk := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Cut.rk_tensor (bare p i) (hz i i), p.size, mul_comm]
  rw [← r x hx]
  apply full_rank (C := fun i => y ⊗ᵤ l.mark i)
    (fun i => Cut.tensor_mono (Finset.le_sup (Finset.mem_univ i)) le_rfl)
  rw [r _ (fun _ => sy _), ← Finset.sum_mul, p.total, one_mul]
  exact congrArg Cut.rk (mix_const p (sy _))

lemma mix_size (p : l.Partition) (I : Ivl S) {x}
    (hx : ∀ i, Separate l (x i)) :
    I.size (mix l x) = ∑ i, l.weight i * I.size (x i) := by
  simp_rw [I.size_def, mix_rank p hx, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, p.total, one_mul]

lemma mix_inf_size (p : l.Partition) (I : Ivl S) {x z}
    (hx : ∀ i, Separate l (x i)) (hz : Separate l z) :
    I.size (mix l x ⊓ z) = ∑ i, l.weight i * I.size (x i ⊓ z) := by
  have eq (a) : I.size (a ⊓ z) = I.size a + I.size z - I.size (a ⊔ z) := by
    linarith [I.size_sup_add_size_inf a z]
  have addz : mix l (fun i => x i ⊔ z) = mix l x ⊔ z := by
    rw [mix_sup p hx (fun _ => hz), mix_const p hz]
  simp_rw [eq, mul_sub, mul_add]
  rw [← addz, mix_size p I hx, mix_size p I (fun i => (hx i).sup hz),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, p.total, one_mul]

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
