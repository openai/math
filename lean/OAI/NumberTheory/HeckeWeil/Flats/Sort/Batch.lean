module
public import OAI.NumberTheory.HeckeWeil.Flats.Sort.Reorder

/-! Batched lookup via sorting and scans. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

variable {α β ι κ : Type} {n : ℕ}

/-- Forward-fill holes using the last available entry. -/
def fill (x : Fin n → Option α) : Fin n → Option α :=
  let scan := run n none (fun i p => if (x i).isSome then x i else p)
  fun i => scan i.succ

theorem fill_rule {x : Fin n → Option α} {a : α} {j i : Fin n}
    (le : j ≤ i) (anchor : x j = some a)
    (ok : ∀ k, j ≤ k → k ≤ i → (x k).isSome → x k = some a) :
    fill x i = some a := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    simp only [fill, run_succ]
    split
    · exact ok i le le_rfl ‹_›
    · rename_i hn
      have lt : j < i := le.lt_of_ne (by rintro rfl; simp [anchor] at hn)
      let p : Fin n := ⟨i.val - 1, by omega⟩
      have e : p.succ = i.castSucc := by ext; dsimp [p]; omega
      rw [← e]
      have pl : p < i := Fin.lt_def.mpr (by dsimp [p]; omega)
      exact ih p pl (Fin.le_def.mpr (by dsimp [p]; omega))
        (fun k jk kp => ok k jk (kp.trans pl.le))

@[wire_rule] theorem Gates.fill_wire [Bus α] [Finite (Pin α)] :
    Gates (fill (α := α) (n := n)) (65536 * (1 + width α) * n) := by
  unfold fill
  wire; oom

/-- Deliver at i from a priority-earlier equal key, assuming such data
exist and consistency among equal-key records. Don't-care elsewhere. -/
def deliver [LinearOrder α] (keys : Fin n → α) (data : Fin n → Option β) :=
  let filled := fill (reorder keys data)
  reorder (sortIdx keys) filled

theorem deliver_rule [LinearOrder α] {keys : Fin n → α} {x : Fin n → Option β}
    {a : β} {i j : Fin n}
    (le : j ≤ i) (same : keys j = keys i) (anchor : x j = some a)
    (ok : ∀ k, keys k = keys i → (x k).isSome → x k = some a) :
    deliver keys x i = some a := by
  let σ := Tuple.sort keys
  have mono : Monotone (keys ∘ σ) := Tuple.monotone_sort keys
  have early : σ.symm j ≤ σ.symm i := by
    by_contra! late
    have tie := (Tuple.eq_sort_iff.mp (show σ = Tuple.sort keys from rfl)).2 _ _ late
      (by simpa using same.symm)
    simp at tie
    exact tie.not_ge le
  unfold deliver reorder sortIdx
  rw [Tuple.sort_perm]
  apply fill_rule early
  · change x (σ (σ.symm j)) = _
    simpa
  · intro k lk rk
    have lo := mono lk
    have hi := mono rk
    simp only [Function.comp_apply, Equiv.apply_symm_apply, same] at lo hi
    exact ok _ (le_antisymm hi lo)

@[wire_rule] theorem Gates.deliver_wire [LinearOrder α]
    [Bus α] [Finite (Pin α)] [Bus β] [Finite (Pin β)] {k : ℕ}
    (cmp : Gates (fun p : α × α => p.1 ≤ p.2) k) :
    Gates (fun p : (Fin n → α) × (Fin n → Option β) => deliver p.1 p.2)
      (2 ^ (shield 32) * sortCost n (k + width α + width β)) := by
  unfold deliver
  wire [cmp]; oom

section Serial
variable [Bus α] [Finite (Pin α)]

/-- Pin serialization into a Fin key. Supplies sortable keys generically
without a custom comparator. -/
def serial (a : α) : Fin (2 ^ width α) :=
  let u : Bits (width α) := send a ∘ (Finite.equivFin (Pin α)).symm
  ⟨ofBits u, ofBits_lt u⟩

theorem serial_injective : Function.Injective (serial (α := α)) := by
  intro a b e
  have h := congrArg (fun v => bits (width α) v.val) e
  simp only [serial, bits_ofBits] at h
  exact Bus.inj ((Finite.equivFin _).symm.surjective.injective_comp_right h)

@[wire_rule] theorem Gates.serial_wire : Gates (serial (α := α)) 0 := by
  unfold serial Function.comp
  wire; oom

end Serial

@[wire_rule] theorem Gates.append_fin [Bus α] {m : ℕ} :
    Gates (fun p : (Fin m → α) × (Fin n → α) => Fin.append p.1 p.2) 0 := by
  apply Makes.free
  rintro _ ⟨⟨i, b⟩, rfl⟩
  induction i using Fin.addCases with
  | left i =>
    refine .inl ⟨Sum.inl ⟨i, b⟩, ?_⟩
    change (fun p => send (p.1 i) b) =
      fun p : (Fin m → α) × (Fin n → α) => send (Fin.append p.1 p.2 _) b
    simp
  | right i =>
    refine .inl ⟨Sum.inr ⟨i, b⟩, ?_⟩
    change (fun p => send (p.2 i) b) =
      fun p : (Fin m → α) × (Fin n → α) => send (Fin.append p.1 p.2 _) b
    simp

/-- Memory records first, then query records; sort by address and the
forward-fill reaches each query since its data record comes first on ties. -/
theorem deliver_batch [LinearOrder α] {m : ℕ} (mem : Fin m → ι)
    (covers : Function.Surjective mem)
    (key : ι → α) (inj : Function.Injective key)
    (data : ι → β) (query : Fin n → ι) (i : Fin n) :
    deliver (Fin.append (fun j => key (mem j)) (fun j => key (query j)))
      (Fin.append (fun j => some (data (mem j))) (fun _ => none))
      (i.natAdd m) = some (data (query i)) := by
  obtain ⟨j, h⟩ := covers (query i)
  apply deliver_rule (j := j.castAdd n)
  · rw [Fin.le_def]; simp; omega
  · simp [h]
  · simp [h]
  · intro k
    induction k using Fin.addCases with
    | left l =>
      intro e
      have : mem l = query i := inj (by simpa using e)
      simp [this]
    | right l => simp

/-- Written explicitly this way to trigger the efficient circuit bound;
using plain application repeatedly could pay for each lookup. -/
def batch (data : ι → α) (addr : κ → ι) : κ → α := data ∘ addr

variable [Bus ι] [Finite (Pin ι)] [Finite ι] [Finite κ] [Bus α] [Finite (Pin α)]

@[wire_rule] theorem Gates.batch_wire :
    Gates (fun p : (ι → α) × (κ → ι) => batch p.1 p.2)
      (2 ^ (shield 80) * sortCost (Nat.card ι + Nat.card κ) (width ι + width α)) := by
  suffices Gates (fun p : (ι → α) × (κ → ι) => fun i => some (p.1 (p.2 i)))
      (2 ^ (shield 80) * sortCost (Nat.card ι + Nat.card κ) (width ι + width α)) by
    apply Makes.restrict this
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨⟨i, some j⟩, rfl⟩
  let a := (Finite.equivFin ι).symm
  let b := (Finite.equivFin κ).symm
  refine Gates.congr (f := fun p : (ι → α) × (κ → ι) =>
    let results := deliver
      (Fin.append (fun j => serial (a j)) (fun j => serial (p.2 (b j))))
      (Fin.append (fun j => some (p.1 (a j))) (fun _ => none))
    fun i => results ((b.symm i).natAdd _)) ?_ ?_
  · wire; oom
  · intro p
    funext i
    simpa using deliver_batch a a.surjective serial serial_injective p.1
      (fun j => p.2 (b j)) (b.symm i)

end OAI.NumberTheory.HeckeWeil.Flats
