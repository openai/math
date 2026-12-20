module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Market

/-!
# Broadcast by positive edges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

/-- Gate the sign by the test. -/
def keep (p : Prop) (s : SignType) : SignType := if p then s else 0

namespace Market

variable {M : Market} {d : ℕ}

/-- Local equality relation on supply. -/
def Sees (M : Market) (s : M.S) {q : M.A → ℕ} (y y' : Stock q) : Prop :=
  ∀ a, M.At s a → y a = y' a

/-- Combining local signals: if claims of a common value agree
across positive edges, all locations agree. -/
lemma common {X} (f : M.S → X)
    (h : ∀ a, M.Live a → f (M.edge a false) = f (M.edge a true))
    (s t : M.S) : f s = f t :=
  M.connected (fun t => f s = f t) (fun a ha => by rw [h a ha]) s t rfl

/-- Write onto each live edge; non-live edges have 0 bits here. -/
def tell (M : Market) (x : Bits d) : Stock (M.publicLen d) :=
  fun a i => x ⟨i.val, i.isLt.trans_le (by simp [publicLen]; split <;> omega)⟩

/-- Locally decode a public string. -/
def hear (s : M.S) (y : Stock (M.publicLen d)) : Bits d :=
  fun i => y (M.via s) ⟨i.val, by simp [publicLen, M.via_live s]⟩

/-- Local test. Global acceptance iff the broadcast is consistent. -/
def audible (s : M.S) (y : Stock (M.publicLen d)) : Prop :=
  M.Sees s (M.tell (hear s y)) y

lemma hear_tell (s : M.S) (x : Bits d) : hear s (M.tell x) = x := rfl

lemma audible_tell (s : M.S) (x : Bits d) : audible s (M.tell x) := fun _ _ => rfl

variable {s : M.S} {y y' : Stock (M.publicLen d)}

lemma Sees.hear_eq (h : M.Sees s y y') : hear s y = hear s y' :=
  funext fun _ => congrFun (h _ (M.via_at s)) _

lemma Sees.audible_eq (h : M.Sees s y y') : audible s y = audible s y' := by
  unfold audible
  rw [h.hear_eq]
  unfold Sees
  exact propext (forall_congr' fun a => forall_congr' fun ha => by rw [h a ha])

lemma tell_injective : Function.Injective (M.tell (d := d)) :=
  Function.LeftInverse.injective (hear_tell M.root)

lemma of_audible (h : ∀ s, audible s y) : ∃ x, M.tell x = y := by
  have c := common (fun s => hear s y) (by
    intro a ha
    have e := (h (M.edge a false) a ⟨_, rfl⟩).trans
      (h (M.edge a true) a ⟨_, rfl⟩).symm
    exact funext fun i => congrFun e ⟨i.val, by rw [publicLen, ite_eq_left ha]; exact i.isLt⟩)
  exact ⟨hear M.root y, funext fun a => by
    rw [c M.root (M.edge a false)]; exact h _ _ ⟨_, rfl⟩⟩

lemma sum_broadcast (F : M.S → Bits d → SignType) :
    (∑ y : Stock (M.publicLen d), ∏ s, (keep (audible s y) (F s (hear s y)) : ℚ)) =
      ∑ x, ∏ s, (F s x : ℚ) := by
  symm
  refine Fintype.sum_of_injective M.tell tell_injective _ _ ?_ ?_
  · intro y hy
    obtain ⟨s, hs⟩ := not_forall.mp (mt of_audible hy)
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [keep, hs])
  · simp [keep, audible_tell, hear_tell]

/-- Place the given sign at root and 1 elsewhere. -/
def here (M : Market) (x : SignType) (s : M.S) := if s = M.root then x else 1

lemma prod_here (M : Market) (x : SignType) : ∏ s, M.here x s = x := by simp [here]

lemma here_cast (M : Market) (x : SignType) :
    ∏ s, (M.here x s : ℚ) = x := by rw [← cast_sign_prod, prod_here]

end Market

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
