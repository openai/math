module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Deposit

@[expose] public section
noncomputable section

/-!
# Deposit localization

Can trim pieces (`Trim`) without changing form values if trimming
only changes them away from the demand window (slot difference has no modes there).
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

variable {R : Type} [CommRing R] [Spectra R]
variable {k : Knob} {I : Band} {α ι : Type} [Fintype ι]
variable {x : α → R} {f : ι → Frac} {out}

lemma tri_eq {R : Type} [AddCommGroup R] (F : Tri R) (a b : Triple R)
    (h : ∀ (c : Triple R), (∀ i, c i = a i ∨ c i = b i) →
      ∀ i, F (Function.update c i (a i - b i)) = 0) :
    F a = F b := by
  let mix (s : Finset Slot) : Triple R := fun i => if i ∈ s then a i else b i
  have step (s : Finset Slot) : F (mix s) = F b := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | insert i s hi ih =>
      have p := h (mix s) (by intro j; unfold mix; split <;> simp) i
      have new : Function.update (mix s) i (a i) = mix (insert i s) := by
        funext j
        by_cases e : j = i <;> simp [mix,e]
      have old : Function.update (mix s) i (b i) = mix s := by
        rw [show b i = mix s i by simp [mix,hi], Function.update_eq_self]
      rw [F.map_update_sub,new,old,ih] at p
      exact sub_eq_zero.mp p
  simpa [mix] using step Finset.univ

variable [Spectral R]

lemma Law.form_eq (L : Law k I x f out) (d) (q : Triple α) (a b : Triple R)
    (ha : ∀ i, Trim (a i) (L.part d i (q i)))
    (hb : ∀ i, Trim (b i) (L.part d i (q i)))
    (diff : ∀ i z, Live ∅ (a i - b i) z → ¬ NearFrac k.h I (f d i) z.r) :
    L.form d a = L.form d b := by
  refine tri_eq _ _ _ ?_
  intro c hc i
  by_contra nz
  have cut (j) : Trim (Function.update c i (a i - b i) j) (L.part d j (q j)) := by
    by_cases e : j = i
    · rw [e, Function.update_self]; exact (ha i).sub (hb i)
    rw [Function.update_of_ne e]
    rcases hc j with u|v
    · rw [u]; exact ha j
    · rw [v]; exact hb j
  obtain ⟨z,hz,n⟩ := (L.fires _ _ _ cut nz).2 i
  rw [Function.update_self] at hz
  exact diff i z hz n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
