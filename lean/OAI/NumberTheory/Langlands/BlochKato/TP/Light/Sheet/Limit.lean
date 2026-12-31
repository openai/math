module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Tuple

/-!
# Light: limits of decompositions

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


namespace Sheet

open Studio.RR
variable {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {U V : Submodule E.R A} {F G : ℕ → Submodule E.R A}

variable [Clear E A] {s : Sheet E A} {I : Type}

lemma Good.rest {K : I → Submodule E.R A} (u : s.Good U) (p : ∀ i, s.Good (K i)) (i) :
    s.Good (Light.rest U K i) := by
  rw [Light.rest, iInf_subtype']
  exact u.and_all (fun j => p j.val)

lemma limit_epic {K : I → ℕ → Submodule E.R A}
    (f : Antitone F) (p : ∀ n, s.Good (F n))
    (k : ∀ i, Antitone (K i)) (q : ∀ i n, s.Good (K i n))
    (e : ∀ n, Epic (F n) (fun i => K i n)) :
    Epic (iInf F) (fun i => iInf (K i)) := by
  intro i
  let T n := rest (F n) (fun j => K j n) i
  have h : iInf T ≤ rest (iInf F) (fun j => iInf (K j)) i :=
    le_rest (iInf_mono (fun _ => rest_le i))
      (fun j t => iInf_mono (fun _ => rest_other t))
  refine le_trans ?_ (sup_le_sup le_rfl h)
  rw [cont (k i) (fun _ _ t => rest_mono (f t) (fun j => k j t) i)
    (q i) (fun n => (p n).rest (fun j => q j n) i)]
  exact iInf_mono fun n => e n i


lemma limit_sum [Finite I] {K : I → ℕ → Submodule E.R A}
    (u : s.Good U) (k : ∀ i, Antitone (K i)) (q : ∀ i n, s.Good (K i n)) :
    U ⊔ (⨆ i, iInf (K i)) = ⨅ n, (U ⊔ ⨆ i, K i n) := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ t : Finset I,
      (∀ n, s.Good (U ⊔ ⨆ i ∈ t, K i n)) ∧
      U ⊔ (⨆ i ∈ t, iInf (K i)) = ⨅ n, (U ⊔ ⨆ i ∈ t, K i n) by
    simpa using (this Finset.univ).2
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using u
  | @insert i t _ ih =>
    simp_rw [Finset.iSup_insert, sup_left_comm U]
    obtain ⟨b,h⟩ := ih
    rw [h]
    exact ⟨fun n => (q i n).sup (b n), cont (k i)
      (fun _ _ h => sup_le_sup le_rfl (iSup₂_mono (fun j _ => k j h))) (q i) b⟩

end Sheet
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
