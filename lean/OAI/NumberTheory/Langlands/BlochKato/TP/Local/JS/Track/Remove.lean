module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Linear

/-!
# Repetition for loop ranks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio LinearMap

variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric E.R D} {e : ℝ →+o D} {K : Set D} {d : D}
  {p : ℕ} [Fact p.Prime] {l : Lit p F e} {ι : Type}

/-- To compare rank of joint masked reading with rank of the mask:
suffices to do so uniformly for all contact windows on the track,
up to a real-valued error depending only on the far endpoint. -/
theorem Track.remove (tr : Track F e K d) (speed : l.Speed)
    {r : ι → Loop F e K} (hr : ∀ i, Refrain l (r i))
    {m : Loop F e K} (hm : Refrain l m) (hid : Loop.Idem m)
    {A B : ℝ} (ha : 0 ≤ A) (err : D → ℝ)
    (upper : ∀ (z : D) {t} (ht : 0 ≤ t), E.length (SectionOf F e K z t) ≠ ⊤ →
      A * E.rk (pi (fun i => r i z ht) ∘ₗ m z ht) ≤ B * E.rk (m z ht) + err (z-e t))
    {t} (ht : 0 ≤ t) :
    A * E.rk (pi (fun i => r i d ht) ∘ₗ m d ht) ≤ B * E.rk (m d ht) := by
  let good (z : D) (t : ℝ) (ht : 0 ≤ t) : Prop :=
    A * E.rk (pi (fun i => r i z ht) ∘ₗ m z ht) ≤ B * E.rk (m z ht)
  change good d t ht
  suffices good (d-e 0) _ (sub_nonneg.mpr ht) by simpa
  refine Tape.remove (fun i => ((hr i).mul hm).signal tr speed) (hm.signal tr speed)
    (fun _ => hid _ _) (B:=B) ha ht ⟨err (d-e t),fun u k => ?_⟩
  rw [Track.top_eq (a:=u) (b:=t)]
  exact upper _ _ (tr.finite u (sub_nonneg.mpr (k.trans ht)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
