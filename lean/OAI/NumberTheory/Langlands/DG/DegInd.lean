module

public import OAI.NumberTheory.Langlands.DG.Pair

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Gr

def project (G : Gr) (n : ℤ) : G →ₗ[ℚ] G :=
  lift (fun m => if n = m then (G.piece m).subtype else 0)

variable {G : Gr}

theorem project_eq {n} {x : G} (hx : Deg n x) : G.project n x = x := by
  rw [project,lift_apply _ hx,ite_eq_left rfl]
  rfl

theorem project_zero {n m} {x : G} (hx : Deg m x) (h : n ≠ m) : G.project n x = 0 := by
  rw [project,lift_apply _ hx,ite_eq_right h]
  rfl

theorem project_deg (n) (x : G) : Deg n (G.project n x) := by
  induction x using Gr.induction with
  | add _ _ a b => rw [map_add]; exact a.add b
  | pure m x hx =>
    by_cases h : n = m
    · subst m
      rwa [project_eq hx]
    · rw [project_zero hx h]
      exact Deg.zero _ _

@[elab_as_elim] theorem duo_deg_indAux {ι : Type} {A B : ι → Gr}
    {motive : ℤ → duo A B → Prop}
    (zero : ∀ n, motive n 0)
    (add : ∀ n x y, motive n x → motive n y → motive n (x+y))
    (join : ∀ i p x, Deg p x → ∀ q y, Deg q y → motive (p+q) (joinDuo A B i x y))
    {n z} (hz : Deg n z) : motive n z := by
  rw [← project_eq hz]
  clear hz
  induction z using duo_induction with
  | zero => rw [map_zero]; exact zero _
  | add _ _ a b => rw [map_add]; exact add _ _ _ a b

  | join i p x hx q y hy =>
    by_cases h : n = p+q
    · subst n
      rw [project_eq (deg_joinDuo i hx hy)]
      exact join i _ _ hx _ _ hy
    · rw [project_zero (deg_joinDuo i hx hy) h]
      exact zero _

@[elab_as_elim] theorem duo_deg_induction {ι : Type} {A B : ι → Gr}
    {motive : ∀ n (z : duo A B), Deg n z → Prop}
    (zero : ∀ n, motive n 0 (Deg.zero _ _))
    (add : ∀ n x y hx hy, motive n x hx → motive n y hy → motive n (x+y) (hx.add hy))
    (join : ∀ i p x (hx : Deg p x) q y (hy : Deg q y),
      motive (p+q) (joinDuo A B i x y) (deg_joinDuo i hx hy))
    {n z} (hz : Deg n z) : motive n z hz := by
  have h := duo_deg_indAux (motive := fun n z => ∃ h, motive n z h)
    (fun n => ⟨_,zero n⟩)
    (by rintro n x y ⟨hx,a⟩ ⟨hy,b⟩; exact ⟨_,add n x y hx hy a b⟩)
    (fun i _ _ hx _ _ hy => ⟨_,join i _ _ hx _ _ hy⟩) hz
  exact h.choose_spec

end Gr

namespace Chain

variable {A B C : Ch}

/-- Descend a DG pairing. -/
def tensorLift (f : A →ₗ[ℚ] B →ₗ[ℚ] C)
    (g : ∀ i x, Deg i x → ∀ j y, Deg j y → Deg (i+j) (f x y))
    (d : ∀ i x, Deg i x → ∀ j y, Deg j y →
      C.d (f x y) = f (A.d x) y + sign i • f x (B.d y)) :
    Chain (A.tensor B) C where
  val := Gr.combine f
  deg := by
    have h : OfDeg 0 (Gr.combine f) := Gr.tensor_ofDeg (by
      intro _ _ hx _ _ hy
      rw [Gr.combine_pair,zero_add]
      exact g _ _ hx _ _ hy)
    intro n x hx
    simpa only [zero_add] using h hx
  d z := by
    induction z using Gr.tensor_induction with
    | add _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]
    | pair _ _ hx _ _ hy =>
      rw [Ch.d_pair _ _ hx,map_add,map_smul,Gr.combine_pair,Gr.combine_pair,Gr.combine_pair]
      exact d _ _ hx _ _ hy

theorem tensorLift_pair (f : A →ₗ[ℚ] B →ₗ[ℚ] C) (g d) (x y) :
    tensorLift f g d (Gr.pair x y) = f x y :=
  Gr.combine_pair f x y

end Chain
end OAI.NumberTheory.Langlands.DG
