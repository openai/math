module

public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceOccurs
public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.SpaceCuts
import OAI.NumberTheory.Langlands.BlochKato.Price.PullComp
import OAI.NumberTheory.Langlands.BlochKato.Price.PullRename

/-!
# Occurring profiles and bijective renaming
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Profile

lemma cut_pull_cut {k I J : Type} [Field k] (φ : Profile k I)
    {s : Set I} {t : Set J} {f : J → I} (h : Set.MapsTo f t s) :
    ((φ.cut s).pull f).cut t = (φ.pull f).cut t := by
  rw [cut_pull, cut_cut_of _ (show t ⊆ f ⁻¹' s from h)]

variable {k I J L : Type} [NormedField k] [IsUltrametricDist k]
    {s : Set I} {t : Set J} {u : Set L} {φ : Profile k I}

theorem Realized.occurs (h : φ.Realized s) : φ.Occurs s := by
  obtain ⟨C, rfl⟩ := h
  exact C.occurs

theorem Occurs.cut (h : φ.Occurs s) : φ.cut s = φ := by
  obtain ⟨-, -, -, -, -, rfl⟩ := h
  exact cut_cut_of _ (Set.Subset.refl _)

theorem Occurs.comp (h : φ.Occurs s) (f : J → I) (g : L → J) :
    (φ.pull f).pull g = φ.pull (f ∘ g) := by
  obtain ⟨_, _, C, _, _, rfl⟩ := h
  rw [cut_pull, cut_pull, cut_pull, C.pull_comp, C.pull_comp, C.pull_comp]
  rfl

theorem Occurs.restrict (h : φ.Occurs s) {f : J → I} (hf : Set.MapsTo f t s) :
    ((φ.pull f).cut t).Occurs t := by
  obtain ⟨_, _, C, g, hg, rfl⟩ := h
  exact ⟨_, _, C, _, hg.comp hf, by rw [cut_pull_cut _ hf, C.pull_comp]⟩

private lemma Occurs.inv (h : φ.Occurs s) {f : J → I} {g : I → J}
    (hg : Set.MapsTo g s t) (eq : Set.EqOn (f ∘ g) id s) :
    (((φ.pull f).cut t).pull g).cut s = φ := by
  rw [cut_pull_cut _ hg, h.comp, pull_congr _ eq, pull_id, h.cut]

theorem Phase.rename (h : φ.Phase s) {f : J → I} (hf : Set.BijOn f t s)
    (ne : t.Nonempty) :
    ((φ.pull f).cut t).Phase t := by
  let : Nonempty J := ⟨ne.choose⟩
  let g := Function.invFunOn f t
  have inv : Set.InvOn g f t s := hf.invOn_invFunOn
  have hg : Set.BijOn g s t := hf.symm inv.symm
  refine ⟨h.realized.rename hf, ?_⟩
  intro ψ r le
  have e : φ = (ψ.pull g).cut s := by
    apply h.eq (r.rename hg)
    rw [← h.realized.occurs.inv hg.mapsTo (show Set.EqOn (f ∘ g) id s from inv.2)]
    exact cut_mono (pull_mono le _) _
  rw [e, r.occurs.inv (f := g) hf.mapsTo inv.1]

end Profile

end OAI.NumberTheory.Langlands.BlochKato.Price
