module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Frame
public import OAI.NumberTheory.Langlands.BlochKato.GCC.KLV
import OAI.NumberTheory.Langlands.BlochKato.GCC.Roof.Extend

/-!
# Vertical matching

Construct a frame identifying the kernels, using KLV.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [T2Space Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
  {G P : Roof Γ}

private lemma extend_ker [IsLie G.ker] (X : URep G.ker) :
    ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧
      ∃ Y : URep (G.tab U), ∀ h, X.char h = Y.char (kernelIn G U h) := by
  obtain ⟨R⟩ := G.retraction
  exact ⟨R.U, R.isOpen, pull X ⟨R.f, R.cont⟩, fun h => by
    rw [pull_char]
    exact (congrArg X.char (R.ret h _ rfl)).symm⟩

lemma framing [KLV] [IsLie G.ker] [IsLie P.ker] [ConnectedSpace G.ker]
    [ConnectedSpace P.ker] (r : G → P → Prop) (h : Paired G P r) :
    ∃ D : Frame G P, D.r = r := by
  let := IsLie.isCompactLie G.ker
  let := IsLie.isCompactLie P.ker
  let rel (x : G.ker) (y : P.ker) := r x y
  have hl x : ∃ y, rel x y := by
    obtain ⟨y, k⟩ := h.left x
    exact ⟨⟨y, (h.π_eq k).symm.trans x.property⟩, k⟩
  have hr y : ∃ x, rel x y := by
    obtain ⟨x, k⟩ := h.right y
    exact ⟨⟨x, (h.π_eq k).trans y.property⟩, k⟩
  have lr (X : URep G.ker) : ∃ Y : URep P.ker, ∀ x y, rel x y → X.char x = Y.char y := by
    obtain ⟨U, hu, X', e⟩ := extend_ker X
    obtain ⟨Y, m⟩ := h.transportLR hu X'
    refine ⟨pull Y (kernelIn P U), fun x y hxy => ?_⟩
    rw [pull_char, e]
    exact m x y hxy _ _
  have rl (Y : URep P.ker) : ∃ X : URep G.ker, ∀ x y, rel x y → X.char x = Y.char y := by
    obtain ⟨U, hu, Y', e⟩ := extend_ker Y
    obtain ⟨X, m⟩ := h.transportRL hu Y'
    refine ⟨pull X (kernelIn G U), fun x y hxy => ?_⟩
    rw [pull_char, e]
    exact m x y hxy _ _
  obtain ⟨e, he⟩ := KLV.intro_klv rel hl hr (fun _ _ k => h.pow k) lr rl
  refine ⟨⟨r, h, e, he, ?_⟩, rfl⟩
  intro g
  obtain ⟨p, hp⟩ := P.surjective (G.π g)
  let t := (ad p).symm.trans (e.symm.trans ((ad g).trans e))
  have t_eq x : t (ad p (e x)) = e (ad g x) := by simp [t]
  have classof (v : P.ker) : IsConj v (t v) := by
    obtain ⟨v, rfl⟩ := (ad p).surjective v
    obtain ⟨x, rfl⟩ := e.surjective v
    rw [t_eq]
    obtain ⟨y, k⟩ := hl x
    exact ((ad p).toMonoidHom.map_isConj (he x y k)).trans
      (he _ (ad p y) (h.conj k hp.symm)).symm
  obtain ⟨z, hz⟩ := KLV.inner t classof
  refine ⟨(z : P)*p, ?_, fun x => ?_⟩
  · rw [map_mul, show P.π z = 1 from z.property, one_mul, hp]
  · rw [ad_mul, ad_ker, ← hz, t_eq]

end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
