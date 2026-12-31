module

public import OAI.NumberTheory.Langlands.FRep.Projector
public import OAI.NumberTheory.Langlands.FRep.FRepInductionDefs
import OAI.NumberTheory.Langlands.FRep.Brauer
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.InductionCharacter
import OAI.NumberTheory.Langlands.FRep.ScalarHom
import OAI.NumberTheory.Langlands.FRep.ScalarOp

/-!
# Operations on models; finite group splitting via Brauer
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands

variable {k L : Type} [Field k] [Field L] {G : Type*} [Group G]

namespace Descends

variable {X Y : FRep L G} {σ : k →+* L}

theorem zero : (0 : FRep L G).Descends σ :=
  ⟨0, map_zero_iso _⟩

theorem prod (h : X.Descends σ) (g : Y.Descends σ) : (X.prod Y).Descends σ := by
  obtain ⟨_, e⟩ := h; obtain ⟨_, f⟩ := g
  exact ⟨_, (map_prod_iso ..).trans (e.prod f)⟩

theorem tensor (h : X.Descends σ) (g : Y.Descends σ) : (X.tensor Y).Descends σ := by
  obtain ⟨_, e⟩ := h; obtain ⟨_, f⟩ := g
  exact ⟨_, (map_tensor_iso ..).trans (e.tensor f)⟩

variable {H : Type*} [Group H]

theorem comp (h : X.Descends σ) (f : H →* G) : (X.comp f).Descends σ := by
  obtain ⟨A, e⟩ := h
  exact ⟨A.comp f, by rw [map_comp]; exact e.comp _⟩

theorem of_surj {f : H →* G} (hf : Function.Surjective f)
    (h : (X.comp f).Descends σ) : X.Descends σ := by
  obtain ⟨A, ⟨e⟩⟩ := h
  have eq (x y) (he : f x = f y) : A.ρ x = A.ρ y := by
    refine LinearMap.ext fun v => A.injective_toMap σ (e.injective ?_)
    change e _ = e _
    rw [← ρ_toMap, ← ρ_toMap, e.comm, e.comm]
    exact congrArg (fun a => X.ρ a _) he
  have aux := hf; choose s hs using aux
  let B := FRep.of (k := k) {
    toFun x := A.ρ (s x)
    map_one' := by rw [eq _ 1 (by simp [hs]), map_one]
    map_mul' x y := by rw [← map_mul]; exact eq _ _ (by simp [hs]) }
  have eb : B.comp f = A := by
    suffices (B.comp f).ρ = A.ρ from congrArg FRep.of this
    exact MonoidHom.ext fun x => eq _ _ (hs _)
  refine ⟨B, (iso_comp_iff _ _ hf).mp ?_⟩
  rw [← map_comp, eb]; exact ⟨e⟩

variable [CharZero L]

theorem ind {f : G →* H} [f.range.FiniteIndex] (h : X.Descends σ)
    (hf : Function.Injective f)
    (s : (X.ind f).Simple ∨ Finite H) : (X.ind f).Descends σ := by
  classical
  obtain ⟨A, e⟩ := h
  refine ⟨A.ind f, Iso.symm ?_⟩
  have hc : (X.ind f).char = ((A.ind f).map σ).char := by
    let := Fintype.ofFinite (H ⧸ f.range)
    funext g
    rw [char_map, X.char_ind hf default, A.char_ind hf default, map_sum, ← e.char]
    simp [apply_ite σ]
  rcases s with s | _
  · exact s.iso_iff_char_eq.mpr hc
  · exact ((semisimple_of_finite _).iso_iff_char_eq (semisimple_of_finite _)).mpr hc

variable [Finite G] [Infinite k]

private theorem cancellation (h : Y.Descends σ) (g : (Y.prod X).Descends σ) :
    X.Descends σ := by
  obtain ⟨A, e⟩ := h
  obtain ⟨B, d⟩ := g
  have emb : A.Embeds B :=
    (embeds_map_iff _ _ σ).mp
      (e.embeds.trans ((ses_prod ..).embeds.trans d.symm.embeds))
  obtain ⟨C, s⟩ := emb.exists_ses
  refine ⟨C, ((semisimple_of_finite _).iso_iff_char_eq (semisimple_of_finite _)).mpr ?_⟩
  funext a
  have := congrFun d.char a
  rwa [char_prod, Pi.add_apply, ← e.char, char_map, s.char, Pi.add_apply, map_add,
    ← char_map, ← char_map, add_right_inj] at this

/-- Finite group splitting, companions-finite. We use exponent instead
of group order for the roots-of-unity hypothesis (line characters on
subgroups take values downstairs). -/
theorem finite [IsAlgClosed L] (n : ℕ) (exp : ∀ g : G, g ^ n = 1)
    (roots : ∀ z : L, z ^ n = 1 → z ∈ Set.range σ) (X : FRep L G) :
    X.Descends σ := by
  let P (a : Class L G) := ∀ A : FRep L G, A.cl = a → A.Descends σ
  have iff (A : FRep L G) : P A.cl ↔ A.Descends σ :=
    ⟨fun h => h A rfl, fun h _ e => h.iso (cl_eq_iff.mp e.symm)⟩
  refine (iff X).mp (Class.brauer_induction P ((iff 0).mpr zero) ?_ ?_ _)
  · intro x y
    rw [add_comm]
    cases x; cases y
    simp only [← cl_prod, iff]
    exact fun h => ⟨cancellation h, h.prod⟩
  intro H _ χ
  refine (iff _).mpr (Descends.ind ?_ H.subtype_injective (.inr inferInstance))
  have h (g) : χ g ∈ Set.range σ := by
    apply roots
    rw [← map_pow, show g ^ n = 1 from Subtype.ext (exp g), map_one]
  choose f hf using h
  let ψ : H →* k := {
    toFun := f
    map_one' := σ.injective (by simp [hf])
    map_mul' x y := σ.injective (by simp [hf]) }
  have hz : (σ : k →* L).comp ψ = χ := MonoidHom.ext hf
  exact ⟨_, hz ▸ map_line_iso σ ψ⟩

end Descends

end OAI.NumberTheory.Langlands.FRep
