module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Slatted.Slats
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Dye
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Sat

/-!
# Slatted criteria

Elementary unary CRT at three levels of a fabric: input bar sections
`X` high, cochains `w` everywhere, and sections `W` high. Used for
mask interpolation and detection.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {R P S B M : Type} [Ring R]
  [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S]

theorem Fabric.Covered.slatted {F : Fabric R (Twist P S)}
    [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
    (h : F.Covered) (i : ℕ) :
    Slatted (fun d => (F.w d).space) (fun _ => True) (mark i) where
  rises _ _ := trivial
  mono _ ha := F.mono (le_add_of_nonneg_right (mark_nonneg.mpr ha))
  meet _ e := ((h i e).inf _).le
  split {d a b} _ e := by
    have eq := ((h i e).sup (d + mark i a + mark i b)).symm
    rw [add_sub_cancel_right, add_right_comm d (mark i a) (mark i b),
      add_sub_cancel_right] at eq
    rw [add_right_comm, sup_comm]
    exact eq.le

variable [AddCommGroup M] [Module R M]

lemma Slatted.transport {D N : Type} [AddCommGroup D] [AddCommGroup N] [Module R N]
    {G : D → Prop} {x : P →+ D}
    {X : D → Submodule R M} {Y : D → Submodule R N}
    (h : Slatted X G x) (f : M →ₗ[R] N) (inj : Function.Injective f)
    (eq : ∀ d, G d → Y d = (X d).map f) :
    Slatted Y G x where
  rises := h.rises
  mono hd ha := by
    rw [eq _ hd, eq _ (h.rises hd ha)]
    exact Submodule.map_mono (h.mono hd ha)
  meet hd e := by
    rw [eq _ (h.rises hd (e.ge.trans inf_le_left)),
      eq _ (h.rises hd (e.ge.trans inf_le_right)), eq _ hd]
    rintro z ⟨⟨u, hu, rfl⟩, v, hv, vu⟩
    obtain rfl := inj vu
    exact ⟨_, h.meet hd e ⟨hu, hv⟩, rfl⟩
  split hd e := by
    have ga := h.rises hd (e.ge.trans inf_le_left)
    have hb := e.ge.trans inf_le_right
    rw [eq _ ga, eq _ (h.rises hd hb), eq _ (h.rises ga hb), ← Submodule.map_sup]
    exact Submodule.map_mono (h.split hd e)

namespace Bar

open DC Lens

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {t : Bar P S B} {X : Twist P S → Submodule R M}

theorem Source.slatted (h : t.Source X) (i : ℕ) :
    Slatted X t.High (mark i) where
  rises hd ha := hd.mark h.ok ha
  mono hd ha := h.mono hd (hd.mark h.ok ha) (le_add_of_nonneg_right (mark_nonneg.mpr ha))
  meet hd e := h.unary i (e.ge.trans inf_le_left) (e.ge.trans inf_le_right) e _ hd
  split hd e := h.crt i (e.ge.trans inf_le_left) (e.ge.trans inf_le_right) e _ hd

variable {s : Score (Twist P S)} {F : Fabric R (Twist P S)}
  {f : T R M ⟶d F.A}

theorem Dye.slatted_W (g : t.Dye X F s f) (h : t.Source X) (i : ℕ) :
    Slatted F.W t.High (mark i) := by
  apply (h.slatted i).transport (f.f.comp (eta R M)) (g.inj.comp (eta_inj ..))
  intro d hd
  rw [(g.reveals h.toSeed).W, h.sat_eq hd]

theorem Dye.blank_W (g : t.Dye X F s f) (h : t.Source X) (i : ℕ)
    {d} (hd : t.High d) (hz : t.bed.w d i = 0) : F.W d = ⊥ := by
  rw [(g.reveals h.toSeed).W, h.sat_eq hd, h.zero i d hd hz, Submodule.map_bot]

end Bar

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
