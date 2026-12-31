module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Paired
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.PeterWeyl

/-! Pair quotients. -/

set_option autoImplicit false
open Topology TopologicalSpace Filter

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

variable {G P : Roof Γ} {r : G → P → Prop}

namespace Panel

variable (w : Panel G) (u : Panel P)

private lemma mem (x : G) (U : Subgroup Γ) :
    w.f x ∈ w.K.tab U ↔ x ∈ G.tab U := by rw [w.K.mem_tab, w.π_f, G.mem_tab]

private def tab (U : Subgroup Γ) : G.tab U →* w.K.tab U :=
  (w.f.comp (G.tab U).subtype).codRestrict _ fun x => (w.mem _ _).mpr x.2

private lemma continuous_tab (U : Subgroup Γ) : Continuous (w.tab U) :=
  (w.continuous.comp continuous_subtype_val).subtype_mk _

private lemma surjective_tab (U : Subgroup Γ) : Function.Surjective (w.tab U) := by
  rintro ⟨x, hx⟩
  obtain ⟨g, rfl⟩ := w.surjective x
  exact ⟨⟨g, (w.mem _ _).mp hx⟩, rfl⟩

/-- Relation induced downstairs. -/
@[expose] public def image (r : G → P → Prop) (x : w.K) (y : u.K) : Prop :=
  ∃ g p, r g p ∧ w.f g = x ∧ u.f p = y

@[expose] public def Kernel (r : G → P → Prop) : Prop :=
  ∀ g p, r g p → (w.f g = 1 ↔ u.f p = 1)

variable {w u} (h : Paired G P r) (k : w.Kernel u r)

include h k

private lemma image_match {U : Subgroup Γ} (hu : IsOpen (U : Set Γ))
    (X : URep (w.K.tab U)) : ∃ Y, Matches (w.image u r) X Y := by
  obtain ⟨x, hx⟩ := pull X _ (w.continuous_tab U)
  obtain ⟨y, hy⟩ := h.transportLR hu x
  have le : (u.tab U).ker ≤ y.ρ.ker := by
    intro p e
    obtain ⟨g, hr⟩ := h.right p
    let a : G.tab U := ⟨g, (h.mem_iff hr).mpr p.2⟩
    have eq : w.tab U a = 1 :=
      Subtype.ext ((k _ _ hr).mpr (congrArg Subtype.val (show u.tab U p = 1 from e)))
    have : x.ρ a = 1 := by rw [← char_eq, hx, hx, eq, map_one]
    exact (hy.ker h (g := a) (p := p) hr).mp this
  have := P.compact_tab hu
  obtain ⟨Y, hY⟩ := descend y (u.continuous_tab U) (u.surjective_tab U) le
  refine ⟨Y, ?_⟩
  rintro _ _ ⟨g, p, e, rfl, rfl⟩ hg hp
  let a : G.tab U := ⟨g, (w.mem _ _).mp hg⟩
  let b : P.tab U := ⟨p, (u.mem _ _).mp hp⟩
  change X.char (w.tab U a) = Y.char (u.tab U b)
  rw [← hx, hY]
  exact hy _ _ e _ _

public lemma paired : Paired w.K u.K (w.image u r) where
  left x := by
    obtain ⟨g, rfl⟩ := w.surjective x
    obtain ⟨p, e⟩ := h.left g
    exact ⟨_, _, _, e, rfl, rfl⟩
  right y := by
    obtain ⟨p, rfl⟩ := u.surjective y
    obtain ⟨g, e⟩ := h.right p
    exact ⟨_, _, _, e, rfl, rfl⟩
  π_eq := by
    rintro _ _ ⟨g, p, e, rfl, rfl⟩
    rw [w.π_f, u.π_f, h.π_eq e]
  pow := by
    rintro _ _ ⟨g, p, e, rfl, rfl⟩ n
    exact ⟨_, _, h.pow e _, map_pow .., map_pow ..⟩
  conj := by
    rintro _ _ ⟨g, p, e, rfl, rfl⟩ x y a
    obtain ⟨z, rfl⟩ := w.surjective x
    obtain ⟨t, rfl⟩ := u.surjective y
    rw [w.π_f, u.π_f] at a
    exact ⟨_, _, h.conj e a, by simp, by simp⟩
  transportLR _ hu := image_match h k hu
  transportRL _ hu Y := by
    have k' : u.Kernel w (flip r) := fun _ _ e => (k _ _ e).symm
    obtain ⟨X, hx⟩ := image_match h.symm k' hu Y
    refine ⟨X, ?_⟩
    rintro x y ⟨g, p, e, a, b⟩
    exact hx.symm x y ⟨p, g, e, b, a⟩

end Panel

namespace Panel

/-- Peter–Weyl, kernel form. -/
public lemma small {D : Set G} (hd : D ∈ 𝓝 (1 : G)) :
    ∃ X : URep G, (X.ρ.ker : Set G) ⊆ D := by
  obtain ⟨X, hx⟩ := urep_separate isOpen_interior.isClosed_compl
    (not_not.mpr (mem_interior_iff_mem_nhds.mpr hd))
  exact ⟨X, fun x e => interior_subset (by
    by_contra hc; exact hx _ hc ((map_one X.ρ).trans e.symm))⟩

private lemma detect (G : Roof Γ) [IsLie G.ker] :
    ∃ X : URep G, ∀ g, G.π g = 1 → X.ρ g = 1 → g = 1 := by
  obtain ⟨A, ha, nss⟩ := IsLie.nss (G := G.ker)
  rw [nhds_subtype_eq_comap] at ha
  obtain ⟨D, hd, hs⟩ := ha
  obtain ⟨X, hx⟩ := small (G := G) hd
  refine ⟨X, fun g hg e => ?_⟩
  have eq := nss (X.ρ.ker.comap G.ker.subtype) (fun _ e => hs (hx e))
  exact congrArg Subtype.val ((Subgroup.eq_bot_iff_forall _).mp eq ⟨g, hg⟩ e)

private lemma ker_detect (w : Panel G) [IsLie w.K.ker] :
    ∃ X : URep G, ∀ g, w.f g = 1 ↔ G.π g = 1 ∧ X.char g = X.char 1 := by
  obtain ⟨Z, hz⟩ := detect w.K
  obtain ⟨X, hx⟩ := pull Z _ w.continuous
  refine ⟨X, fun g => ?_⟩
  rw [hx, hx, map_one, char_eq, ← w.π_f]
  exact ⟨fun e => by rw [e, map_one, map_one]; exact ⟨rfl, rfl⟩,
    fun e => hz _ e.1 e.2⟩

variable [T1Space Γ]

private lemma rep_window (X : URep G) :
    ∃ w : Panel G, IsLie w.K.ker ∧
      ∀ g, w.f g = 1 ↔ G.π g = 1 ∧ X.char g = X.char 1 := by
  obtain ⟨w, hw⟩ := by_normal (G.ker ⊓ X.ρ.ker)
    ((isClosed_singleton.preimage G.continuous).inter (isClosed_singleton.preimage X.continuous_ρ))
    inf_le_left
  have ker (g : G) : w.f g = 1 ↔ G.π g = 1 ∧ X.char g = X.char 1 := by
    rw [char_eq, ← MonoidHom.mem_ker, hw]
    exact Iff.rfl
  refine ⟨w, ?_, ker⟩
  obtain ⟨Z, hz⟩ := descend X w.continuous w.surjective (by rw [hw]; exact inf_le_right)
  let f := Z.ρ.comp w.K.ker.subtype
  have cf : Continuous f := Z.continuous_ρ.comp continuous_subtype_val
  have fi : Function.Injective f := by
    rw [← f.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨x, hx⟩ e
    obtain ⟨g, rfl⟩ := w.surjective x
    apply Subtype.ext
    apply (ker _).mpr
    rw [← w.π_f, ← hz, ← hz, map_one, char_eq]
    exact ⟨hx, e⟩
  have := IsMatrixLie.of_embedding f (cf.isClosedEmbedding fi).isEmbedding
  infer_instance

/-- Given a Lie-kernel window on one side, one can build the matching
Lie-kernel window on the other side. -/
public theorem partner (w : Panel G) [IsLie w.K.ker] (h : Paired G P r) :
    ∃ u : Panel P, IsLie u.K.ker ∧ w.Kernel u r := by
  obtain ⟨X, hx⟩ := ker_detect w
  obtain ⟨Y, hy⟩ := h.matchAll X
  obtain ⟨u, lie, hu⟩ := rep_window Y
  exact ⟨u, lie, fun g p e => by rw [hx, hu, h.π_eq e, hy _ _ e, hy _ _ h.one]⟩

end Panel

end OAI.NumberTheory.Langlands.BlochKato.GCC
