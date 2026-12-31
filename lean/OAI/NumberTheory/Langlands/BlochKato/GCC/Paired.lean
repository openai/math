module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Panel.Window
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Preliminaries on pairings. -/

set_option autoImplicit false
open Topology TopologicalSpace Filter

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

public section

variable {G P : Roof Γ} {r : G → P → Prop}

lemma Matches.symm {U : Subgroup Γ} {X : URep (G.tab U)} {Y : URep (P.tab U)}
    (h : Matches r X Y) : Matches (flip r) Y X :=
  fun p g he hp hg => (h g p he hg hp).symm

namespace Paired

lemma symm (h : Paired G P r) : Paired P G (flip r) where
  left := h.right
  right := h.left
  π_eq _ _ hr := (h.π_eq hr).symm
  pow _ _ hr := h.pow hr
  conj _ _ hr _ _ e := h.conj hr e.symm
  transportLR _ hu y := by
    obtain ⟨x, hx⟩ := h.transportRL hu y
    exact ⟨x, hx.symm⟩
  transportRL _ hu x := by
    obtain ⟨y, hy⟩ := h.transportLR hu x
    exact ⟨y, hy.symm⟩

lemma one (h : Paired G P r) : r 1 1 := by
  obtain ⟨_, e⟩ := h.left 1
  simpa using h.pow e 0

lemma mem_iff (h : Paired G P r) {U : Subgroup Γ} {g p} (e : r g p) :
    g ∈ G.tab U ↔ p ∈ P.tab U := by rw [G.mem_tab, P.mem_tab, h.π_eq e]

end Paired

section
variable {A B : Type*} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]

open Matrix
open scoped ComplexOrder

lemma char_eq (X : URep A) (a : A) : X.char a = X.char 1 ↔ X.ρ a = 1 := by
  unfold URep.char
  rw [map_one]
  refine ⟨fun h => ?_, fun h => congrArg _ h⟩
  rw [← sub_eq_zero, ← trace_conjTranspose_mul_self_eq_zero_iff]
  rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, one_mul, mul_one,
    show (X.ρ a)ᴴ * X.ρ a = 1 from (X.unitary _).1]
  simp only [trace_sub, trace_conjTranspose, h, trace_one, star_natCast, sub_self]

lemma pull (X : URep B) (f : A →* B) (hf : Continuous f) :
    ∃ Y : URep A, ∀ a, Y.char a = X.char (f a) :=
  ⟨⟨X.dim, X.ρ.comp f, X.continuous_ρ.comp hf, fun _ => X.unitary _⟩, fun _ => rfl⟩

lemma descend [CompactSpace A] [T2Space B] (X : URep A) {f : A →* B}
    (hf : Continuous f) (surj : Function.Surjective f) (h : f.ker ≤ X.ρ.ker) :
    ∃ Y : URep B, ∀ a, Y.char (f a) = X.char a := by
  let U := unitary (Matrix (Fin X.dim) (Fin X.dim) ℂ)
  let φ := X.ρ.codRestrict U X.unitary
  have cont : Continuous φ := X.continuous_ρ.subtype_mk _
  obtain ⟨g, cg, eg⟩ := Panel.factor hf surj cont (fun _ ha => Subtype.ext (h ha))
  refine ⟨⟨X.dim, U.subtype.comp g, continuous_subtype_val.comp cg,
    fun a => (g a).2⟩, ?_⟩
  intro a
  change (g (f a)).val.trace = _
  rw [eg]
  rfl

end

lemma Matches.ker (h : Paired G P r) {U : Subgroup Γ}
    {X : URep (G.tab U)} {Y : URep (P.tab U)}
    (m : Matches r X Y) {g : G.tab U} {p : P.tab U} (e : r g p) :
    X.ρ g = 1 ↔ Y.ρ p = 1 := by
  have t : X.char 1 = Y.char 1 := m 1 1 h.one _ _
  have v : X.char g = Y.char p := m _ _ e _ _
  rw [← char_eq, ← char_eq, t, v]

lemma Paired.matchAll (h : Paired G P r) (X : URep G) :
    ∃ Y : URep P, ∀ g p, r g p → X.char g = Y.char p := by
  obtain ⟨x, hx⟩ := pull X (G.tab ⊤).subtype continuous_subtype_val
  obtain ⟨y, hy⟩ := h.transportLR isOpen_univ x
  let f := (MonoidHom.id P).codRestrict (P.tab ⊤) (fun _ => trivial)
  obtain ⟨Y, hY⟩ := pull y f (continuous_id.subtype_mk _)
  refine ⟨Y, fun g p e => ?_⟩
  rw [hY]
  exact (hx ⟨g, trivial⟩).symm.trans (hy _ _ e _ _)

lemma Roof.compact_tab (G : Roof Γ) {U : Subgroup Γ} (hu : IsOpen (U : Set Γ)) :
    CompactSpace (G.tab U) := (G.sub U hu).compact

end

end OAI.NumberTheory.Langlands.BlochKato.GCC

/-! ## Open-base restriction of pairings -/

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

namespace Roof

variable (G : Roof Γ) {U : Subgroup Γ} (hu : IsOpen (U : Set Γ))

public lemma connected_sub_ker [ConnectedSpace G.ker] :
    ConnectedSpace (G.sub U hu).ker := by
  let f : G.ker → (G.sub U hu).ker := fun x =>
    ⟨⟨x, G.mem_tab.mpr (by rw [show G.π x = 1 from x.2]; exact U.one_mem)⟩,
      Subtype.ext x.2⟩
  have cf : Continuous f := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have sf : Function.Surjective f := by
    intro y
    refine ⟨⟨y.val.val, ?_⟩, rfl⟩
    exact congrArg Subtype.val (show (G.sub U hu).π y = 1 from y.2)
  exact sf.connectedSpace cf

variable (V : Subgroup U)

private def reTab : (G.sub U hu).tab V →* G.tab (V.map U.subtype) :=
  ((G.tab U).subtype.comp ((G.sub U hu).tab V).subtype).codRestrict _
    fun x => ⟨_, x.2, rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma continuous_reTab : Continuous (G.reTab hu V) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private lemma bijective_reTab : Function.Bijective (G.reTab hu V) := by
  constructor
  · intro x y e
    have e' := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext e')
  · intro y
    obtain ⟨v, hv, ev⟩ := G.mem_tab.mp y.2
    let x : G.tab U := ⟨y, G.mem_tab.mpr (ev ▸ show U.subtype v ∈ U from v.2)⟩
    have eq : v = (G.sub U hu).π x := Subtype.ext ev
    exact ⟨⟨x, (G.sub U hu).mem_tab.mpr (eq ▸ hv)⟩, rfl⟩

end Roof

namespace Paired

variable {G P : Roof Γ} {r : G → P → Prop}
variable {U : Subgroup Γ} (hu : IsOpen (U : Set Γ))

private lemma subMatch (h : Paired G P r) {V : Subgroup U} (hv : IsOpen (V : Set U))
    (X : URep ((G.sub U hu).tab V)) :
    ∃ Y : URep ((P.sub U hu).tab V),
      Matches (fun (g : G.sub U hu) (p : P.sub U hu) => r g.val p.val) X Y := by
  have := (G.sub U hu).compact_tab hv
  obtain ⟨x, hx⟩ := descend X (G.continuous_reTab hu V) (G.bijective_reTab hu V).2
    (by rw [(G.reTab hu V).ker_eq_bot_iff.mpr (G.bijective_reTab hu V).1]; exact bot_le)
  have hov : IsOpen (V.map U.subtype : Set Γ) := hu.isOpenMap_subtype_val _ hv
  obtain ⟨y, hy⟩ := h.transportLR hov x
  obtain ⟨Y, hY⟩ := pull y (P.reTab hu V) (P.continuous_reTab hu V)
  refine ⟨Y, fun g p e hg hp => ?_⟩
  rw [hY, ← hx]
  exact hy _ _ e _ _

public lemma sub (h : Paired G P r) :
    Paired (G.sub U hu) (P.sub U hu) (fun g p => r g.val p.val) where
  left g := by
    obtain ⟨p, e⟩ := h.left g.val
    exact ⟨⟨p, (h.mem_iff e).mp g.2⟩, e⟩
  right p := by
    obtain ⟨g, e⟩ := h.right p.val
    exact ⟨⟨g, (h.mem_iff e).mpr p.2⟩, e⟩
  π_eq _ _ e := Subtype.ext (h.π_eq e)
  pow _ _ e n := h.pow e n
  conj _ _ e _ _ a := h.conj e (congrArg Subtype.val a)
  transportLR _ hv := h.subMatch hu hv
  transportRL _ hv Y := by
    obtain ⟨X, hx⟩ := h.symm.subMatch hu hv Y
    exact ⟨X, hx.symm⟩

end Paired

end OAI.NumberTheory.Langlands.BlochKato.GCC
