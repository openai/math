module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Roof
public import OAI.NumberTheory.Langlands.CompactBasic
import Mathlib.Topology.Algebra.Group.Quotient

/-! Roof quotients. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC
open Topology TopologicalSpace

@[expose] public noncomputable section

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

structure Panel (G : Roof Γ) where
  K : Roof Γ
  f : G →* K
  continuous : Continuous f
  surjective : Function.Surjective f
  π_f (x) : K.π (f x) = G.π x

namespace Panel

variable {G : Roof Γ} (w : Panel G)

def k : G.ker →* w.K.ker :=
  (w.f.comp G.ker.subtype).codRestrict _ fun x =>
    show w.K.π (w.f x) = 1 from (w.π_f _).trans x.2

lemma val_k (x) : (w.k x).val = w.f x := rfl

lemma continuous_k : Continuous w.k :=
  (w.continuous.comp continuous_subtype_val).subtype_mk _

lemma surjective_k : Function.Surjective w.k := by
  intro y
  obtain ⟨x, e⟩ := w.surjective y
  have : G.π x = 1 := (w.π_f _).symm.trans ((congrArg w.K.π e).trans y.2)
  exact ⟨⟨x, this⟩, Subtype.ext e⟩

lemma connected [ConnectedSpace G.ker] : ConnectedSpace w.K.ker :=
  w.surjective_k.connectedSpace w.continuous_k

lemma by_normal (N : Subgroup G) [N.Normal] (h : IsClosed (N : Set G))
    (hle : N ≤ G.ker) : ∃ w : Panel G, w.f.ker = N := by
  have : IsClosed (N : Set G) := h
  let π' := QuotientGroup.lift N G.π hle
  let K : Roof Γ :=
    { Carrier := G ⧸ N
      π := π'
      continuous := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr G.continuous
      surjective := fun a => by
        obtain ⟨x, e⟩ := G.surjective a
        exact ⟨x, e⟩ }
  let w : Panel G :=
    { K := K
      f := QuotientGroup.mk' N
      continuous := (QuotientGroup.isQuotientMap_mk _).continuous
      surjective := QuotientGroup.mk'_surjective N
      π_f := fun _ => rfl }
  exact ⟨w, QuotientGroup.ker_mk' _⟩

variable [T1Space Γ]

lemma by_stable (N : Subgroup G.ker) (h : IsClosed (N : Set G.ker))
    (hs : ∀ (g : G) (x : G.ker), x ∈ N → MulAut.conjNormal g x ∈ N) :
    ∃ w : Panel G, w.k.ker = N := by
  let M := N.map G.ker.subtype
  have : M.Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    exact ⟨_, hs g x hx, rfl⟩
  have cl : IsClosed (M : Set G) :=
    (h.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨w, e⟩ := by_normal M cl (by
    rintro _ ⟨x, -, rfl⟩
    exact x.2)
  refine ⟨w, ?_⟩
  ext x
  calc
    x ∈ w.k.ker ↔ (x : G) ∈ w.f.ker :=
      ⟨fun h => congrArg Subtype.val (show w.k x = 1 from h), fun h => Subtype.ext h⟩
    _ ↔ (x : G) ∈ M := by rw [e]
    _ ↔ x ∈ N := by
      constructor
      · rintro ⟨z, hz, ez⟩
        rwa [← show z = x from Subtype.ext ez]
      · exact fun hx => ⟨x, hx, rfl⟩

variable {A : Type*} [Group A] [TopologicalSpace A]
variable {B : Type*} [Group B] [TopologicalSpace B]
variable {C : Type*} [Group C] [TopologicalSpace C]

lemma factor [CompactSpace A] [T2Space B] {f : A →* B} {h : A →* C}
    (cf : Continuous f) (sf : Function.Surjective f)
    (ch : Continuous h) (le : f.ker ≤ h.ker) :
    ∃ g : B →* C, Continuous g ∧ ∀ x, g (f x) = h x := by
  let g := f.liftOfSurjective sf ⟨h, le⟩
  have e : ∀ x, g (f x) = h x := by simp [g]
  refine ⟨g, (cf.isClosedMap.isQuotientMap cf sf).continuous_iff.mpr ?_, e⟩
  exact ch.congr fun x => (e x).symm

lemma lie [IsLie B] (h : G.ker →* B) (ch : Continuous h) (e : w.k.ker = h.ker) :
    IsLie w.K.ker := by
  obtain ⟨g, cg, hg⟩ := factor w.continuous_k w.surjective_k ch e.le
  apply IsLie.of_injective g cg
  intro a b eq
  obtain ⟨x, rfl⟩ := w.surjective_k a
  obtain ⟨y, rfl⟩ := w.surjective_k b
  have hx : x * y⁻¹ ∈ h.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← hg x, ← hg y, eq, mul_inv_cancel]
  rw [← e, MonoidHom.mem_ker, map_mul, map_inv] at hx
  exact mul_inv_eq_one.mp hx

end Panel

end
end OAI.NumberTheory.Langlands.BlochKato.GCC
