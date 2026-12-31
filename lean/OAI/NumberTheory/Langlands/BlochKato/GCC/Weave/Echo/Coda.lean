module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Duet.Harmony.Unison
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp.Resonate

/-!
# Recovering the group
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace

variable {G P : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [Group P] [TopologicalSpace P] [IsCompactLie P]
  {T : SubTor G} {S : SubTor P} {r : G → P → Prop}

variable [HWTheory.{0}] [ConnectedSpace G] [ConnectedSpace P]

theorem Echo.recover (e : Echo r) :
    ∃ F : G ≃ₜ* P, ∀ g p, r g p → IsConj (F g) p := by
  obtain ⟨T,hT⟩ := SubTor.exists_isMax G
  obtain ⟨S,hS⟩ := SubTor.exists_isMax P
  obtain ⟨D⟩ := e.duet hT hS
  obtain ⟨A,B,h⟩ := D.start_pair
  obtain ⟨p⟩ := Harp.nonempty hT A
  obtain ⟨q⟩ := Harp.nonempty hS B
  let Z := h.Floor p q
  have : CompactSpace Z := isCompact_iff_compactSpace.mp (h.closed p q).isCompact
  refine e.graph Z (h.closed p q) ?_ ?_ (h.accord p q)
  · let f := (MonoidHom.fst G P).comp Z.subtype
    suffices f.range = ⊤ by
      intro x
      change x ∈ f.range
      rw [this]
      trivial
    apply p.generates_group
    · exact (isCompact_range continuous_subtype_val.fst).isClosed
    · exact fun x => ⟨⟨_,h.cartan p q x⟩,rfl⟩
    · exact fun a t => ⟨⟨_,h.re p q a t⟩,rfl⟩
    · exact fun a t => ⟨⟨_,h.im p q a t⟩,rfl⟩
  · let f := (MonoidHom.snd G P).comp Z.subtype
    suffices f.range = ⊤ by
      intro x
      change x ∈ f.range
      rw [this]
      trivial
    apply q.generates_group
    · exact (isCompact_range continuous_subtype_val.snd).isClosed
    · intro y
      obtain ⟨x,rfl⟩ := D.d.surjective y
      exact ⟨⟨_,h.cartan p q x⟩,rfl⟩
    · intro b t
      obtain ⟨a,rfl⟩ := h.stringsEquiv.surjective b
      exact ⟨⟨_,h.re p q a t⟩,rfl⟩
    · intro b t
      obtain ⟨a,rfl⟩ := h.stringsEquiv.surjective b
      exact ⟨⟨_,h.im p q a t⟩,rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
