module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack.Outward

/-!
# Square venue and crop setup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open ArithmeticIntersections.Packet _root_.Filter

section
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] {J : Type}

/-- Wide filters ask only this and width growth. -/
structure Located (s : Set Wire) (Q : Chart G J) (p : Pack) : Prop where
  ne : p.wire ≠ Q.wire
  miss : p.wire ∉ s

lemma locations (s : Set Wire) (Q : Chart G J) : ∀ᶠ p in wide s Q, Located s Q p :=
  mem_inf_of_right (mem_principal.mpr (fun _ h => ⟨fun e => h (.inl e), fun e => h (.inr e)⟩))

lemma growth (s : Set Wire) (Q : Chart G J) : Tendsto Pack.size (wide s Q) atTop :=
  tendsto_iff_comap.mpr inf_le_left

lemma wide_ne {s} (h : Local s) (Q : Chart G J) : (wide s Q).NeBot :=
  (inferInstance : Pack.outward.NeBot).mono
    (le_inf (tendsto_iff_comap.mp Pack.size_outward)
      (le_principal_iff.mpr (Pack.fresh_outward (h.insert _))))

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} [LinearOrder J] {S : Space}
variable (T : Stage G J S) (k : J)
  (M : Motif G (Cut S)) (s : Set Wire) (Q : Chart G J) (H : Cut S)
  (D : T.slots.Divisor)

structure Hall : Prop where
  priced : T.Priced
  scene : T.slots.Scene
  scalar : ScalarLaw T k

structure Desk : Prop extends Hall T k where
  req : M.Requests T k s
  enc : M.Enclosure T k s Q H D

structure Cutoff (i : J) (z : Profile G) : Prop extends Desk T k M s Q H D where
  early : i < k
  clear : ClearOf D i
  room : D.deg + M.cap.H + z.mass < Q.width

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
