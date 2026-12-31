module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Palette
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Raw
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Pair
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Atlas.Arbitrary
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Valid.Separation
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Volumes
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.SlopeMatrix
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Integral theorem from positive-completion palette
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

open Wall Code

namespace Box.Atlas

theorem room_length {E : Point} (X : Room E) :
    Has X.size (E.length X) := Has.of_finite X.finite

theorem image_length {E : Point} {X Y : Type}
    [AddCommGroup X] [AddCommGroup Y] [Module E.R X] [Module E.R Y]
    (f : X →ₗ[E.R] Y) (hf : Function.Injective f) :
    E.h (Set.range f) {0} = E.length X :=
  (E.length_submodule f.range).symm.trans (E.length_range_of_injective f hf)

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ] [IsOrderedAddMonoid Γ]
  [PosSMulMono ℝ Γ] [Division] [TorsionData] [TorsionLaws] [Division.Laws]
variable {b : Box E R Γ}
variable [Phases] [InfiniteLaws]
variable (a : b.Atlas) (h : b.Valid)

include a h

theorem closed (C) (l) :
    E.Compact (b.cut C l) ∧ ∃ M : Submodule E.R R, (M : Set R) = b.cut C l := by
  have sep := h.separates rectTrack
  have localize (C) (g : b.Wide rect C ∧ b.good rect C (-charge l)) :
      E.Compact (b.cut C l) ∧ ∃ M : Submodule E.R R, (M : Set R) = b.cut C l := by
    obtain ⟨j,-,-,-,e,-⟩ := a.spill_pair h sep rectTrack sep g.1 g.2
    rw [e]
    exact ⟨(Room.stone _).linear_range j, j.range, rfl⟩
  obtain ⟨A,B,rfl,ga,gb⟩ := h.buffer rect C (-charge l)
  rw [a.meet h sep]
  obtain ⟨ca,Ma,ea⟩ := localize A ga
  obtain ⟨cb,Mb,eb⟩ := localize B gb
  exact ⟨h.stone.inter ca cb, Ma ⊓ Mb, congrArg₂ (· ∩ ·) ea eb⟩

theorem wall_volume (C) (l : Bill) :
    Has (b.wallVolume C l.total) (E.h (b.cut C l) {0}) := by
  apply h.boundary l.total (fun C => E.h (b.cut C l) {0})
  · intro A B e
    exact E.h_mono (b.wall.cut_mono (h.mono e) _) Set.Subset.rfl
  · intro A
    rw [← h.volume]
    exact E.h_mono (fun _ hu => hu.1) Set.Subset.rfl
  intro A ha
  have sep := h.separates rectTrack
  obtain ⟨j,-,hj,-,e,-⟩ := a.spill_pair h sep rectTrack sep ha.1 (h.room l ha)
  rw [e,image_length j hj, ← a.rect_charge h l ha]
  exact room_length _

theorem laws : b.Laws where
  compact C l := (a.closed h C l).1
  module C l := (a.closed h C l).2
  clean := a.clean h (h.separates rectTrack)
  zero := a.zero h (h.separates rectTrack)
  sup := a.sup h (h.separates rectTrack)
  volume := a.wall_volume h
  joint S s C l hc := by
    have t : b.Track S := .inr s
    obtain ⟨j,π,hj,hp,e,k⟩ := a.spill_pair h (h.separates rectTrack) t
      (h.separates t) hc.1 (h.room l hc)
    have q : b.cut C l ∩ S.Z C = Set.range (j.comp π.ker.subtype) := by
      rw [e]
      ext u
      constructor
      · rintro ⟨⟨x,rfl⟩,hx⟩
        exact ⟨⟨x,(k x).mpr hx⟩,rfl⟩
      · rintro ⟨x,rfl⟩
        exact ⟨⟨x.val,rfl⟩,(k x).mp x.property⟩
    have hi : Function.Injective (j.comp π.ker.subtype) :=
      fun _ _ e => Subtype.ext (hj e)
    rw [q,image_length _ hi, ← a.slot_charge h s l hc]
    apply Has.sub _ (room_length _)
    rw [E.length_surjective π hp, ← image_length j hj, ← e]
    exact a.wall_volume h C l

end Box.Atlas

public theorem integral_of_palette
    [Division] [TorsionData] [TorsionLaws] [Division.Laws] [Phases] [PhaseLaws]
    [UnaryLaws] [InfiniteLaws] [PaletteAPI] :
    IntegralAPI := by
  exact {
    actor_mul := actor_mul
    unary_shift4 := unary_shift4
    pair := pair
    cut b h := by
      obtain ⟨a⟩ := PaletteAPI.atlas b h
      exact a.column h (h.separates Box.rectTrack)
    test := test
    raw w := raw w
    laws b h := by
      obtain ⟨a⟩ := PaletteAPI.atlas b h
      exact a.laws h }

end OAI.NumberTheory.Langlands.BlochKato.TP.Edges
