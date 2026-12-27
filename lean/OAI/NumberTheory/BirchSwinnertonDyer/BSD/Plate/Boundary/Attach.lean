module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary

/-!
# Attaching one component
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open BSD.Common CategoryTheory

namespace Boundary

variable {R S : Type} [CommRing R] [CommRing S] {a : R →+* S}
variable {X : QP R}

def Attach (c : Cut X.space) (B : Boundary X) : Prop :=
  Cross (Cut.join c.single B.cut)

namespace Attach

variable {c d : Cut X.space} {B B' : Boundary X}
variable (h : Attach c B)

include h in
lemma cross : Cross (Cut.join c.single B.cut) := h

include h in
lemma regular : c.Regular := h.cross.left.regular ()

abbrev one := Boundary.single c h.regular
abbrev big := h.one.join B h.cross
abbrev base := h.one.meet
abbrev «trace» : Boundary h.base := h.one.onMeet B h.cross
abbrev ι : h.base ⟶ X := h.one.meetι
abbrev tip : h.big.I := Sum.inl ()

lemma cut_tip : h.big.cut h.tip = c := rfl

lemma big_good (x : X.space.pt a) : h.big.Good x ↔ c.Good x ∧ B.Good x :=
  (join_good ..).trans (and_congr_left' (single_good ..))

lemma maps : h.big.MapsTo B (𝟙 X) :=
  MapsTo.iff.mpr fun _ m => ((h.big_good _).mp m).2

lemma mapsTrace : h.trace.MapsTo B h.ι :=
  B.mapsTo_pull _ (h.cross.restrict h.one.cutBy)

lemma zero (x : h.base.space.pt a) : c.Zero (h.ι.hom.app a x) := x.property ()

lemma proj (p : X.Proj) : h.base.Proj := h.one.proj p

lemma dim {n} (hd : X.Dim n) : h.base.Dim (n-1) := by
  have e : Nat.card h.one.I = 1 := (by simp : Nat.card Unit = 1)
  rw [← e]; exact h.one.dim hd


lemma maps_big (k : Attach c B') (p : B.MapsTo B' (𝟙 X)) :
    h.big.MapsTo k.big (𝟙 X) :=
  MapsTo.iff.mpr fun x m => (k.big_good x).mpr
    (let g := (h.big_good x).mp m; ⟨g.1, p.good g.2⟩)

lemma maps_trace (k : Attach c B') (p : B.MapsTo B' (𝟙 X)) :
    h.trace.MapsTo k.trace (𝟙 h.base) :=
  MapsTo.iff.mpr fun _ m => p.good (h.mapsTrace.good m)

lemma bare (hc : c.Regular) : Attach c (none X) :=
  ((Cross.join_single_iff (C := (none X).cut)).mpr ⟨(none X).cross, hc,
    Cross.empty (I := Empty) _⟩).swap

lemma pair (e : Cross (Cut.join c.single d.single)) (hd : d.Regular) :
    Attach c (bare hd).big := by
  let f : (bare hd).big.I → Unit := Sum.elim id Empty.elim
  have inj : Function.Injective f := by
    rintro (_|⟨⟨⟩⟩) (_|⟨⟨⟩⟩) _; rfl
  have eq : (bare hd).big.cut = fun i => d.single (f i) := by
    funext i; rcases i with (_|⟨⟨⟩⟩); rfl
  rw [Attach, eq]
  exact (e.swap.joinSelect f inj).swap


/-- Remove a component (the second case in pruning induction). -/
lemma peel (B : Boundary X) (i : B.I) :
    ∃ (D : Boundary X) (h : Attach (B.cut i) D),
      B.MapsTo h.big (𝟙 X) ∧ h.big.MapsTo B (𝟙 X) ∧ Nat.card D.I < Nat.card B.I := by
  let s := ({i} : Set B.I)
  let D := B.sub sᶜ
  let f : Unit → s := fun _ => ⟨i, rfl⟩
  have h : Attach (B.cut i) D := (B.cross.split s).joinSelect f (fun _ _ _ => rfl)
  refine ⟨D, h, MapsTo.iff.mpr fun x g => (h.big_good x).mpr ⟨g i, fun _ => g _⟩, ?_, ?_⟩
  · apply MapsTo.iff.mpr
    intro _ _ _ x g j
    obtain ⟨gi, gd⟩ := (h.big_good x).mp g
    by_cases eq : j = i
    · subst j; exact gi
    · exact gd ⟨j, eq⟩
  · let u : ↑(sᶜ) → B.I := Subtype.val
    have m : ¬ Function.Surjective u := by
      intro p
      obtain ⟨j,e⟩ := p i
      exact j.property e
    change Nat.card ↑(sᶜ) < _
    let := Fintype.ofFinite B.I
    let := Fintype.ofFinite ↑(sᶜ)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_not_surjective u Subtype.val_injective m

end Attach
end Boundary
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
