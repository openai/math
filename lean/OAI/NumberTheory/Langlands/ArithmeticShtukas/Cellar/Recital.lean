module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Cafe.Menu
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Ballad
import OAI.NumberTheory.Langlands.LatticeModifications.CafeCord

/-!
## When two singers agree at the pins

The cabaret overlap mechanism, with three changes from `Concert`:
* fixed limit terrain, pin color speeds common across both performances;
* the pin speeds are allowed to coincide with the sought speed only up
  to a positive factor (possibly different for each pin) on the legs,
  with **no such requirement on auxiliary panels**;
* the lobby may depend on the auxiliary ink stave. To hear the same thing
  we pick a common stave by patching.

We obtain `Cabaret.Ensemble`, thus can run the very same duel (era shifts,
price and mask room, receipt sandwich, shared far gifts and transfer by
folding to near).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar

open Cabaret
open _root_.Filter _root_.Topology LatticeModifications Supply Anchor Almanac Stereo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {I J : Type} {W : I → WireSys B.N} {U : UFrame I}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {D : Daylight S} {good : Customs S B} {b : Pins} {p q : Program S W J b}
    {f g : Face}
    {τ : Tuner} {φ : ∀ i, Broadcast S B (W i) g τ}

structure House (D : Daylight S) (good : Customs S B) : Prop where
  guide : Cafe.Guide S B good
  box : Cafe.Playhouse S B good
  treaty : Notary.Treaty D good
  ear (factor : ℝ) : 0 < factor → Notary.DuetLaw D good factor

abbrev InTune (p : Program S W J b) (t : p.Land) (w : Bool) (factor : ℝ) :=
  ∀ i, draft p t w (.inl i) = factor * p.speed (.inl i)

variable {t : p.Land} {t' : q.Land}

abbrev fixed (p : Program S W J b) (t : p.Land) (z : Offset S.n F) : Debut p :=
  ⟨t, fun _ => p.speed, z⟩

omit [Serre.Available] in
/-- At a pin in tune, we can still use the screening furnished by
the actual pin draft; the Beat condition itself doesn't involve speed. -/
lemma sings {w m u factor} {X : Badges} {δ z} {a : Role p}
    (tune : InTune p t w factor)
    (seat : a.seat.Holds U φ a.d δ)
    (lim : Tendsto δ U.f (𝓝 z))
    (shaft : insert (b.col w) X.face ⊆ g)
    (fair : (p.camp t).Fair U g) (same : p.coherent U) :
    (a.call (fixed p t z) w m u).Soloist U X (b.col w) g φ factor := by
  have h := a.vibrates (m := m) (u := u) seat lim shaft fair same
  exact ⟨shaft, rfl, tune, h.climate, h.beat⟩

section
variable (good) (g : Face) (ban : Finset Nat.Primes) (M : S.Maple J)
    {ticket : Tuner} (L : ∀ i, Cafe.Lobby S B (W i) g ticket)

structure Artist (p : Program S W J b) (t : p.Land) : Prop where
  pitch (U : UFrame I) : Cafe.Pitch good (p.camp t) U g ban M L
  bright (U : UFrame I) : p.n.Bright p.banner (p.during U) p.town
  ordinary : p.nest.shape.Ordinary

structure Recital (p q : Program S W J b) (t : p.Land) (t' : q.Land) : Prop where
  left : Artist good g ban M L p t
  right : Artist good g ban M L q t'
  lr (U : UFrame I) : M.Shares ban U.f p.rig q.rig
  rl (U : UFrame I) : M.Shares ban U.f q.rig p.rig
  draft_eq (w) : draft p t w = draft q t' w
  speed_eq : p.speed = q.speed
  pins (w) : b.col w ∈ g ∧ ∃ factor > 0, InTune p t w factor

end

variable {ban : Finset Nat.Primes} {M : S.Maple J}
    {ticket : Tuner} {L : ∀ i, Cafe.Lobby S B (W i) g ticket}

omit [Serre.Available] in
lemma Artist.lineup (a : Artist good g ban M L p t) (E : U.Epoch) :
    Lineup good p E g :=
  ⟨a.bright U, a.ordinary, (a.pitch U).works,
    .of_forall fun _ => ⟨_, (a.pitch _).toFair⟩, (a.pitch U).welcome⟩

namespace Recital

variable (r : Recital good g ban M L p q t t')
include r

omit [Serre.Available] in
lemma right_tune {w factor} (h : InTune p t w factor) : InTune q t' w factor := by
  intro i
  rw [← r.draft_eq, ← r.speed_eq]
  exact h i

omit [Serre.Available] in
lemma swap : Recital good g ban M L q p t' t :=
  ⟨r.right, r.left, r.rl, r.lr, fun w => (r.draft_eq w).symm, r.speed_eq.symm, fun w => by
    obtain ⟨h,_,pos,tune⟩ := r.pins w
    exact ⟨h,_,pos,r.right_tune tune⟩⟩

variable [∀ i, (W i).Attained] [∀ i, (W i).Independent]

variable {δ δ' : I → Offset S.n F} {z z' : Offset S.n F} {a : Role p} {a' : Role q}

lemma pair (k : House D good)
    (seat : a.seat.Holds U φ a.d δ)
    (seat' : a'.seat.Holds U φ a'.d δ')
    (lim : Tendsto δ U.f (𝓝 z))
    (lim' : Tendsto δ' U.f (𝓝 z')) :
    Costarring D good U g a a' (fixed p t z) (fixed q t' z') := by
  have p₁ := r.left.pitch U
  have p₂ := r.right.pitch U
  refine ⟨⟨seat.near, p₁.welcome, p₁.toFair⟩, ⟨seat'.near, p₂.welcome, p₂.toFair⟩, ?_⟩
  intro w m u X zoom mem on same same' g₁ g₂
  obtain ⟨-,factor,pos,tune⟩ := r.pins w
  have shaft := Finset.insert_subset mem on.face
  refine Notary.DuetLaw.peer (k.ear _ pos) k.treaty p₁.welcome p₂.welcome
    ⟨g₁, g₂,
      sings tune seat lim shaft p₁.toFair same,
      sings (r.right_tune tune) seat' lim' shaft p₂.toFair same', ?_, rfl, rfl,
      Camp.shares p₁.toFair p₂.toFair shaft (k.guide.fills p₁)
        (k.guide.transfers p₁ p₂ (r.lr U) (r.rl U))⟩
  intro i
  change p.speed i / draft p t w i = q.speed i / draft q t' w i
  rw [r.speed_eq, r.draft_eq]

lemma costar (k : House D good) (E : U.Epoch)
    (seat : a.seat.Holds U φ a.d (fun _ => 1))
    (seat' : a'.seat.Holds U φ a'.d δ')
    (lim : Tendsto δ' U.f (𝓝 1)) :
    Costar D good E g a a' := by
  refine ⟨seat.near, seat'.near, ?_⟩
  intro _ _ _ x y z
  filter_upwards [seat.repeats E, seat'.repeats E, enters E lim z] with i l l' h
  obtain ⟨_,zu,tu⟩ := h
  exact ⟨_, _, r.pair k l l' tendsto_const_nhds tu,
    fun _ => x.self_of_nhds, fun _ => y.self_of_nhds, rfl, zu⟩

lemma casts (k : House D good) (E : U.Epoch) : Casts D good p q E g := by
  intro h h' A near H pos d
  -- common auxiliary stave
  obtain ⟨B,reach,near'⟩ := Cafe.knit h h' (r.left.bright U) (r.right.bright U) near H
  obtain ⟨z,-,v⟩ := r.left.bright U
  obtain ⟨z',-,v'⟩ := r.right.bright U
  have p₁ := r.left.pitch U
  have p₂ := r.right.pitch U
  -- same broadcast at two reservations
  obtain ⟨d',δ,s,s',φ,lim,l,l',hc⟩ := k.box.twins p₁.welcome p₂.welcome p₁.hears p₂.hears
    (r.rl U) d z z' 1 H B one_pos
  have u := reach.trans (Reservation.reaches (p := p) ⟨B,s⟩ (hc.mono fun _ a => a.2.2.1) (v 1))
  have u' := Reservation.reaches (p := q) (H := H) ⟨B,s'⟩ (hc.mono fun _ a => a.2.2.2) (v' 1)
  exact ⟨⟨⟨B,s⟩,d⟩, ⟨⟨B,s'⟩,d'⟩, rfl, u, r.costar k E
    ⟨u.nears pos near, by simp; exact hc.mono fun _ a => a.1, l⟩
    ⟨u'.nears pos near', hc.mono fun _ a => a.2.1, l'⟩ lim⟩

theorem ensemble (k : House D good) (E : U.Epoch) (sub : f ⊆ g) :
    Ensemble D good p q E f g :=
  ⟨sub, fun w => (r.pins w).1, r.left.lineup E, r.right.lineup E,
    r.casts k E, r.swap.casts k E⟩

end Recital

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar
