module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Policy
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Playback
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
import OAI.NumberTheory.Langlands.Cyc.Branches

/-!
# Constant-cabin geography

We will always use a single cabin (core frame) across all years. Such
a base has a burst frame equipped with both projections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Filter

variable {I J : Type} {U : UFrame I}

namespace Cabin

abbrev seq (c : Cabin) (I : Type) : I → Cabin := fun _ => c

abbrev constV (c : Cabin) (I : Type) := fun _ : I => c.V

abbrev deck (c : Cabin) (d : Deck U) : Deck (c.burst U) := Deck.left (c.constV I) d

abbrev fstBurst (c : Cabin) (U : UFrame I) : (c.burst U).Reindex U :=
  fst U (c.seq I)

end Cabin


namespace Alps

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

/-- Constant cabin. -/
structure Rise (l : S.Scope p) (y : ℕ → S.QuakeShape) (I : Type) where
  isle : I → Island l y
  cabin : Cabin

variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

abbrev steady (z : Island l y) (c : Cabin) (I : Type) : Rise l y I :=
  ⟨fun _ => z,c⟩

namespace Rise
variable (x : Rise l y I)

abbrev base : Base l y I := ⟨x.isle,x.cabin.seq I⟩

abbrev W := x.base.width

abbrev host := x.base.host

abbrev Reads := Policy (chart p) x.cabin I

abbrev Rows := x.cabin.Rows I

abbrev burst := x.cabin.burst (I:=I)

abbrev deck {U : UFrame I} := x.cabin.deck (U:=U)

abbrev T (e : Bool) : I → Terrain l y := fun i => (x.isle i).T e

abbrev yaw (e : Bool) : Rows x → Terrain l y := x.T e ∘ Sigma.fst

abbrev pre (r : J → I) : Rise l y J := ⟨x.isle ∘ r,x.cabin⟩

abbrev recore (k : Cabin) : Rise l y I := ⟨x.isle,k⟩

end Rise
end Alps

variable {p : Nat.Primes}

namespace Display.Band
variable {D : DiskChart} (a : Band D)

/-- Inertial coset of this endpoint. -/
def turn (z : a.End) (s : D.Spin) : a.End :=
  ⟨D.rot s z,by rw [D.rot_val]; exact z.property⟩

lemma turn_one (z : a.End) : a.turn z 1 = z :=
  Subtype.ext (D.rot_one z)

end Display.Band

private lemma assoc (z : Cyc.Pt p.val) (s : (chart p).Spin) (m : Cyc.Motif p) :
    Associated (m.tag z).α (m.tag ((chart p).rot s z)).α := by
  have h : Associated (Cyc.tag p z).α (Cyc.tag p ((chart p).rot s z)).α := by
    rw [Cyc.tag_α p z.prop.1, Cyc.tag_α p ((chart p).rot s z).prop.1]
    exact Cyc.B_pow_assoc z.prop.1 s
  cases m with
  | inl _ => exact Associated.refl _
  | inr k => exact h.map (Witt.frob ^ k)


variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}

def Island.turn (x : Island l y) (e : Bool) (s : (chart p).Spin) :=
  x.v.a.turn (x.z e) s

lemma Vesper.Guest.spin {v : Vesper l y} {z : Cyc.Pt p.val} {Z w}
    (h : v.Guest z Z w) (s : (chart p).Spin) :
    v.Guest ((chart p).rot s z) Z w :=
  fun b hb i => (assoc z s (v.motif b i)).symm.trans (h _ hb i)


namespace Island
variable (x : Island l y)

/-- Native endpoint year. -/
abbrev turns (e : Bool) (s : I → (chart p).Spin) : x.v.a.Ends I := fun i => x.turn e (s i)

lemma turn_one (e : Bool) : x.turn e 1 = x.z e :=
  Display.Band.turn_one ..

lemma Corner.turn {u : I → Island l y} {f}
    (h : Corner U f u) (e) (s : I → (chart p).Spin) :
    Vesper.Stays U f (v ∘ u)
      (fun i => (u i).turn e (s i))
      (fun i => (u i).venue e) :=
  (h.stays e).mono fun i hi => hi.spin (s i)

end Island

namespace Alps.Rise
variable (x : Rise l y I)

/-- Spin field (arbitrary by row, *after* entering the cabin). -/
abbrev Orbit := I → x.cabin.J → (chart p).Spin

/-- Native EP policy. -/
abbrev ep (e : Bool) (s : x.Orbit) : x.Reads := Policy.ep e s

abbrev turns (e : Bool) (s : x.Orbit) :=
  fun i => (x.isle i).turns e (s i)

end Alps.Rise

end OAI.NumberTheory.Langlands.ArithmeticShtukas


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Supply Filter
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {f : Face} {d : Deck U} {e : Deck V}

namespace Base
variable {b : Base l y I} {H : I → ℝ}

lemma Permit.pre (h : b.Permit U d f) (r : V.Reindex U)
    (s : Deck.Tune r d e) : (b.pre r).Permit V e f where
  outer := h.outer.reindex r
  atCard a ha := by
    obtain ⟨b,hb,w⟩ := s.find' ha
    exact (r.tendsto.eventually (h.atCard b hb)).mono fun j hj =>
      hj.reindex ⟨_,w.tempo.traces j⟩

lemma High.pre (h : b.High U d H) (n : d.Nonempty)
    (r : V.Reindex U) (s : Deck.Sync r d e) :
    (b.pre r).High V e (H ∘ r) where
  tall _ := h.tall _
  deep := h.deep.comp r.tendsto
  frozen := (r.tendsto.eventually h.frozen).mono fun j hj =>
    (s.epoch n j).eventually hj

end Base
namespace Rise

/-- Arithmetic header. -/
structure Area (x : Rise l y I) (f : Face) (d : Deck U) : Prop where
  unary : ∃ r, f.slots = {r}
  permit : x.base.Permit U d f
  valid : d.Valid
  nonempty : d.Nonempty
  shape (a) : a ∈ d → a.shape = f

namespace Area
variable {x : Rise l y I} (h : x.Area f d)
include h

lemma singleton : f.slots.card = 1 := Finset.card_eq_one.mpr h.unary

lemma face : f.Nonempty := by
  have : f.slots.Nonempty := Finset.card_pos.mp (h.singleton ▸ Nat.zero_lt_one)
  exact Finset.image_nonempty.mp this

lemma under : d.Under f where
  valid := h.valid
  nonempty := h.nonempty
  shape _ ha := (h.shape _ ha).symm ▸ h.face
  sub _ ha := (h.shape _ ha).subset

lemma covers : d.Covers f := fun _ ha => (h.shape _ ha).symm.subset

lemma recore (c) : (x.recore c).Area f d :=
  ⟨h.unary,h.permit.recore _,h.valid,h.nonempty,h.shape⟩

lemma pre (r : V.Reindex U) (s : Deck.Tune r d e) :
    (x.pre r).Area f e where
  unary := h.unary
  permit := h.permit.pre r s
  valid := s.right
  nonempty := s.nonempty_iff.mp h.nonempty
  shape _ ha := by
    obtain ⟨_,hb,w⟩ := s.find' ha
    exact w.shape.symm.trans (h.shape _ hb)

lemma sync : Deck.Sync Sigma.fst d (x.deck d) := h.valid.sync_left _

lemma burst : (x.pre Sigma.fst).Area f (x.deck d) :=
  h.pre (x.cabin.fstBurst U) h.sync.toTune

lemma tray (i : x.Rows) : d.tray i.1 = (x.deck d).tray i := h.sync.tray i

end Area
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
