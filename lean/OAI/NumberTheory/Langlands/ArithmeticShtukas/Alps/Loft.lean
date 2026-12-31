module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hearth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cornice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Ramp

/-!
# Loft

Display over the Era hutch booths, discount via the couloir drain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Cart _root_.CategoryTheory Wedge
open _root_.Filter LatticeModifications Place Supply PIT Teller Wall
open scoped Ac

-- Avoid expensive unfolding DG diagram endpoints.
set_option backward.isDefEq.lazyProjDelta false

section
variable {G H : DG.Graph} {J : Type*}

/-- Isomorphisms, ticket-passable in reverse. -/
structure RoundTrip (X : J → Picture G) (Y : J → Picture H)
    (f : ∀ i, (X i).C ⟶ (Y i).C) : Prop where
  iso (i) : IsIso (f i)
  inverse : letI := iso; Picture.Pass Y X (fun i => inv (f i))

lemma RoundTrip.pull {X : J → Picture G} {Y : J → Picture H} {f}
    (h : RoundTrip X Y f) (a) : ∃ b, ∀ i, (X i).Sends (Y i) (f i) b a := by
  let := h.iso
  obtain ⟨b, s⟩ := h.inverse a
  exact ⟨b, fun i => IsIso.inv_inv (f := f i) ▸ (s i).inverse⟩

variable {ι : Type} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}

lemma JointCrop.roundTrip [SealLaw] {X : J → Poster L G} {Y : J → Poster L H}
    {u : G.Map H} {f : ∀ i, (X i).pic.C ⟶ (Y i).pic.C}
    (h : JointCrop Y u)
    (x : ∀ i, Trim (X i).scene) (y : ∀ i, Trim (Y i).scene)
    (p : ∀ i, Direct (X i).scene (Y i).scene u (f i)) :
    RoundTrip (fun i => (X i).pic) (fun i => (Y i).pic) f := by
  let iso (i) : IsIso (f i) := Direct.isIso (p i) (x i) (y i) (h.dense i)
  exact ⟨iso, h.inverse X p⟩
end

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t}
variable {Flt : Fleet B.rates p} {d : Deck U}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {μ : Mist l y t} {w : m.Warranty s l Flt}


namespace Maze

variable (M : Maze t w z L Q) (k : Floor z U) (r : k.x.Forms t) (rd : k.x.RawD s r)
variable (v : t.Valid) (ρ : k.x.Reads)

/-- D era stall over the thin center, discounting via the bare drain arrow. -/
@[instance_reducible]
def loft : Tyrol.Stall Q (center (rd.station v U f k.x.W₀ ρ)) where
  toBooth := M.hutch k r rd v ρ
  discount := rd.drain v U f k.H k.x.W₀ ρ

/-- Display over all readers. -/
@[instance_reducible]
def casement : Tyrol.Display Q (fun i => center (rd.station v U f k.x.W₀ i)) where
  suite := M.loft k r rd v
  salon := k.paid.salon U rd v
  v := k.paid.sight U rd v

end Maze

variable [JacketKit] {c : t.DayRights s l y Flt}

lemma Hearth.drain [SealLaw] (u : Hearth c μ) (dd : Cornice μ c)
    (h : x.Stay t f d r) {H K : I → ℝ}
    (a : Tale μ c (h.bare c H)) (b : Tale μ c (h.bare c K)) (n : Drains H K) :
    let rd := h.rawD s c.mood.charter
    let v := c.amber.valid
    RoundTrip (fun i => (rd.thyme v U f H i).pic) (fun i => (rd.thyme v U f K i).pic)
      (rd.drain v U f H K) := by
  intro rd v
  have tall := u.thyme h a
  have short := u.strip h b a n True (.inl trivial)
  exact (short.peel tall.basic.guard (rd.sheds v U n)).roundTrip tall.trim short.trim
    (fun i => (dd.drain h i a b n).direct)

omit [QLinear B.N] [JacketKit] in
lemma Rise.Tall.drains {H : I → ℝ} (h : x.Tall μ f d r H) : Drains H x.W₀ := by
  intro i
  rw [Cloud.normalize_pos ((x.base.window i).property.trans_le (h.high.tall i))]
  exact h.high.tall i


lemma Hearth.casement [SealLaw] (u : Hearth c μ) (dd : Cornice μ c)
    {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid)
    (k : Maze.Floor z U) {r} (h : k.Tower μ f r) :
    let rd := h.rawD s c.mood.charter
    let v := c.amber.valid
    (M.casement k r rd v).TrueAt
      (G := (rd.hedge v U f k.x.W₀).grove.seeds (bareHead f).eff)
      (fun i => gens (rd.station v U f k.x.W₀ i))
      (f.light (dims S)) := by
  intro rd v
  have a : Tale μ c (h.stay.bare c k.H) := .wide M pay k h
  have b : Tale μ c (h.stay.bare c k.x.W₀) := .thin h.stay
  have trip := u.drain dd h.stay a b h.drains
  constructor
  · intro i
    exact ⟨u.booth pay k h i, u.bench h.stay b i, trip.iso i,
      (dd.drain h.stay i a b h.drains).fare⟩
  · let j : k.x.Reads := .ep false (fun _ _ => 1)
    let X := M.hutch k r rd v j
    let car := (M.cup k r (k.x.lit t s k.H)).carousel rd v
    refine ⟨_, X.flyer car, (fun i => gens (rd.station v U f k.H i)), ?_, trip.pull⟩
    intro i
    exact X.shown car (M.hutch k r rd v i).A.reader (k.paid.sight U rd v i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
