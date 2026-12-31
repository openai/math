module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Honor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Clerk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Seal

/-! # The era-end salary at one slot, including role-profile resizing -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash

open scoped Ac

open LatticeModifications FieldSetup Wall Supply Lander Author Emission AG AG.Space BoxOffice

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
  {b : Album x U} [Serre.Available.{0}]
  [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
  [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
  [TileOrientation p.val l.ground.k g.n g.setup.Emb]
  [HaveLocale] [WTProgram (l.roster Unit)]

variable (r : Sash g l floor)

@[instance_reducible] def room (a : b.Snap) (n : Seal.Mode)
    (ly : b.run.years.Layouts) (j : ℕ) (c : Face) :
    l.Weight →ₗ[ℂ] (((b.run.years.resize ly).venue U n c a.m).C.Obj → ℂ) :=
  (((r.photo a j c).salary ly n).income () (g.clock.totalDim / 2) 0).comp
    (g.grant l)

lemma room_asWorn (a : b.Snap) (n j c w) :
    r.room a n b.run.years.asWorn j c w =
      r.earning (g.grant l w) n a j c := rfl

variable (o : x.Slot H) {y : ℕ → g.setup.QuakeShape}

lemma honor_room (t : Terrain l y) {c : Face} {j : ℕ}
    (hs : c.slots = {j}) (f : Face) {W} (h : 1 ≤ W) (n w) :
    (r.honor (g.grant l w) n o).fee c f t W =
      r.room (o.stop h t (P.film.pad f t)) n (o.booth h).run.years.asWorn j c w :=
  r.honor_fee _ _ _ _ hs f h

structure Lobby (r : Sash g l floor) (a : b.Snap) (j : ℕ) (c : Face)
    (M : ℝ) : Prop where
  grown : b.run.years.Grown U b.run.buttons (fun _ => g.clock.totalDim) c a.m
  caps {ly} :
    (b.run.years.resize ly).Grown U b.run.buttons (fun _ => g.clock.totalDim) c a.m →
    ∀ n, ((b.run.years.resize ly).venue U n c a.m).Caps
      (g.clock.totalDim / 2) (g.postage M) (r.room a n ly j c)
  enlarge {ly ly'} :
    b.run.years.Enlarges U ly ly' b.run.buttons (fun _ => g.clock.totalDim) c a.m →
    ∀ n w Z, r.room a n ly j c w Z =
      r.room a n ly' j c w ((b.run.years.enlarge U ly ly' n c a.m).obj Z)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash
