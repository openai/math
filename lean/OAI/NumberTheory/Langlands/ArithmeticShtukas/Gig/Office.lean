module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Radio

/-!
# Era box-office

At one era angle, an appointment with a run, predicted weather
and scale, and placement route. No palette or aperture need be
specified yet. No hypothesis on rank, width, or dress.

Literal extension through widths or through any actual terrain frame:
the predicted weather, scale, and run of assignments are unaltered.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open LatticeModifications Filter WireSys

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}]
  {I J L : Type}

structure Office (X : I → WireSys B.N)
    (o : Outpost B) (l : S.Scope o.p) (a : S.QuakeShape)
    (U : UFrame I) (V : UFrame J) where
  t : Terrain l fun _ => a
  q : ℝ
  run : Mission.Run X o l (fun _ => a)
  b : U.Branch V
  T : J → Terrain l fun _ => a
  p : Fuze X (fun _ : J => o.sys)

namespace Office

variable {X : I → WireSys B.N}
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {U : UFrame I} {V : UFrame J} {Z : UFrame L} (O : Office X o l a U V)

def extend (c : V.Branch Z) : Office X o l a U Z where
  t := O.t
  q := O.q
  run := O.run
  b := O.b.trans c
  T := O.T ∘ c.base
  p i k := O.p i (c.base k)

structure Opens : Prop where
  works : O.run.Works U
  live : Live O.run O.b O.T O.p

lemma Opens.extend {O : Office X o l a U V} (h : O.Opens)
    (c : V.Branch Z) : (O.extend c).Opens :=
  ⟨h.works,h.live.extend c⟩

def booth (U : UFrame I)
    (q : ℝ) (t : Terrain l fun _ => a)
    (e : ∀ i, (X i).Emb o.sys) : Office X o l a U U where
  t := t
  q := q
  run := radio e (fun _ => t)
  b := .id U
  T _ := t
  p i _ := (e i).spec

lemma booth_opens (U : UFrame I) (q : ℝ) (t : Terrain l fun _ => a)
    (e : ∀ i, (X i).Emb o.sys) : (booth U q t e).Opens where
  works := .of_forall fun _ => Mission.valid_stationary ..
  live := radio_live ..

end Office
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
