module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Tone
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus

/-!
# Year-calibration spine for rank-dress angles

A snug packing gives the year dial on the fixed-dress annual
syntax (`photo`). For angle rows between dress years we use the
strong license `Ray`: at any issued foot, `Tone` with a prescribed
chart and also issue properties (see `Sunlit`). Use this at almost
every row for `Beam`, sufficient to tune speech through the dial.
The activation lemma `ray` is a direct calibration using tickets at
angle tours.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open LatticeModifications Couture Emission Galley SSP

variable {F : Type} [Field F] [NumberField F] {B : Backdrop}
  {S : FieldSetup F} {Ω : Store.{0}} {book : ChartBook Ω}
  {M : PackOn book B.N.op} {g : Foundry B S} {X Y : WireSys B.N} [Reamp.{0}]
  (h : Hallway M g) (d : RankDress X.op M)

abbrev tile : Layout Ω := Layout.big h.seed h.test

variable {I : Type}

abbrev photo : Years B.N.op (fun _ : I => B.script S X) :=
  fun _ => h.year (h.look d)

section
variable [Serre.Available.{0}] {U : UFrame I}

@[expose, instance_reducible] def outlet (t : Trip d U) :
    Port (harbor d t) (fun _ => B.script S X) where
  gear _ := (h.year (h.look d)).gear
  stampAux _ := (h.year (h.look d)).stampAux

theorem outlet_tile (t : Trip d U) :
    (outlet h d t).years (tile h) = photo h d := rfl

end

variable {m : Ω.Move} (hm : Snug (tile h) m)

/-- Same knob as `knob` on outlet/tile for any trip (definitional). -/
@[expose, instance_reducible] def dial (hm : Snug (tile h) m) :
    Knob (photo (I := I) h d) (Shelf d.console.w) where
  play _ := press (salt d) m
  close _ a := (press_support (salt d) m a).mono hm.symm.le

theorem dial_full [Ω.Pulls] : (dial (I := I) h d hm).Full where
  unit _ := press_id (salt d) _
  seq _ := press_seq (salt d) _
  add _ := press_add (salt d) _
  onto _ a p := press_onto (salt d) _ a (p.mono hm.le)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open LatticeModifications Couture SSP Filter _root_.Topology

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {D : ChartBook Ω} {k : PackOn D K}
  {S T : WireSys K} (d : RankDress S k) (e : RankDress T k)
variable {J : Type} {V : UFrame J} [Serre.Available.{0}]

/-- Calibration and eventual supply for an angle lens. Tuning
requires only the first field. Additional issue properties keep
speech available after layout changes; full supply simultaneously
at all region pairs with nested banks, targeting even varying
regions. -/
structure Sunlit (c : SSP.Chart J d.position e.position)
    {l : Lens (d.armor.eye ()) V (fun _ => e.armor.eye ())}
    (a : l.From d.expand (fun _ => e.expand)) : Prop where
  tone : Tone d e c a
  closed : l.Closed
  issues {r : Ω.Region} {q : J → Ω.Region} :
    (∀ᶠ j in V.f, r ≤ q j) → (∀ᶠ j in V.f, Ω.Bank (q j)) → l.Issues₂ r q

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open LatticeModifications Couture SSP WireSys Filter _root_.Topology

variable {B : Backdrop} {Ω : Store.{0}} {D : ChartBook Ω} {M : PackOn D B.N.op}
  [Reamp.{0}] {W Y : WireSys B.N}
  (d : RankDress W.op M) (e : RankDress Y.op M) (r t : Ω.Region)

private lemma direct_close (i : D.Chart) {X} (p : W.op.pred (M.bat i ⊗ₒ X)) :
    d.direct.close i p = d.amp.close i p :=
  d.amp.post_close d.toPort i p

private lemma direct_sp (f : W.Spec Y) {X} (p : d.sys.pred X) :
    (d.direct_full.liftSpec e.direct f.op).sp p =
      (d.full.liftSpec e.amp f.op).sp p := by
  obtain ⟨i,q,rfl⟩ := d.full p
  rw [Amplifier.liftSpec_close,← direct_close,Amplifier.liftSpec_close,direct_close]

lemma climb_sp (f : W.Spec Y) {X} (p : d.sys.pred X) :
    (d.climb (e.tailor r t) () e.shine f).sp p =
      (d.full.liftSpec e.amp f.op).sp p := by
  have h : e.shine.step.comp f.op = f.op := by ext; rfl
  unfold RankDress.climb
  rw [h]
  exact direct_sp d e f p

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {g : Foundry B S}
  [Serre.Available.{0}] {I : Type} {U : UFrame I}

/-- Calibration along a Year leg of course. Final argument from
`Tour.Ticket.tracks_iff`. -/
lemma course_tone (s : g.Shop) (p : I → W.Spec Y)
    {l : Lens (d.armor.eye ()) U (fun _ => e.armor.eye ())}
    {a : l.From d.expand (fun _ => e.expand)}
    (iff : ∀ X x z,
      (d.course r t s U (fun _ => e.tailor r t) (fun _ => ()) (fun _ => e.shine) p).wind.Tracks X x z ↔
        (l.clasp (a.cross X)).Tints x z) :
    Tone d e (fun i => d.full.liftSpec e.amp (p i).op) a := by
  intro X x z
  refine (iff X x z).symm.trans ?_
  refine (d.course_tracks r t s U (fun _ => e.tailor r t) (fun _ => ())
    (fun _ => e.shine) p).trans ?_
  change Tendsto
    (fun i => dist ((d.climb (e.tailor r t) () e.shine (p i)).sp x) (z i)) U.f (𝓝 0) ↔ _
  simp_rw [climb_sp]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open LatticeModifications Couture Emission Galley SSP

variable {F : Type} [Field F] [NumberField F] {B : Backdrop}
  {S : FieldSetup F} {Ω : Store.{0}} {book : ChartBook Ω}
  {M : PackOn book B.N.op} {g : Foundry B S} {X Y : WireSys B.N} [Reamp.{0}]
  (h : Hallway M g) (d : RankDress X.op M)

variable (e : RankDress Y.op M) [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}

/-- A licensed coil between photo years on V. -/
@[expose] def Ray (c : SSP.Chart J d.position e.position)
    (a : Coil (h.year (h.look d)) V (photo h e)) : Prop :=
  ∀ x y g, Sunlit d e c (a.day.foot x y g).src

theorem ray (p : J → X.Spec Y)
    (baked : h.Baked d V (fun _ => h.look e) p) :
    Ray h d e (fun j => d.full.liftSpec e.amp (p j).op)
      (h.coil d V (fun _ => h.look e) p) := by
  intro x y g
  have pass := baked.printed.ticket x y g
  exact {
    tone := course_tone d e h.seed h.test h.shop p pass.tracks_iff
    closed := pass.closed
    issues le := pass.issues₂ (d.course_guards h.seed h.test h.shop V
      (fun _ => (h.look e).y) (fun _ => ()) (fun _ => e.shine) p le)
  }

open Filter

variable {b : U.Branch V}

@[expose] def Beam (c : SSP.Chart J d.position e.position)
    (a : Shift (photo h d) b (photo h e)) : Prop :=
  ∀ᶠ i in U.f, Ray h d e c (a.coil i)

variable {a : Shift (photo h d) b (photo h e)} {c : SSP.Chart J d.position e.position}

lemma Beam.tune (beam : Beam h d e c a)
    (moves : ∀ᶠ i in U.f, c.Moves (b.over i)) {m} (hm : Snug (tile h) m)
    (f : I → Shelf d.console.w) (g : J → Shelf e.console.w)
    (clear : ∀ᶠ i in U.f, ClearsOne (b.over i) c (f i) g)
    (F x y) :
    Tune a F x y ((dial h d hm).note f) ((dial h e hm).note g) := by
  filter_upwards [beam,moves,clear] with i hi move one
  intro hi'
  exact Tone.packed d e (hi _ _ hi').tone move m _ _ one

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
