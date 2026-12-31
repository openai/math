module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortCantor

/-!
# Release and its liftability

Reflecting proof. (ADS hcell.) Transfer from chart to packet equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Whiffs in families

Liftability via arbitrarily accurate secants.
-/

section
open ZoomCalc

open Pack

open Engine
variable [Request] [Design] [Block] [Loom]
variable {P R : Type} [Reps P R] {U : Set P}

theorem port_bud_limit {a : P → Bud}
    (h : ∀ q, ∃ b, Bud.Joint b U ∧ (∀ y ∈ U, Price q (a y - b y))) :
    Bud.Joint a U := by
  choose b l e using h
  have g q y hy := (e q y hy).sub_symm
  exact {
    lam := .limit fun q => ⟨_, (l q).lam, fun _ m => (g q _ m).1⟩
    b := .limit fun q => ⟨_, (l q).b, fun _ m => (g q _ m).2.1⟩
    w := .limit fun q => ⟨_, (l q).w, fun _ m => (g q _ m).2.2.1⟩
    W := .limit fun q => ⟨_, (l q).W, fun _ m => (g q _ m).2.2.2.1 _⟩
    nu := .limit fun q => ⟨_, (l q).nu, fun _ m => (g q _ m).2.2.2.2.1⟩
    X := LiftsOn.limit fun q => ⟨_, (l q).X, fun _ m => (g q _ m.1).2.2.2.2.2 _ _⟩
  }

variable [Through]
variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [LinChangeTheory] [KIPTheory] [MomentTheory]
variable [RibbonTheory] [IntegrationTheory] [GenericTheory]
variable [FitKit.Core] [ElemTheory] [CellarTheory] [ArcTheory]

namespace Seat

theorem whiff_joint {s : P → Seat} {primary z lam y q}
    (h : ∀ t ∈ U, ∃ r sat p, (s t).Stove primary r sat (z t) p ∧
      (s t).satchel r sat p q (lam t, y t))
    (k : Seat.Joint s U) (d : Vars.Joint z U) (l : LiftsOn lam U)
    (a : Vars.Joint y U) :
    Bud.Joint (fun t => (s t).whiff (z t) (lam t, y t)) U := by
  choose r sat p g using h
  apply port_bud_limit
  intro j
  let u := max (300-q) (j+120-2*(q-300))
  have le : 300 ≤ u+q := sub_le_iff_le_add.mp (le_max_left ..)
  have H : Hall U s primary z := ⟨fun _ ht => ⟨_, _, _, (g _ ht).1.start⟩, k, d⟩
  have G : Hall U s primary (fun t => z t + mon u • y t) :=
    ⟨fun _ ht => ⟨_, _, _, ((g _ ht).1.start.persist
      (Wallet.add_mem_ball Wallet.ball_self (((g _ ht).2.smul (.mon u)).mono le))).1⟩,
      k, d.add (a.smul (.const _))⟩
  have J := G.bud ((LiftsOn.const 0).add ((LiftsOn.const (mon u)).smul l))
  refine ⟨_, (J.sub (H.bud (.const 0))).smul (.const (mon u)⁻¹), fun t ht => ?_⟩
  exact (port_secant (g t ht).1.cloud (g t ht).2 le).mono (by
    have : j+120-2*(q-300) ≤ u := le_max_right ..
    linarith)

end Seat

end

/-!
## Performances

Liftability through the retrofitted KKT inverse.
-/

section
open ZoomCalc

open Pack

open Engine
variable [Request] [Design] [Block] [Loom]
variable {P R : Type} [Reps P R] {U : Set P}

variable [Through]

namespace Seat

structure Showbill (U : Set P) (s : P → Seat) (primary : Bool) (r sat : P → ℝ)
    (z : P → Vars) (lock : Bool) : Prop
    extends Chorus U s primary r sat z where
  night (t) : t ∈ U → (s t).Tour primary (r t) (sat t) (z t) auxTop lock primary
  open_ : lock ≤ !primary
  chair : Seat.Joint s U
  cells : Vars.Joint z U

namespace Showbill

-- Internal diagram lemmas work over the same background theory throughout;
-- this keeps intermediate lemmas easy to add, reorder or extract.

set_option linter.unusedSectionVars false
variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [LinChangeTheory] [KIPTheory] [MomentTheory]
variable [RibbonTheory] [IntegrationTheory] [GenericTheory]
variable [FitKit.Sheaves] [ElemTheory] [CellarTheory]
variable [WardLaw] [HighCellarTheory] [ChaseTheory] [AFTheory]
variable [ArcTheory] [BarTheory]
variable [SingleTheory] [Degree.PairTheory]
variable [TransferTheory] [FilterTheory]
variable {s : P → Seat} {primary r sat z lock}
  (h : Showbill U s primary r sat z lock) {a : P → Aux} {q : ℝ}
include h

local notation "E[" t "]" => ember (s t) primary (z t)
local notation "F[" t "]" => Aux.Fits (Stem.can E[t]) primary auxTop
local notation "L[" t "]" => Stem.out E[t] lock
local notation "S[" t "]" => Stem.string E[t] primary
local notation "T[" t "]" => ticket (s t) primary (z t) lock
local notation "C[" t "]" => insertCoin (s t) primary (r t) (sat t) (z t) lock

theorem lead : Stem.Joint (fun t => E[t]) U :=
  Hall.form ⟨fun _ ht => ⟨_, _, _, (h.night _ ht).start⟩, h.chair, h.cells⟩ (.const _)

theorem bar :
    LiftsOn (fun t => (E[t]).σ) U ∧ LiftsOn (fun t => (s t).gain (z t)) U := by
  have g := (BarTheory.joint (fun _ ht => ⟨_, _, (h.night _ ht).buffer⟩)
    h.lead).1.snd.snd.snd
  exact ⟨g.fst, g.snd.congr fun _ ht => (funext (h.night _ ht).gain_eq).symm⟩

theorem wrap {g : P → GeoVec} (l : LiftsOn g U) :
    LiftsOn (fun t => (s t).wrap (z t) (g t)) U :=
  .pi fun i => ((h.bar.2.apply i).div h.chair.menu.ell
    (fun _ ht => (h.night _ ht).ell_pos.ne')).smul (l.apply i)

theorem paper (f : ∀ t ∈ U, (E[t]).Output auxTop (a t)) (l : Aux.Joint a U) :
    Vars.Joint (fun t => T[t] (a t)) U := by
  have j := Net.rows ⟨h.chair, h.cells, l.y.X, fun t ht =>
    ⟨_, _, _, _, (h.night t ht).strand (f t ht).fits.X⟩⟩
  refine j.add (slots_joint l.y.nu (h.wrap l.geo) ?_)
  have pl t ht := (h.night t ht).seed_plain
  have d := SingleTheory.moves.rDil_joint pl h.lead.bud.X
  have k := liftsOn_budPair (fun t ht => (f t ht).fits.X.plain (h.night t ht).bed)
    (fun t ht => SingleTheory.moves.rDil.plain (pl t ht)) l.y.X d h.lead.bud.lam
  cases lock
  · exact l.y.b
  · exact (k.sub l.y.b).div h.bar.1 (fun _ ht => (h.night _ ht).sigma.1.ne')

theorem out (f : ∀ t ∈ U, F[t] (a t)) (l : Aux.Joint a U) (k : ∀ t ∈ U, Price q (a t)) :
    Aux.Joint (fun t => L[t] (a t)) U :=
  CellarTheory.out_joint (fun t ht => ⟨_, _, (h.night t ht).ready_up, f t ht⟩) h.lead l k _

theorem turn {a : P → Word} (l : LiftsOn a U) :
    Aux.Joint (fun t => (E[t]).swivel (a t)) U :=
  ⟨{ (Bud.Joint.zero (U := U)) with
      X := (h.lead.bud.X.actions (fun _ ht => (h.night _ ht).seed_plain)).freq l },
    .const _, .const _⟩

theorem coin (f : ∀ t ∈ U, (E[t]).Output auxTop (a t))
    (l : Aux.Joint a U) (k : ∀ t ∈ U, Price q (a t)) :
    Aux.Joint (fun t => C[t] (a t)) U := by
  have b t ht := (h.night t ht).ticket_fit (f t ht)
  have p t ht := (h.night t ht).ticket_price (f t ht) (k t ht)
  let y t := (s t).answer (r t) (sat t) (z t) lock (T[t] (a t))
  have j : Vars.Joint y U := h.answer b (h.paper f l) p h.open_
  have g t ht := (h.night t ht).works.fits (b t ht)
  have d t ht := (h.night t ht).works.price (b t ht) (p t ht)

  have u : Aux.Joint (fun t => (s t).dress (z t) (0, y t)) U :=
    ⟨whiff_joint (fun t ht => ⟨_, _, _, (h.night t ht).toStove, carry_zero (g t ht) (d t ht)⟩)
      h.chair h.cells (.const _) j, h.wrap j.geo, .const _⟩
  refine u.add (h.turn (l.sub (h.out (fun t ht => ?_) u
    (fun t ht => (h.night t ht).dress_price (g t ht) (d t ht)))).phase)
  exact (CellarTheory.sky (h.night t ht).deck (Bool.false_le _)).mono
    ((h.night t ht).dressed (has_zero (g t ht))).fits (Bool.false_le _) le_rfl

theorem tune {x : P → Sheaf}
    (f : ∀ t ∈ U, Sheaf.Fits (E[t]).can primary auxTop (x t))
    (l : Sheaf.Joint x U) (k : ∀ t ∈ U, Price q (x t)) :
    Aux.Joint (fun t => S[t] (x t)) U := by
  have j : Sheaf.Joint (fun t => (E[t]).mixed (x t)) U :=
    Stem.sieveL (U := {t : P × Word × Sp | t.1 ∈ U ∧ IntWord t.2.1})
      (m := fun t => E[t.1]) (h.lead.flag.comp (.fst .id) fun _ m => m.1)
      (fun i t m => (h.night t.1 m.1).deck.valid.basic.flag_int i)
      (.fst (.snd .id)) (fun _ m => m.2) (x := fun t => x t.1) (r := fun t => t.2.2) l
  have g := h.half (fun t ht => (h.night t ht).ready_up.sieve (f t ht))
    (fun _ _ => Stem.sieve_image) j (fun t ht => Stem.sieve_price (k t ht))
  exact ⟨{ (Bud.Joint.zero (U := U)) with X := g }, .const _, .pi
    (liftsOn_phaseTap (fun t ht => (f t ht).plain ((h.night t ht).deck.buffered le_rfl))
      (fun _ ht => (h.night _ ht).seed_plain) l h.lead.bud.X (.const _))⟩

theorem joint (f : ∀ t ∈ U, F[t] (a t))
    (l : Aux.Joint a U) (k : ∀ t ∈ U, Price q (a t)) :
    Aux.Joint (fun t => (E[t]).back primary lock (a t)) U := by
  have d := l.sub (h.out f l k)
  have g := h.tune (fun t ht => ((f t ht).sub ((h.night t ht).test.out lock (f t ht))).X)
    d.y.X (fun t ht => ((h.night t ht).first_price (f t ht) (k t ht)).1.2.2.2.2.2)
  have n t ht := (h.night t ht).remnant (f t ht)
  have j := d.sub (h.out (fun t ht => (n t ht).1) g
    (fun t ht => (h.night t ht).sideline_price (f t ht) (k t ht)))
  have v := h.coin (fun t ht => (n t ht).2.1) j
    (fun t ht => (h.night t ht).remnant_price (f t ht) (k t ht))
  exact ((l.add g).add v).congr
    fun t ht => ((h.night t ht).receipted (h.night t ht) (f t ht)).symm

end Showbill
end Seat
end

/-!
## Release

Completion of the transfer from the chart to packet equations.
-/

section
open ZoomCalc

open Pack

open Engine
variable [Request] [Design] [Block] [Loom]
variable [Through]
variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [LinChangeTheory] [KIPTheory] [MomentTheory]
variable [RibbonTheory] [IntegrationTheory] [GenericTheory]
variable [FitTheory] [ElemTheory] [CellarTheory]
variable [WardLaw] [HighCellarTheory] [ChaseTheory] [AFTheory]
variable [ArcTheory] [BarTheory]
variable [SingleTheory] [Degree.PairTheory]
variable [TransferTheory] [FilterTheory]

theorem releaseProvider : ReleaseTheory where
  ember h := h.kindle.emberFacts
  flicker h l u := Seat.Stove.flicker ⟨h.kindle, l, u⟩
  playbook h g := Seat.Gig.playbook ⟨h, g⟩
  joint h g l z c _ _ f j k _ w := Seat.Showbill.joint
    ⟨c, (fun t ht => Seat.Gig.grand ⟨h t ht, g t ht⟩ w), w, l, z⟩ f j k

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.releaseProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
