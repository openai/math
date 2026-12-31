module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AverageMore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousTransfer

/-!
# Aggregation of hubs and spindles

Spindle assembly needs most cells transporting correctly along each radix
of interest. For the nodes themselves we demand eventual correctness of
all cells (good degree bounds).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter
open scoped Ac

variable {I : Type}

/-- A grid of hubs, across rows and cells. -/
abbrev HubGrid (R : I → Arith) (ι : I → Type) := ∀ i, ι i → Hub (R i)

variable {U : UFrame I} {R : I → Arith} {S : Arith} {ι : I → Type}

namespace HubGrid

abbrev X (x : HubGrid R ι) : Grid R ι := fun i j => (x i j).X

def Works (x : HubGrid R ι) (U : UFrame I) (A : ∀ i, Palettes (R i))
    (K : I → Set GField) (r w : ℝ) : Prop :=
  ∀ᶠ i in U.f, ∀ j, (x i j).Works (A i) (K i) r w

theorem Works.good {x : HubGrid R ι} {A K r w} (h : x.Works U A K r w) :
    x.X.Good U where
  neutral := h.mono fun _ hi j => (hi j).neutral
  bounded := ⟨_, h.mono fun _ hi j => (hi j).rank.le⟩

end HubGrid

/-- Data for spindle assembly: hubs with transition arrows. -/
structure Splice (R : I → Arith) (ι : I → Type) where
  grid : ℝ → HubGrid R ι
  move : ℝ → ℝ → Ix → Agg.Perm ι
  rad (w v : ℝ) : Ix → (grid w).X.Arrows (grid v).X

/-- Assembly requirements. -/
structure Splice.Valid (s : Splice R ι) (U : UFrame I) (A : ∀ i, Palettes (R i))
    (K : I → Set GField) (r : ℝ) : Prop where
  pos : 0 < r
  works {w} : 0 ≤ w → (s.grid w).Works U A K r w
  steps {w v e} : Hop w v e → Most U.f fun i j =>
    let k := s.move w v e i j
    (s.grid w i j).Steps (s.grid v i k) (K i) e (s.rad w v e i j k)
  id {w} : 0 ≤ w → Most U.f fun i j =>
    s.move w w 0 i j = j ∧ s.rad w w 0 i j j = aid _
  seq {w v u e d} : Hop w v e → Hop v u d → Most U.f fun i j =>
    let k := s.move w v e i j
    let l := s.move w u (e + d) i j
    s.move v u d i k = l ∧
      s.rad w v e i j k ≫ₐ s.rad v u d i k l = s.rad w u (e + d) i j l

namespace Agg

variable (a : Agg U R S ι)

@[instance_reducible] def hub (x : HubGrid R ι) : Hub S :=
  Hub.lim a.p (fun i => (a.avg i).hub (x i))

@[instance_reducible] def spindle (s : Splice R ι) : Spindle S where
  node w := (a.hub (s.grid w)).toNode
  slot w := (a.hub (s.grid w)).slot
  rad w v e := a.map _ _ (s.move w v e) (s.rad w v e)

end Agg

/-- Finite stability of hubs. -/
class Avg.HubAPI : Prop where
  amp {R : Arith} [NeutralTensor R] {A : Palettes R} {K r w} {x : Hub R} {Z : R.Bundle} :
    A.Ready K → x.Works A K r w → Z.Neutral →
    (x.amp Z).Works A K (Z.rank * r) w
  bip {R : Arith} {A : Palettes R} {K r r' w} {x y : Hub R} :
    A.Ready K → x.Works A K r w → y.Works A K r' w →
    (x.bip y).Works A K (r + r') w
  avg {R : Arith} [NeutralTensor R] {A : Palettes R} {K r w} {ι : Type} {x : ι → Hub R}
    {a : Avg R ι} :
    A.Ready K → (∀ i, (x i).Works A K r w) → a.Valid → (a.hub x).Works A K r w

namespace Agg

/-- Inputs for assembly. -/
structure CanAssemble (a : Agg U R S ι) (A : ∀ i, Palettes (R i))
    (K : I → Set GField) (B : Palettes S) (L : Set GField) : Prop where
  ready : a.Ready
  reaches : Palettes.Reaches a.p A K B L
  laws : a.Laws
  transfer : HubTransfer a.p A K B L
  hubs {r w} {x : HubGrid R ι} :
    x.Works U A K r w →
    ∀ᶠ i in U.f, ((a.avg i).hub (x i)).Works (A i) (K i) r w

variable {a : Agg U R S ι} {A K B L}

theorem canAssemble [API] [HubTransferAPI] [Avg.HubAPI]
    (hr : a.Ready) (hp : Palettes.Reaches a.p A K B L) :
    a.CanAssemble A K B L where
  ready := hr
  reaches := hp
  laws := API.laws _ hr
  transfer := HubTransferAPI.transfer hp
  hubs hx := hx.mono fun i h => by
    have := hr.neutralTensor i
    exact Avg.HubAPI.avg (hp.src i) h (hr.valid i)

namespace CanAssemble

variable (d : a.CanAssemble A K B L)
include d

variable {r w : ℝ} {x : HubGrid R ι}

theorem hub (hx : x.Works U A K r w) : (a.hub x).Works B L r w :=
  d.transfer.lim (d.hubs hx)

theorem cut_L (hx : x.Works U A K r w) {e} (he : 0 ≤ e) :
    a.Cut x.X (fun i j => (x i j).L e) ((a.hub x).L e) where
  good := hx.good
  ui := d.laws.ui hx.good
  cut := (d.transfer.traced (d.hubs hx) _).L he

theorem cut_slot (hx : x.Works U A K r w) {F} (hF : F ∈ L) (f) :
    a.Cut x.X (fun i j => (x i j).slot F f) ((a.hub x).slot F f) where
  good := hx.good
  ui := d.laws.ui hx.good
  cut := (d.transfer.traced (d.hubs hx) _).slot hF f

/-- Transport of node transitions on high-density sets. -/
theorem steps {s v : ℝ} {y : HubGrid R ι}
    (hx : x.Works U A K r w) (hy : y.Works U A K s v) {e : Ix} (he : 0 ≤ e)
    {σ : Perm ι} {f : x.X.Arrows y.X}
    (h : Most U.f fun i j => (x i j).Steps (y i (σ i j)) (K i) e (f i j (σ i j))) :
    (a.hub x).Steps (a.hub y) L e (a.map x.X y.X σ f) where
  link :=
    { epic := d.laws.epic hx.good hy.good (h.mono fun _ _ h => h.link.epic)
      ker := d.laws.ker_eq (d.cut_L hx he) hy.good (h.mono fun _ _ h => h.link.ker)
      push he' :=
        d.laws.push_eq (d.cut_L hx (add_nonneg he he')) (d.cut_L hy he')
          (h.mono fun _ _ h => h.link.push he') }
  push {F} hF g := by
    have hF' : Most U.f fun i (_ : ι i) => F ∈ K i :=
      Most.all <| (d.reaches.fields hF).mono fun _ h _ => h
    exact d.laws.push_eq (d.cut_slot hx hF g) (d.cut_slot hy hF g)
      ((h.and hF').mono fun _ _ h => h.1.push h.2 g)

/-- Spindle assembly. -/
theorem spindle {s : Splice R ι} (h : s.Valid U A K r) :
    (a.spindle s).Valid B L r := by
  have hw {w} (hw : 0 ≤ w) := d.hub (h.works hw)
  have step {w v e} (he : Hop w v e) :=
    d.steps (h.works he.src) (h.works he.tgt) he.nn (h.steps he)
  exact {
    pos := h.pos
    holds := hw
    shaft := {
      node hw' := (hw hw').toValid
      link he := (step he).link
      id hw' := d.laws.map_id _ _ (h.works hw').good (h.id hw')
      comp he he' := d.laws.map_seq _ _ _ _ _ _
        (h.works he.src).good (h.works he.tgt).good (h.works he'.tgt).good (h.seq he he')
    }
    push he hF f := (step he).push hF f
  }

end CanAssemble

end Agg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
