module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.EngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Glow.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Engine.Tape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Note
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Normalization and rigidity

* Newton correction and its limit, with no cost in width, and slice
  prices retained.
* The gear facts for a single mixed transformation: near-identity,
  contact and invertibility.
* Gauge rigidity for splicing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped KArith

section
open ZoomCalc Set

variable [Zoom]

/-! ## Newton states -/

section Solve
open Filter

variable {P : ScheduleZ (Label K)} {b p q : ℝ}
variable {c : K} {x : Label K} {A : Gauge} {f : Note} {k : Patch} {g : Graph}

abbrev State := Label K → Cell × K

namespace State

def gauge (u : State) : Gauge := fun x => (u x).1
def adj (u : State) : Note := fun x => (u x).2

def miss (A : Gauge) (f : Note) (g : Graph) (u : State) (x : Label K) :=
  f x + u.adj (A.face x) - u.gauge.push g (x,0)

def tilt (g : Graph) (u : State) (x : Label K) :=
  ((u.gauge.push g).slope (x,0))

def defect (A : Gauge) (f : Note) (g : Graph) (u : State) (x : Label K) :=
  (miss A f g u x, tilt g u x)

def start (A : Gauge) : State := fun x => (A x,0)

end State

open State

structure Frame (P : ScheduleZ (Label K)) (b : ℝ) (A : Gauge) (k : Patch) (u : State) :
    Prop where
  safe : Safe P b A u.gauge
  wage : Wage P u.adj
  allowed : ∀ x ∈ P.dom, Allowed k u.adj x
  anchor : k = none → ∀ x ∈ P.dom, u.gauge.anchored x

def move (A : Gauge) (u : State) (v l : Note) (w : Label K → NK) : State :=
  fun x => (u.gauge x + mix A v w x, u.adj x - l x)

variable {u z : State} {v l : Note} {w : Label K → NK}

/-! ## Newton steps -/

theorem allowed_zero : Allowed k 0 x := by
  cases k
  · exact fun _ _ => rfl
  · exact fun _ => rfl

theorem allowed_sub {l' : Note} (h : Allowed k l x) (h' : Allowed k l' x) :
    Allowed k (fun x => l x-l' x) x := by
  cases k
  · exact fun a d => congrArg₂ _ (h a d) (h' a d)
  · exact fun hx => sub_eq_zero.mpr ((h hx).trans (h' hx).symm)

theorem delta_move :
    (fun x => (move A u v l w).gauge x-u.gauge x) = mix A v w :=
  funext fun _ => add_sub_cancel_left _ _

variable {σ : Label K → Label K} {B : Type} [Prices B]

theorem slice_pull (hσ : MapsTo σ P.dom P.dom) (hi : InvOn σ A.face P.dom P.dom)
    {F : Label K → B} (h : Slice P p F c) :
    Slice P p (fun x => F (σ x)) c :=
  fun _ hx hx' => h _ (hσ hx) ((congrArg Label.c (hi.2 hx)).trans hx')

theorem relax {F : Label K → B} (h : Slice P p F c) (hqp : q ≤ p) :
    Slice P q F c := fun _ hx hx' => (h _ hx hx').mono hqp

namespace Setup

variable (H : Setup P b A f k g)
include H

theorem frame_move (hu : Frame P b A k u)
    (hv : Wage P v) (hl : Wage P l) (hw : Wage P w)
    (h : ∀ x ∈ P.dom, Allowed k l x ∧ (k = none → v x.anchor = 0))
    (pv : ∀ c, Slice P (9e9*b) v c) (pw : ∀ c, Slice P (9e9*b) w c) :
    Frame P b A k (move A u v l w) where
  safe := by
    refine ⟨hu.safe.wage.add (H.stage.mix_wage hv hw),fun x hx => ?_⟩
    change Price _ (u.gauge x + mix A v w x - A x)
    rw [add_sub_right_comm]
    exact (hu.safe.small x hx).add (H.stage.mix_small (pv _) (pw _) x hx rfl)
  wage := hu.wage.sub hl
  allowed x hx := allowed_sub (hu.allowed x hx) (h x hx).1
  anchor hk x hx := by
    change u.gauge.a x.anchor + (mix A v w x.anchor).1 = 0
    rw [hu.anchor hk x hx,zero_add,H.fresh hk]
    simp [mix,Gauge.zero_face,Gauge.d,(h x hx).2 hk]

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem effect (hu : Frame P b A k u)
    (hz : Frame P b A k (move A u v l w))
    (hv : Wage P v) (hw : Wage P w)
    (pv : Slice P p v c) (pl : Slice P p l c) (pw : Slice P p w c) :
    let z := move A u v l w
    Step P b A z.gauge u.gauge v w c p ∧
    Slice P p (fun x => z x - u x) c ∧
    Slice P (p-303*b) (fun x => tilt g z x - tilt g u x) c ∧
    Slice P (p+7e9*b) (fun x => miss A f g z x -
      (miss A f g u x - (difZ v (A.face x) (f.X (A.face x)) + l (A.face x)))) c := by
  intro z
  have hs : Step P b A z.gauge u.gauge v w c p :=
    ⟨hz.safe,hu.safe,delta_move,hv,hw,pv,pw⟩
  have hd : Slice P p (fun x => z.gauge x - u.gauge x) c := by
    rw [hs.eqn]
    exact H.stage.mix_small pv pw
  refine ⟨hs,fun x hx hc => (hd x hx hc).pair ?_, fun x hx hc =>
    (H.stage.stable hz.safe hu.safe hd x hx hc).snd, fun x hx hc => ?_⟩
  · change Price p (u.adj x - l x - u.adj x)
    rw [sub_right_comm, sub_self,zero_sub]
    exact (pl x hx hc).neg
  · have h := (H.stage.change_value hs x hx hc).neg
    dsimp only [miss]
    rw [show z.adj (A.face x) = u.adj (A.face x) - l (A.face x) from rfl]
    convert h using 1
    dsimp only
    karith

/-- Improve the value, using the first String. -/
theorem value_step (hu : Frame P b A k u)
    (hd : ∀ c, Slice P (1e10*b) (defect A f g u) c) :
    ∃ y, Frame P b A k y ∧
      ∀ c p, Slice P p (defect A f g u) c →
        Slice P (p-b) (fun x => y x - u x) c ∧
        Slice P (p+b) (miss A f g y) c ∧ Slice P (p-304*b) (tilt g y) c := by
  obtain ⟨a,ha,hs⟩ := H.strings
  obtain ⟨s,hm,hi⟩ := H.foot.back
  have hw : Wage P (miss A f g u) :=
    (H.note.add (hu.wage.pull H.foot.forward)).sub (H.stage.terrace hu.safe).base
  obtain ⟨v,l,hv,hl,he,hp⟩ := hs.value _ (hw.pull hm) (fun x hx =>
    (hd _ _ (hm.maps hx) rfl).fst.mono (by price [H.fee]))
  have take c p (h : Slice P p (defect A f g u) c) :
      Slice P (p-b) v c ∧ Slice P (p-b) l c := by
    obtain ⟨pv,pl⟩ := hp p c (slice_pull hm.maps hi fun x hx hc => (h x hx hc).fst)
    exact ⟨relax pv (by price [ha]),relax pl (by price [ha])⟩
  let y := move A u v l 0
  have hy : Frame P b A k y :=
    H.frame_move hu hv hl (.const 0) (fun x hx => (he x hx).2)
      (fun c => relax (take c _ (hd c)).1 (by price [H.fee])) (fun _ _ _ _ => Price.zero)
  refine ⟨y,hy,fun c p h => ?_⟩
  obtain ⟨pv,pl⟩ := take c p h
  obtain ⟨_,pd,pt,pm⟩ := H.effect hu hy hv (.const 0) pv pl (fun _ _ _ => Price.zero)
  refine ⟨pd,fun x hx hc => ?_,fun x hx hc => ?_⟩
  · have hf := pm x hx hc
    have e := (he (A.face x) (H.stage.face_mem hx)).1
    rw [hi.1 hx] at e
    dsimp only at hf
    rw [e,sub_self,sub_zero] at hf
    exact hf.mono (by price [H.fee])
  · rw [← sub_add_cancel (tilt g y x) (tilt g u x)]
    exact ((pt x hx hc).mono (by price [])).add ((h x hx hc).snd.mono (by price [H.fee]))

/-- Newton step gaining one fee in defect price. -/
theorem improve (hu : Frame P b A k u)
    (hd : ∀ c, Slice P (1e10*b) (defect A f g u) c) :
    ∃ z, Frame P b A k z ∧
      ∀ c p, Slice P p (defect A f g u) c →
        Slice P (p-305*b) (fun x => z x - u x) c ∧ Slice P (p+b) (defect A f g z) c := by
  obtain ⟨y,hy,take⟩ := H.value_step hu hd
  obtain ⟨a,ha,hs⟩ := H.strings
  obtain ⟨s,hm,hi⟩ := H.foot.back
  have wt : Wage P (fun x => -tilt g y x) := (H.stage.terrace hy.safe).slope.base.neg
  have pt (x) (hx : x ∈ P.dom) : Price 0 (-tilt g y x) :=
    (((take _ _ (hd x.c)).2.2 x hx rfl).mono (by price [H.fee])).neg
  obtain ⟨w,hw,he,hp⟩ := hs.normal _ _ ((H.stage.terrace H.stage.safe).hess.pull hm)
    (fun _ hx => H.hess _ (hm.maps hx)) (wt.pull hm) (fun _ hx => pt _ (hm.maps hx))
  have pw c p (h : Slice P p (defect A f g u) c) : Slice P (p-305*b) w c :=
    relax (hp (p-304*b) c (slice_pull hm.maps hi fun x hx hc => ((take c p h).2.2 x hx hc).neg))
      (by price [ha])
  let z := move A y 0 0 w
  have hz : Frame P b A k z :=
    H.frame_move hy (.const 0) (.const 0) hw (fun _ _ => ⟨allowed_zero,fun _ => rfl⟩)
      (fun _ _ _ _ => Price.zero) (fun c => relax (pw c _ (hd c)) (by price [H.fee]))
  refine ⟨z,hz,fun c p h => ?_⟩
  obtain ⟨pd,pm,_⟩ := take c p h
  obtain ⟨step,pd',_,pm'⟩ := H.effect hy hz (.const 0) hw
    (fun _ _ _ => Price.zero) (fun _ _ _ => Price.zero) (pw c p h)
  constructor
  · intro x hx hc
    dsimp only
    rw [← sub_add_sub_cancel _ (y x)]
    exact (pd' x hx hc).add ((pd x hx hc).mono (by price [H.fee]))
  intro x hx hc
  have ps := H.stage.change_slope step x hx hc
  dsimp only at ps
  have e := he (A.face x) (H.stage.face_mem hx)
  rw [hi.1 hx] at e
  rw [e, sub_neg_eq_add, tilt, sub_add_cancel] at ps
  have hd' : Price (p+b) (miss A f g z x - miss A f g y x) := by
    have h' := pm' x hx hc
    simp only [show (0 : Note) = fun _ => 0 from rfl,difZ_const,add_zero,sub_zero] at h'
    exact h'.mono (by price [H.fee])
  refine Price.pair ?_ (ps.mono (by price [H.fee]))
  simpa only [sub_add_cancel] using hd'.add (pm x hx hc)

end Setup

theorem start_defect (x : Label K)
    (h : Price p ((A.push g).jet x - (f x,0))) :
    Price p (defect A f g (start A) x) := by
  have h₁ : Price p (f x - A.push g (x,0)) := h.fst.sub_symm
  have h₂ : Price p ((A.push g).slope (x,0) - 0) := h.snd
  rw [sub_zero] at h₂
  change Price p (f x + 0 - A.push g (x,0),_)
  rw [add_zero]
  exact h₁.pair h₂

/-- Sequence estimates. -/
structure Track (P : ScheduleZ (Label K)) (b : ℝ) (A : Gauge) (f : Note) (k : Patch)
    (g : Graph) (s : ℕ → State) : Prop where
  base : s 0 = start A
  frame : ∀ n, Frame P b A k (s n)
  gain : ∀ n c p, Slice P p (defect A f g (s n)) c →
    Slice P (p-305*b) (fun x => s (n+1) x - s n x) c ∧
    Slice P (p+b) (defect A f g (s (n+1))) c

omit [Zoom] in
theorem steps {α : Type} (R : α → α → Prop) (ok : α → Prop)
    (h : ∀ x, ok x → ∃ y, ok y ∧ R x y) {x₀ : α} (h₀ : ok x₀) :
    ∃ s : ℕ → α, s 0 = x₀ ∧ (∀ n, ok (s n)) ∧ ∀ n, R (s n) (s (n+1)) := by
  choose next hn hr using h
  let u : ℕ → Subtype ok := Nat.rec ⟨x₀,h₀⟩ (fun _ x => ⟨next x.val x.property,hn _ _⟩)
  exact ⟨fun n => (u n).val,rfl,fun n => (u n).property,fun n => hr _ (u n).property⟩

theorem Setup.track [ArcTheory] [TransferTheory] [FilterTheory]
    (H : Setup P b A f k g) : ∃ s, Track P b A f k g s := by
  let ok (u : State) := Frame P b A k u ∧ ∀ c, Slice P (1e10*b) (defect A f g u) c
  let R (u z : State) := ∀ c p, Slice P p (defect A f g u) c →
        Slice P (p-305*b) (fun x => z x - u x) c ∧ Slice P (p+b) (defect A f g z) c
  have nr u (hu : ok u) : ∃ z, ok z ∧ R u z := by
    obtain ⟨z,hz,r⟩ := H.improve hu.1 hu.2
    exact ⟨z,⟨hz,fun c => relax (r c _ (hu.2 c)).2 (by price [H.fee])⟩,r⟩
  have hb : ok (start A) := by
    refine ⟨⟨H.stage.safe,.const 0,fun _ _ => allowed_zero,fun hk x _ => ?_⟩,
      fun _ x hx _ => start_defect x (H.jet x hx)⟩
    rw [H.fresh hk]
    rfl
  obtain ⟨s,hz,hs,hg⟩ := steps R ok nr hb
  exact ⟨s,hz,fun n => (hs n).1,hg⟩

/-! ## Limit -/

namespace Track

variable {s : ℕ → State}
variable (ht : Track P b A f k g s) (H : Setup P b A f k g)
include ht H

theorem late (q : ℝ) : ∃ n, ∀ c, Slice P q (defect A f g (s n)) c := by
  have it (c) (n : ℕ) : Slice P (1e10*b+n*b) (defect A f g (s n)) c := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_mul,add_zero,ht.base]
      exact fun x hx _ => start_defect x (H.jet x hx)
    | succ n ih => exact relax (ht.gain n c _ ih).2 (by price [])
  obtain ⟨n,hn⟩ := exists_nat_gt (q/b)
  exact ⟨n,fun c => relax (it c n) (by price [H.fee,(div_lt_iff₀ H.fee).mp hn])⟩

theorem tail {n i : ℕ} (h : Slice P p (defect A f g (s n)) c) (hi : n ≤ i) :
    Slice P (p-305*b) (fun x => s i x - s n x) c ∧ Slice P p (defect A f g (s i)) c := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨fun x _ _ => by dsimp only; rw [sub_self]; exact .zero, h⟩
  | succ i _ ih =>
    obtain ⟨hc,hd⟩ := ht.gain _ _ _ ih.2
    refine ⟨fun x hx he => ?_,relax hd (by price [H.fee])⟩
    dsimp only
    rw [← sub_add_sub_cancel _ (s i x)]
    exact (hc x hx he).add (ih.1 x hx he)

theorem limit_state : ∃ u : State, ∀ x ∈ P.dom, LimZ atTop (fun n => s n x) (u x) := by
  have claim (x) (hx : x ∈ P.dom) : PriceCauchy (fun n => s n x) := by
    intro q
    obtain ⟨n,hn⟩ := ht.late H (q+305*b)
    refine ⟨n,fun i hi j hj => ?_⟩
    dsimp only
    rw [← sub_add_sub_cancel _ (s n x)]
    exact (((ht.tail H (hn x.c) hi).1 x hx rfl).add
      ((ht.tail H (hn x.c) hj).1 x hx rfl).sub_symm).mono (by price [])
  exact ⟨fun x => Classical.epsilon (LimZ atTop (fun n => s n x)),
    fun x hx => Classical.epsilon_spec (claim x hx).complete⟩

variable (hu : ∀ x ∈ P.dom, LimZ atTop (fun n => s n x) (u x))
include hu

theorem error {n : ℕ} (h : Slice P p (defect A f g (s n)) c) :
    Slice P (p-305*b) (fun x => u x-s n x) c :=
  fun x hx he => (hu x hx).sub_price ((eventually_ge_atTop n).mono
    fun _ hi => (ht.tail H h hi).1 x hx he)

theorem limit_frame [ArcTheory] : Frame P b A k u := by
  have hw : Wage P u := by
    refine Wage.limit fun q => ?_
    obtain ⟨n,hn⟩ := ht.late H (q+305*b)
    exact ⟨s n,(ht.frame n).safe.wage.pair (ht.frame n).wage,
      fun x hx => (ht.error H hu (hn x.c) x hx rfl).sub_symm.mono (by price [])⟩
  refine ⟨⟨hw.fst,fun x hx => (hu x hx).fst.sub_price
    (.of_forall fun n => (ht.frame n).safe.small x hx)⟩, hw.snd, ?_, ?_⟩
  · intro x hx
    cases k with
    | none =>
      intro a d
      exact (hu (x.atAng a d) (H.fiber hx rfl)).snd.uniq ((hu x hx).snd.congr
        (.of_forall fun n => ((ht.frame n).allowed x hx a d).symm))
    | some _ =>
      intro hx'
      exact (hu x hx).snd.uniq ((LimZ.const 0).congr
        (.of_forall fun n => ((ht.frame n).allowed x hx hx').symm))
  · intro hk x hx
    exact (hu x.anchor (H.fiber hx rfl)).fst.fst.uniq ((LimZ.const 0).congr
      (.of_forall fun n => ((ht.frame n).anchor hk x hx).symm))

omit ht H hu in
theorem jet_defect (h : Price p (defect A f g u x)) :
    Price p ((u.gauge.push g).jet x - (f x + u.adj (A.face x),0)) := by
  simp only [Graph.jet,Prod.mk_sub_mk,sub_zero]
  exact (show Price p (_ - _) from h.fst).sub_symm.pair h.snd

theorem solved [ArcTheory] (x : Label K) (hx : x ∈ P.dom) :
    (u.gauge.push g).jet x = (f x + u.adj (A.face x),0) := by
  refine eq_of_price fun q => ?_
  obtain ⟨n,hn⟩ := ht.late H (q+1000*b)
  have he := ht.error H hu (hn x.c)
  have hg : Slice P ((q+1000*b)-305*b) (fun x => u.gauge x - (s n).gauge x) x.c :=
    fun _ hx hc => (he _ hx hc).fst
  have hs := H.stage.stable (ht.limit_frame H hu).safe (ht.frame n).safe hg x hx rfl
  rw [← sub_add_sub_cancel _ (((s n).gauge.push g).jet x)]
  refine (hs.mono (by price [H.fee])).add ?_
  rw [← sub_add_sub_cancel _ (f x + (s n).adj (A.face x),0)]
  refine ((jet_defect (hn x.c x hx rfl)).mono (by price [H.fee])).add ?_
  rw [Prod.mk_sub_mk,add_sub_add_left_eq_sub,sub_self]
  exact ((he _ (H.stage.face_mem hx) rfl).sub_symm.snd.mono (by price [H.fee])).pair .zero

end Track

public theorem solve [ArcTheory] [TransferTheory] [FilterTheory] (H : Setup P b A f k g) :
    Output P b A f k g := by
  obtain ⟨s,ht⟩ := H.track
  obtain ⟨u,hu⟩ := ht.limit_state H
  have hr := ht.limit_frame H hu
  refine ⟨u.gauge,u.adj,hr.safe.wage,hr.wage,fun x hx =>
    ⟨ht.solved H hu x hx,hr.allowed x hx,fun hk => hr.anchor hk x hx⟩,?_⟩
  intro p c hp x hx hc
  have hd : Slice P p (defect A f g (s 0)) c := by
    rw [ht.base]
    exact fun x hx hc => start_defect x (hp x hx hc)
  have he := ht.error H hu hd x hx hc
  dsimp only at he
  rw [ht.base] at he
  change Price _ (u.gauge x-A x,u.adj x-0) at he
  rw [sub_zero] at he
  exact he.mono (by price [H.fee])

end Solve

/-! ## Gear: ordinary size calculus -/

open ZoomCalc.Cart

-- Typeclass search shortcuts for the gear calculations.

@[reducible] local instance : Module K (Label K) := inferInstance
@[reducible] local instance : Cart (Label K) := inferInstance
@[reducible] local instance : Module K (Cylinder K) := inferInstance
@[reducible] local instance : Cart (Cylinder K) := inferInstance

variable {A B R S : Type} {b : ℝ} {d e : K} {D : Set K} {z : Cylinder K}

section
variable [GenericTheory]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem unit_pi {j : ℕ} {x : Fin j → A} (h : ∀ i, size (x i) ≤ 1) : size x ≤ 1 :=
  size_le_iff.mpr ⟨zero_le_one,fun i => (size_le_iff.mp (h i.1)).2 i.2⟩

theorem sm_add {x y : A} (hx : size x ≤ d) (hy : size y ≤ e) :
    size (x+y) ≤ d+e :=
  (size_add_le x y).trans (add_le_add hx hy)

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem sm_fst {x : A × B} (h : size x ≤ d) : size x.1 ≤ d :=
  size_le_iff.mpr ⟨(size_le_iff.mp h).1,fun i => (size_le_iff.mp h).2 (Sum.inl i)⟩

theorem sm_snd {x : A × B} (h : size x ≤ d) : size x.2 ≤ d :=
  size_le_iff.mpr ⟨(size_le_iff.mp h).1,fun i => (size_le_iff.mp h).2 (Sum.inr i)⟩

theorem sm_pair {x : A} {y : B} (hx : size x ≤ d) (hy : size y ≤ d) : size (x,y) ≤ d := by
  refine size_le_iff.mpr ⟨(size_le_iff.mp hx).1,?_⟩
  rintro (i|i)
  · exact (size_le_iff.mp hx).2 i
  · exact (size_le_iff.mp hy).2 i

theorem sm_mul {x y : K} (hx : size x ≤ d) (hy : size y ≤ e) :
    size (x*y) ≤ d*e := by
  rw [size_k] at hx hy
  rw [size_k,abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem axes {c θ ψ : K} (hc : |c| ≤ 1) (hθ : |θ| ≤ 1) (hψ : |ψ| ≤ 1) :
    size ((c,0,(θ,ψ),0) : Label K) ≤ 1 := by
  rw [← size_k] at hc hθ hψ
  have hz : size (0 : K) ≤ 1 := by rw [size_zero]; exact zero_le_one
  exact sm_pair hc (sm_pair hz (sm_pair (sm_pair hθ hψ) hz))

end

structure Tiny [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    (b : ℝ) (D : Set K) (d : K) (F : Cylinder K → A) : Prop where
  width : Buffered b (bench D)
  paid : Paid b (bench D) F
  val {z : Cylinder K} : z ∈ bench D → size (F z) ≤ d
  unit {z v : Cylinder K} : z ∈ bench D → size v ≤ 1 → size (difZ F z v) ≤ d

namespace Tiny

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
variable {F G : Cylinder K → A}

theorem mono (h : Tiny b D d F) (hle : d ≤ e) : Tiny b D e F :=
  ⟨h.width,h.paid,fun hz => (h.val hz).trans hle,fun hz hv => (h.unit hz hv).trans hle⟩

theorem at_z (h : Tiny b D d F) (hz : z ∈ bench D) : HolAt F z := h.paid.holAt h.width hz

theorem congr (h : Tiny b D d F) (he : EqOn F G (bench D)) : Tiny b D d G := by
  refine ⟨h.width,h.paid.congr he,fun hz => he hz ▸ h.val hz,?_⟩
  intro z v hz hv
  have e : F =ᶠ[nhdsZ z] G := (disc_mem_nhdsZ b).mono fun _ hy => he (h.width hz hy)
  rw [← difZ_congr e]
  exact h.unit hz hv

variable [GenericTheory]

theorem const (hw : Buffered b (bench D)) (x : A) (hx : size x ≤ d) :
    Tiny b D d (fun _ => x) :=
  ⟨hw,.const x,fun _ => hx,fun _ _ => by rw [difZ_const,size_zero]; exact (size_nonneg _).trans hx⟩

theorem zero (hw : Buffered b (bench D)) (hd : 0 ≤ d) : Tiny b D d (fun _ => (0 : A)) :=
  const hw _ (by rwa [size_zero])

variable [ArcTheory]

theorem slope (h : Tiny b D d F) (hz : z ∈ bench D) (v) :
    size (difZ F z v) ≤ d * size v := by
  rcases (size_nonneg v).eq_or_lt with hv | hv
  · rw [size_eq_zero.mp hv.symm,difZ_dir_zero,size_zero,size_zero,mul_zero]
  have hu := h.unit (v:=(size v)⁻¹ • v) hz (by
    rw [size_smul,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne'])
  rw [(h.at_z hz).difZ_dir_smul,size_smul,abs_of_pos (inv_pos.mpr hv)] at hu
  exact (div_le_iff₀ hv).mp (by rwa [div_eq_inv_mul])

section
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]

theorem pair {G : Cylinder K → B} (h : Tiny b D d F) (g : Tiny b D d G) :
    Tiny b D d (fun z => (F z,G z)) := by
  refine ⟨h.width,h.paid.pair g.paid,fun hz => sm_pair (h.val hz) (g.val hz),fun hz hv => ?_⟩
  rw [(h.at_z hz).difZ_pair (g.at_z hz)]
  exact sm_pair (h.unit hz hv) (g.unit hz hv)

variable {p : Cylinder K → A × B}

theorem fst (h : Tiny b D d p) : Tiny b D d (fun z => (p z).1) := by
  refine ⟨h.width,h.paid.fst,fun hz => sm_fst (h.val hz),fun hz hv => ?_⟩
  rw [(h.at_z hz).difZ_fst]
  exact sm_fst (h.unit hz hv)

theorem snd (h : Tiny b D d p) : Tiny b D d (fun z => (p z).2) := by
  refine ⟨h.width,h.paid.snd,fun hz => sm_snd (h.val hz),fun hz hv => ?_⟩
  rw [(h.at_z hz).difZ_snd]
  exact sm_snd (h.unit hz hv)

end

section
variable [AddCommGroup R] [RepsGroup A R]

theorem add (h : Tiny b D d F) (g : Tiny b D e G) :
    Tiny b D (d+e) (fun z => F z + G z) := by
  refine ⟨h.width,h.paid.add g.paid,fun hz => sm_add (h.val hz) (g.val hz),fun hz hv => ?_⟩
  rw [(h.at_z hz).difZ_add (g.at_z hz)]
  exact sm_add (h.unit hz hv) (g.unit hz hv)

theorem neg (h : Tiny b D d F) : Tiny b D d (fun z => -F z) := by
  refine ⟨h.width,h.paid.neg,fun hz => ?_,fun hz hv => ?_⟩
  · rw [size_neg]
    exact h.val hz
  · rw [(h.at_z hz).difZ_neg,size_neg]
    exact h.unit hz hv

theorem sub (h : Tiny b D d F) (g : Tiny b D e G) :
    Tiny b D (d+e) (fun z => F z-G z) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

end

variable {L : Cylinder K → Cylinder K}

omit [GenericTheory] [ArcTheory] in
theorem paid_near (h : Tiny b D d (fun z => L z-z)) : Paid b (bench D) L :=
  (h.paid.add Paid.id).congr (fun _ _ => sub_add_cancel ..)

theorem slope_near (h : Tiny b D d (fun z => L z-z)) (hz : z ∈ bench D) (v) :
    size (difZ L z v - v) ≤ d * size v := by
  have hs := h.slope hz v
  rw [(h.paid_near.holAt h.width hz).difZ_sub HolAt.id,HasDifZ.id.difZ] at hs
  exact hs

variable {f g : Cylinder K → K}

theorem mul (h : Tiny b D d f) (k : Tiny b D e g) :
    Tiny b D (d*e+d*e) (fun z => f z * g z) := by
  refine ⟨h.width,h.paid.mul k.paid,fun hz => ?_,fun hz hv => ?_⟩
  · have he := sm_mul (h.val hz) (k.val hz)
    exact he.trans (le_add_of_nonneg_right ((size_nonneg _).trans he))
  · rw [(h.at_z hz).difZ_mul (k.at_z hz)]
    exact sm_add (sm_mul (h.unit hz hv) (k.val hz)) (sm_mul (h.val hz) (k.unit hz hv))

omit [ArcTheory] in
theorem jac_lower (h : Tiny b D d f) (hd : d ≤ 1/2) (hz : z ∈ bench D) :
    1/2 ≤ 1+f z := by
  have he := (h.val hz).trans hd
  rw [size_k,abs_le] at he
  karith [he]

omit [ArcTheory] in
theorem jac_ne (h : Tiny b D d f) (hd : d ≤ 1/2) (hz : z ∈ bench D) :
    1+f z ≠ 0 := (lt_of_lt_of_le (by karith) (h.jac_lower hd hz)).ne'

theorem jac_inv (h : Tiny b D d f) (hd : d ≤ 1/2) :
    Tiny b D 2 (fun z => (1+f z)⁻¹) := by
  refine ⟨h.width,?_,?_,?_⟩
  · simp only [← one_div]
    refine (Wage.const 1).div ((Wage.const 1).add h.paid) (q:=0) (fun z hz => ?_)
    have he := (h.val hz).trans hd
    rw [size_k] at he
    zprice +sign [he,h.jac_lower hd hz]
  · intro z hz
    have he := h.jac_lower hd hz
    rw [size_k,abs_inv,abs_of_pos (by karith [he]),inv_eq_one_div]
    exact (div_le_iff₀ (by karith [he])).mpr (by karith [he])
  · intro z v hz hv
    have he := h.jac_lower hd hz
    rw [(((HasDifZ.const 1).add ((h.at_z hz).hasDifZ v)).inv (h.jac_ne hd hz)).difZ,
      zero_add, size_k, abs_div, abs_neg, abs_of_nonneg (sq_nonneg (1+f z))]
    have : 1/4 ≤ (1+f z)^2 := by karith [he,he * he]
    exact (div_le_iff₀ (by karith [this])).mpr ((show |difZ f z v| ≤ 1/2 from by
      rw [← size_k]; exact (h.unit hz hv).trans hd).trans (by karith [this]))

end Tiny

/-! ## Light fields and direct map estimates -/

variable {C : Gauge}

namespace Light
variable (H : Light b d D C)
include H

theorem bench_width : Buffered b (bench D) := by
  rintro z ⟨hx,m,hm,hn⟩ y hy
  have he := mem_disc.mp hy
  refine ⟨H.width hx he.fst,m,hm,?_⟩
  rw [← disc_eq hn]
  exact he.snd.mono H.fee.le

omit H in
theorem bench_label :
    (ScheduleZ.iso b (bench D)).Map (.iso b (slab D)) Prod.fst where
  lifts := LiftsOn.id.fst
  maps _ hz := hz.1
  trial ha := ⟨ha.arc.fst,fun _ ht => (ha.maps ht).1,
    fun _ ht => (mem_disc.mp (ha.probe ht)).fst⟩
  pair hp := hp.rel.elim

variable [GenericTheory]

theorem c_tiny : Tiny b D 1 (fun z => z.1.c) := by
  refine ⟨H.bench_width,Paid.id.fst.fst,?_,?_⟩
  · intro z hz
    rw [size_k]
    exact H.small _ hz.1
  · intro z v hz hv
    have i : HasDifZ (fun x => x) z v v := .id
    unfold Label.c
    rw [i.fst.fst.difZ]
    exact sm_fst (sm_fst hv)

theorem normal_tiny : Tiny b D 3 (fun z => z.2) := by
  refine ⟨H.bench_width,Paid.id.snd,?_,?_⟩
  · rintro z ⟨_,m,hm,hn⟩
    have h := high_size.mpr (mem_disc.mp hn)
    have he : size (z.2-m) ≤ 1 := by zprice +sign [h]
    have := sm_add he hm
    rw [sub_add_cancel] at this
    exact this.trans (by karith)
  · intro z v hz hv
    have i : HasDifZ (fun x => x) z v v := .id
    rw [i.snd.difZ]
    exact (sm_snd hv).trans (by karith)

omit H [GenericTheory] in
theorem label_dif (F : Gauge) (z v : Cylinder K) :
    difZ (fun y => F y.1) z v = difZ F z.1 v.1 :=
  difZ_congr_line (.of_forall fun _ => rfl)

theorem low_d {x : Label K} (hx : x ∈ slab D) {v} (hv : size v ≤ 1) :
    size (difZ C x v) ≤ d := by
  simpa only [iterZ_succ,iterZ_zero] using
    H.low x hx 1 (by decide) (fun _ => v) (unit_pi fun _ => hv)

theorem input_tiny : Tiny b D d (fun z => C z.1) := by
  refine ⟨H.bench_width,H.paid.pull bench_label,?_,?_⟩
  · intro z hz
    simpa only [iterZ_zero] using
      H.low _ hz.1 0 (by decide) 0 (by rw [size_zero]; exact zero_le_one)
  · intro z v hz hv
    rw [label_dif]
    exact H.low_d hz.1 (sm_fst hv)

variable [ArcTheory]

theorem u_tiny : Tiny b D 4 C.u :=
  (H.normal_tiny.fst.sub H.input_tiny.snd.snd).mono (by karith [H.cap])

theorem eval_tiny {Y : Cylinder K → Cell} (hy : Tiny b D d Y) :
    Tiny b D (15*d) (fun z => Gauge.eval (Y z) (C.u z) z.2.2) :=
  ((hy.fst.add (hy.snd.fst.mul H.u_tiny)).add (hy.snd.snd.mul H.normal_tiny.snd)).mono (by karith)

theorem value_tiny : Tiny b D (15*d) C.value := H.eval_tiny H.input_tiny

variable [TransferTheory] [FilterTheory]

theorem diff_tiny (w : Label K) (hw : size w ≤ 1) :
    Tiny b D (15*d) (fun z => C.diff z w) := by
  refine H.eval_tiny (Y:=fun z => difZ C z.1 w) ⟨H.bench_width,
    (H.paid.dif H.width.iso w).pull bench_label,
    fun hz => H.low_d hz.1 hw,?_⟩
  intro z v hz hv
  rw [label_dif (fun y => difZ C y w)]
  have h : size (Fin.cons v.1 (fun _ : Fin 1 => w)) ≤ 1 :=
    unit_pi (Fin.cases (sm_fst hv) (fun _ => hw))
  simpa only [iterZ_succ,iterZ_zero,Fin.cons_zero,Fin.cons_succ] using H.low _ hz.1 2 le_rfl _ h

theorem jac : Tiny b D (15*d) (fun z => C.diff z Label.dθ) := by
  apply H.diff_tiny
  refine axes ?_ ?_ ?_ <;> simp

theorem dec : Tiny b D (15*d) (fun z => C.diff z Label.dc) := by
  apply H.diff_tiny
  refine axes ?_ ?_ ?_ <;> simp

theorem scale_ne (hz : z ∈ bench D) : C.scale z ≠ 0 :=
  H.jac.jac_ne (by karith [H.cap]) hz

theorem scale_paid : Paid b (bench D) C.scale :=
  (Wage.const _).add H.jac.paid

theorem source_shift :
    Tiny b D (400*d) (fun z => C.source z - z) := by
  have hi : Tiny b D 2 (fun z => (C.scale z)⁻¹) :=
    H.jac.jac_inv (by karith [H.cap])
  have hψ := H.diff_tiny Label.dψ (by
    refine axes ?_ ?_ ?_ <;> simp)
  have hc := (hψ.neg.sub (H.c_tiny.mul H.jac)).mul hi
  have hu := H.input_tiny.snd.snd.neg
  have hp := (H.input_tiny.snd.fst.sub (H.normal_tiny.snd.mul H.jac)).mul hi
  refine (((hc.mono (by karith [H.pos])).pair (.zero H.bench_width (by karith [H.pos]))).pair
    ((hu.mono (by karith [H.pos])).pair (hp.mono (by karith [H.pos])))).congr ?_
  rintro ⟨⟨c,y⟩,u,p⟩ hz
  have he := mul_inv_cancel₀ (H.scale_ne hz)
  rw [Gauge.scale] at he
  simp only [Gauge.source,Gauge.scale,Label.c,Gauge.d,Gauge.b,Gauge.u,Label.atC,Prod.mk_sub_mk,sub_self]
  congr 2
  · karith [he * c]
  · karith
  · karith [he * p]

theorem out_shift :
    Tiny b D (60*d) (fun z => C.out z-z) := by
  have hθ := (H.value_tiny.sub (H.c_tiny.mul H.dec)).sub
    (H.normal_tiny.snd.mul H.input_tiny.snd.snd)
  have ha := (hθ.mono (show _ ≤ 60*d by karith [H.pos])).pair
    (H.dec.neg.mono (by karith [H.pos]))
  have hd : 0 ≤ 60*d := by karith [H.pos]
  have he : Tiny b D (60*d) (fun _ => (0 : K)) := .zero H.bench_width hd
  refine ((he.pair (he.pair (ha.pair he))).pair (.zero H.bench_width hd)).congr ?_
  rintro ⟨⟨c,v,⟨θ,ψ⟩,t⟩,n⟩ -
  simp [Gauge.out,Gauge.dest,Gauge.d,Label.atAng,Label.c,Label.θ,Label.ψ,
    Label.v,Label.t,sub_eq_add_neg]

/-! ## Contact identity -/

omit [GenericTheory] [TransferTheory] [FilterTheory] in
theorem diff_expand (hz : z ∈ bench D) (v : Label K) :
    C.diff z v =
      v.θ * C.diff z Label.dθ + v.ψ * C.diff z Label.dψ + v.c * C.diff z Label.dc +
        v.t * C.diff z Label.dt + v.v * C.diff z Label.dv := by
  have hc := H.paid.holAt H.width hz.1
  have ha (v w) : C.diff z (v+w) = C.diff z v + C.diff z w := by
    simp only [Gauge.diff,Gauge.eval,hc.difZ_dir_add,Prod.fst_add,Prod.snd_add]
    karith
  have hs (t : K) (v) : C.diff z (t • v) = t*C.diff z v := by
    simp only [Gauge.diff,Gauge.eval,hc.difZ_dir_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    karith
  have e : v = v.θ • Label.dθ + v.ψ • Label.dψ + v.c • Label.dc +
      v.t • Label.dt + v.v • Label.dv := by
    simp [Label.dθ,Label.dψ,Label.dc,Label.dt,Label.dv,Prod.ext_iff]
  exact (congrArg (C.diff z) e).trans (by simp only [ha,hs])

theorem cotangent (hz : z ∈ bench D) (v : Cylinder K) :
    let q' := difZ C.dest z v
    q'.θ - z.1.c*q'.ψ + z.2.2*v.2.1 =
      v.1.θ - z.1.c*v.1.ψ + C.diff z v.1 +
        (z.2.2 + C.b z.1)*difZ C.u z v - v.1.c*C.diff z Label.dc := by
  have i : HasDifZ (fun z => z) z v v := .id
  have hc := i.fst.comp (H.paid.holAt H.width hz.1)
  have hu := i.snd.fst.sub hc.snd.snd
  have hh : HasDifZ C.value z v
      (C.diff z v.1 + C.b z.1*difZ C.u z v + C.d z.1*v.2.2) :=
    has_eval hc ((H.u_tiny.at_z hz).hasDifZ v) i.snd.snd
  let w := difZ (fun y => C.diff y Label.dc) z v
  let u := difZ C.u z v
  let j := (difZ C z.1 v.1).2.2
  have hq : difZ C.dest z v =
      v.1.atAng (v.1.θ +
        (C.diff z v.1 + C.b z.1*u + C.d z.1*v.2.2 -
          (v.1.c*C.diff z Label.dc + z.1.c*w) - (v.2.2*C.d z.1 + z.2.2*j))) (v.1.ψ-w) := by
    have hd := (H.dec.at_z hz).hasDifZ v
    have hx := i.fst
    have hθ := hx.snd.snd.fst.fst.add ((hh.sub (hx.fst.mul hd)).sub (i.snd.snd.mul hc.snd.snd))
    have hψ := hx.snd.snd.fst.snd.sub hd
    exact (hx.fst.pair (hx.snd.fst.pair ((hθ.pair hψ).pair hx.snd.snd.snd))).difZ
  have he : u = v.2.1-j := hu.difZ
  dsimp only
  rw [hq]
  dsimp only [Label.θ,Label.ψ,Label.ang,Label.atAng]
  karith [he * z.2.2]

theorem contact (hz : z ∈ bench D) (v : Cylinder K) :
    let s := C.source z
    let s' := difZ C.source z v
    let q' := difZ C.dest z v
    C.scale z * (s'.1.θ - s.1.c * s'.1.ψ + s.2.2 * s'.2.1) =
    q'.θ - z.1.c * q'.ψ + z.2.2 * v.2.1 -
      C.diff z Label.dt * v.1.t - C.diff z Label.dv * v.1.v := by
  intro s s' q'
  have h := (H.source_shift.paid_near.holAt H.bench_width hz).hasDifZ v
  have i : HasDifZ (fun z => z) z v v := .id
  have ha : s'.1.2 = v.1.2 := h.fst.snd.difZ.symm.trans i.fst.snd.difZ
  have hu : s'.2.1 = difZ C.u z v := h.snd.fst.difZ.symm
  have hθ : s'.1.θ = v.1.θ := congrArg (fun p => p.2.1.1) ha
  have hψ : s'.1.ψ = v.1.ψ := congrArg (fun p => p.2.1.2) ha
  have hc : s.1.c*C.scale z = z.1.c-C.diff z Label.dψ := div_mul_cancel₀ _ (H.scale_ne hz)
  have hp : s.2.2*C.scale z = z.2.2+C.b z.1 := div_mul_cancel₀ _ (H.scale_ne hz)
  rw [hθ,hψ,hu]
  have eq := H.cotangent hz v
  dsimp only at eq
  karith [hc * v.1.ψ,hp * difZ C.u z v,eq,H.diff_expand hz v.1,
    (show C.scale z = 1 + C.diff z Label.dθ from rfl) * v.1.θ]

end Light

/-! ## Backtracking -/

theorem mvt_size [IntegrationTheory] [GenericTheory]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f f' : K → A} (hf : LiftsOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo 0 1, HasDifZ f t 1 (f' t))
    (hb : ∀ t ∈ Ioo 0 1, size (f' t) ≤ e) (he : 0 ≤ e) :
    size (f 1 - f 0) ≤ e := by
  refine size_le_iff.mpr ⟨he,fun i => ?_⟩
  obtain ⟨t,ht,h⟩ := mean_valueZ (f':=fun t => coord (f' t) i) zero_lt_one
    (hf.coord.apply i) fun t ht => ((hd t ht).linear coord.toLinearMap).apply i
  rw [sub_zero,mul_one] at h
  rw [map_sub,Pi.sub_apply,h]
  exact (abs_coord_le_size ..).trans (hb t ht)

def driftZ (C : Gauge) (z : Cylinder K) := C.out z - z

abbrev angZ (z : Cylinder K) := z.1.ang

abbrev here (z : Cylinder K) (a : NK) : Cylinder K := (z.1.atAng a.1 a.2,z.2)

def wheel (C : Gauge) (z : Cylinder K) (a : NK) :=
  angZ z - angZ (driftZ C (here z a))

theorem here_mem (hz : z ∈ bench D) (a) : here z a ∈ bench D := hz

theorem out_mem (C : Gauge) (hz : z ∈ bench D) : C.out z ∈ bench D := hz

theorem back_mem (C : Gauge) (hz : z ∈ bench D) : C.back z ∈ bench D := hz

theorem wheel_iff (a) : wheel C z a = a ↔ C.out (here z a) = z := by
  change angZ z - (angZ (C.out (here z a))-a) = a ↔ _
  rw [sub_sub_eq_add_sub,add_sub_right_comm,add_eq_right,sub_eq_zero,eq_comm]
  exact ⟨fun h => Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext h rfl))) rfl,
    congrArg angZ⟩

namespace Light
variable (H : Light b d D C) [ArcTheory] [TransferTheory] [FilterTheory]
variable [GenericTheory] [IntegrationTheory]
include H

theorem lip (x y : Cylinder K)
    (h : ∀ t ∈ Icc (0:K) 1, y+t•(x-y) ∈ bench D) :
    size (driftZ C x - driftZ C y) ≤ 1/2 * size (x-y) := by
  let p (t : K) := y+t•(x-y)
  have hs : Tiny b D (1/2) (driftZ C) := H.out_shift.mono (by karith [H.cap])
  have hp : LiftsOn p (Icc 0 1) := (LiftsOn.const _).add (LiftsOn.id.smul (.const _))
  have hd t : HasDifZ p t 1 (x-y) := by
    have a : HasDifZ (fun t => t) t (1:K) 1 := .id
    simpa using (HasDifZ.const y).add (a.smul (.const (x-y)))
  have he := mvt_size (hs.paid.lifts.comp hp (fun t ht => h t ht))
    (f':=fun t => difZ (driftZ C) (p t) (x-y))
    (fun t ht => (hd t).comp (hs.at_z (h t (Ioo_subset_Icc_self ht))))
    (fun t ht => hs.slope (h t (Ioo_subset_Icc_self ht)) _)
    (mul_nonneg (by karith) (size_nonneg _))
  simpa [p] using he

theorem wheel_lip (hz : z ∈ bench D) : SizeLip (1/2) (wheel C z) univ := by
  intro a _ r _
  have h (t : K) : here z r + t • (here z a - here z r) ∈ bench D := by
    have : here z r + t • (here z a - here z r) = here z (r+t•(a-r)) := by
      simp [here,Label.atAng]
      rfl
    rw [this]
    exact here_mem hz _
  have hs : size (here z a - here z r) ≤ size (a-r) := by
    simp only [here,Label.atAng,Prod.mk_sub_mk,sub_self]
    refine sm_pair (sm_pair ?_ (sm_pair ?_ (sm_pair le_rfl ?_))) ?_ <;>
      rw [size_zero] <;> exact size_nonneg _
  rw [wheel,wheel,sub_sub_sub_cancel_left,← neg_sub (angZ (driftZ C (here z a))),size_neg]
  exact (sm_fst (sm_snd (sm_snd (sm_fst (H.lip _ _ (fun t _ => h t)))))).trans
    (mul_le_mul_of_nonneg_left hs (by karith))

omit [IntegrationTheory] in
theorem wheel_lifts {U : Set (Cylinder K × NK)}
    (hu : ∀ p ∈ U, p.1 ∈ bench D) :
    LiftsOn (Function.uncurry (wheel C)) U := by
  have i : LiftsOn (fun p => p) U := .id
  have x := i.fst.fst
  have h : LiftsOn (fun p => here p.1 p.2) U :=
    (x.fst.pair (x.snd.fst.pair (i.snd.pair x.snd.snd.snd))).pair i.fst.snd
  have hd := H.out_shift.paid.lifts.comp h (fun p hp => here_mem (hu p hp) _)
  exact x.snd.snd.fst.sub hd.fst.snd.snd.fst

theorem big (hz : z ∈ bench D) : WeakDisc (-1) (wheel C z) (angZ z) := by
  refine WeakDisc.of_sizeLip ?_ ((H.wheel_lip hz).mono (subset_univ _))
    (by karith) (by karith) (by rw [show (1-1/2:K) = 1/2 from by karith]; zprice []) ?_
  · exact (H.wheel_lifts (U:=bench D ×ˢ univ) (fun _ hp => hp.1)).comp
      ((LiftsOn.const z).pair .id) (fun _ _ => ⟨hz,trivial⟩)
  · have he : size (angZ (driftZ C z)) ≤ 1 :=
      (sm_fst (sm_snd (sm_snd (sm_fst (H.out_shift.val hz))))).trans (by karith [H.cap])
    change angZ z - angZ (driftZ C z) ∈ _
    rw [mem_disc,sub_right_comm,sub_self,zero_sub,← high_size,size_neg]
    zprice +sign [he,size_nonneg (angZ (driftZ C z))]

theorem out_back (hz : z ∈ bench D) : C.out (C.back z) = z :=
  Classical.epsilon_spec (p:=fun a => C.out (here z a) = z)
    ⟨_,(wheel_iff _).mp (H.big hz).fixed⟩

theorem back_eq (hz : z ∈ bench D) (x : Cylinder K) (hx : C.out x = z) : C.back z = x := by
  have e : here z (angZ x) = x := by rw [← hx]; rfl
  have hu := ((H.wheel_lip hz).shrinks (by karith)).uniq (mem_univ (angZ (C.back z)))
    (mem_univ (angZ x)) ((wheel_iff _).mpr (H.out_back hz))
    ((wheel_iff _).mpr (by rw [e]; exact hx))
  change here z (angZ (C.back z)) = x
  rw [hu,e]

theorem lifts_back : LiftsOn C.back (bench D) := by
  have i : LiftsOn (fun x => x) (bench D) := .id
  have hl := WeakDisc.lifts_fixedZ (fun _ hz => H.big hz)
    i.fst.snd.snd.fst (H.wheel_lifts (fun _ hp => hp.1))
  exact (((i.fst.fst.pair (i.fst.snd.fst.pair (hl.pair i.fst.snd.snd.snd))).pair i.snd)).congr
    (fun _ hz => (H.back_eq hz _ ((wheel_iff _).mp (H.big hz).fixed)).symm)

/-- The local contraction, on the full cylinder. -/
theorem small_disc (hz : z ∈ bench D) (y) (hy : y ∈ disc b z) :
    WeakDisc b (fun x => y - driftZ C x) (C.back z) := by
  have hs := H.bench_width (back_mem C hz)
  refine WeakDisc.of_sizeLip ((LiftsOn.const _).sub (H.out_shift.paid.lifts.mono hs))
    (c:=1/2) ?_ (by karith) (by karith)
    (by rw [show (1-1/2:K) = 1/2 from by karith]; zprice []) ?_
  · intro x hx r hr
    dsimp only
    rw [sub_sub_sub_cancel_left,← neg_sub (driftZ C x),size_neg]
    refine H.lip x r (fun t ht => hs ?_)
    rw [← disc_eq hr,mem_disc,add_sub_cancel_left]
    have he := mem_disc.mp (show x ∈ disc b r from (disc_eq hr).symm ▸ hx)
    zprice +sign [he,ht.1,ht.2]
  · rw [mem_disc,driftZ,H.out_back hz,sub_sub,sub_add_cancel]
    exact hy

theorem back_paid : Paid b (bench D) C.back := by
  refine Paid.mk (H.lifts_back) (fun z hz => ?_)
  have hd : Hol (driftZ C) (disc b (C.back z)) := H.out_shift.paid.hol H.bench_width (back_mem C hz)
  have hh := WeakDisc.hol_fixedZ (H.small_disc hz) (.const _)
    (Hol.id.fst.sub (hd.comp Hol.id.snd (fun _ hp => hp.2)))
  refine hh.congr (fun y hy => (H.back_eq (H.bench_width hz hy) _ ?_).symm)
  have he := (H.small_disc hz y hy).fixed
  rw [driftZ,sub_sub_eq_add_sub,add_sub_right_comm,add_eq_right,sub_eq_zero] at he
  exact he.symm

theorem dback (hz : z ∈ bench D) (v : Cylinder K) :
    size (difZ C.back z v - v) ≤ 1e6*d*size v := by
  have hs := H.out_shift.paid_near.holAt H.bench_width (back_mem C hz)
  have hb := H.back_paid.holAt H.bench_width hz
  have he : (fun z => C.out (C.back z)) =ᶠ[nhdsZ z] fun z => z :=
    (disc_mem_nhdsZ b).mono fun _ hy => H.out_back (H.bench_width hz hy)
  let w := difZ C.back z v
  have eq : difZ C.out (C.back z) w = v := by
    unfold w
    rw [← hs.difZ_comp hb,difZ_congr he,difZ_id]
  have h := H.out_shift.slope_near (back_mem C hz) w
  rw [eq,← neg_sub w,size_neg] at h
  have ht := size_add_le (w-v) v
  rw [sub_add_cancel] at ht
  have hw : size w ≤ 2 * size v := by
    have cap : 60*d ≤ 1/2 := by karith [H.cap]
    karith [cap * size_nonneg w,h,ht]
  exact h.trans (by karith [hw * H.pos,H.pos * size_nonneg v])

public theorem gear : Gear b d D C where
  width := H.bench_width
  scale := H.scale_paid
  source := H.source_shift.paid_near
  out := H.out_shift.paid_near
  back := H.back_paid
  scale_near z hz := by
    rw [Gauge.scale,add_sub_cancel_left,← size_k]
    exact (H.jac.val hz).trans (by karith [H.pos])
  source_near _ hz := (H.source_shift.val hz).trans (by karith [H.pos])
  out_near _ hz := (H.out_shift.val hz).trans (by karith [H.pos])
  back_near z hz := by
    have h := H.out_shift.val (back_mem C hz)
    rw [H.out_back hz,← neg_sub (C.back z),size_neg] at h
    exact h.trans (by karith [H.pos])
  dscale z hz v := by
    unfold Gauge.scale
    rw [((HasDifZ.const 1).add ((H.jac.at_z hz).hasDifZ v)).difZ,zero_add,← size_k]
    exact (H.jac.slope hz v).trans (by karith [H.pos * size_nonneg v])
  dsource _ hz v := (H.source_shift.slope_near hz v).trans (by karith [H.pos * size_nonneg v])
  dout _ hz v := (H.out_shift.slope_near hz v).trans (by karith [H.pos * size_nonneg v])
  dback _ hz := H.dback hz
  back_out _ hz := H.back_eq (out_mem C hz) _ rfl
  out_back _ hz := H.out_back hz
  contact _ hz := H.contact hz

end Light
end

/-!
# Gauge rigidity

Given shear, the tradeoff between transport and gauge size also goes
the other way. Key point for value rigidity: if a paid field is transported
well by a sheared flow, its angular oscillation must be tiny. We prove
this directly over the field by commuting with the inclination derivative
and going out to a very long time.

Together with normal hyperbolicity and gauge anchoring, this allows us to
run the triangular linearization "in reverse": nearby almost-solutions
agree to precision almost as high as that of the equation.
-/

section
open ZoomCalc Set

variable [Zoom]

section

-- Typeclass search shortcuts

@[reducible] local instance : Module K (Label K) := inferInstance
@[reducible] local instance : Cart (Label K) := inferInstance

variable {b p q : ℝ} {D : Set K} {x : Label K}

abbrev FieldZ := Label K → Label K

def run {B : Type} [Sub B] [SMul K B] [Prices B]
    (V : FieldZ) (u : Label K → B) (x : Label K) : B :=
  difZ u x (V x)

/-! ## Lie brackets and wages -/

variable {V W : FieldZ} {u : Note}

theorem dif_run [ArcTheory] (hu : HolAt u x) (v w : Label K) (hw : HasDifZ W x v w) :
    difZ (run W u) x v = difZ (fun y => difZ u y (W x)) x v + difZ u x w := by
  have h := hu.holAt_difZ (W x)
  have i : HasDifZ (fun y => y) x v v := .id
  have h₂ : difZ (fun z : Label K × Label K => difZ u z.1 z.2) (x,W x) (0,w) =
      difZ u x w := by
    rw [← ((HasDifZ.pair (.const x) hw).comp h).difZ]
    exact (hw.linear hu.difZLinear).difZ
  unfold run
  rw [((i.pair hw).comp h).difZ,((i.pair (.const (W x))).comp h).difZ,
    ← h₂,← h.difZ_dir_add,Prod.mk_add_mk,add_zero,zero_add]

theorem bracket [ArcTheory] (hu : HolAt u x) {v w : Label K}
    (hw : HasDifZ W x (V x) w) (hv : HasDifZ V x (W x) v) :
    run V (run W u) x = run W (run V u) x + difZ u x (w-v) := by
  rw [run,dif_run hu _ _ hw,hu.difZ_comm]
  conv_rhs => lhs; rw [run,dif_run hu _ _ hv]
  rw [hu.difZ_dir_sub,add_assoc,add_sub_cancel]

theorem run_paid [ArcTheory] [TransferTheory] [FilterTheory]
    {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup R] [Module ℝ R] [Reps B R] [RepsCart B R]
    {u : Label K → B} (hd : Buffered b (slab D))
    (hv : Paid b (slab D) V) (hu : Paid b (slab D) u) :
    Paid b (slab D) (run V u) where
  lifts := (hu.lifts.difZ_local fun _ hx => ⟨hd hx,hu.hol hd hx⟩).comp
    (.pair .id hv.lifts) fun _ hx => ⟨hx,trivial⟩
  arc hx := (hu.hol hd (hx.maps zero_mem_delta)).arc_difZ (.disc ..)
    hx.arc (hv.arc hx) hx.probe
  eq h := h.rel.elim

/-- A global price over the slab. -/
def Fund {B : Type} [Prices B] (D : Set K) (p : ℝ) (u : Label K → B) :=
  ∀ x ∈ slab D, Price p (u x)

theorem Fund.mono {B : Type} [Prices B] {u : Label K → B}
    (hp : Fund D p u) (h : q ≤ p) : Fund D q u :=
  fun x hx => (hp x hx).mono h

theorem Fund.run [ArcTheory] (hp : Fund D p u) (hu : Paid b (slab D) u)
    (hd : Buffered b (slab D)) (hv : Fund D 0 V) :
    Fund D (p-b) (Engine.run V u) := by
  intro x hx
  have h : Cash b x p u := ⟨hu.hol hd hx,fun _ hy => hp _ (hd hx hy)⟩
  exact (h.dif (hv x hx)).price

/-! ## MVT over the field -/

structure TrackZ (D : Set K) (V : FieldZ) (y : K → Label K) : Prop where
  lifts : Lifts y
  mem : ∀ t, y t ∈ slab D
  dif : ∀ t, HasDifZ y t 1 (V (y t))

namespace TrackZ

variable [ArcTheory] [IntegrationTheory]
variable (hd : Buffered b (slab D)) (hu : Paid b (slab D) u)
variable {y : K → Label K} {s : K}
include hd hu

theorem mvt (h : TrackZ D V y) (hs : 0 < s) :
    ∃ t ∈ Ioo (0 : K) s, u (y s) - u (y 0) = run V u (y t) * s := by
  have hl := hu.lifts.comp h.lifts (fun _ _ => h.mem _)
  simpa only [sub_zero] using mean_valueZ (f' := fun t => run V u (y t))
    hs (hl.mono (subset_univ _)) (fun t _ => (h.dif t).comp (hu.holAt hd (h.mem t)))

theorem drift (h : TrackZ D V y) (hp : Fund D p (run V u))
    (hs : 0 < s) (hq : Price q s) :
    Price (p+q) (u (y s) - u (y 0)) := by
  obtain ⟨t,_,ht⟩ := h.mvt hd hu hs
  rw [ht]
  exact (hp _ (h.mem t)).mul hq

/-- A point of low drift, reached within a chosen length scale. -/
theorem stop (h : TrackZ D V y) (hp : Fund D p u) (q : ℝ) :
    ∃ t, 0 < t ∧ Price (-q) t ∧ Price (p+q) (run V u (y t)) := by
  obtain ⟨t,⟨ht,ht'⟩,e⟩ := h.mvt hd hu (mon_pos (-q))
  have hm := ExactPrice.mon (-q)
  refine ⟨t,ht,hm.price.of_abs_le (by rw [abs_of_pos ht,abs_of_pos (mon_pos _)]; exact ht'.le),?_⟩
  rw [← (div_eq_iff hm.ne_zero).mpr e, ← sub_neg_eq_add]
  exact ((hp _ (h.mem _)).sub (hp _ (h.mem 0))).div hm.low

end TrackZ

/-! ## Shear

Write `C` for the inclination derivative, and `J` for the direction
`(c,1)` in angle slots. Then
`[C,X] = twist · J`, `[X,J]=0`, and `[C,J]` is the first angle direction.
-/

namespace Shear

def C : FieldZ := fun _ => Label.dc
def angle (z : NK) : Label K := (0,0,z,0)
def J : FieldZ := fun x => angle (x.c,1)
def twist (f : Note) (x : Label K) := run C f.Ω x

theorem c_fund : Fund D 0 C := by
  intro x _
  unfold C
  zprice []

theorem j_paid : Paid b (slab D) J :=
  .pair (.const _) (.pair (.const _) (.pair (Paid.id.fst.pair (.const _)) (.const _)))

theorem j_dif (x v : Label K) :
    HasDifZ J x v (angle (v.c,0)) :=
  .pair (.const _) (.pair (.const _) (.pair (.pair (HasDifZ.id.fst) (.const _)) (.const _)))

theorem shift_eq (x : Label K) (z : NK) :
    x + angle z = x.atAng (x.θ+z.1) (x.ψ+z.2) := by
  simp [angle,Label.atAng,Prod.ext_iff]

theorem shift_mem (hx : x ∈ slab D) (z : NK) : x + angle z ∈ slab D :=
  by rw [shift_eq]; exact hx

theorem scale (t : K) (z : NK) : t • angle z = angle (t • z) := by simp [angle]

theorem line (hx : x ∈ slab D) (z : NK) :
    TrackZ D (fun _ => angle z) (fun t => x+t • angle z) where
  lifts := .add (.const _) (.smul .id (.const _))
  mem _ := by rw [scale]; exact shift_mem hx _
  dif t := by
    have i : HasDifZ (fun t => t) t 1 1 := .id
    simpa only [one_smul,smul_zero,add_zero,zero_add] using
      (HasDifZ.const x).add (i.smul (.const (angle z)))

end Shear

variable {f : Note} {g : Graph}

namespace Rig
open Shear
variable (H : Rig b D f g)
include H

theorem j_fund : Fund D 0 J :=
  fun x hx => .pair .zero (.pair .zero (.pair ((H.small x hx).pair .one) .zero))

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem sails : f.Sails D := Note.sails H.width H.note H.toric

theorem x_paid : Paid b (slab D) f.X :=
  have h := Note.pay_speed H.width H.note
  .pair (.const _) (.pair (.const _) (.pair (h.1.pair h.2) (.const _)))

theorem twist_price : Fund D (0-b) (Shear.twist f) :=
  Fund.run (fun x hx => (H.speed x hx).snd) (Note.pay_speed H.width H.note).2 H.width c_fund

theorem x_shift (hx : x ∈ slab D) (z : NK) : f.X (x+angle z) = f.X x := by
  rw [shift_eq,Note.X,H.sails.toric_ω hx,H.sails.toric_Ω hx]
  rfl

theorem jx (hu : HolAt u x) (hx : x ∈ slab D) :
    run f.X (run J u) x = run J (run f.X u) x := by
  have hj : HasDifZ J x (f.X x) 0 := j_dif _ _
  have hh : HasDifZ f.X x (J x) 0 := by
    refine HasDifZ.congr_line (x := x) (v := x) (.const (f.X x)) ?_
    exact .of_forall fun t => by rw [J,scale,H.x_shift hx]
  rw [bracket hu hj hh, sub_self]
  simp

theorem cx (hu : HolAt u x) (hx : x ∈ slab D) :
    run C (run f.X u) x =
      run f.X (run C u) x + Shear.twist f x * run J u x := by
  have hf := (H.note.holAt H.width hx).hasDifZ (C x)
  have hΩ : HasDifZ f.Ω x (C x) (Shear.twist f x) :=
    ((Note.pay_speed H.width H.note).2.holAt H.width hx).hasDifZ _
  have hω : HasDifZ f.ω x (C x) (Shear.twist f x * x.c) := by
    have eq : f.ω = fun y => f y + y.c * f.Ω y := by
      funext y; rw [Note.ω,Note.Ω,mul_neg,sub_eq_add_neg]
    rw [eq]
    have h := hf.add (HasDifZ.id.fst.mul hΩ)
    rw [show (C x).1 = 1 from rfl,one_mul,← add_assoc,
      show f.Ω x = -difZ f x (C x) from rfl,add_neg_cancel,zero_add] at h
    rw [mul_comm]
    exact h
  have hX : HasDifZ f.X x (C x) (Shear.twist f x • J x) := by
    rw [J,scale,Prod.smul_mk,smul_eq_mul,smul_eq_mul,mul_one]
    exact .pair (.const _) (.pair (.const _) (.pair (hω.pair hΩ) (.const _)))
  have hc : HasDifZ C x (f.X x) 0 := .const _
  rw [bracket hu hX hc,sub_zero,hu.difZ_dir_smul]
  rfl

variable [IntegrationTheory]

theorem track (hx : x ∈ slab D) :
    TrackZ D f.X (fun t => f.orbit t x) where
  lifts := H.sails.lifts .id (.const _) fun _ _ => hx
  mem _ := hx
  dif := H.sails.dif hx

/-- Single bracket estimate. Advance along an orbit. `C u` is bounded
so its advance rate is tiny somewhere along. Since
`C(X u) = X(C u) + twist*J u`, then `J u` is tiny there. But it
travels nearly unchanged back to the start! -/
theorem key (hq : 0 ≤ q)
    (hu : Paid b (slab D) u) (hp : Fund D p u) (hr : Fund D (p+2*q) (run f.X u)) :
    Fund D (p+q-2*b) (run J u) ∧ Fund D (p+q-3*b) (run f.X (run C u)) := by
  have hw := run_paid H.width H.x_paid hu
  have h₁ := hr.run hw H.width c_fund
  have h₂ : Fund D (p+2*q-b) (run f.X (run J u)) := by
    intro x hx
    rw [H.jx (hu.holAt H.width hx) hx]
    exact hr.run hw H.width H.j_fund x hx
  have hc : Paid b (slab D) (run C u) := run_paid H.width (.const _) hu
  have hj : Fund D (p+q-2*b) (run J u) := by
    intro x hx
    have h := H.track hx
    obtain ⟨t,ht,hq',h₃⟩ := h.stop H.width hc (hp.run hu H.width c_fund) q
    have hd := h.drift H.width (run_paid H.width j_paid hu) h₂ ht hq'
    rw [H.sails.zero hx] at hd
    let y := f.orbit t x
    have hy : y ∈ slab D := h.mem t
    have e : run J u y = (run C (run f.X u) y - run f.X (run C u) y) / Shear.twist f y := by
      apply (eq_div_iff (H.twist _ hy).ne_zero).mpr
      rw [H.cx (hu.holAt H.width hy) hy,add_sub_cancel_left,mul_comm]
      rfl
    rw [← sub_sub_cancel (run J u y) (run J u x)]
    refine Price.sub ?_ (hd.mono (by price [H.fee]))
    rw [e]
    exact ((((h₁ y hy).mono (by price [hq])).sub h₃).div (H.twist y hy)).mono (by price [])
  refine ⟨hj,fun x hx => ?_⟩
  rw [eq_sub_of_add_eq (H.cx (hu.holAt H.width hx) hx).symm]
  exact ((h₁ x hx).mono (by price [H.fee,hq])).sub
    (((H.twist_price x hx).mul (hj x hx)).mono (by price []))

theorem angular (hu : Paid b (slab D) u) (hp : Fund D p u)
    (hr : Fund D (p+1e9*b) (run f.X u)) {z : NK} (hz : Price 0 z) :
    Fund D (p+1e7*b) (run (fun _ => angle z) u) := by
  obtain ⟨hj,hc⟩ := H.key (q := 5e8*b) (by price [H.fee]) hu hp
    (hr.mono (by price []))
  have h₁ := hj.run (run_paid H.width j_paid hu) H.width c_fund
  have h₂ := (H.key (q := 2e8*b) (by price [H.fee]) (u := run C u)
    (run_paid H.width (.const _) hu) (hp.run hu H.width c_fund)
    (hc.mono (by price [H.fee]))).1
  intro x hx
  have hh := hu.holAt H.width hx
  have ht : Price (p+1e7*b) (difZ u x Label.dθ) := by
    have d : HasDifZ J x (C x) Label.dθ := j_dif _ _
    have e := bracket hh (V := C) d (.const _)
    rw [sub_zero] at e
    rw [← add_sub_cancel_left (run J (run C u) x) (difZ u x Label.dθ), ← e]
    exact ((h₁ x hx).mono (by price [H.fee])).sub ((h₂ x hx).mono (by price [H.fee]))
  have eq : angle z = (z.1 - z.2*x.c) • Label.dθ + z.2 • J x := by
    simp [J,angle,Label.dθ]
  rw [run,eq,hh.difZ_dir_add,hh.difZ_dir_smul,hh.difZ_dir_smul]
  have ha := hz.fst.sub ((hz.snd.mul (H.small x hx)).mono (by price []))
  exact ((ha.mul ht).mono (by price [])).add
    ((hz.snd.mul (hj x hx)).mono (by price [H.fee]))

/-- Transport error may be small only up to a toric term:
take angular differences before the bracket argument. Thus angular
derivatives have tiny variation. They are also tiny at some point by
a long-line mean value argument, so tiny everywhere. -/
theorem angular_of_osc (hu : Paid b (slab D) u) (hp : Fund D p u)
    (hr : ∀ x ∈ slab D, ∀ a : NK, Price (p+1e9*b) (run f.X u (x+angle a) - run f.X u x))
    {z : NK} (hz : Price 0 z) :
    Fund D (p+1e7*b) (run (fun _ => angle z) u) := by
  intro x hx
  obtain ⟨t,_,_,ht⟩ := (line hx z).stop H.width hu hp (1e7*b)
  rw [scale] at ht
  let a := t • z
  let v : Note := fun y => u (y+angle a)-u y
  have hm : MapsTo (fun y => y+angle a) (slab D) (slab D) :=
    fun _ hy => shift_mem hy _
  have hv : Paid b (slab D) v := by
    suffices h : Paid b (slab D) (fun y => u (y+angle a)) from h.sub hu
    refine Paid.mk (hu.lifts.comp (.add .id (.const _)) hm) (fun _ hy =>
      (hu.hol H.width (hm hy)).comp (Hol.id.add (.const _)) ?_)
    intro w hw
    rwa [mem_disc,add_sub_add_right_eq_sub]
  have hvp : Fund D p v := fun y hy => (hp _ (hm hy)).sub (hp y hy)
  have hd {y} (hy : y ∈ slab D) (w) :
      difZ v y w = difZ u (y+angle a) w - difZ u y w := by
    have i : HasDifZ (fun y => y+angle a) y w w := by
      simpa using (HasDifZ.id (x := y) (v := w)).add (.const (angle a))
    exact ((i.comp (hu.holAt H.width (hm hy))).sub ((hu.holAt H.width hy).hasDifZ w)).difZ
  have hvr : Fund D (p+1e9*b) (run f.X v) := by
    intro y hy
    have h := hr y hy a
    rw [run,H.x_shift hy] at h
    rw [run,hd hy]
    exact h
  have ha := H.angular hv hvp hvr hz x hx
  rw [run,hd hx] at ha
  rw [run, ← sub_sub_cancel (difZ u (x+angle a) (angle z)) (difZ u x _)]
  exact ht.sub ha

omit H [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] in
private theorem reduce_angle (s t : K) :
    ∃ d, IntK (d / (2*K.pi)) ∧ Price 0 ((t+d)-s) := by
  have h : (2*K.pi) ≠ 0 := mul_ne_zero (by exact two_ne_zero) K.pi_pos.ne'
  obtain ⟨z,hz,ht⟩ := IntK.exists_nearest ((t-s) / (2*K.pi))
  refine ⟨-z * (2*K.pi), by rw [mul_div_cancel_right₀ _ h]; exact hz.neg,?_⟩
  have hp : Price 0 ((t-s) / (2*K.pi) - z) :=
    (show Price 0 (1/2 : K) by zprice []).of_abs_le (ht.trans (le_abs_self _))
  rw [add_sub_right_comm,neg_mul,← sub_eq_add_neg,
    ← div_mul_cancel₀ (t-s) h,← sub_mul]
  zprice [hp]

theorem shear (hu : Paid b (slab D) u) (hp : Fund D p u)
    (hr : ∀ x ∈ slab D, ∀ a : NK, Price (p+1e9*b) (run f.X u (x+angle a) - run f.X u x))
    (ha : ∀ x ∈ slab D, Price (p+1e7*b) (u x.anchor))
    (he : ∀ x ∈ slab D, ∀ d d', IntK (d / (2*K.pi)) → IntK (d' / (2*K.pi)) →
      u (x.atAng (x.θ+d) (x.ψ+d')) = u x) :
    Fund D (p+1e7*b) u := by
  intro x hx
  let y := x.anchor
  obtain ⟨d,hd,hdp⟩ := reduce_angle y.θ x.θ
  obtain ⟨d',hd',hdp'⟩ := reduce_angle y.ψ x.ψ
  have h := H.angular_of_osc hu hp hr (hdp.pair hdp')
  have ht := (line (x := y) hx _).drift H.width hu h zero_lt_one Price.one
  rw [one_smul,zero_smul,add_zero,add_zero,shift_eq,add_sub_cancel,add_sub_cancel] at ht
  rw [← he _ hx d d' hd hd', ← sub_add_cancel (u _) (u y)]
  exact ht.add (ha _ hx)

end Rig
end

/-! ## Glow adapters -/

open scoped Matrix

namespace Adapter

@[expose] public section

/-- Column conversion. -/
def vec : NK →ₗ[K] Glow.Vec where
  toFun x := ![x.1,x.2]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

def unvec : Glow.Vec →ₗ[K] NK where
  toFun v := (v 0,v 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unvec_vec (x : NK) : unvec (vec x) = x := rfl

theorem vec_unvec (x : Glow.Vec) : vec (unvec x) = x := by
  ext i; fin_cases i <;> rfl

theorem vec_price {p : ℝ} {x : NK} (h : Price p x) : Price p (vec x) := by
  intro i
  fin_cases i
  · exact h.fst
  · exact h.snd

theorem unvec_price {p : ℝ} {x : Glow.Vec} (h : Price p x) : Price p (unvec x) :=
  (h.apply 0).pair (h.apply 1)

/-- The star matrix. -/
def mat : NM →ₗ[K] Glow.Mat where
  toFun m := !![m.2.1,-m.1.1; m.2.2,-m.1.2]
  map_add' _ _ := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact neg_add _ _
  map_smul' _ _ := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (mul_neg _ _).symm

theorem mulVec (m : NM) (x : NK) : mat m *ᵥ vec x = vec (m.star.mul x) := by
  ext i
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  fin_cases i <;> rfl

theorem near [GenericAPI.SizeTheory] {m : NM} (h : Cart.size (m - NM.diag) ≤ 1e-12) :
    Glow.Near (mat m) := by
  let s := K.sqrt 27
  have hs : 0 < s := K.sqrt_pos.mpr (by karith)
  have hsq : s ^ 2 = 27 := K.sq_sqrt (by karith)
  have hlo : 1 ≤ s := le_of_sq_le_sq (by karith [hsq]) hs.le
  have hhi : s ≤ 6 := le_of_sq_le_sq (by karith [hsq]) (by karith)
  have hc₁ : 0.05 ≤ s⁻¹ := by rw [inv_eq_one_div,le_div_iff₀ hs]; karith [hhi]
  have hc₂ : s⁻¹ ≤ 4 := by rw [inv_eq_one_div,div_le_iff₀ hs]; karith [hlo]
  have hd : Cart.size (m - NM.diag) ≤ s⁻¹ / 100 := h.trans (by karith [hc₁])
  have k := (Cart.size_le_iff.mp hd).2
  refine ⟨s⁻¹,⟨hc₁,hc₂⟩,?_,?_,?_,?_⟩
  · change |m.2.1| ≤ _
    have : |m.2.1 - s⁻¹*0| ≤ s⁻¹ / 100 := k (.inr (.inl ()))
    rwa [mul_zero,sub_zero] at this
  · change |-m.1.1 - _| ≤ _
    rw [show -m.1.1 - s⁻¹ / 3 = -(m.1.1 - s⁻¹*(-1/3)) from by karith,abs_neg]
    exact k (.inl (.inl ()))
  · rw [mul_comm]
    exact k (.inr (.inr ()))
  · change |-m.1.2| ≤ _
    have : |m.1.2 - s⁻¹*0| ≤ s⁻¹ / 100 := k (.inl (.inr ()))
    rw [abs_neg]
    rwa [mul_zero,sub_zero] at this

end
end Adapter

variable {b p e : ℝ} {D : Set K} {f r r' : Note} {g : Graph} {C C' : Gauge} {x : Label K}

/-! ## Normal rigidity -/

def spring (f : Note) (g : Graph) (w : Label K → NK) (x : Label K) :=
  run f.X w x + (g.hess x).star.mul (w x)

namespace Rig

variable (H : Rig b D f g)
variable [ArcTheory] [TransferTheory] [FilterTheory]
include H

theorem stiffness : Paid b (slab D) g.hess := by
  simpa only [Gauge.zero_push] using (H.stage.terrace H.stage.safe).hess

theorem spring_paid {w : Label K → NK} (hw : Paid b (slab D) w) :
    Paid b (slab D) (spring f g w) :=
  have m := H.stiffness
  (run_paid H.width H.x_paid hw).add
    (((m.snd.fst.mul hw.fst).add (m.fst.fst.neg.mul hw.snd)).pair
      ((m.snd.snd.mul hw.fst).add (m.fst.snd.neg.mul hw.snd)))

variable [IntegrationTheory] [GenericAPI.SizeTheory] [Glow.Theory]

open Adapter

theorem restore {w : Label K → NK} (hw : Paid b (slab D) w)
    (hp : Fund D p (spring f g w)) : Fund D p w := by
  intro x hx
  let y := fun t => f.orbit t x
  have h := H.track hx
  have hl : LiftsOn y Glow.T := h.lifts.mono (subset_univ _)
  have hm : MapsTo y Glow.T (slab D) := fun _ _ => h.mem _
  have hr : Glow.Ready (fun t => mat (g.hess (y t))) (fun t => vec (spring f g w (y t))) :=
    ⟨(H.stiffness.lifts.comp hl hm).linear mat,
      ((H.spring_paid hw).lifts.comp hl hm).linear vec,
      fun t _ => Adapter.near (H.hess _ (h.mem t))⟩
  have hs := Glow.price_green hr (fun t _ => vec_price (hp _ (h.mem t)))
  have eq := Glow.eq_green hr (y := fun t => vec (w (y t))) (by
    refine ⟨(hw.lifts.comp hl hm).linear vec,fun t _ => ?_⟩
    dsimp only
    rw [mulVec,spring,map_add,add_sub_cancel_right]
    exact ((h.dif t).comp (hw.holAt H.width (h.mem t))).linear vec)
  rw [← eq, show y 0 = x from H.sails.zero hx] at hs
  exact unvec_price hs

end Rig

/-! ## Bootstrapping the difference

Values: the toric adjustments drop out by shear. Slopes: the normal
equation controls the remaining variation by hyperbolicity. Both steps
use the frozen linearization from `Tape`. -/

abbrev bass (C C' : Gauge) : Note := fun x => C'.a x - C.a x
abbrev treble (C C' : Gauge) : Label K → NK := fun x => (C' x).2 - (C x).2

theorem flat_mix (v : Note) (w : Label K → NK) :
    mix 0 v w = fun x => (v x,w x) := by
  funext x
  rw [mix,Gauge.zero_face,show (0 : Gauge).d x = 0 from rfl,mul_zero,add_zero]

namespace Plays
variable (h : Plays b e D f g C r)
include h

theorem safe (hb : 0 < b) : Safe (.iso b (slab D)) b 0 C :=
  ⟨h.paid,fun x hx => by simpa using (h.small x hx).mono (q := 9e9*b) (by price [hb])⟩

theorem first (hx : x ∈ slab D) : Price e (C.push g (x,0) - (f x+r x)) :=
  (h.jet x hx).fst

theorem second (hx : x ∈ slab D) : Price e ((C.push g).slope (x,0)) := by
  have : Price e ((C.push g).slope (x,0)-0) := (h.jet x hx).snd
  rwa [sub_zero] at this

end Plays

namespace Rig
variable (H : Rig b D f g) [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable (h : Plays b e D f g C r) (h' : Plays b e D f g C' r')
include H h h'

theorem bass_small (he : p ≤ e-1e9*b) (hp : Fund D p (C'-C)) :
    Fund D (p+1e7*b) (bass C C') := by
  have hv : Paid b (slab D) (bass C C') := (h'.paid.sub h.paid).fst
  have hs (c : K) : Step (.iso b (slab D)) b 0 C' C (bass C C') (treble C C') c p :=
    ⟨h'.safe H.fee,h.safe H.fee,(flat_mix _ _).symm,hv,(h'.paid.sub h.paid).snd,
      fun x hx _ => (hp x hx).fst,fun x hx _ => (hp x hx).snd⟩
  have ha {x} (hx : x ∈ slab D) :
      Price (p+1e9*b) (run f.X (bass C C') x - (r' x-r x)) := by
    have d := H.stage.change_value (hs x.c) x hx rfl
    dsimp only at d
    rw [Gauge.zero_face] at d
    rw [← sub_add_sub_cancel _ (C'.push g (x,0) - C.push g (x,0))]
    refine (d.sub_symm.mono (by price [H.fee])).add ?_
    rw [← add_sub_add_left_eq_sub (r' x) (r x) (f x),sub_sub_sub_comm]
    exact ((h'.first hx).sub (h.first hx)).mono (by price [he])
  refine H.shear hv (fun x hx => (hp x hx).fst) ?_ ?_ ?_
  · intro x hx a
    rw [Shear.shift_eq]
    have d := ha (x := x.atAng (x.θ+a.1) (x.ψ+a.2)) hx
    rw [h'.toric x hx,h.toric x hx] at d
    have dh := d.sub (ha hx)
    rwa [sub_sub_sub_cancel_right] at dh
  · exact fun x hx => ((h'.anchor x hx).sub (h.anchor x hx)).mono (by price [H.fee,he])
  · intro x hx d d' i i'
    simp only [bass,Gauge.a,h.deck x hx d d' i i',h'.deck x hx d d' i i']

variable [Glow.Theory] [GenericAPI.SizeTheory]

theorem improve (he : p ≤ e-1e9*b) (hp : Fund D p (C'-C)) :
    Fund D (p+b) (C'-C) := by
  have hv := H.bass_small h h' he hp
  -- First change just the value component
  let B : Gauge := fun x => (C'.a x,(C x).2)
  have hb : Safe (.iso b (slab D)) b 0 B :=
    ⟨h'.paid.fst.pair h.paid.snd,fun x hx =>
      ((h'.safe H.fee).small x hx).fst.pair ((h.safe H.fee).small x hx).snd⟩
  have hl : Fund D (p+1e7*b) (B-C) := by
    intro x hx
    change Price _ (bass C C' x,(C x).2 - (C x).2)
    rw [sub_self]
    exact (hv x hx).pair .zero
  have hw : Paid b (slab D) (treble C C') := (h'.paid.sub h.paid).snd
  have hs (c : K) : Step (.iso b (slab D)) b 0 C' B 0 (treble C C') c p := by
    refine ⟨h'.safe H.fee,hb,?_,.const _,hw,fun _ _ _ => .zero,fun x hx _ => (hp x hx).snd⟩
    rw [flat_mix]
    funext x
    exact Prod.ext (sub_self (C'.a x)) rfl
  suffices ht : Fund D (p+b) (treble C C') from
    fun x hx => ((hv x hx).mono (by price [H.fee])).pair (ht x hx)
  apply H.restore hw
  intro x hx
  have h₁ := H.stage.stable hb (h.safe H.fee) (fun y hy _ => hl y hy) x hx rfl
  have h₂ := H.stage.change_slope (hs x.c) x hx rfl
  dsimp only at h₂
  rw [Gauge.zero_face,Gauge.zero_push] at h₂
  rw [← sub_sub_cancel ((C'.push g).slope (x,0) - (B.push g).slope (x,0)) (spring _ _ _ _)]
  refine Price.sub ?_ (h₂.mono (by price [H.fee]))
  rw [← sub_sub_sub_cancel_right _ _ ((C.push g).slope (x,0))]
  exact (((h'.second hx).sub (h.second hx)).mono (by price [H.fee,he])).sub
    (h₁.snd.mono (by price [H.fee]))

theorem rigidity : Fund D (e-1e9*b) (C'-C) := by
  by_contra hn
  have hp (n : ℕ) : Fund D (n*b) (C'-C) := by
    induction n with
    | zero =>
      exact fun x hx => ((h'.small x hx).sub (h.small x hx)).mono
        (by rw [Nat.cast_zero]; price [H.fee])
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact H.improve h h' (le_of_not_ge (fun hz => hn (ih.mono hz))) ih
  obtain ⟨n,hN⟩ := exists_nat_gt ((e-1e9*b)/b)
  exact hn ((hp n).mono ((div_lt_iff₀ H.fee).mp hN).le)

end Rig

end

open ZoomCalc

public theorem engine [ArcTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [GenericTheory] [Glow.Theory] : EngineTheory where
  source_face := Alike.source_face
  stability := Alike.stability
  gear h := h.gear
  solve := solve
  rigidity H h h' := H.rigidity h h'

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.Engine.engine

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Engine
