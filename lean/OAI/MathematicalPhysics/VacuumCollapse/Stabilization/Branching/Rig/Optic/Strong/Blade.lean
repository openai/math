module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Passage
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong

open scoped Names

open_stabilization_methods

/-!
# Flights on half-legs

A blade is a flight towards a (possibly shadowed) vertex or gate,
with a clearance rule saying we can only be very near a vertex
at comparable remaining time. For fees there are two regimes:
width (D) ordinary use the grazing estimate; near the final
vertex use the fair rate on a blade-adapted momentum weight.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar Branching.Billing SmoothBranching.Billing SmoothBranching.Rig.Zoom Branching.Ultra SmoothBranching.Ultra Filter Set SmoothBranching.Cyl SmoothBranching.EAlg Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable [Zoom] [Depth] [Early] [Slow] [Deep]

-- Fixed throughout

set_option linter.unusedSectionVars false

variable {a t u v : Hy ℝ}

/-- Weight for travel towards `t`. -/
def grip (r t m u : ℝ) := min 1 (Real.log r⁻¹ * (r + m + |u-t|))

private lemma down {r m a t : ℝ} (hr : 0 < r) (hl : 0 < Real.log r⁻¹) (hm : 0 ≤ m) :
    Down a t (grip r t m) where
  cont := by unfold grip; fun_prop
  val _ _ := ⟨lt_min zero_lt_one (by positivity),min_le_left ..⟩
  dec u hu v hv := by
    have : u ∈ uIcc v t := by
      rcases mem_uIcc.mp hu with h|h <;>
        simp_all [mem_uIcc]
    exact min_le_min_left _ (mul_le_mul_of_nonneg_left
      (by linarith only [abs_sub_right_of_mem_uIcc this, abs_sub_comm v t,
        abs_sub_comm u t]) hl.le)

lemma ev_min (x y : Hy ℝ) :
    Ev (x ≤ y ∧ min x y = x) ∨ Ev (y ≤ x ∧ min x y = y) :=
  ev_or.mp (.of_forall ((le_total x y).imp (fun h => ⟨h,min_eq_left h⟩)
    (fun h => ⟨h,min_eq_right h⟩)))

variable {m : Hy ℝ}

lemma grip_size (hm : Ev (0 ≤ m)) (h : m ≲[subp] 1)
    (i : u-t ≲[subp] 1) :
    grip r t m u ≐[subp] (r + m + |u-t|) := by
  unfold grip
  tune [hm,h,i,log_r_tick,ev_min 1 (Real.log r⁻¹ * (r + m + |u-t|))]

lemma grip_weight (hm : Ev (0 ≤ m)) (l : t-a ≲[mac] 1) :
    Weight a t (grip r t m) := by
  have hl : Ev (0 < Real.log r⁻¹) := by tune [log_r_tick]
  have g : Ev (Down a t (grip r t m)) := filter_all _ => down ¡r_pos ¡hl ¡hm
  have c : Bill mac 1 a t (fun _ => 1) := Bill.const (by tune []) (by tune [l])
  have p : Bill mac 1 a t (fun u => |(Real.log r⁻¹)⁻¹| * knot r t u) :=
    (knot_energy l t).scale _ (by tune [])
  refine ⟨g,(c.add p).of_bound (g.mono fun g =>
    ⟨g.cont.inv₀ (fun u hu => (g.val u hu).1.ne'), fun u hu => inv_nonneg.mpr (g.val u hu).1.le⟩)
    (fun u _ => ?_)⟩
  unfold grip
  tune [knot_value t u,hm,hl,ev_min 1 (Real.log r⁻¹ * (r + m + |u-t|))]

lemma earlier (hu : Stop a t u) (hv : Stop a u v) : Stop v t u :=
  filter_all _ => by
    have h := ¡hu
    have i := ¡hv
    rcases mem_uIcc.mp h with j|j <;> simp_all [mem_uIcc]

lemma flip (a t : Hy ℝ) : Ev (|t-a| = |a-t|) := .of_forall (abs_sub_comm ..)

lemma tail_rel (hu : Stop a t u) (hv : Stop a u v) : v-u ≲ v-t := by
  ugrow [span_bound (earlier hu hv) stop_left,flip v t]

def Show.box (P : Show) (a : ℝ) (e : Phase) (u : ℝ) := P.D (P.place a e u)

/-- A paired flight (identical corrected/reference entrance),
starting away from shadow. The clearance law encodes the one-armed geometry. -/
structure Blade (n : ℕ) (s : Hy Stock) (P : Hy Show)
    (a : Hy ℝ) (e : Hy Phase) (t : Hy ℝ) : Prop extends Pairing n s P a e e t where
  wide : P.box a e a ≐[poly] 1
  clear {u : Hy ℝ} : Stop a t u → P.box a e u ≺[mac] b^600 → u-t ≲[mac] P.box a e u

variable [Geometry.Kernel.API]
variable {n : ℕ} {s : Hy Stock} {P : Hy Show} {e : Hy Phase}

namespace Blade

variable (h : Blade n s P a e t)
include h

lemma sub (hu : Stop a t u) : Blade n s P a e u :=
  ⟨h.toPairing.sub hu,h.wide,fun hv i => by
    tune [tail_rel hu hv,h.clear (stop_of_left hu hv) i]⟩

lemma tick : Ev (0 < P.box a e t) ∧ r ≲[mac] P.box a e t ∧ P.box a e t ≲[mac] 1 :=
  let i := (h.live.size h.place.solid).tick
  ⟨i.1,i.2.2.1,i.2.2.2.1⟩

lemma width (hu : Stop a t u) (hv : Stop a t v) :
    P.box a e u ≲[mac] (P.box a e v + |u-v|) := by
  let z : Hy (ℝ → V 4) := P.place a e
  have x : Solid (z u) := h.voyage.solid hu
  have y : Solid (z v) := h.voyage.solid hv
  have k : ‖z u-z v‖ ≲[mac] u-v := h.voyage.lip hv hu
  have p : Ev (0 < P.D (z v)) := (h.sub hv).tick.1
  change P.D (z u) ≲[mac] (P.D (z v) + |u-v|)
  tune [h.live.tuneBox.dist x,h.live.tuneBox.dist y,h.live.tuneBox.floor,
    rel_tick s.d (z u),rel_tick s.d (z v),rel_move (d := s.d) y x,k,p]

lemma narrow (hu : Stop a t u) (i : P.box a e u ≺[mac] b^600) :
    P.box a e u ≐[mac] (P.box a e t + |u-t|) := by
  tune [(h.sub hu).tick,h.tick,h.width hu stop_right,h.width stop_right hu,h.clear hu i,
    flip u t]

lemma knot_funds {A : Hy ℝ} {cost : Hy (ℝ → ℝ)}
    (j : ∀ u : Hy ℝ, Stop a t u → cost u ≲[subp] |A| * knot r t u) :
    Funds a t A cost :=
  funds_by ((knot_bill h.trip.length t).scale A (by tune [])) j

end Blade

/-- Slightly reduced value gain. -/
def tail (r b D : ℝ) := b ^ (0.4:ℝ) * (r/D) ^ (0.15:ℝ)

namespace Blade

variable (h : Blade n s P a e t)
include h

lemma both :
    ‖P.path a e t - s.ref a e t‖ ≲[subp] tail r b (P.box a e t) ∧
    ‖P.corrected a e t - s.ref a e t‖ ≲[subp] tail r b (P.box a e t) := by
  unfold tail
  refine h.toPairing.both (by simp; tune []) (h.knot_funds fun u hu => ?_) ?_
  · change (1+1/P.box a e u)*fall r b (P.box a e u) ≲[subp] _
    unfold fall
    by_cases i : P.box a e u ≺[mac] b^600
    · tune [h.tick,(h.sub hu).tick,knot_value t u,h.narrow hu i]
    · tune [h.tick,(h.sub hu).tick,knot_value t u,i,span_bound stop_right hu,h.trip.length]
  · change fall r b (P.box a e t) ≲[subp] _
    unfold fall
    tune [h.tick]

lemma tail_small : tail r b (P.box a e t) ≲[subp] b^(0.4:ℝ) := by
  unfold tail
  tune [h.tick]

lemma position : ‖(P.path a e t).1 - (s.ref a e t).1‖ ≺[poly] 1 := by
  have w := grip_weight (m := 0) (by tune []) h.trip.length
  have v := h.compare w (A := r^(0.15:ℝ))
    ((price_le (w.val stop_left) _).trans (by simp; tune []))
    (h.knot_funds fun u hu => by
      change (1+grip r t 0 u/P.box a e u)*fall r b (P.box a e u) ≲[subp] _
      unfold fall
      have l : u-t ≲[subp] 1 := by tune [span_bound stop_right hu,h.trip.length]
      have g := grip_size (m := 0) (by tune []) (by tune []) l
      by_cases i : P.box a e u ≺[mac] b^600
      · tune [(h.sub hu).tick,knot_value t u,h.clear hu i,l,g]
      · tune [(h.sub hu).tick,knot_value t u,i,l,g])
  have p : ‖(P.path a e t).1 - (s.ref a e t).1‖ ≲[subp] r^(0.15:ℝ) :=
    ((price_iff (w.val stop_right)).mp v).1
  tune [p]

end Blade

lemma blade_gauge : Gauge (b^700) (b^(0.3:ℝ)) :=
  ⟨by tune [],by tune []⟩

lemma Live.blade (h : Live n s P) (j : Trip s.d.cap s.model a e t)
    (wide : P.D (tx a e.1) ≐[poly] 1)
    (clear : ∀ u : Hy ℝ, Stop a t u → ∀ x : Hy (V 3),
      ‖x - (s.ref a e u).1‖ ≲[mac] b^700 →
      Stage s.d.cap (tx u x) →
      P.D (tx u x) ≺[mac] b^600 →
      u-t ≲[mac] P.D (tx u x)) :
    Blade n s P a e t := by
  have mk (u : Hy ℝ) (hu : Stop a t u) (p : Pairing n s P a e e u)
      (w : Tube a u (b^700) (b^(0.3:ℝ)) (P.path a e) (s.ref a e)) :
      Blade n s P a e u := by
    refine ⟨p,?_,fun {v} hv i => ?_⟩
    · simpa [Show.box,Show.place,event] using! wide
    · have : v-t ≲[mac] P.box a e v :=
        clear v (stop_of_left hu hv) (P.path a e v).1
          (by tune [(w hv).left]) (p.sub hv).place i
      tune [tail_rel hu hv,this]
  have i : ‖P.start a e-e‖ ≺[poly] 1 := by
    have k : ‖P.start a e-e‖ ≲[subp] fall r b (P.D (tx a e.1)) :=
      (h.slip j.start).undress j.initial.solid
    tune [k,fall_plain (h.size j.start.solid) wide]
  obtain ⟨p,w⟩ := h.launch (.inr j.toTrail) j.initial.solid blade_gauge (e := e)
    (fits_of_loose (blade_gauge.loose (by tune [i.vfst]) (by tune [i.vsnd])))
    (fun u hu p w => by
      have q := mk u hu p w
      exact blade_gauge.loose (by tune [q.position]) (by tune [q.both.1.vsnd,q.tail_small]))
  exact mk t stop_right p w

/-- A time scale, often the leg length. -/
structure TimeScale (d : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  length : d ≲[mac] 1
  lower : 1 ≲[poly] d

variable {d : Hy ℝ}

lemma TimeScale.tick (h : TimeScale d) : Ev (0 < d) ∧ d ≲[mac] 1 ∧ 1 ≲[poly] d :=
  ⟨h.pos,h.length,h.lower⟩

lemma settles_split {β : Budget} {A : Hy ℝ} {f : Hy (ℝ → ℝ)} (hu : Stop a t u)
    (p : Settles β A a u f) (q : Settles β A u t f) :
    Settles β A a t f := by
  intro r
  have e : Ev (charge a u f + charge u t f = charge a t f) :=
    filter_all _ => charge_split (¡r).cont ¡hu
  refine ⟨r,?_⟩
  ugrow [e,(p (rate_sub r stop_left hu)).bound,(q (rate_sub r hu stop_right)).bound]

namespace Blade

variable (h : Blade n s P a e t)
include h

lemma ordinary (k : P.box a e t ≐[poly] 1) (hu : Stop a t u) :
    P.box a e u ≐[poly] 1 := by
  by_cases i : P.box a e u ≺[mac] b^600
  · tune [h.narrow hu i,h.tick,k,i]
  · tune [i,(h.sub hu).tick]

lemma patch (i : P.box a e t ≺[poly] 1) :
    ∃ u : Hy ℝ, Stop a t u ∧ u-t ≺[mac] b^600 ∧ 1 ≲[poly] (u-t) := by
  have g : 1 ≲[poly] (a-t) := by tune [h.width stop_left stop_right,h.wide,i]
  let u : Hy ℝ := t + b^1000*(a-t)
  refine ⟨u,?_,?_⟩
  · have v : Ev (0 < b^1000 ∧ b^1000 < 1) := by tune []
    filter_upwards [v] with _ k
    rcases le_total a t with m|m
    · exact mem_uIcc.mpr (.inl (by unfold u; constructor <;> nlinarith))
    · exact mem_uIcc.mpr (.inr (by unfold u; constructor <;> nlinarith))
  · have w : Ev (u-t = b^1000*(a-t)) := .of_forall (by intro; unfold u; ring)
    tune [w,g,h.trip.length,flip t a]

lemma pay_last (i : P.box a e t ≺[poly] 1) (k : ℕ) :
    Settles subp (r*b^(0.4:ℝ)) a t (toll s P a e true k r (grip r t (P.box a e t))) := by
  obtain ⟨u,hu,w,l⟩ := h.patch i
  have wt := grip_weight (h.tick.1.mono le_of_lt) h.trip.length
  have g (v : Hy ℝ) (hv : Stop a t v) :=
    grip_size (u := v) (t := t) (h.tick.1.mono le_of_lt) (by tune [h.tick])
      (by tune [span_bound stop_right hv,h.trip.length])
  apply settles_split hu
  · refine h.pay_plain stop_left hu wt (fun v hv => ?_) (by tune []) k
    have j := stop_of_left hu hv
    have e₁ := span_bound stop_right (earlier hu hv)
    have y : v-t ≐[poly] 1 := by
      tune [e₁,flip t v,l,span_bound stop_right j,h.trip.length]
    refine ⟨show P.box a e v ≐[poly] 1 from ?_,by tune [g v j,h.tick,y]⟩
    by_cases n : P.box a e v ≺[mac] b^600
    · tune [h.narrow j n,h.tick,y]
    · tune [n,(h.sub j).tick]
  · refine h.pay_fair hu stop_right wt (fun v hv => ?_) true k
    have j := stop_of_right hu hv
    have n : P.box a e v ≺[mac] b^600 := by
      tune [h.width j stop_right,i,span_bound stop_right hv,flip t u,w]
    change P.box a e v ≐[subp] _
    tune [h.narrow j n,h.tick,g v j]

lemma payment (hd : TimeScale d) (l : t-a ≲[mac] d) (k : ℕ) :
    ∃ W : Hy (ℝ → ℝ), Weight a t W ∧
      (∀ u : Hy ℝ, Stop a t u → r ≲[subp] W u) ∧ W a ≲[subp] d ∧
      (P.box a e t ≐[poly] 1 → d ≲[subp] W t) ∧
      Settles subp (r*b^(0.4:ℝ)) a t (toll s P a e true k r W) := by
  by_cases i : P.box a e t ≺[poly] 1
  · have p := h.tick.1.mono le_of_lt
    have g (u : Hy ℝ) (hu : Stop a t u) := grip_size (u := u) (t := t) p (by tune [i])
      (by tune [span_bound stop_right hu,h.trip.length])
    exact ⟨_,grip_weight p h.trip.length,fun u hu => by tune [g u hu,p],
      by tune [g _ stop_left,l,flip t a,i,hd.tick],fun j => by tune [i,j],h.pay_last i k⟩
  · have p := hd.pos.mono le_of_lt
    have w := grip_weight p h.trip.length
    have g (u : Hy ℝ) (hu : Stop a t u) : grip r t d u ≐[subp] d := by
      have v := span_bound stop_right hu
      tune [grip_size (u := u) (t := t) p (by tune [hd.tick]) (by tune [v,h.trip.length]),
        hd.tick,v,l]
    exact ⟨_,w,fun u hu => by tune [g u hu,hd.tick], (g _ stop_left).1,
      fun _ => (g _ stop_right).2,h.pay_plain stop_left stop_right w (fun u hu =>
        ⟨h.ordinary (by tune [i,h.tick]) hu,by tune [g u hu,hd.tick]⟩) (by tune []) k⟩
end Blade

namespace TimeScale

variable (hd : TimeScale d) {cap : Hy ℝ}
include hd

lemma pad_fee (i : Mark cap a e) (pr : Bool) (k : ℕ) :
    Fee mac k r d (fun v => reset pr (pad r d e v)) 0 ∧
    OJet mac k 1 (fun v => reset pr (pad r d e v)) 0 := by
  have p : Fee mac k r d (pad r d e) 0 := Fee.pad _
  have q : OJet mac k (r/d) (pad r d e) 0 :=
    (p.fst.mono (by tune [hd.tick])).prodMk p.snd
  have j := q.chain (((i.resetJet pr).osc k).congr_point (.of_forall (pad_zero ..).symm))
    (by tune [hd.tick])
  exact ⟨⟨by simpa only [reset_fst] using p.fst, j.snd.mono (by tune [])⟩,j.mono (by tune [hd.tick])⟩

lemma pad_cd (e : Hy Phase) (k : ℕ) :
    Ev (ContDiffAt ℝ k (pad r d e) 0) :=
  (Fee.pad (β := mac) e).cd

lemma model_fee {g : Hy Met} (l : t-a ≲[mac] d) (h : Station cap g)
    (j : Trip cap g a e t) (pr : Bool) (k : ℕ) :
    Fee mac k r d (fun v => run pr g a (pad r d e v) t) 0 := by
  let D : Hy ℝ := min 1 d
  have eD : D ≐[mac] d := by unfold D; tune [hd.tick,ev_min 1 d]
  have w : Weight a t (fun _ => D) := Weight.const
    (by unfold D; tune [hd.tick,ev_min 1 d]) (by tune [l,eD])
  obtain ⟨f,s⟩ := hd.pad_fee j.initial pr k
  have y : Fee mac k r D (fun v => run pr g a (pad r d e v) t) 0 :=
    ((j.routes h.arena pr).plot (hd.pad_cd e) (.of_forall (pad_zero ..))).easy_fee le_rfl w
      (fun u hu => by simp only [pad_zero]; exact h.easy (j.mark_run hu pr) pr)
      (by simpa [run])
      (by simpa [run] using (show Fee mac k r D (fun v => reset pr (pad r d e v)) 0 from
        ⟨f.fst,f.snd.mono (by tune [eD])⟩)) stop_right
  exact ⟨y.fst,y.snd.mono (by tune [eD])⟩

end TimeScale

lemma Blade.osc (h : Blade n s P a e t) (hd : TimeScale d) (l : t-a ≲[mac] d) (k : ℕ) :
    let f : Hy (Phase → Phase) := fun (v : Phase) =>
      pcRay P.g P.c a (pad r d e v) t - pRay s.model a (pad r d e v) t
    OJet subp k (r*b^(0.4:ℝ)) (fun v => (f v).1) 0 ∧
      (P.box a e t ≐[poly] 1 → OJet subp k (r*b^(0.4:ℝ)/d) (fun v => (f v).2) 0) := by
  obtain ⟨W,w,i,j,u,p⟩ := h.payment hd l k
  obtain ⟨f,v⟩ := hd.pad_fee h.model.initial true k
  have r := h.ride.oscillation mac_subp h.live.arena h.live.station h.model w i
    (by tune []) (by tune [])
    (fun _ hu => (h.sub hu).both.2.trans (h.sub hu).tail_small) p
    (hd.pad_cd e) (.of_forall (pad_zero ..)) (hd.pad_cd e) (.of_forall (pad_zero ..))
    v ⟨f.fst.mono_budget mac_subp, (f.snd.mono_budget mac_subp).mono
      (by tune [j,w.val stop_left])⟩
    (by simp only [sub_self]; exact ⟨.const _,.const _⟩)
  exact ⟨r.fst,fun k => r.snd.mono (by tune [u k,hd.tick])⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong
