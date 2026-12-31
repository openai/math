module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Helm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour.Range
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Picard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Kernel

/-!
# Orbital normalization

Parts:

* Fields: Filtered fields for the oscillator normalization
* Shear: Long shear and orbital homotopy
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Toll

open ZoomCalc

open Rotor

-- We keep a fixed standing set of analysis instances in the internal spin proof
-- (these are among the parameters on the provider of SpinTheory).

set_option linter.unusedSectionVars false

attribute [local irreducible] stepR
variable [Zoom] [Request] [Design] [Forecast]
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [GenericTheory] [FourierTheory] [PlaneTheory]

/-!
## Fields: Filtered fields for the oscillator normalization

The oscillator part of the ray construction (for both kinds of station)
will balance the hard modes into integrable resonance islands. Here we
build the filtered Lie algebra of fields. It controls:

* localization both absolute and (more tightly) modulo axially
  invariant fields;
* prices for the high-order Picard iteration;
* widths including a generous width for the rotation variable;
* exact spectrum constraint (through the gate) for the first two angles;
* liftability, conicity, periodicity.

See also `Ray.Helm`.
-/

section Fields

structure Spin (s : Tour) where
  p : s.Pilot
  g : s.Gate
  t : Tempo
  hs : s.Ready
  hp : p.Valid
  hg : s.Closed g
  ht : t.Valid s.toParams

namespace Spin
open scoped Toll.Pay

variable {s : Tour} (b : Spin s) {i : s.index} {z y : Orbit}

theorem stable {k} (hk : s.Fits k) (w : b.p.New i k z) (d : y ∈ disc (s.fare 10) z) :
    b.p.New i k y :=
  w.stable_new b.hp b.hs hk (d.price.mono (by rtoll s))

local macro "fits_" : tactic => `(tactic| exact fits _ (by norm_num) (by norm_num))

theorem nine : s.Fits 9 := by fits_

/-! ## Rotating arcs -/

theorem act_lip (w : b.p.New i 9 z) (θ : Actions)
    (d : y ∈ disc (s.fare 10) z) :
    act θ y ∈ disc (s.fare 10) (act θ z) := by
  let a : Orbit := (![z.1 0 + θ 0,z.1 1 + θ 1,0,z.1 3 + θ 2], ![z.2 0,ax z,0,z.2 3])
  have h : Hol (fun y => act θ y - a) (disc 0 z) :=
    ((hol_act w.exact_ax θ).comp ((Hol.const θ).pair .id)
      (fun _ hy => ⟨mem_disc_self,hy⟩)).sub (.const _)
  have p (v : Orbit) (hv : High 0 (v-z)) : Price 0 (act θ v - a) := by
    have va := ax_disc w.exact_ax hv
    have x : Price 0 (xx v) := by
      rw [← add_sub_cancel (xx z) (xx v)]
      exact ((w.price_xx b.hs).mono (by rtoll s)).add (hv.price.fst.apply 2)
    have y : Price 0 (yy v) := by
      rw [yy, ← add_sub_cancel (z.2 2) (v.2 2)]
      exact ((((w.price_two b.hs).mono (by rtoll s)).add
        (hv.price.snd.apply 2)).div va.low).mono (by simp)
    have rx : Price 0 (rotx (θ 3) v) := by payas (rtoll s) Price.cos _ * x + Price.sin _ * y
    have ry : Price 0 (roty (θ 3) v) := by payas (rtoll s) Price.cos _ * y - Price.sin _ * x
    have rs : Price 0 (spin (θ 3) v) := by
      exact (((x.mul y).sub (rx.mul ry)).div Toll.Pay.lowTwo).mono (by simp)
    change Price 0 ((act θ v).1 - a.1, (act θ v).2 - a.2)
    refine Price.pair (Plane.byFour ?_ ?_ ?_ ?_) (Plane.byFour ?_ ?_ ?_ ?_)
    · change Price _ (_+θ 0 - (_+θ 0))
      rw [add_sub_add_right_eq_sub]
      exact hv.price.fst.apply 0
    · change Price _ (v.1 1 + θ 1 + _ - (_+θ 1))
      rw [add_sub_right_comm, add_sub_add_right_eq_sub]
      exact (hv.price.fst.apply 1).add rs
    · exact rx.sub .zero
    · change Price _ (_+θ 2 - (_+θ 2))
      rw [add_sub_add_right_eq_sub]
      exact hv.price.fst.apply 3
    · exact hv.price.snd.apply 0
    · exact hv.price.snd.apply 1
    · exact ((va.price.mul ry).mono (by simp)).sub .zero
    · exact hv.price.snd.apply 3
  have e := h.high_sub_disc p (d.mono (by rtoll s)) mem_disc_self d
  rw [zero_add, sub_zero, sub_sub_sub_cancel_right] at e
  exact e

theorem in_fan {θ : Actions} :
    θ ∈ s.fan ↔ ∀ j, High (![s.fare 8,s.fare 8,s.fare 8,s.spinCost] j) (θ j) := by
  simp only [fan, box, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero]

theorem fan_zero : 0 ∈ s.fan := in_fan.2 fun _ => .zero

theorem fan_add {θ ψ : Actions} (h : θ ∈ s.fan) (g : ψ ∈ s.fan) :
    θ + ψ ∈ s.fan :=
  in_fan.2 fun j => (in_fan.1 h j).add (in_fan.1 g j)

theorem fan_high {θ : Actions} (h : θ ∈ s.fan) : High 0 θ :=
  high_pi_iff.2 fun j => (in_fan.1 h j).mono (by fin_cases j <;> simp <;> rtoll s)

def Ride (i : s.index) (z : K → Orbit) : Prop :=
  ∃ c, b.p.New i 9 c ∧ ∃ θ y, Arc θ ∧ Set.MapsTo θ delta s.fan ∧ Arc y ∧
    Set.MapsTo y delta (disc (s.fare 10) c) ∧ ∀ t ∈ delta, z t = act (θ t) (y t)

variable {b} {r : K → Orbit}

theorem Ride.new (h : b.Ride i r) {t} (ht : t ∈ delta) : b.p.New i 9 (r t) := by
  obtain ⟨c,w,θ,y,-,-,-,d,e⟩ := h
  rw [e _ ht]
  exact (b.stable nine w (d ht)).act_new _

theorem Ride.arc (h : b.Ride i r) : Arc r := by
  obtain ⟨c,w,θ,y,a,f,u,d,e⟩ := h
  exact ((hol_act w.exact_ax 0).arc (a.pair u) (fun _ ht =>
    ⟨by simpa [disc] using fan_high (f ht), (d ht).mono (by rtoll s)⟩)).congr
      fun _ ht => (e _ ht).symm

theorem tiny (w : b.p.New i 9 z) (a : Arc r) (d : Set.MapsTo r delta (disc (s.fare 10) z)) :
    b.Ride i r :=
  ⟨z,w,_,_,.const 0,fun _ _ => fan_zero,a,d,
    fun _ ht => (act_zero (b.stable nine w (d ht)).ax_pos.ne').symm⟩

theorem Ride.perturb (h : b.Ride i r) {v : Orbit} (hv : High (s.fare 10) v) :
    b.Ride i (fun t => r t + v) := by
  have d' (t) : r t + v ∈ disc (s.fare 10) (r t) := by simpa [disc] using hv
  have ax (t) (ht : t ∈ delta) :=
    (b.stable nine (h.new ht) (d' t)).exact_ax
  obtain ⟨c,w,θ,y,a,f,_,d,e⟩ := id h
  refine ⟨c,w,θ,fun t => act (-θ t) (r t + v),a,f,
    arc_act (h.arc.add (.const v)) ax a.neg (fun _ ht =>
      ((fan_high (f ht)).price.neg.sub
       (fan_high (f zero_mem_delta)).price.neg).apply 3), ?_, ?_⟩
  · intro t ht
    refine (b.act_lip (h.new ht) (-θ t) (d' t)).sub_trans ?_
    rw [e _ ht, act_neg (b.stable nine w (d ht)).ax_pos.ne']
    exact d ht
  · intro t ht
    rw [← act_add (ax t ht).low.ne_zero, add_neg_cancel, act_zero (ax t ht).low.ne_zero]

/-! ## Filtered algebra -/

variable (b)

def Moves (i : s.index) (z : Orbit) (v : X4) : Prop :=
  b.t.Deck v ∨ (¬ b.p.New i 1 z ∧ ∃ a, v = stepVec (0,a))

def shift (v : X4) (z : Orbit) : Orbit := (z.1+v,z.2)

theorem action_walk (z : Orbit) (x : K × K) : action (walk x z) = action z :=
  Pilot.action_shift _ rfl

theorem new_walk {k} (w : b.p.New i k z) (x : K × K) :
    b.p.New i k (walk x z) :=
  w.shift _ rfl

theorem lifts_walk (z : Orbit) : Lifts (fun x => walk x z) :=
  ((LiftsOn.const _).add lifts_stepVec).pair (.const _)

abbrev Field (s : Tour) := s.index × Orbit → K

def notes (n : ℕ) (i : s.index) (z : Orbit) :=
  b.g i n (s.lab i (action z)).pitch

structure Tame (l : Bool) (n : ℕ) (p : ℝ) (wt : K → K) (f : Field s) : Prop where
  lifts : LiftsOn f b.p.bore
  arc {i : _} {r : _} : b.Ride i r → Arc (fun t => f (i,r t))
  price {i : _} {z : _} : b.p.New i 9 z → Price p (f (i,z))
  scale {i : _} {z : _} : b.p.New i 9 z → ∀ {a}, 0 < a → ExactPrice 0 a →
    f (i,OpticK.scale a z) = wt a * f (i,z)
  move {i : _} {z : _} : b.p.New i 9 z → ∀ {v}, b.Moves i z v →
    f (i,shift v z) = f (i,z)
  cut {i : _} {z : _} : b.p.New i 9 z → l = true → ¬ b.p.New i 6 z → f (i,z) = 0
  range {i : _} {z : _} : b.p.New i 9 z →
    b.t.Range (b.notes n i z) (fun x => f (i,walk x z))

variable {b} {l l' : Bool} {n n' : ℕ} {p p' : ℝ} {wt : K → K}
variable {f g : Field s}

theorem Moves.pitch {v} (h : b.Moves i z v) : v 2 = 0 := by
  rcases h with d | ⟨_,a,rfl⟩
  · exact d.pitch
  · rfl

theorem tame {f : s.Field} (h : s.Envelope b.p b.g b.t n p f) :
    b.Tame false n p id (Function.uncurry f) where
  lifts := h.lifts
  arc := by
    rintro i r ⟨c,w,θ,y,a,e,u,d,hr⟩
    exact ((h.orb w).arc (a.pair u) (fun _ ht => ⟨e ht,d ht⟩)).congr
      fun _ ht => by rw [hr _ ht]; rfl
  price w := h.paid w
  scale w _ := h.conic w _
  move w v m := by
    rcases m with d | ⟨u,a,rfl⟩
    · exact h.periodic w _ d
    · exact h.soft w u a
  cut _ := by simp
  range := by
    intro i z w
    apply Tempo.Range.of b.ht.freq_pos.ne'
      (h.lifts.comp ((LiftsOn.const i).pair (lifts_walk z)) (fun x _ => b.new_walk w x))
    · exact walk_period (f := f i) b.ht.m_int fun x => h.periodic (b.new_walk w x)
    · exact fun _ hk hc => h.spectrum w _ ⟨_,hk,rfl,hc⟩

namespace Tame

theorem envelope (h : b.Tame l n p id f) :
    s.Envelope b.p b.g b.t n p (Function.curry f) where
  conic w _ := h.scale w
  periodic w _ d := h.move w (.inl d)
  lifts := h.lifts
  paid w := h.price w
  orb w := fun {_} a d =>
    h.arc ⟨_,w,_,_,a.fst,fun _ ht => (d ht).1,a.snd,fun _ ht => (d ht).2,fun _ _ => rfl⟩
  spectrum := by
    rintro i z w _ ⟨k,hk,rfl,hc⟩
    exact (h.range w).spec.mem hk hc
  soft w u a := h.move w (.inr ⟨u,a,rfl⟩)

theorem mono (h : b.Tame l n p wt f) (d : n ≤ n') (e : p' ≤ p) :
    b.Tame l n' p' wt f where
  __ := h
  price w := (h.price w).mono e
  range w := (h.range w).mono fun _ => b.hg.mono d

theorem widen (h : b.Tame l n p wt f) :
    b.Tame false n p wt f :=
  { h with cut := by simp }

theorem zero : b.Tame l n p wt 0 where
  lifts := .const _
  arc _ := .const _
  price _ := .zero
  scale := by simp
  move _ _ _ := rfl
  cut _ _ _ := rfl
  range _ := .zero

theorem add (h : b.Tame l n p wt f) (u : b.Tame l n p wt g) :
    b.Tame l n p wt (f+g) where
  lifts := h.lifts.add u.lifts
  arc e := (h.arc e).add (u.arc e)
  price w := (h.price w).add (u.price w)
  scale w a pa ea := by simp only [Pi.add_apply, h.scale w pa ea, u.scale w pa ea, mul_add]
  move w _ m := by simp only [Pi.add_apply, h.move w m, u.move w m]
  cut w e v := by simp only [Pi.add_apply, h.cut w e v, u.cut w e v, add_zero]
  range w := (h.range w).add (u.range w)

theorem sum {ι : Type*} (S : Finset ι) {f : ι → Field s}
    (h : ∀ j ∈ S, b.Tame l n p wt (f j)) :
    b.Tame l n p wt (∑ j ∈ S, f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert j S d ih =>
    rw [Finset.sum_insert d]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih fun _ m => h _ (Finset.mem_insert_of_mem m))

theorem smul (h : b.Tame l n p wt f) {a : K} (pa : Price p' a) :
    b.Tame l n (p'+p) wt (a • f) where
  lifts := (LiftsOn.const _).mul h.lifts
  arc e := (Arc.const _).mul (h.arc e)
  price w := pa.mul (h.price w)
  scale w _ d e := by simp only [Pi.smul_apply, smul_eq_mul, h.scale w d e]; ring
  move w _ m := by simp only [Pi.smul_apply, h.move w m]
  cut w e v := by simp only [Pi.smul_apply, h.cut w e v, smul_zero]
  range w := (h.range w).const_mul _

theorem neg (h : b.Tame l n p wt f) : b.Tame l n p wt (-f) := by
  simpa using h.smul Price.one.neg

theorem sub (h : b.Tame l n p wt f) (u : b.Tame l n p wt g) :
    b.Tame l n p wt (f-g) :=
  sub_eq_add_neg f g ▸ h.add u.neg

theorem mul {wf wg} (h : b.Tame l n p wf f) (u : b.Tame l' n' p' wg g)
    (e : ∀ a, wf a * wg a = wt a) :
    b.Tame (l || l') (n+n') (p+p') wt (f*g) where
  lifts := h.lifts.mul u.lifts
  arc d := (h.arc d).mul (u.arc d)
  price w := (h.price w).mul (u.price w)
  scale w a d v := by
    rw [Pi.mul_apply, h.scale w d v, u.scale w d v, ← e, Pi.mul_apply]
    ring
  move w _ m := by simp only [Pi.mul_apply, h.move w m, u.move w m]
  cut w d v := by
    rw [Pi.mul_apply]
    rcases Bool.or_eq_true_iff.mp d with r | r
    · rw [h.cut w r v, zero_mul]
    · rw [u.cut w r v, mul_zero]
  range w := (h.range w).mul (u.range w) (fun _ _ => b.hg.add)

theorem hol (h : b.Tame l n p wt f) (w : b.p.New i 9 z) :
    Hol (fun y => f (i,y)) (disc (s.fare 10) z) :=
  fun {_} a d => h.arc (tiny w a d)

end Tame

/-! ## Derivatives -/

def rate (v : Orbit) (f : Field s) (x : s.index × Orbit) :=
  Picard.rate x.2 v (fun y => f (x.1,y))

theorem Tame.dif (h : b.Tame l n p wt f) (w : b.p.New i 9 z) (v) :
    HasDifZ (fun y => f (i,y)) z v (rate v f (i,z)) := by
  have d := ((h.hol w).at_disc mem_disc_self).hasDifZ v
  rw [rate, Picard.rate_eq d]
  exact d

variable {v : Orbit}

theorem Moves.near {x} (m : b.Moves i z x) (d : High (s.fare 10) (y-z)) :
    b.Moves i y x := by
  rcases m with e | ⟨a,c⟩
  · exact .inl e
  · exact .inr ⟨fun h => a (b.stable (by fits_) h d.sub_symm), c⟩

theorem note_change (w : b.p.New i 9 z) (d : High (s.fare 10) (y-z)) {x}
    (h : b.notes n i y x) :
    b.notes n i z x := by
  refine b.hg.recenter h ?_
  have a := w.action_lip b.hs nine (by rtoll s) d.price
  exact (w.zone.pitch_lip b.hs nine (by rtoll s) a).mono (by rtoll s)

theorem shift_add (x) (z v : Orbit) : shift x z + v = shift x (z+v) :=
  Prod.ext (add_right_comm ..) rfl

theorem Tame.rate_range (h : b.Tame l n p wt f) (hv : Price 0 v)
    (w : b.p.New i 9 z) :
    b.t.Range (b.notes n i z) (fun x => rate v f (i,walk x z)) := by
  let a := mon (s.fare 10)
  have close (y : Orbit) {u} (hu : u ∈ delta) :
      y + u • (a • v) ∈ disc (s.fare 10) y := by
    rw [mem_disc, add_sub_cancel_left]
    exact (hu.smul_price ((Price.mon _).smul hv)).mono (by simp)
  apply Tempo.Range.deriv (F := fun u x => f (i, walk x z + u • (a • v))) (v := a⁻¹)
  · exact fun x => (h.hol (b.new_walk w x)).arc (.line ..) fun _ hu => close _ hu
  · intro u hu
    have e (x) : walk x z + u • (a • v) = walk x (z + u • (a • v)) := shift_add _ _ _
    simp_rw [e]
    exact (h.range (b.stable nine w (close _ hu))).mono fun _ =>
      note_change w (close _ hu)
  · intro x
    exact (h.dif (b.new_walk w x) v).congr_line (Filter.Eventually.of_forall fun t => by
      rw [zero_add, smul_eq_mul, smul_smul, inv_mul_cancel_right₀ (mon_pos _).ne'])

theorem scale_line (a t : K) (z v : Orbit) :
    OpticK.scale a z + t • OpticK.scale a v = OpticK.scale a (z+t • v) := by
  apply Prod.ext
  · rfl
  · exact (by change a • z.2 + t • (a • v.2) = a • (z.2+t • v.2); module)

theorem Tame.rate_tame {out : K → K} (h : b.Tame l n p wt f) (hv : Price 0 v)
    (hom : ∀ a, 0 < a → ∃ c : K, c ≠ 0 ∧ OpticK.scale a v = c • v ∧ wt a = c * out a) :
    b.Tame l n (p-s.fare 10) out (rate v f) := by
  have close : ∀ᶠ t : K in nhdsZ 0, High (s.fare 10) (t • v) :=
    (eventually_high_nhdsZ (s.fare 10)).mono fun t ht => by
      simpa using ht.smul_price hv
  have near (y : Orbit) : ∀ᶠ t : K in nhdsZ 0, High (s.fare 10) ((y + t • v)-y) := by
    simpa
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.rate_range hv⟩
  · refine (LiftsOn.difZ_family ?_ (fun x hx => h.hol hx) (.snd .id) (.const v)).congr
      fun _ hx => (h.dif hx v).difZ
    exact h.lifts.comp (((LiftsOn.id.fst).fst).pair (.snd .id))
      fun _ hx => b.stable nine hx.1 hx.2
  · intro i r a
    exact arc_of_hasDifZ (fun _ ht => h.dif (a.new ht) v)
      (close.mono (fun _ d => h.arc (a.perturb d)))
  · intro i z w
    rw [← (h.dif w v).difZ]
    exact ((h.hol w).price_difZ_disc (fun _ d => h.price (b.stable nine w d))
      mem_disc_self hv).mono (by simp)
  · intro i z w a pa ea
    obtain ⟨c,nc,e,e'⟩ := hom a pa
    apply mul_left_cancel₀ nc
    rw [← mul_assoc, ← e']
    exact ((h.dif (w.scale_new pa ea) v).dir_smul c).uniq
      (((h.dif w v).const_smul (wt a)).congr_line ((near z).mono fun _ d => by
        rw [← e, scale_line, h.scale (b.stable nine w d) pa ea]; rfl))
  · intro i z w x m
    exact (h.dif (w.shift _ m.pitch) v).uniq
      ((h.dif w v).congr_line ((near z).mono fun _ d => by
        rw [show (_,_) = shift x z from rfl, shift_add]
        exact (h.move (b.stable nine w d) (m.near d)).symm))
  · intro i z w e u
    exact (h.dif w v).uniq ((HasDifZ.const (x := z) (v := v) 0).congr_line
      ((near z).mono fun _ d =>
        (h.cut (b.stable nine w d) e fun a => u (b.stable (by fits_) a d.sub_symm)).symm))

/-! ## Extended bracket -/

theorem rate_add (v) (f g : Field s) :
    rate v (f+g) = rate v f + rate v g :=
  funext fun _ => map_add _ (fun y => f (_,y)) (fun y => g (_,y))

theorem rate_smul (v) (f : Field s) (a : K) :
    rate v (a • f) = a • rate v f :=
  funext fun _ => map_smul _ a (fun y => f (_,y))

def ex (j : Fin 4) : Orbit := (Pi.single j 1,0)
def ep (j : Fin 4) : Orbit := (0,Pi.single j 1)

def bracket (f g : Field s) : Field s :=
  (∑ j, rate (ep j) f * rate (ex j) g) -
  (∑ j, rate (ex j) f * rate (ep j) g)

theorem bracket_add (f g h : Field s) :
    bracket f (g+h) = bracket f g + bracket f h := by
  simp only [bracket, rate_add, mul_add, Finset.sum_add_distrib]
  abel

theorem add_bracket (f g h : Field s) :
    bracket (f+g) h = bracket f h + bracket g h := by
  simp only [bracket, rate_add, add_mul, Finset.sum_add_distrib]
  abel

theorem smul_bracket (a : K) (f g : Field s) :
    bracket (a • f) g = a • bracket f g := by
  simp only [bracket, rate_smul, smul_mul_assoc, smul_sub, Finset.smul_sum]

theorem bracket_eq (hf : HolAt (fun y => f (i,y)) z) (hg : HolAt (fun y => g (i,y)) z) :
    bracket f g (i,z) = OpticK.br (fun y => f (i,y)) (fun y => g (i,y)) z := by
  unfold OpticK.br
  rw [← hg.difZLinear_apply, OpticK.map_eq_xp]
  simp only [HolAt.difZLinear_apply, OpticK.X, OpticK.dx, OpticK.dp, Pi.neg_apply,
    smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
  simp only [bracket, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, rate, ex, ep,
    Picard.rate_eq (hf.hasDifZ _), Picard.rate_eq (hg.hasDifZ _), sub_eq_add_neg]

theorem price_single (j : Fin 4) : Price 0 (Pi.single j (1 : K) : Actions) := by
  refine price_pi_iff.2 fun _ => ?_
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem Tame.dx (h : b.Tame l n p id f) (j) :
    b.Tame l n (p-s.fare 10) id (rate (ex j) f) :=
  h.rate_tame ((price_single j).pair .zero)
    fun _ _ => ⟨1,one_ne_zero,by simp [OpticK.scale, ex],by simp⟩

theorem Tame.dp (h : b.Tame l n p id f) (j) :
    b.Tame l n (p-s.fare 10) (fun _ => 1) (rate (ep j) f) :=
  h.rate_tame (Price.zero.pair (price_single j))
    fun a pa => ⟨a,pa.ne',Prod.ext (smul_zero _).symm rfl,by simp⟩

theorem Tame.br (h : b.Tame l n p id f) (u : b.Tame l' n' p' id g) :
    b.Tame (l || l') (n+n') ((p-s.fare 10)+(p'-s.fare 10)) id (bracket f g) :=
  .sub (.sum _ fun _ _ => (h.dp _).mul (u.dx _) fun _ => one_mul _)
    (.sum _ fun _ _ => (h.dx _).mul (u.dp _) fun _ => mul_one _)

/-! ## Invariants and taper -/

variable (b)

theorem invariant (F : s.index → Actions → K)
    (lift : LiftsOn (Function.uncurry F) (s.zones 9))
    (ha : ∀ {i a}, b.p.Bowl i 9 a → Hol (F i) (disc (s.fare 9) a))
    (hp : ∀ {i a}, b.p.Bowl i 9 a → Price p (F i a))
    (hom : ∀ i a {x}, x ≠ 0 → F i (x • a) = wt x * F i a)
    (cut : l = true → ∀ {i a}, b.p.Bowl i 9 a → ¬ b.p.Bowl i 6 a → F i a = 0) :
    b.Tame l 0 p wt (fun x => F x.1 (action x.2)) where
  lifts := lift.comp ((LiftsOn.id.fst).pair
    (liftsOn_action LiftsOn.id.snd (fun _ w => w.ax_pos.ne'))) fun _ w => w.zone
  arc := by
    rintro i r ⟨c,w,θ,y,_,_,u,d,e⟩
    refine ((ha w).arc (arc_action u
      (fun _ ht => (b.stable nine w (d ht)).exact_ax))
      (fun _ ht => (w.action_lip b.hs nine (by rtoll s) (d ht).price).high (by rtoll s))).congr ?_
    intro t ht
    change _ = F _ _
    rw [e _ ht, action_act (b.stable nine w (d ht)).ax_pos.ne']
  price w := hp w
  scale w _ a _ := by rw [action_scale a.ne', hom _ _ a.ne']
  move w _ m := by rw [shift, Pilot.action_shift _ m.pitch]
  cut w e := cut e w
  range w := by
    simp_rw [action_walk]
    exact .const (b.hg.zero ..) _

abbrev pilot : Field s := Function.uncurry b.p.R

theorem pilot_tame : b.Tame false 0 (s.gy 300) id b.pilot :=
  b.invariant _ (b.hp.lifts_ham b.hs nine)
    (fun w => (b.hp.hol_ham b.hs nine).mono fun _ d =>
      w.zone.stable b.hs nine (d.price.mono (by rtoll s)))
    (fun w => w.shell)
    (fun _ _ _ x => Pilot.ham_smul x)
    (by simp)

def clamp (p : ℝ) (x : K) :=
  K.smoothTransition (1 + x / mon p) * K.smoothTransition (1 - x / mon p)

theorem clamp_lifts : Lifts (clamp p) := by
  unfold clamp
  exact ((LiftsOn.const _).add (.div .id (.const _) (fun _ _ => (mon_pos _).ne'))).smoothTransition.mul
    ((LiftsOn.const _).sub (.div .id (.const _) (fun _ _ => (mon_pos _).ne'))).smoothTransition

theorem clamp_hol (x : K) : Hol (clamp p) (disc p x) := by
  have h : Hol (fun x : K => x / mon p) (disc p x) := by
    simp_rw [div_eq_mul_inv]
    exact Hol.id.mul (.const _)
  refine ((hol_smoothTransition (1 + x / mon p)).comp
    ((Hol.const _).add h) ?_).mul
    ((hol_smoothTransition (1 - x / mon p)).comp ((Hol.const _).sub h) ?_)
  · intro y d
    rw [mem_disc, add_sub_add_left_eq_sub, ← sub_div]
    exact (d.div (ExactPrice.mon _).low).mono (by simp)
  · intro y d
    rw [mem_disc, sub_sub_sub_cancel_left, ← sub_div]
    exact (d.sub_symm.div (ExactPrice.mon _).low).mono (by simp)

theorem clamp_price (x) : Price 0 (clamp p x) :=
  ((Price.smoothTransition _).mul (Price.smoothTransition _)).mono (by simp)

theorem clamp_one {x : K} (d : High p x) : clamp p x = 1 := by
  have h : High 0 (x / mon p) := (d.div (ExactPrice.mon _).low).mono (by simp)
  unfold clamp
  rw [K.smoothTransition.one_of_small, K.smoothTransition.one_of_small, one_mul]
  · rw [sub_sub_cancel]; exact h
  · rw [sub_add_cancel_left]; exact h.neg

theorem clamp_ne {x} (d : clamp p x ≠ 0) : Price p x := by
  have p1 : 0 < 1 + x / mon p := lt_of_not_ge fun h =>
    d (by rw [clamp, K.smoothTransition.zero_of_nonpos h, zero_mul])
  have p2 : 0 < 1 - x / mon p := lt_of_not_ge fun h =>
    d (by rw [clamp, K.smoothTransition.zero_of_nonpos h, mul_zero])
  refine (Price.mon p).of_abs_le ?_
  have a : |x / mon p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rwa [abs_div, div_le_one (abs_pos.mpr (mon_pos _).ne')] at a

def apron (s : Tour) (i : s.index) (a : Actions) :=
  clamp (-s.radius 6) (s.pair i a).1 *
  clamp (s.unit + -2 * s.radius 6) (s.pair i a).2

def taper (s : Tour) : Field s := fun x => apron s x.1 (action x.2)

theorem taper_one (w : b.p.New i 5 z) : taper s (i,z) = 1 := by
  rw [taper, apron, clamp_one, clamp_one, one_mul]
  · exact w.zone.pair_two.high (by rtoll s)
  · exact w.pitch.high (by rtoll s)

theorem taper_tame : b.Tame true 0 0 (fun _ => 1) (taper s) := by
  apply b.invariant (apron s)
  · exact (clamp_lifts.comp (b.hs.lifts_pair.fst) (fun _ _ => trivial)).mul
      (clamp_lifts.comp (b.hs.lifts_pair.snd) (fun _ _ => trivial))
  · intro i a w
    have fits := w.zone.disc b.hs nine
    have h := b.hs.hol_pair.mono fits
    have p (x) (d : High (s.fare 9) (x-a)) :
        High s.g (s.pair i x - s.pair i a) :=
      (h.high_sub_disc (fun _ y => (fits y).pair_price nine)
        (d.mono (by rtoll s)) mem_disc_self d).mono (by rtoll s)
    have h' : Hol (s.pair i) (disc (s.fare 9) a) :=
      h.mono fun _ d => d.mono (by rtoll s)
    exact ((clamp_hol _).comp h'.fst (fun _ d => (p _ d).fst.mono (by rtoll s))).mul
      ((clamp_hol _).comp h'.snd (fun _ d => (p _ d).snd.mono (by rtoll s)))
  · exact fun _ => ((clamp_price _).mul (clamp_price _)).mono (by simp)
  · intro i a x hx
    rw [apron, pair_smul hx, one_mul]
    rfl
  · intro _ i a w u
    by_contra d
    have cd := mul_ne_zero_iff.mp d
    apply u
    refine ⟨w.pos, w.axial, clamp_ne cd.1, ?_, w.shell⟩
    have h := (clamp_ne cd.2).div s.exact_scale.low
    simp only [pair, mul_div_cancel_left₀ _ s.scale_pos.ne'] at h
    exact h.mono (by rtoll s)

end Spin

end Fields

/-!
## Shear: Long shear and orbital homotopy

We integrate along the pilot flow for time on the scale inverse to the
target resonance width. The pilot is integrable, and the large time means
large shearing, but the rotating-arc fields are preserved with *no* loss.
An exact filter identity along the shear gives the solution operator.

Then `Picard` gives the full homotopy and endpoint shear-width conclusion
needed for integrability. We use the endpoint spectrum and the supplied
marks to obtain this integrability (in the form of `License`).
-/

section Shear

namespace Spin
open scoped ZoomCalc.ZMove

variable {s : Tour} (b : Spin s) {i : s.index} {z y : Orbit}

/-! ## Velocity -/

def time (s : Tour) := mon (s.gy (-80))

theorem clock (s : Tour) : ExactPrice (s.gy (-80)) (time s) := .mon _

def V (i) (a) := time s • rates (b.p.ham i) a

variable {a : Actions}

theorem ham_disc (w : b.p.Bowl i 9 a) :
    Hol (b.p.ham i) (disc (s.gy 302) a) :=
  (b.hp.hol_ham b.hs nine).mono fun _ d =>
    (w.stable b.hp b.hs nine d.price).zone

theorem ham_at (w : b.p.Bowl i 9 a) :
    HolAt (b.p.ham i) a :=
  (b.ham_disc w).at_disc mem_disc_self

theorem V_hol (w : b.p.Bowl i 9 a) :
    Hol (b.V i) (disc (s.gy 302) a) :=
  (Hol.const _).smul (hol_pi_iff.2 fun _ =>
    (b.ham_disc w).hol_difZ_const (.disc _ _) _)

theorem V_price (w : b.p.Bowl i 9 a) :
    Price (s.gy (-82)) (b.V i a) :=
  ((clock s).price.smul (price_pi_iff.2 fun _ =>
    (b.ham_disc w).price_difZ_disc
      (fun _ d => (w.stable b.hp b.hs nine d.price).shell)
      mem_disc_self (price_single _))).mono (by rtoll s)

theorem V_lifts :
    LiftsOn (Function.uncurry b.V) {x | b.p.Bowl x.1 9 x.2} := by
  refine (LiftsOn.const _).smul (LiftsOn.pi fun _ =>
    LiftsOn.difZ_family ?_ (fun _ w => b.ham_disc w) (.snd .id) (.const _))
  exact (b.hp.lifts_ham b.hs nine).comp ((LiftsOn.id.fst.fst).pair (.snd .id))
    fun _ d => (d.1.stable b.hp b.hs nine d.2.price).zone

theorem V_scale (w : b.p.Bowl i 9 a) {x : K} (px : 0 < x) (ex : ExactPrice 0 x) :
    b.V i (x • a) = b.V i a := by
  suffices rates (b.p.ham i) (x • a) = rates (b.p.ham i) a by rw [V, this]; rfl
  funext j
  apply mul_left_cancel₀ px.ne'
  let v : Actions := Pi.single j 1
  exact (((b.ham_at (w.smul px ex)).hasDifZ v).dir_smul x).uniq
    ((((b.ham_at w).hasDifZ v).const_smul x).congr_line
      (Filter.Eventually.of_forall fun t => by
        rw [smul_comm t x, ← smul_add, Pilot.ham_smul px.ne']; rfl))

theorem V_lip (w : b.p.New i 9 z) (d : y ∈ disc (s.fare 10) z) :
    High (s.fare 8) (b.V i (action y) - b.V i (action z)) := by
  have da := w.action_lip b.hs nine (by rtoll s) d.price
  exact ((b.V_hol w).price_sub_disc (fun _ e => b.V_price (w.stable b.hp b.hs nine e.price))
    (da.high (by rtoll s)) mem_disc_self da).high (by rtoll s)

/-! ## Shear -/

def shear (i) (u : K) (z : Orbit) := act (u • b.V i (action z)) z

variable {k : ℝ}

theorem shear_new (w : b.p.New i k z) (u) : b.p.New i k (b.shear i u z) :=
  w.act_new _

theorem shear_action (w : b.p.New i k z) (u) :
    action (b.shear i u z) = action z :=
  action_act w.ax_pos.ne' _

theorem shear_add (w : b.p.New i k z) (u t) :
    b.shear i u (b.shear i t z) = b.shear i (u+t) z := by
  rw [shear, b.shear_action w, shear, ← act_add w.ax_pos.ne', ← add_smul]
  rfl

theorem shear_zero (w : b.p.New i k z) : b.shear i 0 z = z := by
  rw [shear, zero_smul, act_zero w.ax_pos.ne']

theorem shear_act (w : b.p.New i k z) (u θ) :
    b.shear i u (act θ z) = act θ (b.shear i u z) := by
  rw [shear, action_act w.ax_pos.ne', ← act_add w.ax_pos.ne', add_comm, act_add w.ax_pos.ne']
  rfl

theorem shift_act {v} (hv : v 2 = 0) (hz : ax z ≠ 0) :
    shift v z = act ![v 0,v 1,v 3,0] z := by
  rw [act_shift hz _ (by simp)]
  unfold shift
  congr 2
  ext j
  fin_cases j <;> simp [hv]

theorem shear_shift (w : b.p.New i k z) (u) {v} (hv : v 2 = 0) :
    b.shear i u (shift v z) = shift v (b.shear i u z) := by
  rw [shift_act hv w.ax_pos.ne', shift_act hv (b.shear_new w _).ax_pos.ne', b.shear_act w]

theorem shear_scale (w : b.p.New i 9 z) (u) {x} (px : 0 < x) (ex : ExactPrice 0 x) :
    b.shear i u (OpticK.scale x z) = OpticK.scale x (b.shear i u z) := by
  rw [shear, action_scale px.ne', b.V_scale w px ex, act_scale px.ne']
  rfl

theorem fare_fan {θ : Actions} (h : High (s.fare 8) θ) : θ ∈ s.fan :=
  in_fan.2 fun j => (h.apply j).mono (by fin_cases j <;> simp; rtoll s)

theorem shear_ride {r} (h : b.Ride i r) {u} (pu : Price 0 u) :
    b.Ride i (fun t => b.shear i u (r t)) := by
  obtain ⟨c,w,θ,y,a,f,r,d,e⟩ := h
  let C := u • b.V i (action c)
  have wy (t) (ht : t ∈ delta) := b.stable nine w (d ht)
  refine ⟨act C c, w.act_new _,
    fun t => θ t + u • (b.V i (action (y t)) - b.V i (action c)),
    fun t => act C (y t), ?_, ?_, ?_, ?_, ?_⟩
  · exact a.add ((Arc.const _).smul (((b.V_hol w).arc
      (arc_action r (fun t ht => (wy t ht).exact_ax)) (fun _ ht =>
        (w.action_lip b.hs nine (by rtoll s) (d ht).price).high (by rtoll s))).sub (.const _)))
  · exact fun _ ht => fan_add (f ht) (fare_fan ((pu.smul_high (b.V_lip w (d ht))).mono (by simp)))
  · exact arc_act r (fun t ht => (wy t ht).exact_ax) (.const _) (by simp)
  · exact fun _ ht => b.act_lip w _ (d ht)
  · intro t ht
    dsimp only [C]
    rw [e _ ht, b.shear_act (wy t ht), shear, ← act_add (wy t ht).ax_pos.ne',
      ← act_add (wy t ht).ax_pos.ne', add_assoc, smul_sub, sub_add_cancel]

def trail (f : Field s) (x : s.index × Orbit) (u) := f (x.1, b.shear x.1 u x.2)

def prim (f : Field s) : Field s := fun x => Kernel.prim (b.trail f x)

variable {b} {f g : Field s} {l : Bool} {n : ℕ} {p : ℝ} {wt : K → K}

attribute [local irreducible] V

theorem Tame.lifts_trail (h : b.Tame l n p wt f) :
    LiftsOn (Function.uncurry (b.trail f)) (b.p.bore ×ˢ Set.univ) := by
  have v : LiftsOn (fun x => b.V x.1.1 (action x.1.2)) (b.p.bore ×ˢ (Set.univ : Set K)) :=
    b.V_lifts.comp ((LiftsOn.id.fst.fst).pair
      (liftsOn_action (.snd (.fst .id)) (fun _ w => w.1.ax_pos.ne'))) (fun _ w => w.1)
  have u : LiftsOn (fun x => b.shear x.1.1 x.2 x.1.2) (b.p.bore ×ˢ Set.univ) :=
    liftsOn_act (.snd (.fst .id)) (fun _ w => w.1.ax_pos.ne') (LiftsOn.id.snd.smul v)
  exact h.lifts.comp ((LiftsOn.id.fst.fst).pair u) fun _ w => b.shear_new w.1 _

theorem Tame.lifts_one (h : b.Tame l n p wt f) (w : b.p.New i 9 z) :
    Lifts (b.trail f (i,z)) :=
  h.lifts_trail.comp ((LiftsOn.const (i,z)).pair .id) fun _ _ => ⟨w,trivial⟩

theorem Moves.shear {v} (m : b.Moves i z v) (w : b.p.New i 9 z) (u) :
    b.Moves i (b.shear i u z) v := by
  simp only [Moves, Pilot.New, b.shear_action w]
  exact m

theorem Tame.primitive (h : b.Tame l n p wt f) :
    b.Tame l n p wt (b.prim f) where
  lifts := Kernel.lifts_prim (h.lifts_trail.mono fun _ d => ⟨d.1,trivial⟩)
  price w := Kernel.price_prim ((h.lifts_one w).mono (Set.subset_univ _))
    fun _ _ => h.price (b.shear_new w _)
  arc d := Kernel.arc_prim
    (fun _ hu => h.arc (b.shear_ride d (Kernel.unit_price hu)))
    fun _ ht => (h.lifts_one (d.new ht)).mono (Set.subset_univ _)
  scale w _ px ex := by
    rw [prim, prim, ← Kernel.prim_const_mul]
    refine Kernel.prim_congr fun u _ => ?_
    unfold trail
    dsimp only
    rw [b.shear_scale w _ px ex, h.scale (b.shear_new w _) px ex]
  move w v m := by
    refine Kernel.prim_congr fun u _ => ?_
    unfold trail
    dsimp only
    rw [b.shear_shift w _ m.pitch, h.move (b.shear_new w _) (m.shear w _)]
  cut w e u := by
    rw [← Kernel.prim_const 0]
    refine Kernel.prim_congr fun _ _ => h.cut (b.shear_new w _) e ?_
    rw [Pilot.New, b.shear_action w]
    exact u
  range := by
    intro i z w
    apply Tempo.Range.prim
    · exact h.lifts_trail.comp (((LiftsOn.const i).pair
        ((lifts_walk z).comp (.fst .id) (fun _ _ => trivial))).pair (.snd .id))
        fun _ _ => ⟨b.new_walk w _,trivial⟩
    · intro u _
      have e (x) : b.trail f (i,walk x z) u = f (i, walk x (b.shear i u z)) :=
        congrArg (fun y => f (i,y)) (b.shear_shift w u (v := stepVec x) rfl)
      simp_rw [e]
      have a := h.range (b.shear_new w u)
      rw [notes, b.shear_action w] at a
      exact a

/-! ## Homological equation -/

theorem Tame.atZ (h : b.Tame l n p wt f) (w : b.p.New i 9 z) :
    HolAt (fun y => f (i,y)) z :=
  (h.hol w).at_disc mem_disc_self

theorem Tame.rate_trail (h : b.Tame l n p wt f) (w : b.p.New i 9 z) :
    HasDifZ (b.trail f (i,z)) 0 1 (time s * bracket b.pilot f (i,z)) := by
  have a : HolAt (fun t => act t z) 0 :=
    (holAt_act w.ax_pos.ne' 0).comp (f := fun t => (t,z)) (HolAt.id.pair (.const z))
  have d := a.hasDifZ (rates (b.p.ham i) (action z))
  rw [rotation w.ax_pos.ne' (b.ham_at w)] at d
  have e : HasDifZ (fun θ => f (i, act θ z)) 0 (rates (b.p.ham i) (action z))
      (bracket b.pilot f (i,z)) := by
    have g : HolAt (fun y => f (i,y)) (act 0 z) := by rw [act_zero w.ax_pos.ne']; exact h.atZ w
    have dg := d.comp g
    rw [act_zero w.ax_pos.ne'] at dg
    rw [bracket_eq (b.pilot_tame.atZ w) (h.atZ w)]
    exact dg
  refine (e.dir_smul (time s)).congr_line (Filter.Eventually.of_forall fun t => ?_)
  rw [zero_add, zero_add, smul_eq_mul t, mul_one]
  unfold trail shear
  rw [V]

theorem Tame.filter (h : b.Tame l n p wt f) (w : b.p.New i 9 z) :
    bracket b.pilot (time s • b.prim f) (i,z) =
      Kernel.avg (b.trail f (i,z)) - f (i,z) := by
  have d := Kernel.slope (h.lifts_one w)
  have e : b.trail f (i,z) 0 = f (i,z) :=
    congrArg (fun y => f (i,y)) (b.shear_zero w)
  rw [e] at d
  apply mul_left_cancel₀ (clock s).low.ne_zero
  refine ((h.primitive.smul (clock s).price).rate_trail w).uniq
    ((d.const_smul (time s)).congr_line (Filter.Eventually.of_forall fun t => ?_))
  refine congrArg (fun x => time s • x) (Kernel.prim_congr (fun u _ => ?_))
  exact congrArg (fun y => f (i,y)) (b.shear_add w u _).symm

variable (b)

def legal (f : Field s) : Prop :=
  ∀ ⦃i z⦄, b.p.New i 5 z → Arc (b.trail f (i,z))

def drift : Picard.Drift (s.index × Orbit) :=
  ⟨bracket b.pilot, bracket, bracket_add _, add_bracket, bracket_add, smul_bracket⟩

def gain (s : Tour) (k : ℕ) : ℝ := k * s.budget 0.06

def law : Picard.Law (s.index × Orbit) :=
  fun l n k => b.Tame l n (gain s k) id

theorem gain_succ (s : Tour) (k) : gain s (k+1) = gain s k + s.budget 0.06 := by
  simp [gain, add_mul]

theorem gain_add (s : Tour) (k j) : gain s (k+j) = gain s k + gain s j := by
  simp [gain, add_mul]

theorem solve {k} (h : b.Tame false n (gain s (k+1)) id f) :
    ∃ g, b.law true n k g ∧ b.law true n k (- b.drift.D g) ∧
      b.legal (f - - b.drift.D g) := by
  let F := f * taper s
  have hF : b.Tame true n ((gain s k + s.budget 0.06) + 0) id F := by
    rw [← gain_succ]
    exact h.mul b.taper_tame (fun _ => mul_one _)
  let g := time s • b.prim F
  have G := hF.primitive.smul (clock s).price
  refine ⟨g, G.mono le_rfl (by rtoll s),
    (b.pilot_tame.br G).neg.mono (by simp) (by rtoll s), ?_⟩
  rw [sub_neg_eq_add]
  intro i z w
  refine (Kernel.arc_avg_shift (hF.lifts_one (w.mono_new (by norm_num)))).congr ?_
  intro t _
  have w' := b.shear_new w t
  change _ = f _ + bracket b.pilot (time s • b.prim F) (i,b.shear i t z)
  have e : F (i,b.shear i t z) = f (i,b.shear i t z) := by
    simp [F,b.taper_one w']
  rw [hF.filter (w'.mono_new (by norm_num)), e, add_sub_cancel]
  exact Kernel.avg_congr fun _ _ =>
    congrArg (fun y => F (i,y)) (b.shear_add w _ t).symm

theorem setup : Picard.Setup b.law b.drift b.legal s.cap where
  widen := Tame.widen
  weaken h d e := Tame.mono h d (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr e) (by rtoll s))
  zero := Tame.zero
  add := Tame.add
  smul h a := (Tame.smul h a).mono le_rfl (by simp)
  legal_zero _ _ _ := Arc.const _
  legal_add h u _ _ w := (h w).add (u w)
  bracket := by
    intro f g i k j h u pos _
    refine (Tame.br h u).mono (by omega) ?_
    have e := gain_succ s (k+j-1)
    rw [Nat.sub_add_cancel (by omega), gain_add] at e
    rw [← sub_eq_iff_eq_add.mpr e]
    rtoll s
  solve := by
    rintro f i (_|k) h hk _
    · omega
    · obtain ⟨g,a,d,u⟩ := b.solve h
      exact ⟨_, _, d, a, u, by rw [add_neg_cancel]; exact Tame.zero⟩

/-! ## Applying the iteration -/

def turns (s : Tour) := s.m.v 241.27

theorem turns_pos (s : Tour) : 0 < turns s :=
  s.m.pos (by decide +kernel)

private theorem sq_big {x n : ℕ} (a : 0 < x) (b : n ≠ 0) :
    x * x ≤ x ^ (x + 2 ^ n) := by
  rw [← sq]
  exact Nat.pow_le_pow_right a (le_trans (Nat.le_self_pow b 2) (Nat.le_add_left ..))

theorem room (s : Tour) : 2 ^ turns s * s.pages ≤ s.cap := by
  have step {i j k} (a : Menu.Valid i) (d : Menu.Valid j) (e : Menu.Valid k)
      (u : i < j) (v : j < k) :
      2 ^ s.m.v i * s.m.v j ≤ s.m.v k := by
    calc
      _ ≤ s.m.v j * s.m.v j := Nat.mul_le_mul_right _
        (((Slot.step_spec _).tower 1 (by decide)).le.trans (s.m.step a d u))
      _ ≤ s.m.v j ^ (s.m.v j + 2 ^ 4096) :=
        sq_big (s.m.pos d) (by decide)
      _ ≤ _ := (Slot.step_spec _).pow.le.trans (s.m.step d e v)
  unfold pages cap
  split <;> apply step <;> decide +kernel

theorem pages_le (s : Tour) : s.pages ≤ s.cap :=
  (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)).trans (room s)

theorem profit (s : Tour) : s.fare 241.27 ≤ gain s (4 + turns s) := by
  rw [gain_add]
  have x : s.fare 241.27 ≤ gain s (turns s) := by
    rw [gain, mul_comm]
    exact mul_le_mul_of_nonneg_right (by rtoll s) (Nat.cast_nonneg _)
  exact x.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (by rtoll s)))

variable {b} {P : K → Field s}

theorem path_hol (h : Picard.Path (b.Tame l n p wt) P)
    (w : b.p.New i 9 z) (v : K) :
    Hol (fun x => P x.1 (i,x.2)) (disc (s.fare 10) (v,z)) := by
  induction h with
  | power h k =>
    exact ((Hol.id.fst).pow k).mul ((h.hol w).comp Hol.id.snd fun _ d => d.snd)
  | add _ _ a c => exact a.add c

theorem path_lifts (h : Picard.Path (b.Tame l n p wt) P) :
    LiftsOn (fun x => P x.2.1 (x.1,x.2.2)) (s.band b.p) := by
  induction h with
  | power h k =>
    exact ((LiftsOn.id.snd.fst).pow k).mul
      (h.lifts.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd) fun _ d => d.2)
  | add _ _ a c => exact a.add c

variable (b)

/-- Remaining: mark any tame legal Hamiltonian. -/
def Reader : Prop :=
  ∀ F, b.Tame false s.cap 0 id F → b.legal F →
    ∃ sig code, s.Marker b.p sig code ∧
      ∀ i z, b.p.New i 5 z → Price (s.gy 400) (b.p.R i z) → ax z = 1 →
        s.License (code i) z (fun y => F (i,y))

theorem pilot_legal : b.legal b.pilot :=
  fun i z w => (Arc.const (b.pilot (i,z))).congr fun _ _ =>
    congrArg (b.p.ham i) (b.shear_action w _).symm

theorem motion (read : b.Reader)
    (hf : b.Tame false s.pages (s.budget 0.24) id f) :
    ∃ m : s.Motion, m.Valid b.p (Function.curry f) b.g b.t := by
  have f4 : b.law false s.pages 4 f :=
    hf.mono le_rfl (by simp only [gain,Nat.cast_ofNat]; rtoll s)
  obtain ⟨P,G,A,q,d⟩ := Picard.iterate b.setup f4 (turns_pos s) (room s)
  have d3 : s.budget 0.16 ≤ gain s 3 := by simp only [gain,Nat.cast_ofNat]; rtoll s
  have step v (hv : Price 0 v) : b.Tame true s.cap (s.budget 0.16) id (P v) :=
    Tame.mono (q.path.eval b.setup hv) (room s) d3
  have gen := Tame.mono q.gen (room s) d3
  let R (v) := b.pilot + f + P v
  have run v (hv : Price 0 v) : b.Tame false s.cap 0 id (R v) :=
    .add (.add (b.pilot_tame.mono (by omega) (by rtoll s))
       (hf.mono (pages_le s) (by rtoll s))) ((step v hv).widen.mono le_rfl (by rtoll s))
  obtain ⟨_,code,m,use⟩ := read _ (run 1 .one) (by
    unfold R; rw [add_assoc]; exact b.setup.legal_add b.pilot_legal d)
  refine ⟨⟨fun v => Function.curry (P v), Function.curry G, code⟩,
    fun v hv => (step v hv).envelope, gen.envelope, congrArg Function.curry q.start,
    fun _ w => path_hol q.path w _, path_lifts q.path, ?_, ?_,
    m.lifts, m.price, m.hol, m.support, use _ _⟩
  · exact fun hv w u => ⟨(step _ hv).cut w rfl u, gen.cut w rfl u⟩
  · intro i v z hv w
    change Price (s.fare 241.27)
      (difZ (fun t => R t (i,z)) v 1 -
        OpticK.br (fun y => R v (i,y)) (fun y => G (i,y)) z)
    rw [← bracket_eq ((run v hv).atZ w) (gen.atZ w)]
    have eqn := ((HasDifZ.const ((b.pilot + f) (i,z))).add (q.slope v (i,z)))
    change HasDifZ (fun t => R t (i,z)) v 1
      (0 + (bracket b.pilot G + bracket (f + P v) G + A v) (i,z)) at eqn
    rw [zero_add, ← add_bracket, ← add_assoc, Pi.add_apply] at eqn
    rw [eqn.difZ, add_sub_cancel_left]
    exact (Tame.price (q.err.eval b.setup hv) w).mono (profit s)

/-! ## Reading resonances -/

abbrev Both := (K × K) × K × K

def pack (k : Actions) : Both := ((k 0,k 1), (k 2,k 3))

theorem lifts_pack : Lifts pack := by unfold pack; zmove

theorem pack_int (k : Actions) : CartInt (pack k) ↔ CartInt k := by
  simp [pack, cartInt_prod, cartInt_pi, Fin.forall_fin_succ, and_assoc]

theorem packed (x : Both) : ∃ k, x = pack k :=
  ⟨![x.1.1,x.1.2,x.2.1,x.2.2],rfl⟩

def angle (x : Both) : Actions :=
  ![(b.t.angle x.1).1, (b.t.angle x.1).2, x.2.1 * (2*K.pi), x.2.2 * (2*K.pi)]

def param (θ : Actions) : Both :=
  (b.t.param (θ 0,θ 1), (θ 2 / (2*K.pi), θ 3 / (2*K.pi)))

theorem angle_add (x y) : b.angle (x+y) = b.angle x + b.angle y := by
  ext j; fin_cases j <;> simp [angle, Tempo.angle_add, add_mul]

theorem angle_smul (t : K) (x) : b.angle (t • x) = t • b.angle x := by
  ext j; fin_cases j <;> simp [angle, Tempo.angle_smul, mul_assoc]

theorem angle_zero : b.angle 0 = 0 := by simpa using b.angle_smul 0 0

theorem circle_ne : 2 * K.pi ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'

theorem angle_param (θ) : b.angle (b.param θ) = θ := by
  ext j; fin_cases j <;>
    simp [angle, param, Tempo.angle_param b.ht.freq_pos.ne', div_mul_cancel₀ _ circle_ne]

theorem pair_param (k θ) :
    label b.t k ⬝ᵥ θ = 2*K.pi * pairZ (pack k) (b.param θ) := by
  simp [label, dotProduct, Fin.sum_univ_four, pack, param, pairZ_prod, pairZ_k, Tempo.param]
  have h := K.pi_pos.ne'
  field_simp
  ring

theorem angle_lifts : Lifts b.angle := by
  unfold angle
  refine LiftsOn.pi fun j => ?_
  fin_cases j
  · exact (b.t.lifts_angle.comp (.fst .id) (fun _ _ => trivial)).fst
  · exact (b.t.lifts_angle.comp (.fst .id) (fun _ _ => trivial)).snd
  · exact LiftsOn.id.snd.fst.mul (.const _)
  · exact LiftsOn.id.snd.snd.mul (.const _)

theorem deck_cons {x : K × K} {r} (d : T.Glide.Turn (b.t.freq*x.1)) (a : T.Glide.Turn x.2)
    (h : T.Glide.Turn r) : b.t.Deck ![x.1,x.2,0,r] := by
  refine ⟨d, ?_, rfl, h⟩
  rw [T.Glide.Turn, mul_div_assoc]
  exact b.ht.m_int.mul a

theorem lattice (w : b.p.New i 9 z) {y} (hy : CartInt y) :
    ∃ v, b.t.Deck v ∧ act (b.angle y) z = shift v z := by
  obtain ⟨h,a⟩ := cartInt_prod.1 hy
  rw [← Tempo.param_angle b.ht.freq_pos.ne' y.1, Tempo.lattice] at h
  obtain ⟨u,v⟩ := cartInt_prod.1 a
  rw [act_shift w.ax_pos.ne']
  · refine ⟨_,?_,rfl⟩
    simp [angle]
    apply b.deck_cons h.1 h.2
    change IntK (y.2.1 * _ / _)
    rw [mul_div_cancel_right₀ _ circle_ne]
    exact cartInt_k.1 u
  · change IntK (y.2.2 * _ / _)
    rw [mul_div_cancel_right₀ _ circle_ne]
    exact cartInt_k.1 v

def tone (f : Field s) (x : s.index × Orbit) (y) := f (x.1, act (b.angle y) x.2)

def signal (f : Field s) : s.Signal := fun x => coef (b.tone f x.1) (pack x.2)

variable {b} (h : b.Tame false s.cap 0 id f)
include h

theorem lifts_tone :
    LiftsOn (Function.uncurry (b.tone f)) (b.p.bore ×ˢ Set.univ) :=
  h.lifts.comp (LiftsOn.id.fst.fst.pair (liftsOn_act LiftsOn.id.fst.snd
    (fun _ u => u.1.ax_pos.ne')
    (b.angle_lifts.comp (.snd .id) (fun _ _ => trivial)))) fun _ u => u.1.act_new _

theorem tone_spec (w : b.p.New i 9 z) :
    Spec (fun k => CartInt k ∧ coef (b.tone f (i,z)) k ≠ 0) (b.tone f (i,z)) where
  lifts := (lifts_tone h).comp ((LiftsOn.const (i,z)).pair .id) fun _ u => ⟨w,u⟩
  periodic := by
    intro x y hy
    obtain ⟨v,d,e⟩ := b.lattice (w.act_new (b.angle x)) hy
    simp only [tone,b.angle_add]
    rw [add_comm, act_add w.ax_pos.ne', e]
    exact h.move (w.act_new _) (.inl d)
  mem a c := ⟨a,c⟩

variable {k' : Actions} (w : b.p.New i 5 z) (hk : CartInt k')
variable (hc : b.signal f ((i,z),k') ≠ 0)
include w hk hc

theorem narrow {θ} (ha : ∀ y, action y = action z →
      Arc (fun t => f (i, act (t • θ) y))) :
    Price 0 (label b.t k' ⬝ᵥ θ) := by
  have arc (x) : Arc (fun t => b.tone f (i,z) (x + t • b.param θ)) := by
    refine (ha _ (action_act w.ax_pos.ne' (b.angle x))).congr fun t _ => ?_
    simp only [tone,b.angle_add,b.angle_smul,b.angle_param]
    rw [← act_add w.ax_pos.ne', add_comm]
  have r := (((tone_spec h (w.mono_new (by norm_num))).narrow arc).mem
    ((pack_int k').2 hk) hc).2
  rw [b.pair_param]
  exact (((Price.ofNat 2).mul Price.pi_const).mul r).mono (by simp)

theorem small (a : b.legal f) :
    Price (s.gy 80) (difZ (b.p.ham i) (action z) (label b.t k')) := by
  have e : Price 0 (label b.t k' ⬝ᵥ b.V i (action z)) := by
    refine narrow h w hk hc fun y ey => ?_
    rw [← ey]
    exact a (show b.p.New i 5 y by rw [Pilot.New, ey]; exact w)
  rw [V, dotProduct_smul, ← dif_rates (b.ham_at (w.mono_new (by norm_num)))] at e
  have r := e.div (clock s).low
  rw [smul_eq_mul, mul_div_cancel_left₀ _ (clock s).low.ne_zero] at r
  exact r.mono (by rtoll s)

theorem spin : Price (-s.spinCost) (label b.t k' 3) := by
  let θ : Actions := Pi.single 3 (mon s.spinCost)
  have e : Price 0 (label b.t k' ⬝ᵥ θ) := by
    refine narrow h w hk hc fun y ey => ?_
    have wy : b.p.New i 9 y := by rw [Pilot.New, ey]; exact w.mono_new (by norm_num)
    refine h.arc ⟨y,wy,_,_,Arc.id.smul (.const θ), ?_, .const y,
      fun _ _ => mem_disc_self, fun _ _ => rfl⟩
    intro t ht
    rw [in_fan]
    intro j
    simp only [θ, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split
    · subst j
      exact (ht.mul_price (Price.mon _)).mono (by simp)
    · rw [mul_zero]
      exact .zero
  unfold θ at e
  rw [dotProduct_single] at e
  have r := e.div (ExactPrice.mon s.spinCost).low
  rw [mul_div_cancel_right₀ _ (mon_pos _).ne'] at r
  exact r.mono (by simp)

theorem hard (nz : label b.t k' 1 ≠ 0) : b.p.Bowl i 1 (action z) := by
  by_contra n
  let θ : Actions := Pi.single 1 (mon (-1) / label b.t k' 1)
  have e : Price 0 (label b.t k' ⬝ᵥ θ) := by
    refine narrow h w hk hc fun y ey => ?_
    have wy : b.p.New i 9 y := by rw [Pilot.New, ey]; exact w.mono_new (by norm_num)
    have u : ¬ b.p.New i 1 y := by rw [Pilot.New, ey]; exact n
    refine (Arc.const (f (i,y))).congr fun t _ => ?_
    let v := stepVec (0,(t • θ) 1)
    refine (h.move wy (v := v) (.inr ⟨u,_,rfl⟩)).symm.trans ?_
    rw [shift_act (v := v) rfl wy.ax_pos.ne']
    have a : ![v 0,v 1,v 3,0] = t • θ := by
      ext j
      fin_cases j <;> simp [v, stepVec, θ]
    rw [a]
  unfold θ at e
  rw [dotProduct_single, mul_div_cancel₀ _ nz] at e
  have r := e.le (ExactPrice.mon _).low
  norm_num at r

theorem gate : b.notes s.cap i z (label b.t k' 0,label b.t k' 1) := by
  have wn := w.mono_new (k' := 9) (by norm_num)
  by_contra n
  apply hc
  change coef (b.tone f (i,z)) (pack k') = 0
  rw [coef, fourierCoeffZ_prod' ((tone_spec h wn).lifts.ofK.mono (Set.subset_univ _))]
  refine Eq.trans (congrArg (fun F => fourierCoeffZ F _) (funext ?_)) (fourierCoeffZ_zero _)
  intro y
  let Z := act (b.angle (0,y)) z
  have e : (fun x => b.tone f (i,z) (x,y)) = (fun x => f (i, walk (b.t.angle x) Z)) := by
    funext x
    rw [tone, show (x,y) = (x,(0,0)) + (0,y) from Prod.ext (add_zero x).symm (zero_add y).symm,
      b.angle_add, act_add w.ax_pos.ne']
    have eq : walk (b.t.angle x) Z = act (b.angle (x,(0,0))) Z := by
      rw [show walk _ Z = shift (stepVec (b.t.angle x)) Z from rfl,
        shift_act (v := stepVec _) rfl (wn.act_new _).ax_pos.ne']
      simp [angle,stepVec,Z]
    rw [eq]
  change coef (fun x => b.tone f (i,z) (x,y)) _ = 0
  rw [e]
  have r := h.range (wn.act_new (b.angle (0,y)))
  rw [notes, action_act w.ax_pos.ne'] at r
  refine r.spec.out (cartInt_prod.1 ((pack_int k').2 hk)).1 ?_
  rw [Tempo.freqOf,mul_comm]
  exact n

omit w hk hc

theorem sensor (d : b.legal f) : s.Sensor b.p b.g b.t (b.signal f) where
  lifts := by
    refine liftsOn_fourierCoeffZ
      (f := fun x y => (b.tone f x.1 y : KC)) ?_
      (lifts_pack.comp (.snd .id) (fun _ _ => trivial))
    exact ((lifts_tone h).ofK.comp ((LiftsOn.id.fst.fst).pair (.snd .id))
      fun _ e => ⟨e.1.1,trivial⟩)
  probe w k c := ⟨gate h w k c, spin h w k c, small h w k c d, hard h w k c⟩

include w

theorem stable_spatial (u : KV 3)
    (e : ∀ k, CartInt k → b.signal f ((i,z),k) ≠ 0 → line k ⬝ᵥ u = 0) :
    f (i, spatial u z) = f (i,z) := by
  let θ : Actions := Fin.cons 0 u
  suffices b.tone f (i,z) (0 + b.param θ) = b.tone f (i,z) 0 by
    rw [tone,tone,zero_add,b.angle_param,b.angle_zero,act_zero w.ax_pos.ne'] at this
    exact this
  apply (tone_spec h (w.mono_new (by norm_num))).invariant
  intro x hx
  obtain ⟨k,rfl⟩ := packed x
  apply (mul_eq_zero.mp _).resolve_left circle_ne
  rw [← b.pair_param, ← e k ((pack_int k).1 hx.1) hx.2]
  simp [θ,label,dotProduct,line,Fin.sum_univ_four,Fin.sum_univ_three]
  rfl

theorem license {code} (m : s.Marker b.p (b.signal f) code)
    (pr : Price (s.gy 400) (b.p.R i z)) (one : ax z = 1) :
    s.License (code i) z (fun y => f (i,y)) := by
  by_cases e : ∃ k, CartInt k ∧ b.signal f ((i,z),k) ≠ 0 ∧ line k ≠ 0
  · obtain ⟨k,a,c,l⟩ := e
    obtain ⟨u,v,_,d⟩ := m.marks w pr one a l c
    refine .inr ⟨u,v,d,fun p hp => stable_spatial h w p ?_⟩
    intro j aj cj
    by_cases lj : line j = 0
    · rw [lj, zero_dotProduct]
    · rw [(m.marks w pr one aj lj cj).2.2.1, smul_dotProduct, hp, smul_zero]
  · refine .inl fun p => stable_spatial h w p ?_
    intro k a c
    have : line k = 0 := not_not.mp fun l => e ⟨k,a,c,l⟩
    rw [this, zero_dotProduct]

omit h w

theorem reader (m : s.Marks b.p b.g b.t) : b.Reader := by
  intro f h d
  obtain ⟨c,u⟩ := m _ (sensor h d)
  exact ⟨_,c,u,fun _ _ w => license h w u⟩

end Spin

end Shear

end

section

open ZoomCalc

theorem Spin.theory [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [GenericTheory] [FourierTheory] [PlaneTheory] :
    SpinTheory where
  motion s hs p hp g hg t ht m f h := by
    let b : Spin s := ⟨p,g,t,hs,hp,hg,ht⟩
    exact b.motion (Spin.reader m) (Spin.tame h)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Ray.Tour.Spin.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour
