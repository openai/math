module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveScreenCenterLatitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Time

/-!
# Response ribbons

Internal packet space for the normal-incidence wall problem in ADS qpre.
The short time and the inward depth are denoted t,z. The only other
argument n is an angular parameter. Packets have a temporal band,
unit depth width and the indicated angular width. We work on positive
depth with a halo through zero, extending by zero outside this region
purely so that differential identities are exact equalities of packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal use in a single solver; keep a uniform environment through
-- calculations using the same set of APIs.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section

open ZoomCalc
variable [Zoom]

structure Net where
  p : ℝ
  β : ℝ
  l : ℝ
  h : ℝ
  pnn : 0 ≤ p
  room : 21 ≤ β
  lo : -20 ≤ l
  hi : h ≤ 0

/-- Fixed polarization conditions: a projector (may depend on n) and parity. -/
class Pane (A : Type) [AddCommGroup A] [Module K A] where
  proj (n : KS2) : A →ₗ[K] A
  flip : A →ₗ[K] A

abbrev half : Set K := {z | 0 ≤ z ∨ High 0 z}
abbrev slab : Set (K × K × KS2) := Set.univ ×ˢ half ×ˢ Set.univ

lemma zero_half : 0 ∈ half := .inl le_rfl

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] [Pane A]

abbrev Field (A : Type) := K → K → KS2 → A

structure Regular (N : Net) (f : Field A) : Prop where
  lift : LiftsOn (fun a => f a.1 a.2.1 a.2.2) slab
  depth (t n) {z} (hz : z ∈ half) : Hol (fun y => f t y n) (kBall 0 z)
  angle (t n) {z} (hz : z ∈ half) : Hol (f t z) (kBall N.p n)
  band (n) {z} (hz : z ∈ half) : TimeBand true N.l N.h (fun t => f t z n)
  proj (t n) {z} (hz : z ∈ half) : Pane.proj n (f t z n) = f t z n
  flip (t n) {z} (hz : z ∈ half) : f t z (-n) = Pane.flip (f t z n)
  sweep (n) {z} (hz : z ∈ half) {q} (hq : N.β < q) (sz : Price (-q) z)
    {t} (ht : ¬ Price (-q) t) : f t z n = 0

variable {N : Net}

structure Ribbon (N : Net) (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] {R : Type} [Reps A R] [Pane A] where
  run : Field A
  good : Regular N run
  off (t n) {z} (hz : z ∉ half) : run t z n = 0

namespace Ribbon

instance : CoeFun (Ribbon N A) (fun _ => Field A) := ⟨run⟩

lemma run_inj : Function.Injective (run : Ribbon N A → Field A) := by
  rintro ⟨⟩ ⟨⟩ rfl; rfl

lemma ext {f g : Ribbon N A} (h : ∀ t z n, z ∈ half → f t z n = g t z n) : f = g := by
  apply run_inj
  funext t z n
  by_cases hz : z ∈ half
  · exact h _ _ _ hz
  · exact (f.off _ _ hz).trans (g.off _ _ hz).symm

instance : Zero (Ribbon N A) where
  zero :=
    { run := fun _ _ _ => 0
      good := ⟨.const _, fun _ _ _ _ => .const _, fun _ _ _ _ => .const _, fun _ _ _ => .zero,
        fun _ _ _ _ => map_zero _, fun _ _ _ _ => (map_zero _).symm, fun _ _ _ _ _ _ _ _ => rfl⟩
      off := fun _ _ _ _ => rfl }

instance : Add (Ribbon N A) where
  add f g :=
    { run := fun t z n => f t z n + g t z n
      good :=
        { lift := f.good.lift.add g.good.lift
          depth := fun _ _ _ hz => (f.good.depth _ _ hz).add (g.good.depth _ _ hz)
          angle := fun _ _ _ hz => (f.good.angle _ _ hz).add (g.good.angle _ _ hz)
          band := fun _ _ hz => (f.good.band _ hz).add (g.good.band _ hz)
          proj := fun _ _ _ hz => by rw [map_add, f.good.proj _ _ hz, g.good.proj _ _ hz]
          flip := fun _ _ _ hz => by rw [map_add, f.good.flip _ _ hz, g.good.flip _ _ hz]
          sweep := fun _ _ hz _ hq sz _ ht => by
            rw [f.good.sweep _ hz hq sz ht, g.good.sweep _ hz hq sz ht, add_zero] }
      off := fun _ _ _ hz => by rw [f.off _ _ hz, g.off _ _ hz, add_zero] }

def act (r : K → K) (l : LiftsOn r half) (h : ∀ z ∈ half, Hol r (kBall 0 z))
    (f : Ribbon N A) : Ribbon N A where
  run t z n := r z • f t z n
  good := {
    lift := (l.comp LiftsOn.id.snd.fst (fun _ hx => hx.2.1)).smul f.good.lift
    depth := fun _ _ _ hz => (h _ hz).smul (f.good.depth _ _ hz)
    angle := fun _ _ _ hz => Hol.smul (.const _) (f.good.angle _ _ hz)
    band := fun _ _ hz => (f.good.band _ hz).const_smul _
    proj := fun _ _ _ hz => by rw [map_smul, f.good.proj _ _ hz]
    flip := fun _ _ _ hz => by rw [map_smul, f.good.flip _ _ hz]
    sweep := fun _ _ hz _ hq sz _ ht => by rw [f.good.sweep _ hz hq sz ht, smul_zero] }
  off := fun _ _ _ hz => by rw [f.off _ _ hz, smul_zero]

instance : SMul K (Ribbon N A) where
  smul c := act (fun _ => c) (.const _) (fun _ _ => .const _)

instance : Neg (Ribbon N A) := ⟨fun f => (-1 : K) • f⟩

section

variable (f g : Ribbon N A) (t z : K) (n : KS2)

lemma run_zero : (0 : Ribbon N A) t z n = 0 := rfl
lemma run_add : (f + g) t z n = f t z n + g t z n := rfl
lemma run_smul (c : K) : (c • f) t z n = c • f t z n := rfl
lemma run_neg : (-f) t z n = - f t z n := neg_one_smul K _

end

instance : AddCommGroup (Ribbon N A) where
  add_assoc f g h := ext fun t z n _ => add_assoc (f t z n) (g t z n) (h t z n)
  add_comm f g := ext fun t z n _ => add_comm (f t z n) (g t z n)
  add_zero f := ext fun t z n _ => add_zero (f t z n)
  zero_add f := ext fun t z n _ => zero_add (f t z n)
  neg_add_cancel f := ext fun t z n _ => by rw [run_add, run_neg, run_zero, neg_add_cancel]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module K (Ribbon N A) where
  one_smul f := ext fun t z n _ => one_smul K (f t z n)
  mul_smul x y f := ext fun t z n _ => mul_smul x y (f t z n)
  smul_zero x := ext fun _ _ _ _ => smul_zero x (A := A)
  zero_smul f := ext fun t z n _ => zero_smul K (f t z n)
  smul_add x f g := ext fun t z n _ => smul_add x (f t z n) (g t z n)
  add_smul x y f := ext fun t z n _ => add_smul x y (f t z n)

def eval (t z : K) (n : KS2) : Ribbon N A →ₗ[K] A where
  toFun f := f t z n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma run_sub (f g : Ribbon N A) (t z : K) (n : KS2) :
    (f - g) t z n = f t z n - g t z n := map_sub (eval t z n) f g

/-- Multiply by a smooth radial function. -/
def cover (r : K → K) (l : LiftsOn r half) (h : ∀ z ∈ half, Hol r (kBall 0 z)) :
    Module.End K (Ribbon N A) where
  toFun := act r l h
  map_add' f g := ext fun t z n _ => smul_add (r z) (f t z n) (g t z n)
  map_smul' c f := ext fun t z n _ => smul_comm (r z) c (f t z n)

def Z : Module.End K (Ribbon N A) := cover (fun z => z) .id (fun _ _ => .id)

lemma run_Z (f : Ribbon N A) (t z : K) (n : KS2) :
    (Z f) t z n = z • f t z n := rfl

end Ribbon

variable {t z : K}

lemma in_half (hz : z ∈ half) : kBall 0 z ⊆ half := by
  intro y (hy : High 0 (y-z))
  rcases hz with hz | hz
  · rcases le_total 0 y with h|h
    · exact .inl h
    · exact .inr (hy.of_abs_le (by rwa [abs_of_nonpos h, abs_of_nonpos (sub_nonpos.mpr
        (h.trans hz)), neg_le_neg_iff, sub_le_self_iff]))
  · exact .inr (by simpa using hy.add hz)

lemma Regular.congr {f g : Field A} (h : Regular N f)
    (e : ∀ z ∈ half, ∀ t, f t z = g t z) :
    Regular N g where
  lift := h.lift.congr (fun _ ha => congrFun (e _ ha.2.1 _) _)
  depth := fun _ _ _ hz => (h.depth _ _ hz).congr (fun _ hy => congrFun (e _ (in_half hz hy) _) _)
  angle := fun _ _ _ hz => by rw [← e _ hz]; exact h.angle _ _ hz
  band := fun n z hz => by simp only [← e _ hz]; exact h.band n hz
  proj := fun _ _ _ hz => by rw [← e _ hz]; exact h.proj _ _ hz
  flip := fun _ _ _ hz => by rw [← e _ hz]; exact h.flip _ _ hz
  sweep := fun _ _ hz _ hq sz _ ht => by rw [← e _ hz]; exact h.sweep _ hz hq sz ht

namespace Ribbon

open Classical in
def pack (f : Field A) (h : Regular N f) : Ribbon N A where
  run t z n := if z ∈ half then f t z n else 0
  good := h.congr fun _ hz _ => funext fun _ => (ite_eq_left hz).symm
  off _ _ _ hz := ite_eq_right hz

lemma run_pack (f : Field A) (h : Regular N f) (t n) (hz : z ∈ half) :
    pack f h t z n = f t z n := ite_eq_left hz

variable (f : Ribbon N A)

lemma proj (t z n) : Pane.proj n (f t z n) = f t z n := by
  by_cases hz : z ∈ half
  · exact f.good.proj _ _ hz
  · rw [f.off _ _ hz, map_zero]

lemma flip (t z n) : f t z (-n) = Pane.flip (f t z n) := by
  by_cases hz : z ∈ half
  · exact f.good.flip _ _ hz
  · rw [f.off _ _ hz, f.off _ _ hz, map_zero]

lemma line (n) (hz : z ∈ half) : Lifts (fun t => f t z n) :=
  f.good.lift.comp (.pair .id (.pair (.const _) (.const _))) (fun _ _ => ⟨trivial,hz,trivial⟩)

lemma time (t n) (hz : z ∈ half) : Hol (fun x => f x z n) (kBall 0 t) :=
  (f.good.band n hz).hol.mono N.hi t

lemma ht (t n) (hz : z ∈ half) : HolAt (fun x => f x z n) t :=
  ⟨0,f.time t n hz⟩

lemma hz (t n) (hm : z ∈ half) : HolAt (fun y => f t y n) z :=
  ⟨0,f.good.depth t n hm⟩

lemma sw (n) {q} (hq : N.β < q) (sz : Price (-q) z) (ht : ¬ Price (-q) t) :
    f t z n = 0 := by
  by_cases h : z ∈ half
  · exact f.good.sweep n h hq sz ht
  · exact f.off _ _ h

variable [ArcTheory]

lemma hol_param {X : Type} [Arcs X] {g : X → K → A} {S : Set X} {y : K}
    (hl : ∀ x ∈ S, Hol (g x) (kBall 0 y)) (hr : ∀ u ∈ kBall 0 y, Hol (fun x => g x u) S) :
    Hol (fun x => difZ (g x) y 1) S := by
  intro a ha h
  refine arc_of_hasDifZ (fun t ht => (show HolAt (g (a t)) y from ⟨0,hl _ (h ht)⟩).hasDifZ 1) ?_
  filter_upwards [mem_nhdsZ.mpr (.disc 0 0)] with s hs
  exact hr _ (show High 0 (_-y) by simpa [mem_disc] using hs) ha h

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [TimeTheory]

lemma dif_disc {f g : K → A} {z : K} (e : ∀ y ∈ kBall 0 z, f y = g y) :
    difZ f z 1 = difZ g z 1 :=
  difZ_congr (Filter.mem_of_superset (mem_nhdsZ.mpr (.disc 0 z)) (fun y hy => e y hy)) 1

lemma dif_zero {f : K → A} {z : K} (e : ∀ y ∈ kBall 0 z, f y = 0) :
    difZ f z 1 = 0 := (dif_disc (g := fun _ => 0) e).trans (difZ_const ..)

/-! ### Differentiating -/

lemma regular_dt : Regular N (fun t z n => difZ (fun x => f x z n) t 1) where
  lift := LiftsOn.difZ_family (r := 0)
    (f.good.lift.comp (.pair LiftsOn.id.snd LiftsOn.id.fst.snd)
      (fun _ hx => ⟨trivial,hx.1.2⟩))
    (fun _ hx => f.time _ _ hx.2.1) LiftsOn.id.fst (.const _)
  depth := fun _ _ _ hz => hol_param (fun _ hy => f.time _ _ (in_half hz hy))
    (fun _ _ => f.good.depth _ _ hz)
  angle := fun _ _ _ hz => hol_param (fun _ _ => f.time _ _ hz) (fun _ _ => f.good.angle _ _ hz)
  band := fun _ _ hz => (f.good.band _ hz).derivative (f.line _ hz) 1
  proj := fun t n _ h => by simpa only [f.proj] using ((f.ht t n h).difZ_linear (Pane.proj n) 1).symm
  flip := fun t n _ h => by
    simp only [f.flip]; exact (f.ht t n h).difZ_linear Pane.flip 1
  sweep := fun n _ _ _ hq sz t ht => dif_zero fun x (hx : High 0 (x-t)) =>
    f.sw n hq sz (fun h => ht (by simpa using h.sub (hx.price.mono (by linarith [N.room]))))

lemma regular_dz : Regular N (fun t z n => difZ (fun y => f t y n) z 1) where
  lift := LiftsOn.difZ_family (r := 0)
    (f.good.lift.comp (.pair LiftsOn.id.fst.fst (.pair LiftsOn.id.snd LiftsOn.id.fst.snd.snd))
      (fun _ hx => ⟨trivial,in_half hx.1.2.1 hx.2,trivial⟩))
    (fun _ hx => f.good.depth _ _ hx.2.1) LiftsOn.id.snd.fst (.const _)
  depth := fun _ _ _ hz => (f.good.depth _ _ hz).hol_difZ_const (.disc ..) _
  angle := fun _ _ _ hz => hol_param (fun _ _ => f.good.depth _ _ hz)
    (fun _ hy => f.good.angle _ _ (in_half hz hy))
  band := fun _ _ hz => TimeBand.param_hol (p := 0)
    (fun _ hy => f.good.band _ (in_half hz hy)) (fun _ hy => f.line _ (in_half hz hy))
    (fun _ => f.good.depth _ _ hz) _
  proj := fun t n _ h => by simpa only [f.proj] using ((f.hz t n h).difZ_linear (Pane.proj n) 1).symm
  flip := fun t n _ h => by simp only [f.flip]; exact (f.hz t n h).difZ_linear Pane.flip 1
  sweep := fun n z _ _ hq sz _ ht => dif_zero fun y (hy : High 0 (y-z)) =>
    f.sw n hq (by simpa using (hy.price.mono (by linarith [N.room])).add sz) ht

def make (op : Ribbon N A → Field A) (reg : ∀ f, Regular N (op f))
    (add : ∀ f g t z n, z ∈ half → op (f+g) t z n = op f t z n + op g t z n)
    (smul : ∀ (c : K) f t z n, z ∈ half → op (c • f) t z n = c • op f t z n) :
    Module.End K (Ribbon N A) where
  toFun f := pack (op f) (reg f)
  map_add' _ _ := ext fun _ _ _ h => by simp only [run_add, run_pack _ _ _ _ h]; exact add _ _ _ _ _ h
  map_smul' _ _ := ext fun _ _ _ h => by
    simp only [run_smul, run_pack _ _ _ _ h]; exact smul _ _ _ _ _ h

def dt : Module.End K (Ribbon N A) :=
  make (fun f t z n => difZ (fun y => f y z n) t 1) (fun f => regular_dt f)
    (fun f g t _ n h => (f.ht t n h).difZ_add (g.ht t n h) _)
    (fun c f t _ n h => (f.ht t n h).difZ_const_smul c _)

lemma run_dt (t n) (h : z ∈ half) :
    (dt f) t z n = difZ (fun y => f y z n) t 1 := run_pack _ (regular_dt f) _ _ h

def dz : Module.End K (Ribbon N A) :=
  make (fun f t z n => difZ (fun y => f t y n) z 1) (fun f => regular_dz f)
    (fun f g t _ n h => (f.hz t n h).difZ_add (g.hz t n h) _)
    (fun c f t _ n h => (f.hz t n h).difZ_const_smul c _)

lemma run_dz (t n) (h : z ∈ half) :
    (dz f) t z n = difZ (fun y => f t y n) z 1 := run_pack _ (regular_dz f) _ _ h

lemma dt_Z : dt (Z f) = Z (dt f) := ext fun t z n h => by
  rw [run_Z, run_dt _ _ _ h, run_dt _ _ _ h]
  exact (f.ht t n h).difZ_const_smul z _

lemma dz_Z : dz (Z f) = f + Z (dz f) := ext fun t z n h => by
  rw [run_dz _ _ _ h, run_add, run_Z, run_dz _ _ _ h, ← one_smul K (f t z n)]
  exact ((HasDifZ.id (x := z)).smul ((f.hz t n h).hasDifZ _)).difZ

lemma joint (t n) (h : z ∈ half) :
    HolAt (fun p : K × K => f p.1 p.2 n) (t,z) := by
  have : Hol (fun p : K × K => f p.1 p.2 n) (kBall 0 t ×ˢ kBall 0 z) :=
    hol_prod (fun _ _ => f.good.depth _ _ h) (fun _ hy => f.time _ _ (in_half h hy))
  exact ⟨0,this.mono (fun p hp => ⟨hp.fst,hp.snd⟩)⟩

lemma pt (g : K × K → A) (t z) : difZ g (t,z) (1,0) = difZ (fun x => g (x,z)) t 1 := by
  conv_lhs => rw [← difZ_line]
  conv_rhs => rw [← difZ_line]
  simp

lemma pz (g : K × K → A) (t z) : difZ g (t,z) (0,1) = difZ (fun y => g (t,y)) z 1 := by
  conv_lhs => rw [← difZ_line]
  conv_rhs => rw [← difZ_line]
  simp

lemma dz_dt : dz (dt f) = dt (dz f) := ext fun t z n h => by
  rw [run_dz _ _ _ h, run_dt _ _ _ h]
  refine (dif_disc (fun y hy => run_dt f t n (in_half h hy))).trans
    (Eq.trans ?_ (dif_disc (fun x _ => run_dz f x n h)).symm)
  have e := (f.joint t n h).difZ_comm (0,1) (1,0)
  rw [pz, pt] at e
  simpa only [pt,pz] using e

lemma dif_pair (t n) (h : z ∈ half) (a b : K) :
    difZ (fun p : K × K => f p.1 p.2 n) (t,z) (a,b) =
      a • (dt f) t z n + b • (dz f) t z n := by
  rw [show (a,b) = a • ((1,0) : K × K) + b • ((0,1) : K × K) by simp]
  have j := f.joint t n h
  rw [j.difZ_dir_add, j.difZ_dir_smul, j.difZ_dir_smul, pt, pz, run_dt _ _ _ h, run_dz _ _ _ h]

/-! ### Temporal primitive -/

lemma regular_I : Regular N (fun t z n => lop (-21) (fun x => f x z n) t) where
  lift := lop_liftsOn _
    (f.good.lift.comp (.pair LiftsOn.id.snd LiftsOn.id.fst.snd)
      (fun _ hx => ⟨trivial,hx.1.2⟩)) LiftsOn.id.fst
  depth := fun _ _ _ h _ ha d => lop_arc _
    (fun _ hs => f.line _ (in_half h (d hs))) (fun _ => f.good.depth _ _ h ha d) _
  angle := fun _ _ _ h _ ha d => lop_arc _
    (fun _ _ => f.line _ h) (fun _ => f.good.angle _ _ h ha d) _
  band := fun _ _ h => (f.good.band _ h).via_lop (f.line _ h) _
  proj := fun t n z _ => by rw [← congrFun (lop_map _ _ _) t]; simp only [f.proj]
  flip := fun t n z _ => by rw [← congrFun (lop_map _ _ _) t]; simp only [f.flip]
  sweep := fun n _ _ q hq sz t ht => lop_eq_zero fun u hu => f.sw n hq sz fun h => by
    apply ht
    have d : Price (-q) (u - t) :=
      ((Price.mon _).of_abs_le (hu.trans (le_abs_self _))).mono (by linarith [N.room])
    simpa using h.sub d

def I : Module.End K (Ribbon N A) :=
  make (fun f t z n => lop (-21) (fun x => f x z n) t) (fun f => regular_I f)
    (fun f g t z n _ => congrFun (lop_add _ (fun x => f x z n) (fun x => g x z n)) t)
    (fun c f t z n _ => congrFun (lop_smul _ c (fun x => f x z n)) t)

lemma run_I (t n) (h : z ∈ half) :
    (I f) t z n = lop (-21) (fun x => f x z n) t := run_pack _ (regular_I f) t n h

lemma dt_I : dt (I f) = f := ext fun t z n h => by
  rw [run_dt _ _ _ h, show (fun y => (I f) y z n) = _ from funext (fun y => run_I f y n h)]
  exact ((f.good.band n h).gap rfl |>.primitive (f.line n h) (by linarith [N.lo]) t).difZ

lemma I_dt : I (dt f) = f := ext fun t z n h => by
  rw [run_I _ _ _ h]
  exact congrFun (((f.good.band n h).gap rfl).lop_dif (f.line n h) ((dt f).line n h)
    (fun x => by rw [run_dt _ _ _ h]; exact (f.ht x n h).hasDifZ 1) (by linarith [N.lo])) t

lemma inj_dt : Function.Injective (dt : Module.End K (Ribbon N A)) :=
  Function.LeftInverse.injective (g := I) fun f => I_dt f

lemma dz_I : dz (I f) = I (dz f) := inj_dt (by rw [dt_I, ← dz_dt, dt_I])

lemma I_Z : I (Z f) = Z (I f) := inj_dt (by rw [dt_Z, dt_I, dt_I])

/-! ### Shear translations -/

lemma regular_shift (c : K) (hc : Price 0 c) :
    Regular N (fun t z n => f (t + c*z) z n) where
  lift := f.good.lift.comp
    (.pair (LiftsOn.id.fst.add ((LiftsOn.const c).mul LiftsOn.id.snd.fst)) LiftsOn.id.snd)
    (fun _ hx => ⟨trivial,hx.2⟩)
  angle := fun _ _ _ h => f.good.angle _ _ h
  band := fun _ _ h => (f.good.band _ h).shift _
  proj := fun _ _ _ _ => f.proj ..
  flip := fun _ _ _ _ => f.flip ..
  sweep := fun n z _ q hq sz _ ht => f.sw n hq sz fun h =>
    ht (by simpa using h.sub (show Price (-q) (c*z) by simpa using hc.mul sz))
  depth := fun t n z h => by
    have g : Hol (fun p : K × K => f p.1 p.2 n) (kBall 0 (t+c*z) ×ˢ kBall 0 z) :=
      hol_prod (fun _ _ => f.good.depth _ _ h) (fun _ hy => f.time _ _ (in_half h hy))
    refine g.comp (.pair (.add (.const t) (.mul (.const c) .id)) .id)
      (fun y (hy : High 0 (y-z)) => ⟨?_,hy⟩)
    show High 0 (t + c*y - (t + c*z))
    simpa [mul_sub] using hc.mul_high hy

def shift (c : K) (hc : Price 0 c) : Module.End K (Ribbon N A) :=
  make (fun f t z n => f (t+c*z) z n) (fun f => regular_shift f c hc)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)

section
variable (c : K) (hc : Price 0 c)

lemma run_shift (t z n) : (shift c hc f) t z n = f (t+c*z) z n := by
  by_cases h : z ∈ half
  · exact run_pack _ (regular_shift f c hc) t n h
  · rw [off _ _ _ h, off _ _ _ h]

lemma dt_shift : dt (shift c hc f) = shift c hc (dt f) := by
  refine ext fun t z n h => ?_
  rw [run_dt _ _ _ h, run_shift, run_dt _ _ _ h]
  simp only [run_shift]
  have d : HasDifZ (fun y => y+c*z) t 1 1 := by
    simpa using (HasDifZ.id (x := t) (v := 1)).add (HasDifZ.const (c*z))
  exact (d.comp (f.ht _ n h)).difZ

lemma dz_shift : dz (shift c hc f) = shift c hc (dz f) + c • shift c hc (dt f) :=
  ext fun t z n h => by
    rw [run_dz _ _ _ h, run_add, run_smul]
    simp only [run_shift]
    have d : HasDifZ (fun y => (t+c*y,y)) z 1 (c,1) := by
      simpa using ((HasDifZ.const t).add ((HasDifZ.const c).mul HasDifZ.id)).pair
        (HasDifZ.id (x := z) (v := 1))
    refine (d.comp (f.joint _ n h)).difZ.trans ?_
    rw [dif_pair _ _ _ h, one_smul, add_comm]

lemma shift_Z : shift c hc (Z f) = Z (shift c hc f) :=
  ext fun _ _ _ _ => by simp only [run_Z, run_shift]

end

/-! ### Primitive from zero depth -/

lemma box_abs {y : K} (hy : y ∈ (boxZ 0 z).set) : |y| ≤ |z| := by
  rw [boxZ_set_k, Set.mem_uIcc] at hy
  exact hy.elim (fun h => by rw [abs_of_nonneg h.1]; exact h.2.trans (le_abs_self _))
    (fun h => by rw [abs_of_nonpos h.2]; exact (neg_le_neg h.1).trans (neg_le_abs _))

lemma box_half (h : z ∈ half) : (boxZ 0 z).set ⊆ half := by
  intro y hy
  rcases h with h|h
  · rw [boxZ_set_k, Set.uIcc_of_le h] at hy
    exact .inl hy.1
  · exact .inr (h.of_abs_le (box_abs hy))

lemma vertical (t n) : LiftsOn (fun y => f t y n) half :=
  f.good.lift.comp (.pair (.const _) (.pair .id (.const _))) (fun _ h => ⟨trivial,h,trivial⟩)

lemma vertical_box (t n) (h : z ∈ half) :
    LiftsOn (fun y => f t y n) (boxZ 0 z).set := (f.vertical t n).mono (box_half h)

lemma regular_prim : Regular N (fun t z n => integralZ (boxZ 0 z) (fun y => f t y n)) where
  lift := liftsOn_boxZ (.const _) LiftsOn.id.snd.fst
    (f.good.lift.comp (.pair LiftsOn.id.fst.fst (.pair LiftsOn.id.snd LiftsOn.id.fst.snd.snd))
      (fun _ hx => ⟨trivial,box_half hx.1.2.1 hx.2,trivial⟩))
  depth := fun t n z h _ ha d => arc_boxZ (.const _) ha
    (fun _ hs => f.vertical_box _ _ (in_half h (d hs))) fun x hx => by
      have r (r : K) : Cart.boxMap 0 r x = r*x := by
        change 0 + (r - 0) * x = _
        simp
      have hz := box_half h (Cart.mapsTo_boxMap _ _ hx)
      rw [r] at hz
      simp only [r]
      rw [unitZ_set_k] at hx
      have px : Price 0 x := Price.one.of_abs_le (by simpa [abs_of_nonneg hx.1] using hx.2)
      refine f.good.depth t n hz (ha.mul (.const x)) (fun s hs => ?_)
      show High 0 (_*x - z*x)
      simpa only [sub_mul, zero_add] using High.mul_price (d hs) px
  angle := fun _ _ _ h _ ha d => arc_integralZ_finite
    (fun _ hy => f.good.angle _ _ (box_half h hy) ha d) (fun _ _ => f.vertical_box _ _ h)
  band := fun _ _ h => TimeBand.integral
    (f.good.lift.comp (.pair LiftsOn.id.snd (.pair LiftsOn.id.fst (.const _)))
      (fun _ hx => ⟨trivial,box_half h hx.1,trivial⟩))
    (fun _ hy => f.good.band _ (box_half h hy))
  proj := fun _ _ _ _ => by rw [map_integralZ]; simp only [f.proj]
  flip := fun _ _ _ _ => by rw [map_integralZ]; simp only [f.flip]
  sweep := fun n _ _ _ hq sz _ ht =>
    (integralZ_congr' (g := fun _ => 0)
      (fun _ hy => f.sw n hq (sz.of_abs_le (box_abs hy)) ht)).trans (integralZ_zero _)

def prim : Module.End K (Ribbon N A) :=
  make (fun f t z n => integralZ (boxZ 0 z) (fun y => f t y n)) (fun f => regular_prim f)
    (fun f g t _ n _ => integralZ_add _ (fun y => f t y n) (fun y => g t y n))
    (fun c f t _ n _ => integralZ_smul _ c (fun y => f t y n))

lemma run_prim (t n) (h : z ∈ half) :
    (prim f) t z n = integralZ (boxZ 0 z) (fun y => f t y n) :=
  run_pack _ (regular_prim f) t n h

lemma dz_prim : dz (prim f) = f := ext fun t z n h => by
  rw [run_dz _ _ _ h]
  exact (dif_disc (fun _ hy => f.run_prim t n (in_half h hy))).trans
    (hasDifZ_primitive (f.vertical t n) (by rw [← boxZ_set_k]; exact box_half h)
      ((NearZ.disc ..).mono (in_half h))).difZ

lemma prim_at (t n) : (prim f) t 0 n = 0 := by
  rw [run_prim _ _ _ zero_half]
  have h := boxZ_add_k (f := fun y => f t y n) (a := 0) (b := 0) (c := 0)
    (by rw [Set.union_self, ← boxZ_set_k]; exact f.vertical_box _ _ zero_half)
  exact add_right_cancel (h.trans (zero_add _).symm)

end Ribbon

/-! ## Estimates -/

/-- Exponent of the depth, with a floor on the depth. -/
structure Layer (r : ℝ) (z : K) : Prop where
  mem : z ∈ half
  size : ExactPrice r (1+z)

variable {r p q : ℝ}

lemma one_low (h : z ∈ half) : Low 0 (1+z) := by
  rcases h with h|h
  · exact (ExactPrice.one (A := K)).low.of_abs_le
      (by rw [abs_one]; exact (le_add_of_nonneg_right h).trans (le_abs_self _))
  exact (ExactPrice.one.add h).low

lemma Layer.nonpos (h : Layer r z) : r ≤ 0 :=
  h.size.low_iff.mp (one_low h.mem)

lemma Layer.price (h : Layer r z) : Price r z := by
  simpa using h.size.price.sub (Price.one.mono h.nonpos)

lemma Layer.exact (h : Layer r z) (hr : r < 0) : ExactPrice r z := by
  simpa using h.size.sub (Price.one.high hr)

lemma Layer.near (h : Layer r z) {y} (hy : y ∈ kBall 0 z) : Layer r y :=
  ⟨in_half h.mem hy, by simpa [← add_assoc] using h.size.add (High.mono hy h.nonpos)⟩

lemma Layer.small (h : z ∈ half) (hp : Price 0 z) : Layer 0 z :=
  ⟨h, Price.one.add hp, one_low h⟩

lemma layers (h : z ∈ half) : ∃ r, Layer r z :=
  (exists_exact (one_low h).ne_zero).imp fun _ hr => ⟨h,hr⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [TimeTheory]

namespace Ribbon

def Pays (r p : ℝ) (f : Ribbon N A) : Prop := ∀ t z n, Layer r z → Price p (f t z n)

variable {f g : Ribbon N A}

lemma Pays.mono (h : Pays r p f) (hq : q ≤ p) : Pays r q f :=
  fun _ _ _ l => (h _ _ _ l).mono hq

lemma Pays.add (h : Pays r p f) (k : Pays r p g) : Pays r p (f+g) :=
  fun _ _ _ l => (h _ _ _ l).add (k _ _ _ l)

lemma Pays.neg (h : Pays r p f) : Pays r p (-f) := fun t z n l => by
  rw [run_neg]; exact (h t z n l).neg

lemma Pays.sub (h : Pays r p f) (k : Pays r p g) : Pays r p (f-g) := h.add k.neg

lemma Pays.smul (h : Pays r p f) {c : K} (hc : Price 0 c) : Pays r p (c • f) := fun _ _ _ l => by
  rw [run_smul]; simpa using hc.smul (h _ _ _ l)

lemma Pays.Z (h : Pays r p f) : Pays r (r+p) (Z f) :=
  fun _ _ _ l => l.price.smul (h _ _ _ l)

lemma Pays.dt (h : Pays r p f) : Pays r p (dt f) := fun t z n l => by
  rw [run_dt _ _ _ l.mem]
  simpa using (f.time t n l.mem).price_difZ_disc (fun _ _ => h _ _ _ l)
    (mem_disc_self ..) Price.one

lemma Pays.dz (h : Pays r p f) : Pays r p (dz f) := fun t z n l => by
  rw [run_dz _ _ _ l.mem]
  simpa using (f.good.depth t n l.mem).price_difZ_disc (fun _ hy => h _ _ _ (l.near hy))
    (mem_disc_self ..) Price.one

lemma Pays.I (h : Pays r p f) : Pays r (p-21) (I f) := fun t z n l => by
  rw [run_I _ _ _ l.mem, show p-21 = -21+p by ring]
  exact lop_price (f.line n l.mem) fun _ _ => h _ _ _ l

lemma Pays.shift (h : Pays r p f) (c : K) (hc : Price 0 c) : Pays r p (shift c hc f) :=
  fun _ _ _ l => by rw [run_shift]; exact h _ _ _ l

lemma Pays.prim (h : Pays 0 p f) : Pays 0 p (prim f) := fun t z n l => by
  rw [run_prim _ _ _ l.mem]
  have m : Price 0 (boxZ 0 z).mass := by rw [boxZ_mass_k, sub_zero]; exact l.price
  simpa using price_integralZ_finite m (f.vertical_box t n l.mem)
    (fun _ hy => h _ _ _ (.small (box_half l.mem hy) (l.price.of_abs_le (box_abs hy))))

lemma remove_Z (h : Pays r p (Z f)) : Pays r (p-r) f := fun t z n l => by
  by_cases hz : High r z
  · have hr : r = 0 := le_antisymm l.nonpos (le_of_not_gt fun e => (l.exact e).low hz)
    subst r
    rw [sub_zero]
    have l0 : Layer 0 (0:K) := .small zero_half Price.zero
    by_cases e : z = 0
    · subst z
      simpa [dz_Z, run_add, run_Z] using h.dz t 0 n l0
    have m : Set.MapsTo (fun y => y) delta (kBall 0 (0:K)) :=
      fun _ hy => show High 0 (_ - 0) by rw [sub_zero]; exact hy
    let w y := (Z f) t y n
    have a : Arc w := (Z f).good.depth t n zero_half .id m
    have e' : shiftZ w z = f t z n := by
      apply smul_right_injective A e
      simp only [smul_shiftZ, w, run_Z, zero_smul, sub_zero]
    exact e' ▸ a.price_shift (fun _ hy => h _ _ _ (l0.near (m hy))) _ hz
  · have d : ExactPrice r z := ⟨l.price,hz⟩
    rw [show p-r = -r+p by ring, ← inv_smul_smul₀ d.ne_zero (f t z n)]
    exact d.inv.price.smul (h _ _ _ l)

def sink : Module.End K (Ribbon N A) :=
  cover (fun z => (1 + z)⁻¹) ((LiftsOn.add (.const _) .id).inv (fun _ h => (one_low h).ne_zero))
    (fun z h => by
      obtain ⟨_,l⟩ := layers h
      exact (Hol.add (.const _) .id).inv (fun _ hy => (l.near hy).size))

lemma sink_cancel (f : Ribbon N A) : sink f + Z (sink f) = f :=
  ext fun t z n h => by
    change _ • f t z n + z • (1+z)⁻¹ • f t z n = _
    simpa only [add_smul, one_smul] using smul_inv_smul₀ (one_low h).ne_zero (f t z n)

lemma Pays.sink (h : Pays r p f) : Pays r (-r+p) (sink f) :=
  fun _ _ _ l => l.size.inv.price.smul (h _ _ _ l)

variable [ElemTheory]

def cutoff (c : K) (hc : Price 0 c) : Module.End K (Ribbon N A) :=
  cover (fun z => K.smoothTransition (4-c*z))
    ((LiftsOn.sub (.const _) (.mul (.const _) .id)).smoothTransition)
    (fun z _ => (hol_smoothTransition (4-c*z)).comp (.sub (.const _) (.mul (.const _) .id))
      (fun y hy => show High 0 (4-c*y-(4-c*z)) by
        rw [sub_sub_sub_cancel_left, ← mul_sub, ← neg_sub]
        simpa using hc.mul_high (High.neg hy)))

def cut : Module.End K (Ribbon N A) := cutoff 1 Price.one

lemma run_cutoff (c : K) (hc : Price 0 c) (f : Ribbon N A) (t z n) :
    (cutoff c hc f) t z n = K.smoothTransition (4-c*z) • f t z n := rfl

lemma cut_pays (h : r = 0 → Pays r p f) : Pays r p (cut f) := fun t z n l => by
  rw [cut, run_cutoff, one_mul]
  rcases lt_or_eq_of_le l.nonpos with hr|hr
  · have zl : ¬Price 0 z := by rw [(l.exact hr).price_iff]; exact not_le.mpr hr
    have zp := l.mem.resolve_right fun e => zl e.price
    have big : 4 ≤ z := le_of_not_gt fun e => zl ((Price.ofNat (A := K) 4).of_le zp e.le)
    rw [K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr big), zero_smul]
    exact .zero
  · simpa using (Price.smoothTransition _).smul (h hr _ _ _ l)

/-! ### Germs along the wall -/

def Seam (f g : Ribbon N A) : Prop := ∀ t z n, High 0 z → f t z n = g t z n

lemma Seam.symm (h : Seam f g) : Seam g f := fun _ _ _ hz => (h _ _ _ hz).symm

lemma Seam.dz (h : Seam f g) : Seam (dz f) (dz g) := fun t z n hz => by
  rw [run_dz _ _ _ (.inr hz), run_dz _ _ _ (.inr hz)]
  exact dif_disc fun _ hy => h _ _ _ (by simpa using High.add hy hz)

lemma Seam.I (h : Seam f g) : Seam (I f) (I g) := fun t z n hz => by
  rw [run_I _ _ _ (.inr hz), run_I _ _ _ (.inr hz)]
  simp only [h _ _ _ hz]

lemma cut_seam (f : Ribbon N A) : Seam (cut f) f := fun _ z _ hz => by
  have e := hz.abs_lt (ExactPrice.one (A := K)).low
  rw [cut, run_cutoff, one_mul, K.smoothTransition.one_of_one_le, one_smul]
  rw [abs_one] at e
  linarith [le_abs_self z]

def Van : ℕ → Ribbon N A → Prop
  | 0, _ => True
  | k+1, f => (∀ t n, f t 0 n = 0) ∧ Van k (dz f)

variable {j : ℕ}

lemma van_base (f : Ribbon N A) : Van 0 f := trivial

lemma Van.lower (h : Van (j+1) f) : Van j f := by
  induction j generalizing f with
  | zero => trivial
  | succ _ ih => exact ⟨h.1, ih h.2⟩

lemma Van.add (h : Van j f) (k : Van j g) : Van j (f + g) := by
  induction j generalizing f g with
  | zero => trivial
  | succ _ ih =>
    exact ⟨fun _ _ => by rw [run_add, h.1, k.1, add_zero], by rw [map_add]; exact ih h.2 k.2⟩

lemma Van.smul (h : Van j f) (c : K) : Van j (c • f) := by
  induction j generalizing f with
  | zero => trivial
  | succ _ ih =>
    exact ⟨fun _ _ => by rw [run_smul, h.1, smul_zero], by rw [map_smul]; exact ih h.2⟩

lemma Van.neg (h : Van j f) : Van j (-f) := h.smul (-1)

lemma Van.dt (h : Van j f) : Van j (dt f) := by
  induction j generalizing f with
  | zero => trivial
  | succ _ ih =>
    exact ⟨fun t n => by rw [run_dt _ _ _ zero_half]; simp only [h.1, difZ_const],
      by rw [dz_dt]; exact ih h.2⟩

lemma Van.prim (h : Van j f) : Van (j+1) (prim f) := ⟨prim_at f, by rwa [dz_prim]⟩

lemma Van.Z (h : Van j f) : Van (j+1) (Z f) := by
  induction j generalizing f with
  | zero => exact ⟨fun _ _ => by rw [run_Z, zero_smul], trivial⟩
  | succ _ ih =>
    exact ⟨fun _ _ => by rw [run_Z, zero_smul], by rw [dz_Z]; exact h.add (ih h.2)⟩

lemma Van.congr (h : Van j f) (e : Seam g f) : Van j g := by
  induction j generalizing f g with
  | zero => trivial
  | succ _ ih =>
    exact ⟨fun t n => (e _ _ _ High.zero).trans (h.1 t n), ih h.2 e.dz⟩

lemma Van.cut (h : Van j f) : Van j (cut f) := h.congr (cut_seam _)

lemma van_zero (j : ℕ) : Van j (0 : Ribbon N A) := by
  induction j with
  | zero => trivial
  | succ _ ih => exact ⟨fun _ _ => rfl, by rwa [map_zero]⟩

lemma Seam.van (e : Seam f 0) (j : ℕ) : Van j f := (van_zero j).congr e

lemma Van.coeff (h : Van j f) (t n) (i : ℕ) (hi : i < j) :
    coeffZ (fun z => f t z n) i = 0 := by
  induction j generalizing i f with
  | zero => omega
  | succ j ih =>
    cases i with
    | zero => rw [coeffZ_zero, h.1]
    | succ i =>
      have d : coeffZ (fun z => difZ (fun y => f t y n) z 1) i = 0 := by
        refine Eq.trans (coeffZ_congr ?_ i) (ih h.2 i (by omega))
        filter_upwards [mem_nhdsZ.mpr (.disc 0 0)] with z hz
        exact (run_dz f _ _ (in_half zero_half hz)).symm
      rw [coeffZ, iterZ_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul]
      exact (congrArg (_ • ·) d).trans (smul_zero _)

lemma arc (f : Ribbon N A) (t n) : Arc (fun z => f t z n) :=
  f.good.depth t n zero_half .id (fun _ h => show High 0 (_-0) by rw [sub_zero]; exact h)

/-! ### Constant extensions from the far end -/

lemma prim_log (h : ∀ r, r ≤ 0 → Pays r (p-r) f) (r) : Pays r p (prim f) :=
  fun t z n l => by
    rcases eq_or_lt_of_le l.nonpos with e|e
    · subst r
      simpa only [sub_zero] using (h _ le_rfl).prim t z n l
    have hz : 0 ≤ z := l.mem.resolve_right fun high =>
      (l.exact e).low (high.mono l.nonpos)
    rw [run_prim _ _ _ l.mem, integralZ_congr' (g := fun x => f t (max x 0) n) (by
      intro x hx
      rw [boxZ_set_k, Set.uIcc_of_le hz] at hx
      rw [max_eq_left hx.1])]
    refine Center.price_int_area ((f.vertical t n).comp (.max .id (.const _))
      (fun _ _ => .inl (le_max_right _ _))) hz (fun x hx => ?_)
    rw [max_eq_left hx.1]
    obtain ⟨_,lx⟩ := layers (.inl hx.1)
    simpa using lx.price.smul (h _ lx.nonpos t x n lx)

def Flat (f : Ribbon N A) : Prop := dz f = 0

def Far (N : Net) (z : K) : Prop := 0 ≤ z ∧ ¬Price (-N.β) z

lemma far_mon (N : Net) {q : ℝ} (h : q < -N.β) : Far N (mon q) :=
  ⟨(mon_pos _).le, by rw [(ExactPrice.mon _).price_iff]; exact not_le.mpr h⟩

lemma Far.mono {y} (h : Far N z) (e : z ≤ y) : Far N y :=
  ⟨h.1.trans e, fun hp => h.2 (hp.of_le h.1 e)⟩

lemma Far.mem (h : Far N z) : z ∈ half := .inl h.1

lemma Far.lt (h : Far N z) (l : Layer r z) : r < -N.β :=
  lt_of_not_ge fun e => h.2 (l.price.mono e)

lemma far_lt (l : Layer r z) (h : r < -N.β) : Far N z := by
  have e := l.exact (by linarith [N.room])
  exact ⟨l.mem.resolve_right (fun high => e.low (high.mono l.nonpos)),
    by rw [e.price_iff]; exact not_le.mpr h⟩

def Ends (f : Ribbon N A) : Prop := ∀ t z n, Far N z → f t z n = 0

lemma Ends.shift (h : Ends f) (c : K) (hc : Price 0 c) : Ends (shift c hc f) :=
  fun _ _ _ e => by rw [run_shift]; exact h _ _ _ e

lemma Ends.I (h : Ends f) : Ends (I f) := fun _ _ _ e => by
  rw [run_I _ _ _ e.mem]
  exact lop_eq_zero fun _ _ => h _ _ _ e

lemma Ends.after (h : Ends (dz f)) (hz : Far N z) {y} (hy : Far N y) (t n) :
    f t z n = f t y n := by
  have aft : ∀ x ∈ Set.uIcc y z, Far N x := fun x hx =>
    (Set.mem_uIcc.mp hx).elim (fun r => hy.mono r.1) (fun r => hz.mono r.1)
  exact eq_of_hasDifZ_zero ((f.vertical t n).mono fun x hx => (aft x hx).mem) (fun x hx => by
    have a := aft x (Set.uIoo_subset_uIcc_self hx)
    rw [← h t _ n a, run_dz _ _ _ a.mem]
    exact (f.hz t n a.mem).hasDifZ 1)

lemma Flat.base (h : Flat f) (hz : z ∈ half) (t n) : f t z n = f t 0 n := by
  have sub : Set.uIcc 0 z ⊆ half := boxZ_set_k 0 z ▸ box_half hz
  refine eq_of_hasDifZ_zero ((f.vertical t n).mono sub) (fun x hx => ?_)
  have a := sub (Set.uIoo_subset_uIcc_self hx)
  have e := (f.hz t n a).hasDifZ 1
  rwa [← run_dz _ _ _ a, h] at e

lemma Flat.add (h : Flat f) (k : Flat g) : Flat (f + g) := by
  unfold Flat; rw [map_add, h, k, add_zero]

lemma Flat.sub (h : Flat f) (k : Flat g) : Flat (f - g) := by
  unfold Flat; rw [map_sub, h, k, sub_zero]

lemma Flat.I (h : Flat f) : Flat (I f) := by unfold Flat; rw [dz_I, h, map_zero]

lemma Flat.dt (h : Flat f) : Flat (dt f) := by unfold Flat; rw [dz_dt, h, map_zero]

lemma flat_of (h : ∀ z ∈ half, ∀ t n, f t z n = f t 0 n) : Flat f :=
  ext fun t z n e => by
    rw [run_dz _ _ _ e]
    exact (dif_disc (g := fun _ => f t 0 n) (fun y hy => h _ (in_half e hy) _ _)).trans
      (difZ_const ..)

lemma edge (h : Ends (dz f)) (price : ∀ r, Pays r p f) :
    ∃ g : Ribbon N A, Flat g ∧ (∀ r, Pays r p g) ∧
      ∀ t z n, Far N z → f t z n = g t z n := by
  let d := mon (-N.β-1)
  have a : Far N d := far_mon _ (by linarith)
  have reg : Regular N (fun t _ n => f t d n) :=
    { lift := f.good.lift.comp (.pair LiftsOn.id.fst (.pair (.const _) LiftsOn.id.snd.snd))
        (fun _ _ => ⟨trivial,a.mem,trivial⟩)
      depth := fun _ _ _ _ => .const _
      angle := fun _ _ _ _ => f.good.angle _ _ a.mem
      band := fun _ _ _ => f.good.band _ a.mem
      proj := fun _ _ _ _ => f.proj ..
      flip := fun _ _ _ _ => f.flip ..
      sweep := fun _ _ _ q hq _ _ ht => (h.after a (far_mon N (neg_lt_neg hq)) _ _).trans
        (f.sw _ hq (Price.mon _) ht) }
  obtain ⟨r,l⟩ := layers a.mem
  exact ⟨pack _ reg,
    flat_of (fun _ e _ _ => by rw [run_pack _ _ _ _ e, run_pack _ _ _ _ zero_half]),
    fun _ t _ n e => by rw [run_pack _ _ _ _ e.mem]; exact price _ t _ n l,
    fun t z n e => by rw [run_pack _ _ _ _ e.mem]; exact h.after e a t n⟩

end Ribbon

end

/-!
## Short wall response equations

Algebra and analysis for the normal-incidence solver in ADS qpre.
Remaining geometric task after this file: identify these response equations
as precisely the block entries of the compact linearized Einstein operator.

Coordinates are short time t and depth z. The compact metric perturbation
is decomposed as follows.

* Transverse spatial block: ½ S times the transverse identity, plus shear U.
* tt block: S−T, tz block: P, zz block: L.
* Mixed blocks with one transverse index: v (temporal), X (depth).

This leads to three separate systems: scalar, vector and shear. We work
simultaneously in all ribbon polarizations; the systems themselves need
no distinction between scalars, vectors and matrices.

All residuals here are for the compact contravariant equation (density).
`aTT` denotes the tt entry; `aTA` the time/transverse block; `traceEq` the
spacetime trace; `aShear` the transverse-traceless part. The target
forcing F is multiplied by depth to the fourth power.
-/

open ZoomCalc
variable [Zoom]

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [TimeTheory] [ElemTheory]

namespace Ribbon

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] [Pane A] {N : Net}

def z4 (f : Ribbon N A) := Z (Z (Z (Z f)))

def aTT (s l : Ribbon N A) :=
  -Z (Z (dz (dz s))) + (2:K) • Z (dz s - dz l) + (6:K) • l

def aTZ (s l : Ribbon N A) :=
  Z (Z (dt (dz s))) + (2:K) • Z (dt l)

def aZZ (s t p l : Ribbon N A) :=
  -Z (Z (dt (dt s))) - (2:K) • Z (dz t + (2:K) • dt p) - (6:K) • l

def traceEq (s t p l : Ribbon N A) :=
  (-2:K) • Z (Z (dt (dt s) + dt (dt l) - (2:K) • dt (dz p) - dz (dz t))) -
    (6:K) • Z (dz t + (2:K) • dt p - dz l) - (24:K) • l

def aTA (v x : Ribbon N A) :=
  Z (Z (dz (dz v) - dt (dz x))) - (2:K) • Z (dz v - dt x)

def aZA (v x : Ribbon N A) :=
  Z (Z (-dt (dz v) + dt (dt x)))

def aShear (u : Ribbon N A) :=
  Z (Z (dt (dt u) - dz (dz u))) + (2:K) • Z (dz u)

/-- Defect bound: cost of an extra frame derivative allowed. -/
def Tiny (w : ℝ) (d : Ribbon N A) : Prop :=
  ∀ r, r ≤ 0 → Pays r (w-r) d

/-- Equation match up to small error. -/
def Match (w : ℝ) (a f : Ribbon N A) : Prop :=
  ∃ e, a = z4 (f + e) ∧ ∀ r, r ≤ 0 → Pays r (w-42-2*r) e

/-- Forcing price on each layer, compactly supported. -/
def Source (v : ℝ) (f : Ribbon N A) : Prop :=
  ∀ r, r ≤ 0 → ∀ w, w = v ∨ r < -N.β → Pays r (w - 2*r) f

/-- Reply price on each layer for the non-scattering modes. -/
def Kept (v : ℝ) (f : Ribbon N A) : Prop :=
  ∀ r, r ≤ 0 → ∀ w, w = v ∨ r < -N.β → Pays r (w + r - 70) f

variable {v w r : ℝ} {a f : Ribbon N A}

lemma match_of (h : a = z4 f) : Match w a f :=
  ⟨0, by rwa [add_zero], fun _ _ _ _ _ _ => Price.zero⟩

lemma Kept.ends (h : Kept v f) : Ends f := fun t z n e => by
  obtain ⟨r,l⟩ := layers e.mem
  exact zero_of_price fun w =>
    (h r l.nonpos (w-r+70) (.inr (e.lt l)) t z n l).mono (by linarith)

lemma Source.ends (h : Source v f) : Ends f := fun t z n e => by
  obtain ⟨r,l⟩ := layers e.mem
  exact zero_of_price fun w =>
    (h r l.nonpos (w+2*r) (.inr (e.lt l)) t z n l).mono (by linarith)

lemma Pays.cutPrim (h : Pays r v f) : Pays r v (cut (Ribbon.prim f)) :=
  cut_pays (by rintro rfl; exact h.prim)

lemma seam_cutPrim (f : Ribbon N A) : Seam (dz (cut (prim f))) f := by
  simpa only [dz_prim] using (cut_seam (prim f)).dz

/-! ### The tangential equations from approximate conservation -/

lemma match_tangential {g : Ribbon N A} (hd : Tiny w (Z (dt f + dz g)))
    (ha : a = z4 (-I (dz g))) : Match w a f :=
  ⟨-I (dt f + dz g), by rw [ha,map_add,I_dt]; congr 1; abel,
   fun r hr => (remove_Z (hd r hr)).I.neg.mono (by linarith)⟩

/-! ### Vector modes -/

lemma vector_response {t f : Ribbon N A}
    (hf : Source v f) (hd : Tiny w (Z (dt t + dz f))) :
    ∃ u x, Van 3 u ∧ Seam x 0 ∧ Kept v u ∧ Kept v x ∧
      Match w (aTA u x) t ∧ Match w (aZA u x) f := by
  let q := Z (Z (I f))
  let u := cut (prim (-q))
  let x := I (dz u + q)
  have b : dt x = dz u + q := dt_I _
  have price (r : ℝ) (hr : r ≤ 0) (p) (hp : p = v ∨ r < -N.β) :
      Pays r (p+r-70) u ∧ Pays r (p+r-70) x := by
    have pq := (hf r hr p hp).I.Z.Z
    have pu := pq.neg.cutPrim
    exact ⟨pu.mono (by linarith), (pu.dz.add pq).I.mono (by linarith)⟩
  refine ⟨u,x,(van_base (I f)).Z.Z.neg.prim.cut, ?_,
    fun r hr p hp => (price r hr p hp).1, fun r hr p hp => (price r hr p hp).2,
    match_tangential hd ?_, match_of ?_⟩
  · have e := seam_cutPrim (-q)
    have d : Seam (dz u + q) 0 := fun a z n hz => by
      rw [run_add, show (dz u) a z n = _ from e a z n hz, run_neg, run_zero, neg_add_cancel]
    simpa only [map_zero] using d.I
  · rw [aTA, ← dz_dt, b]
    simp only [q, z4, dz_Z, dz_I, map_add, map_sub, map_neg]
    module
  · rw [aZA, b, map_add dt, neg_add_cancel_left]
    simp only [q, dt_Z, dt_I, z4]

/-! ### Scalar modes -/

lemma halfPrice : Price 0 (1/2 : K) :=
  Price.one.of_le (by norm_num) (by norm_num)
lemma quarterPrice : Price 0 (1/4 : K) :=
  Price.one.of_le (by norm_num) (by norm_num)

/-- The z component of the Ward identity, here immediate by the
two-variable block formulas. -/
lemma traceWard (s t p l : Ribbon N A) :
    traceEq s t p l =
      (4:K) • aZZ s t p l - Z (dz (aZZ s t p l)) - Z (dt (aTZ s l)) := by
  simp only [traceEq, aZZ, aTZ, dt_Z, dz_Z, dz_dt, map_sub, map_add, map_smul, map_neg]
  module

lemma normal_tt (s l : Ribbon N A) {c : Ribbon N A}
    (h : Z (dz s) + (2:K) • l = Z (Z (Z (I c)))) :
    aTZ s l = z4 c ∧ aTT s l = z4 (-I (dz c)) := by
  constructor
  · simpa only [z4, aTZ, map_add, map_smul, dt_Z, dt_I] using congrArg Z (congrArg dt h)
  · have e : aTT s l = (3:K) • (Z (dz s) + (2:K) • l) - Z (dz (Z (dz s) + (2:K) • l)) := by
      simp only [aTT, dz_Z, map_add, map_sub, map_smul]
      module
    rw [e,h]
    simp only [z4, dz_Z, dz_I, map_add, map_neg]
    module

lemma constraints {c zz : Ribbon N A} (hc : Source (v-21) c) (hzz : Source v zz) :
    ∃ s t p l, Van 3 s ∧ Van 4 t ∧ Seam p 0 ∧ Seam l 0 ∧
      Kept v s ∧ Kept v t ∧ Kept v p ∧ Kept v l ∧
      aTZ s l = z4 c ∧ aTT s l = z4 (-I (dz c)) ∧ aZZ s t p l = z4 zz := by
  let y := Z (Z (I c))
  let s := cut (prim y)
  let x := Z (Z (Z zz)) + Z (dt (dt s))
  let b := (-(1/2) : K) • x
  let t := cut (prim b)
  let g := y - dz s
  let l := (1/2 : K) • Z g
  let p := I ((-(1/4) : K) • (x + (2:K) • dz t + (3:K) • g))

  have price (r) (hr : r ≤ 0) (w : ℝ) (hw : w = v ∨ r < -N.β) :
      Pays r (w+r-70) s ∧ Pays r (w+r-70) t ∧ Pays r (w+r-70) p ∧ Pays r (w+r-70) l := by
    have py : Pays r (w-42) y :=
      (hc _ hr (w-21) (hw.imp (fun e => by rw [e]) id)).I.Z.Z.mono (by linarith)
    have ps := py.cutPrim
    have px : Pays r (r+(w-42)) x :=
      ((hzz r hr w hw).Z.Z.Z.mono (by linarith)).add ps.dt.dt.Z
    have pt := (px.smul halfPrice.neg).cutPrim
    have pg := py.sub ps.dz
    have e := (px.add (pt.dz.smul (Price.ofNat 2))).add
      ((pg.smul (Price.ofNat 3)).mono (by linarith))
    exact ⟨ps.mono (by linarith), pt.mono (by linarith),
      (e.smul quarterPrice.neg).I.mono (by linarith), (pg.Z.smul halfPrice).mono (by linarith)⟩

  have vs : Van 3 s := (van_base (I c)).Z.Z.prim.cut
  have vx : Van 3 x := (van_base zz).Z.Z.Z.add vs.dt.dt.lower.Z
  have gs : Seam g 0 := fun a z n hz => by
    rw [show g = y - dz s from rfl, run_sub, show (dz s) a z n = _ from seam_cutPrim y a z n hz,
      sub_self, run_zero]
  have pair := normal_tt s l (c := c) (by unfold l g y; rw [map_sub]; module)
  refine ⟨s,t,p,l,vs,(vx.smul _).prim.cut,?_,?_,
    fun r h w e => (price r h w e).1, fun r h w e => (price r h w e).2.1,
    fun r h w e => (price r h w e).2.2.1, fun r h w e => (price r h w e).2.2.2, pair.1, pair.2, ?_⟩
  · have d : Seam ((-(1/4) : K) • (x + (2:K) • dz t + (3:K) • g)) 0 := fun a z n hz => by
      simp only [run_smul, run_add, show (dz t) a z n = _ from seam_cutPrim b a z n hz, gs _ _ _ hz,
        run_zero, b]
      module
    simpa only [map_zero] using d.I
  · intro _ _ _ hz
    simp only [l, run_smul, run_Z, gs _ _ _ hz, run_zero, smul_zero]
  · rw [aZZ]
    unfold p l
    rw [dt_I]
    simp only [x, z4, map_add, map_smul]
    module

lemma scalar_response {tt tz zz tr : Ribbon N A}
    (htz : Source v tz) (hzz : Source v zz) (htr : Source v tr)
    (hd : Tiny w (Z (dt tt + dz tz))) (he : Tiny w (Z (dt tz + dz zz) + tr)) :
    ∃ s t p l, Van 3 s ∧ Van 4 t ∧ Seam p 0 ∧ Seam l 0 ∧
      Kept v s ∧ Kept v t ∧ Kept v p ∧ Kept v l ∧
      Match w (aTT s l) tt ∧ Match w (aTZ s l) tz ∧
      Match w (aZZ s t p l) zz ∧ Match w (traceEq s t p l) tr := by
  let d := Z (dt tz + dz zz) + tr
  let g := sink d
  let c := tz - I g
  have pg (r) (hr : r ≤ 0) : Pays r (w-2*r) g := (he r hr).sink.mono (by linarith)
  have pc : Source (v-21) c := by
    intro r hr q hq
    have e : q + 21 = v ∨ r < -N.β := hq.imp (fun h => by linarith) id
    have h := htz r hr _ e
    have hd' := ((h.dt.add (hzz r hr _ e).dz).Z.add ((htr r hr _ e).mono (by linarith))).sink.I
    exact (h.mono (by linarith)).sub (hd'.mono (by linarith))
  obtain ⟨s,t,p,l,vs,vt,ep,el,ks,kt,kp,kl,m,n,o⟩ := constraints pc hzz
  refine ⟨s,t,p,l,vs,vt,ep,el,ks,kt,kp,kl, ?_, ?_,match_of o,?_⟩
  · refine ⟨-I (dt tt + dz c), ?_, fun r hr => ?_⟩
    · rw [n, map_add, I_dt]; congr 1; abel
    · have h : Pays r (w - 21 - 2*r) (dt tt + dz c) := by
        rw [show c = tz - I g from rfl, map_sub, ← add_sub_assoc]
        exact ((remove_Z (hd r hr)).mono (by linarith)).sub ((pg r hr).I.dz.mono (by linarith))
      exact h.I.neg.mono (by linarith)
  · exact ⟨-I g, by rwa [← sub_eq_add_neg], fun r hr => (pg r hr).I.neg.mono (by linarith)⟩
  · refine ⟨-g, ?_, fun r hr => (pg r hr).neg.mono (by linarith)⟩
    have h : tr + -g = -Z (dt c + dz zz) := by
      unfold c
      rw [map_sub, dt_I, sub_add_eq_add_sub, map_sub]
      have a : g + Z g = Z (dt tz + dz zz) + tr := sink_cancel d
      rw [eq_sub_of_add_eq' a.symm]
      abel
    rw [traceWard,m,o,h]
    simp only [z4, dz_Z, dt_Z, map_add, map_neg]
    module

/-! ### Shear -/

/-- Checking variation of constants via coupled first-order equations
for the sum b and difference d of the two (shifted) amplitudes.
The corresponding metric shear is z ∂t b − d. -/
lemma shear_pair {b d : Ribbon N A}
    (hb : dz b = dt d - I (I (I f)))
    (hd : dz d = dt b - Z (I (I f)))
    (hv : Van 1 d) :
    aShear (Z (dt b) - d) = z4 f ∧ Van 3 (Z (dt b) - d) := by
  have u : dz (Z (dt b) - d) = Z (dt (dt d)) := by
    rw [map_sub, dz_Z, dz_dt, hb, map_sub, dt_I, map_sub, hd]
    abel
  constructor
  · rw [aShear, u, dz_Z, dz_dt, dz_dt, hd]
    simp only [dt_Z, map_sub, dt_I, map_add, z4]
    module
  · exact ⟨fun _ _ => by rw [run_sub, run_Z, hv.1, zero_smul, sub_zero],
      by rw [u]; exact hv.dt.dt.Z⟩

def Tone (p : ℝ) (b : Ribbon N A) : Prop := Flat b ∧ ∀ r, Pays r p b

lemma run_leg (h : Source v f) (c : K) (hc : Price 0 c) :
    ∃ j : Ribbon N A, Tone (v-63) j ∧
    ∀ p, p ≤ v - 63 → ∀ k : Ribbon N A, Tone p k →
    ∃ a, dz a = c • dt a + (-(1/2):K) • (I (I (I f)) + c • Z (I (I f))) ∧
      (∀ r, Pays r p a) ∧
      (∀ t n, a t 0 n = k t 0 n) ∧
      ∀ t z n, Far N z → (dt a) t z n = (dt (j+k)) (t+c*z) z n := by
  let g := (-(1/2):K) • (I (I (I f)) + c • Z (I (I f)))
  have eg : Ends g := fun t z n e => by
    have hy := h.ends.I.I
    simp only [g, run_smul, run_Z, run_add, hy _ _ _ e, hy.I _ _ _ e, smul_zero, add_zero]
  let m := shift (-c) hc.neg g
  let b := prim m
  have db : dz b = m := dz_prim _
  have eb : Ends (dz b) := db.symm ▸ eg.shift _ _
  have pb : ∀ r, Pays r (v-63) b := prim_log (fun r hr => by
    have x := (h r hr v (.inl rfl)).I.I
    have y := x.I
    exact (((y.mono (q := v-63-r) (by linarith)).add
      ((x.Z.smul hc).mono (by linarith))).smul halfPrice.neg).shift _ _)
  obtain ⟨j,fj,pj,e⟩ := edge eb pb
  refine ⟨j,⟨fj,pj⟩,fun p hp k hk => ⟨shift c hc (b+k), ?_,
    fun r => (((pb r).mono hp).add (hk.2 r)).shift c hc, ?_, ?_⟩⟩
  · have cancel : shift c hc m = g :=
      ext fun _ _ _ _ => by simp [m, run_shift]
    rw [dz_shift, dt_shift, map_add dz, hk.1, add_zero, db, cancel, add_comm]
  · intro t n
    rw [run_shift, run_add, prim_at, zero_add, mul_zero, add_zero]
  · intro t z n h
    rw [dt_shift, run_shift, run_dt _ _ _ h.mem, run_dt _ _ _ h.mem]
    simp only [run_add, e _ _ _ h]

lemma shear_response (h : Source v f) :
    ∃ j : Ribbon N A, Tone (v-63) j ∧
    ∀ p, p ≤ v → ∀ b : Ribbon N A, Tone p b →
    ∃ u : Ribbon N A, Van 3 u ∧
      (∀ r, r ≤ 0 → Pays r (p + r - 70) u) ∧
      aShear u = z4 f ∧
      ∀ t z n, Far N z →
        Price (p-70) (u t z n - z • (b (t+z) 0 n + b (t-z) 0 n + j (t-z) 0 n)) := by
  obtain ⟨j,hj,wj⟩ := run_leg h 1 Price.one
  obtain ⟨i,hi,wi⟩ := run_leg h (-1) Price.one.neg
  have flat := (hi.1.sub hj.1).dt
  refine ⟨dt (i-j), ⟨flat,fun r => ((hi.2 r).sub (hj.2 r)).dt⟩, fun p hp b hb => ?_⟩
  let k := I b - j
  have slack : p-70 ≤ v-63 := by linarith
  have hk : Tone (p-70) k :=
    ⟨hb.1.I.sub hj.1, fun r => ((hb.2 r).I.mono (by linarith)).sub ((hj.2 r).mono slack)⟩
  obtain ⟨x,dx,px,zx,tx⟩ := wj _ slack k hk
  obtain ⟨y,dy,py,zy,ty⟩ := wi _ slack k hk
  have s := shear_pair (f := f) (b := x+y) (d := x-y)
    (by rw [map_add,dx,dy,map_sub dt]; module)
    (by rw [map_sub,dx,dy,map_add dt]; module)
    ⟨fun _ _ => by rw [run_sub,zx,zy,sub_self], trivial⟩
  refine ⟨_,s.2,?_,s.1,?_⟩
  · intro r hr
    exact ((((px r).add (py r)).dt.Z.mono (by linarith)).sub
      (((px r).sub (py r)).mono (by linarith)))
  · intro t z n e
    have a : dt (j + k) = b := by rw [show j+k = I b by unfold k; abel, dt_I]
    have c : dt (i + k) = b + dt (i-j) := by rw [show i+k = I b + (i-j) by unfold k; abel,
      map_add, dt_I]
    rw [run_sub, run_Z, map_add, run_add, tx _ _ _ e, ty _ _ _ e, a, c, run_add,
      hb.1.base e.mem, hb.1.base e.mem, flat.base e.mem, ← add_assoc,
      one_mul, neg_one_mul, ← sub_eq_add_neg, sub_right_comm, sub_self, zero_sub]
    obtain ⟨r,l⟩ := layers e.mem
    exact ((px r).sub (py r) t z n l).neg

end Ribbon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wall
