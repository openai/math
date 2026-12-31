module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StabilityOfSingleAngleFormulas
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Fundamental

/-!
# The core pivot

We invert the linear core of the single-angle slot (see `SingleAngleGeometry`).
The file `Return` uses this to solve the nonlinear system and
to invert the linear pivot — both by conjugacy to the core
(after a rebase of the parent if necessary).

* `Audible`: rebasing.
* Single-angle character equations (`Station.fast` etc.).
* `Tone` module of purely oscillatory symbols: within it the retarded
  tangent solver works *exactly* (not merely on active apertures).
* Finally, the core pivot and its inverse (`body` and `back`).
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Set
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix
set_option maxHeartbeats 20000

/-!
## Rebasing the frozen residual

One may change the frame away from active apertures of the current slot.
Paper III, elimination by active single-angle apertures (RD). We also
use this to splice a final pivot (RM).
-/

section
variable {A : Type} [CommRing A] [Algebra ℚ A] (c : DifferentialLayer.Cell A)
private theorem frozen_res : c.frozen.fRes = c.fRes := rfl
private theorem frozen_lin : c.frozen.lin = c.lin := rfl
end

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

theorem World.OK.dt_line (hw : w.OK) (f : w.Sym) {p} (hp : p ∈ w.S) :
    HasDerivAt (fun t => f (w.here (t, p.2))) (A.dt f (w.here p)) p.1 := by
  simpa using! (f.hasDerivAt_dt (hw.here_mem.mpr hp)).comp p.1
    ((hasDerivAt_id' _).sub_const w.start)

theorem World.Meet.dt {D} (hw : w.OK) {f g} (h : w.Meet D f g) :
    w.Meet D (A.dt f) (A.dt g) := by
  intro p hp hd
  apply (hw.dt_line f hp).unique ((hw.dt_line g hp).congr_of_eventuallyEq ?_)
  exact Filter.eventually_of_mem (hw.open_U.mem_nhds hp.1)
    (fun _ ht => h _ ⟨ht, hp.2⟩ hd)

namespace Score

variable {s : Score w J} {i : Slot J} {f g : w.Sym}

local notation "P" => s.stack.pref i.succ
local notation "c" => s.cell i

/-- Agreement on active apertures, within the through-slot prefix. -/
def Audible (s : Score w J) (i : Slot J) (f g : w.Sym) : Prop :=
  (s.stack.pref i.succ f ∧ s.stack.pref i.succ g) ∧ w.Meet {x | s.Active i x} f g

theorem audible_refl (h : P f) : s.Audible i f f :=
  ⟨⟨h, h⟩, fun _ _ _ => rfl⟩

theorem quiet_gate {x} (hx : ¬ s.Active i x) {a} (ha : s.Here i a) :
    x ∈ s.gate i a := by
  by_contra hn
  exact hx ⟨a, ha, hn⟩

variable (hs : s.OK)
include hs

private theorem Audible.diff_shift (h : s.Audible i f g)
    {p} (hp : p ∈ w.S) {a} (ha : s.Here i a) :
    (f - g : w.Sym) (w.here (p.1, p.2.1, p.2.2 + a)) = (f - g : w.Sym) (w.here p) := by
  have h' : (p.1, p.2.1, p.2.2 + a) ∈ w.S := ⟨hp.1, hp.2.1, trivial⟩
  by_cases hx : p.2 ∈ s.gate i a
  · simp [h.1.1.2 p hp i a hx, h.1.2.2 p hp i a hx]
  have hy : (p.2.1, p.2.2 + a) ∉ s.gate i a :=
    fun e => hx (hs.cylinder hp.2.1 e (fun k hk => by simp [ha k hk.ne]))
  simp [h.2 p hp ⟨_, ha, hx⟩, h.2 _ h' ⟨_, ha, hy⟩]

/-- Key point: the difference is invariant under current-slot shifts.
Either the shift is gated, or both points are active. -/
theorem Audible.slow (h : s.Audible i f g) : (c).slow (f - g) := by
  rw [slow_iff]
  intro k hk
  rw [hs.world.indep_iff]
  rintro ⟨t, x, θ⟩ hp r
  simpa [ea] using h.diff_shift hs hp (a := r • Pi.single k 1) (fun j hj => by
    have : j ≠ k := by rintro rfl; contradiction
    simp [this])

theorem Audible.fast (h : s.Audible i f g) (j) : (c).b j f = (c).b j g := by
  rw [← sub_eq_zero, ← map_sub, ← h.slow hs]
  exact (hs.laws i).b_avg ..

local notation "R" => s.Audible i

/-- Agreement on active apertures persists through all frozen operators. -/
theorem OK.audible : (c).frozen.Rel (c).frozen (R) := by
  have a := hs.pref_inv (i := i) le_rfl
  have b j {f g} (h : R f g) : R ((c).b j f) ((c).b j g) := by
    rw [h.fast hs]
    exact audible_refl (a.b _ h.1.2)
  refine {
    d := b
    b := b
    prim := fun _ _ h => ⟨⟨a.prim h.1.1, a.prim h.1.2⟩, h.2.prim hs.world⟩
    dt := fun _ _ h => ⟨⟨a.dt h.1.1, a.dt h.1.2⟩, h.2.dt hs.world⟩
    init := fun _ _ h => ⟨⟨a.init h.1.1, a.init h.1.2⟩, h.2.start hs.world⟩
    zero := audible_refl a.zero
    one := audible_refl a.one
    add := fun _ _ _ _ h k => ⟨⟨a.add h.1.1 k.1.1, a.add h.1.2 k.1.2⟩,
      fun _ hp hx => congrArg₂ (· + ·) (h.2 _ hp hx) (k.2 _ hp hx)⟩
    neg := fun _ _ h => ⟨⟨a.neg h.1.1, a.neg h.1.2⟩, fun _ hp hx => congrArg Neg.neg (h.2 _ hp hx)⟩
    mul := fun _ _ _ _ h k => ⟨⟨a.mul h.1.1 k.1.1, a.mul h.1.2 k.1.2⟩,
      fun _ hp hx => congrArg₂ (· * ·) (h.2 _ hp hx) (k.2 _ hp hx)⟩
    rat := fun _ _ _ h => ⟨⟨a.rat _ h.1.1, a.rat _ h.1.2⟩, fun _ hp hx => by
      rw [A.rat_smul_apply, A.rat_smul_apply, h.2 _ hp hx]⟩
    closed := ?_
    avg := ?_ }
  · apply (a.closed.prod a.closed).inter
    change IsClosed {z : w.Sym × w.Sym | w.Meet _ z.1 z.2}
    simp only [World.Meet, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq ((A.continuous_apply _).comp continuous_fst)
        ((A.continuous_apply _).comp continuous_snd)
  · intro f g h
    refine ⟨⟨a.avg h.1.1, a.avg h.1.2⟩, ?_⟩
    intro p hp hx
    rw [← sub_eq_zero, ← A.sub_apply, ← map_sub]
    change (c).avg (f - g) (w.here p) = _
    rw [h.slow hs, A.sub_apply, h.2 _ hp hx, sub_self]

theorem Audible.eq_of_avg (h : R f g) (he : (c).avg f = (c).avg g) : f = g := by
  rw [← sub_eq_zero, ← h.slow hs, map_sub, he, sub_self]

/-- The pack sets the mean. Thus, to identify (the pack in) two evaluations of the
frozen residual or its linearization, we only need agreement on active apertures. -/
theorem OK.audible_pack {a v v' d x}
    (h : DifferentialLayer.SRel (R) ((c).frozen.pack a v d x) ((c).frozen.pack a v' d x)) :
    (c).frozen.pack a v d x = (c).frozen.pack a v' d x := by
  refine Prod.ext (funext fun j => (h.1 j).eq_of_avg hs ?_) rfl
  simp only [Cell.pack, Pi.add_apply, map_add, Function.comp_apply]
  have e (x) : (c).avg ((c).frozen.osc x) = 0 := (hs.laws i).avg_osc _
  simp only [e]

variable {F G : DifferentialLayer.Defo w.Sym} {S : DifferentialLayer.Mat3 w.Sym}
  {m v : DifferentialLayer.Vec w.Sym} {x : DifferentialLayer.State w.Sym}

theorem OK.audible_res (e : DifferentialLayer.DRel (R) F G)
    (hS : DifferentialLayer.MPred (P) S) (hm : DifferentialLayer.VPred (P) m)
    (hx : DifferentialLayer.SPred (P) x) :
    (c).fRes F S m x = (c).fRes G S m x := by
  apply hs.audible_pack
  change DifferentialLayer.SRel (R) ((c).fRes F S m x) ((c).fRes G S m x)
  rw [← frozen_res]
  exact hs.audible.fRes e
    (fun a b => audible_refl (hS a b)) (fun a => audible_refl (hm a))
    ⟨fun a => audible_refl (hx.1 a), audible_refl hx.2⟩

theorem OK.audible_lin (e : DifferentialLayer.DRel (R) F G) (hv : DifferentialLayer.VPred (P) v)
    (hS : DifferentialLayer.MPred (P) S) (hm : DifferentialLayer.VPred (P) m)
      (hx : DifferentialLayer.SPred (P) x) :
    (c).lin F v 0 S m x = (c).lin G v 0 S m x := by
  apply hs.audible_pack
  change DifferentialLayer.SRel (R) ((c).lin F v 0 S m x) ((c).lin G v 0 S m x)
  rw [← frozen_lin]
  exact hs.audible.lin e (fun a => audible_refl (hv a)) hs.audible.zeroD
    (fun a b => audible_refl (hS a b)) (fun a => audible_refl (hm a))
    ⟨fun a => audible_refl (hx.1 a), audible_refl hx.2⟩

omit hs in
theorem audible_frame
    (hf : DifferentialLayer.DPred (s.stack.pref i.castSucc) F)
    (hg : DifferentialLayer.DPred (s.stack.pref i.castSucc) G)
    (ha : ∀ {x}, x.1 ∈ w.W → s.Active i x → ∀ t ∈ w.U,
      w.pathM x F.1 t = w.pathM x G.1 t ∧ w.pathM x F.2 t = w.pathM x G.2 t) :
    DifferentialLayer.DRel (R) F G :=
  have lt := (Fin.castSucc_lt_succ (i := i)).le
  ⟨fun j k => ⟨⟨pref_mono (hf.1 j k) lt, pref_mono (hg.1 j k) lt⟩,
      fun _ hp hx => congrArg (· j k) (ha hp.2.1 hx _ hp.1).1⟩,
   fun j k => ⟨⟨pref_mono (hf.2 j k) lt, pref_mono (hg.2 j k) lt⟩,
      fun _ hp hx => congrArg (· j k) (ha hp.2.1 hx _ hp.1).2⟩⟩

end Score

namespace SingleAngleGeometry
open Matrix
variable {u : SingleAngleGeometry w} {s : Score w J} {i : Slot J}
local notation "pre" => s.stack.pref i.castSucc
local notation "post" => s.stack.pref i.succ
local notation "c" => s.cell i

/-!
## Single-angle character equations

The gated symbol alphabet at this slot has only one angle
on active apertures, none off. This gives exact identities of
symbol operators (including `fast`), with no need to choose a
global angular chart.
-/

namespace Station
variable (h : u.Station s i)
include h

variable {p : Pt I} {j : I} {f : w.Sym}

private theorem dark (hf : post f) (hp : p ∈ w.S) {a : I → 𝓡}
    (hg : ∀ z : 𝓡, p.2 ∈ s.gate i (z • a)) :
    dirDerivWithin univ (0, 0, a) (fun q => f (w.here q)) p = 0 := by
  let v : Pt I := (0, 0, a)
  have d := hasDerivAt_dirDerivWithin_line
    ((h.ok.world.reg f).regAt (h.ok.world.open_S.mem_nhds hp)).diff v
  apply d.unique ((hasDerivAt_const _ (f (w.here p))).congr_of_eventuallyEq ?_)
  filter_upwards with z
  rcases p with ⟨t, x, θ⟩
  simpa [v] using hf.2 _ hp i _ (hg z)

private theorem dark_rest (hf : post f) (hp : p ∈ w.S)
    (hq : ¬s.Active i p.2) (hj : s.slot j = i) :
    w.daAngle j f (w.here p) = 0 := by
  rw [h.ok.world.daAngle j f hp]
  exact h.dark hf hp fun z => Score.quiet_gate hq fun k hk => by
    have n : k ≠ j := by rintro rfl; contradiction
    simp [n]

/-- On each active aperture the current angle gradient is proportional to
the character: differentiate along any shift annihilated by the character. -/
private theorem tone (hf : post f) (hp : p ∈ w.S)
    (ha : s.Active i p.2) :
    ∃ q : I → 𝓡, (∑ j ∈ s.angles i, q j • A.vec (w.here p) (s.wave j)) = A.vec (w.here p) u.k ∧
      ∀ j, s.slot j = i → w.daAngle j f (w.here p) = q j * (u.d f) (w.here p) := by
  obtain ⟨q, hq, ker, eq⟩ := (h.here hp.2.1 ha).character
  refine ⟨q, eq _ hp.1, fun j hj => ?_⟩
  rw [SingleAngleGeometry.d, h.ok.world.daAngle _ _ hp, h.ok.world.daAngle _ _ hp,
    dirDerivWithin, dirDerivWithin, ← sub_eq_zero, ← smul_eq_mul, ← map_smul, ← map_sub]
  simp only [ea, Prod.smul_mk, Prod.mk_sub_mk, smul_zero, sub_self]
  apply h.dark hf hp
  intro z
  apply ker
  · intro k hk
    have nj : k ≠ j := by rintro rfl; contradiction
    have nt : k ≠ u.tick := by rintro rfl; exact hk h.tick
    simp [nj, nt]
  · simp [dotProduct_smul, dotProduct_sub, hq]

theorem fast (hf : post f) (l) :
    (c).b l f = u.k l * u.d f := by
  apply h.ok.world.ext
  intro p hp
  change s.fast i l f (w.here p) = _
  rw [Score.fast_apply, A.sum_apply, A.mul_apply]
  by_cases a : s.Active i p.2
  · obtain ⟨q, e, d⟩ := h.tone hf hp a
    have sum : u.k l (w.here p) =
        ∑ j ∈ s.angles i, q j * s.wave j l (w.here p) := by
      simpa using! congrFun e.symm l
    rw [sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by
      rw [A.mul_apply, d j (s.mem_angles.mp hj), ← mul_assoc, mul_comm _ (q j)]
  · rw [SingleAngleGeometry.d, h.dark_rest hf hp a h.tick, mul_zero]
    exact Finset.sum_eq_zero fun j hj => by
      rw [A.mul_apply, h.dark_rest hf hp a (s.mem_angles.mp hj), mul_zero]

theorem slow (hf : post f) (hd : u.d f = 0) : (c).slow f := by
  rw [Score.slow_iff]
  intro j hj
  have z : w.daAngle j f = 0 := by
    apply h.ok.world.ext
    intro p hp
    rw [A.zero_apply]
    by_cases a : s.Active i p.2
    · obtain ⟨q, _, d⟩ := h.tone hf hp a
      rw [d _ hj, hd, A.zero_apply, mul_zero]
    · exact h.dark_rest hf hp a hj
  apply Eq.symm
  rw [← sub_eq_zero, ← A.osc_eq, ← h.ok.world.anti_da, z, map_zero]

theorem avg (hf : post f) : u.avg f = (c).avg f := by
  have a : post (A.avg u.tick f) := h.ok.pref_avg hf (by rw [h.tick])
  have q := h.slow a (daAngle_indep (A.indep_avg ..))
  rw [SingleAngleGeometry.avg, ← q, ← Score.commute_avg (fun j _ => A.avg_comm u.tick j) f]
  exact Score.indep_avg h.tick f

theorem avgV {v} (hv : DifferentialLayer.VPred post v) : u.avg ∘ v = (c).avg ∘ v :=
  funext fun j => h.avg (hv j)

theorem d_anti (hf : post f) : u.d (u.anti f) = (c).osc f := by
  rw [SingleAngleGeometry.d, SingleAngleGeometry.anti, h.ok.world.da_anti, A.osc_eq, Cell.osc, ← h.avg hf]
  rfl

theorem avg_anti (f) : (c).avg (u.anti f) = 0 :=
  Score.slot_anti_zero h.tick f

theorem avg_d (f) : (c).avg (u.d f) = 0 := by
  rw [SingleAngleGeometry.d, ← (Curved.daAngle _).avgSlot]
  exact daAngle_indep (Score.indep_avg h.tick f)

theorem grad (hf : post f) : DifferentialLayer.grad (c).b f = u.d f • u.k :=
  funext fun j => (h.fast hf j).trans (mul_comm ..)

theorem jacobian {a} (ha : DifferentialLayer.VPred post a) :
    DifferentialLayer.jacobian (c).b a = vecMulVec (u.d ∘ a) u.k :=
  Matrix.ext fun j l => (h.fast (ha j) l).trans (mul_comm ..)

end Station

/-!
## The purely oscillatory module

Purely oscillatory quantities, through all gates including this
slot, are a module over earlier coefficients. Effective duality
of k, r holds exactly on this module.
-/

section
/-- Through this slot, no mean. -/
def Tone (s : Score w J) (i : Slot J) (x : w.Sym) : Prop :=
  s.stack.pref i.succ x ∧ (s.cell i).avg x = 0

def Tones (s : Score w J) (i : Slot J) (a : DifferentialLayer.Vec w.Sym) : Prop :=
  DifferentialLayer.VPred (Tone s i) a

variable {x y : w.Sym} {a b : DifferentialLayer.Vec w.Sym}

namespace Tone

theorem zero : Tone s i 0 := ⟨s.pref_const _ 0, map_zero _⟩

theorem add (hx : Tone s i x) (hy : Tone s i y) : Tone s i (x + y) :=
  ⟨Score.pref_add hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩

theorem neg (hx : Tone s i x) : Tone s i (-x) :=
  ⟨Score.pref_neg hx.1, by rw [map_neg, hx.2, neg_zero]⟩

theorem sub (hx : Tone s i x) (hy : Tone s i y) : Tone s i (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem mul (hx : Tone s i x) (hy : pre y) : Tone s i (x * y) :=
  have k := Score.pref_step.mp hy
  ⟨Score.pref_mul hx.1 k.1, by rw [mul_comm, Score.avg_mul k.2, hx.2, mul_zero]⟩

theorem sum {α : Type} {t : Finset α} {f : α → w.Sym}
    (hf : ∀ j ∈ t, Tone s i (f j)) : Tone s i (∑ j ∈ t, f j) :=
  ⟨Score.pref_sum (fun j hj => (hf j hj).1), by
    rw [map_sum]; exact Finset.sum_eq_zero (fun j hj => (hf j hj).2)⟩

theorem scale (hx : Tone s i x) (ha : DifferentialLayer.VPred pre a) : Tones s i (x • a) :=
  fun j => hx.mul (ha j)

theorem osc_self (hx : Tone s i x) : (c).osc x = x := by
  rw [Cell.osc, hx.2, sub_zero]

end Tone

namespace Tones

theorem zero : Tones s i 0 := fun _ => Tone.zero

theorem add (ha : Tones s i a) (hb : Tones s i b) : Tones s i (a + b) :=
  fun j => (ha j).add (hb j)

theorem neg (ha : Tones s i a) : Tones s i (-a) :=
  fun j => (ha j).neg

theorem sub (ha : Tones s i a) (hb : Tones s i b) : Tones s i (a - b) :=
  fun j => (ha j).sub (hb j)

theorem dot (ha : Tones s i a) (hb : DifferentialLayer.VPred pre b) : Tone s i (b ⬝ᵥ a) := by
  rw [dotProduct_comm]
  exact Tone.sum fun j _ => (ha j).mul (hb j)

theorem mv (ha : Tones s i a) {M} (hM : DifferentialLayer.MPred pre M) : Tones s i (M *ᵥ a) :=
  fun j => ha.dot (hM j)

theorem pref (ha : Tones s i a) : DifferentialLayer.VPred post a := fun j => (ha j).1

theorem mean (ha : Tones s i a) : (c).avg ∘ a = 0 :=
  funext fun j => (ha j).2

end Tones

theorem Launch.tones (ha : Launch s i a) : Tones s i a :=
  fun j => ⟨(ha.loc j).1, congrFun ha.mean j⟩

namespace Station
variable (h : u.Station s i)
include h

theorem prim (hx : Tone s i x) : Tone s i (A.prim x) :=
  ⟨h.ok.pref_prim hx.1,
    ((h.ok.laws i).prim_avg x).symm.trans (by rw [hx.2, map_zero])⟩

theorem primV (ha : Tones s i a) : Tones s i (A.prim ∘ a) := fun j => h.prim (ha j)

theorem dtone (hx : post x) : Tone s i (u.d x) :=
  ⟨h.pref.d hx, h.avg_d _⟩

theorem anti_tone (hx : post x) : Tone s i (u.anti x) :=
  ⟨h.pref.anti hx, h.avg_anti _⟩

theorem osc (hx : post x) : Tone s i ((c).osc x) :=
  ⟨h.inv.sub hx (h.inv.avg hx), (h.ok.laws i).avg_osc x⟩

theorem lift_tones (hx : post x) : Tones s i (u.lift x) :=
  (h.anti_tone hx).scale h.r

theorem linear_tones (ha : Tones s i a) : Tones s i (u.linear a) :=
  (ha.mv h.GU).add ((h.primV ha).mv h.BU)

theorem tangent_tones (ha : Tones s i a) : Tones s i (u.tangent a) :=
  let b := ha.mv h.L
  b.sub (((h.primV (b.mv h.V)).mv h.U).mv h.drift)

variable {q : Venue I} {t : 𝓡}

theorem blank (hx : Tone s i x) (hq : q.1 ∈ w.W)
    (hd : ¬s.Active i q) (ht : t ∈ w.U) :
    x (w.here (t, q)) = 0 := by
  rw [← hx.osc_self, ← h.d_anti hx.1]
  exact h.dark_rest (h.pref.anti hx.1) ⟨ht, hq, trivial⟩ hd h.tick

theorem blankV (ha : Tones s i a) (hq : q.1 ∈ w.W)
    (hd : ¬s.Active i q) (ht : t ∈ w.U) :
    w.pathV q a t = 0 :=
  funext fun j => h.blank (ha j) hq hd ht

theorem ext (hx : Tone s i x) (hy : Tone s i y)
    (he : ∀ q, q.1 ∈ w.W → s.Active i q → ∀ t ∈ w.U,
      x (w.here (t, q)) = y (w.here (t, q))) : x = y := by
  have a : s.Audible i x y :=
    ⟨⟨hx.1, hy.1⟩, fun _ hp ha => he _ hp.2.1 ha _ hp.1⟩
  exact a.eq_of_avg h.ok (hx.2.trans hy.2.symm)

theorem extV (ha : Tones s i a) (hb : Tones s i b)
    (he : ∀ q, q.1 ∈ w.W → s.Active i q → EqOn (w.pathV q a) (w.pathV q b) w.U) : a = b :=
  funext fun j => h.ext (ha j) (hb j) fun q hq hc _ ht => congrFun (he q hq hc ht) j

/-- Duality effective even on the closed gates (on tones). -/
theorem k_dot (hx : Tone s i x) : u.k ⬝ᵥ (x • u.r) = x := by
  apply h.ext ((hx.scale h.r).dot h.k) hx
  intro q hq hc t ht
  have e : A.vec (w.here (t, q)) u.k ⬝ᵥ A.vec (w.here (t, q)) u.r = 1 :=
    (h.here hq hc).dual t ht
  rw [A.dotProduct_apply, A.vec_smul, dotProduct_smul, e, smul_eq_mul, mul_one]

theorem r_dot (hx : Tone s i x) : u.r ⬝ᵥ (x • u.k) = x := by
  rw [dotProduct_smul, dotProduct_comm, ← dotProduct_smul, h.k_dot hx]

/-! ### The retarded solver on tones -/

private theorem defect (hq : q.1 ∈ w.W) (ht : t ∈ w.U) :
    w.pathV q (u.linear b - a) t =
      ((u.stroke a q).G t *ᵥ w.pathV q b t +
      (u.stroke a q).B (w.pathM q u.F.2) t *ᵥ intervalIntegral w.start t (w.pathV q b)) -
        w.pathV q a t := by
  rw [← B_eq, ← h.ok.world.path_prim hq ht b]
  simp [SingleAngleGeometry.linear, World.pathV, World.pathM, DifferentialLayer.gram, Stroke.G, stroke]

/-- Recognition: tangent equation with a scalar pressure. -/
theorem recover (ha : Tones s i a) (hb : Tones s i b)
    (hk : u.k ⬝ᵥ b = 0) (he : u.linear b - a = x • u.k) :
    b = u.tangent a := by
  apply h.extV hb (h.tangent_tones ha)
  intro q hq hc
  refine (h.solver hq hc a).uniq ⟨h.ok.world.pathV hq b, ?_, ?_⟩ (h.tangent_eval hq hc a a)
  · intro t ht
    change w.pathV q u.k w.start ⬝ᵥ _ = 0
    rw [← h.k_const hq ht, World.pathV, World.pathV, ← A.dotProduct_apply, hk, A.zero_apply]
  · intro t ht z hz
    rw [← sub_eq_zero, ← dotProduct_sub, ← h.defect hq ht, he, World.pathV, A.vec_smul]
    change z ⬝ᵥ (_ • w.pathV q u.k t) = 0
    change w.pathV q u.k w.start ⬝ᵥ _ = 0 at hz
    rw [h.k_const hq ht, dotProduct_smul, dotProduct_comm, hz, smul_zero]

theorem tangent_perp (ha : Tones s i a) :
    u.k ⬝ᵥ u.tangent a = 0 := by
  apply h.ext ((h.tangent_tones ha).dot h.k) Tone.zero
  intro q hq hc t ht
  have e : A.vec (w.here (t, q)) u.k = (u.stroke a q).k := h.k_const hq ht
  rw [A.dotProduct_apply, e, A.zero_apply]
  exact (h.tangent_eval hq hc a a).tan t ht

omit h in
private theorem normal_eq {k r x : AsymptoticVector3} (e : k ⬝ᵥ r = 1)
    (hex : ∀ z, k ⬝ᵥ z = 0 → z ⬝ᵥ x = 0) :
    x = (r ⬝ᵥ x) • k := by
  apply Stroke.dot_ext
  intro z
  have eq := hex (z - (k ⬝ᵥ z) • r) (by simp [dotProduct_sub, dotProduct_smul, e])
  rw [sub_dotProduct, smul_dotProduct, sub_eq_zero] at eq
  rw [eq, dotProduct_smul, dotProduct_comm k, smul_eq_mul, mul_comm, smul_eq_mul]

theorem tangent_normal (ha : Tones s i a) :
    u.linear (u.tangent a) - a =
      (u.r ⬝ᵥ (u.linear (u.tangent a) - a)) • u.k := by
  have hb := (h.linear_tones (h.tangent_tones ha)).sub ha
  apply h.extV hb ((hb.dot h.r).scale h.k)
  intro q hq hc t ht
  have e : A.vec (w.here (t, q)) u.k = (u.stroke a q).k := h.k_const hq ht
  unfold World.pathV
  rw [A.vec_smul, A.dotProduct_apply]
  apply normal_eq ((h.here hq hc).dual t ht)
  intro z hz
  change z ⬝ᵥ w.pathV q _ t = 0
  rw [h.defect hq ht, dotProduct_sub]
  exact sub_eq_zero.mpr ((h.tangent_eval hq hc a a).test _ ht z (by rw [← e]; exact hz))

end Station

end

/-!
## The core pivot

Impose incompressibility by the scalar pressure; include means in the
equation. On the symbols through this slot, even if there are places
with no active aperture, this gives an *invertible* operator.
-/

/-- Core operator: linear covector equation, coupled to pressure and incompressibility. -/
def body (u : SingleAngleGeometry w) (z : DifferentialLayer.State w.Sym) : DifferentialLayer.State w.Sym :=
  ((u.avg ∘ z.1) + (u.linear (u.wave z) - u.d z.2 • u.k),
   u.avg z.2 + u.d (u.k ⬝ᵥ u.wave z))

def ripple (u : SingleAngleGeometry w) (r : DifferentialLayer.State w.Sym) : w.Sym :=
  u.r ⬝ᵥ (u.linear (u.response r) - u.wave r)

/-- Inverse. Velocity response by lifting incompressibility and solving tangent
momentum; now read off the pressure derivative (`ripple`) and integrate. -/
def back (u : SingleAngleGeometry w) (r : DifferentialLayer.State w.Sym) : DifferentialLayer.State w.Sym :=
  ((u.avg ∘ r.1) + u.response r, u.avg r.2 + u.anti (u.ripple r))

theorem body_add (u : SingleAngleGeometry w) (x y) :
    u.body (x + y) = u.body x + u.body y := by
  dsimp only [body, Prod.fst_add, Prod.snd_add]
  rw [wave_add, linear_add, map_add, map_add, add_smul, dotProduct_add, map_add,
    map_comp_add, add_sub_add_comm, add_add_add_comm]
  exact Prod.ext rfl (add_add_add_comm ..)

theorem body_sub (u : SingleAngleGeometry w) (x y) :
    u.body (x - y) = u.body x - u.body y :=
  eq_sub_iff_add_eq.mpr (by rw [← body_add, sub_add_cancel])

namespace Station
variable (h : u.Station s i)
include h
variable {x : w.Sym} {a : DifferentialLayer.Vec w.Sym} {z : DifferentialLayer.State w.Sym}

theorem pure (hx : Tone s i x) : u.avg x = 0 :=
  (h.avg hx.1).trans hx.2

theorem pureV (ha : Tones s i a) : u.avg ∘ a = 0 :=
  (h.avgV ha.pref).trans ha.mean

theorem d_ext (hx : Tone s i x) (dx : u.d x = 0) : x = 0 := by
  rw [← h.slow hx.1 dx, hx.2]

theorem avg_pref (hx : post x) : post (u.avg x) := by
  rw [h.avg hx]; exact h.inv.avg hx

theorem avgV_pref (ha : DifferentialLayer.VPred post a) : DifferentialLayer.VPred post (u.avg ∘ a) :=
  fun j => h.avg_pref (ha j)

private theorem extract (b) (hx : Tone s i x) : u.avg (u.avg b + x) = u.avg b := by
  rw [map_add, h.pure hx, add_zero]
  exact A.indep_avg _ _

private theorem extractV (b) (ha : Tones s i a) : u.avg ∘ ((u.avg ∘ b) + a) = u.avg ∘ b :=
  funext fun j => h.extract _ (ha j)

omit h in
theorem d_avg (x : w.Sym) : u.d (u.avg x) = 0 :=
  daAngle_indep (A.indep_avg ..)

theorem wave (hz : DifferentialLayer.SPred post z) : Tones s i (u.wave z) := by
  rw [SingleAngleGeometry.wave, h.avgV hz.1]; exact fun j => h.osc (hz.1 j)

theorem momentum (hz : DifferentialLayer.SPred post z) :
    Tones s i (u.linear (u.wave z) - u.d z.2 • u.k) :=
  (h.linear_tones (h.wave hz)).sub ((h.dtone hz.2).scale h.k)

theorem mass (hz : DifferentialLayer.SPred post z) :
    Tone s i (u.d (u.k ⬝ᵥ u.wave z)) :=
  h.dtone ((h.wave hz).dot h.k).1

theorem body_pref (hz : DifferentialLayer.SPred post z) : DifferentialLayer.SPred post (u.body z) :=
  ⟨h.inv.addV (h.avgV_pref hz.1) (h.momentum hz).pref,
   h.inv.add (h.avg_pref hz.2) (h.mass hz).1⟩

theorem body_kernel (hz : DifferentialLayer.SPred post z) (e : u.body z = 0) : z = 0 := by
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  dsimp only [SingleAngleGeometry.body, Prod.fst_zero, Prod.snd_zero] at e1 e2
  -- Both means vanish.
  have a := congrArg (fun y => u.avg ∘ y) e1
  have b := congrArg u.avg e2
  simp only [h.extractV _ (h.momentum hz), map_comp_zero] at a
  rw [h.extract _ (h.mass hz), map_zero] at b
  rw [a, zero_add, sub_eq_zero] at e1
  rw [b, zero_add] at e2
  -- Velocity tangent; tangent solve on zero.
  have tan := h.d_ext ((h.wave hz).dot h.k) e2
  have t := h.recover Tones.zero (h.wave hz) tan
    (by rw [sub_zero]; exact e1)
  rw [tangent_zero] at t
  rw [t, linear_zero] at e1
  rw [SingleAngleGeometry.wave, a, sub_zero] at t
  refine Prod.ext t (h.d_ext ⟨hz.2, (h.avg hz.2).symm.trans b⟩ ?_)
  rw [← h.r_dot (h.dtone hz.2), ← e1, dotProduct_zero]

/-- After the lift, the right hand side fed to the tangent solver consists of tones. -/
theorem free (hz : DifferentialLayer.SPred post z) :
    Tones s i (u.wave z - u.linear (u.lift z.2)) :=
  (h.wave hz).sub (h.linear_tones (h.lift_tones hz.2))

theorem response (hz : DifferentialLayer.SPred post z) : Tones s i (u.response z) :=
  (h.lift_tones hz.2).add (h.tangent_tones (h.free hz))

theorem ripple (hz : DifferentialLayer.SPred post z) : Tone s i (u.ripple z) :=
  ((h.linear_tones (h.response hz)).sub (h.wave hz)).dot h.r

theorem back_pref (hz : DifferentialLayer.SPred post z) : DifferentialLayer.SPred post (u.back z) :=
  ⟨h.inv.addV (h.avgV_pref hz.1) (h.response hz).pref,
   h.inv.add (h.avg_pref hz.2) (h.pref.anti (h.ripple hz).1)⟩

theorem body_response (hz : DifferentialLayer.SPred post z) :
    u.linear (u.response z) - u.wave z = u.ripple z • u.k := by
  simp only [SingleAngleGeometry.ripple, SingleAngleGeometry.response, linear_add, add_comm (u.linear (u.lift z.2))]
  rw [← sub_sub_eq_add_sub]
  exact h.tangent_normal (h.free hz)

theorem normal_response (hz : DifferentialLayer.SPred post z) :
    u.k ⬝ᵥ u.response z = u.anti z.2 := by
  rw [SingleAngleGeometry.response, dotProduct_add, h.tangent_perp (h.free hz), add_zero]
  exact h.k_dot (h.anti_tone hz.2)

theorem body_back (hz : DifferentialLayer.SPred post z) : u.body (u.back z) = z := by
  have hr := h.ripple hz
  have a : u.avg ∘ (u.back z).1 = u.avg ∘ z.1 := h.extractV _ (h.response hz)
  have b : u.wave (u.back z) = u.response z := by
    rw [SingleAngleGeometry.wave, a]; exact add_sub_cancel_left ..
  rw [SingleAngleGeometry.body, a, b, h.normal_response hz]
  dsimp only [SingleAngleGeometry.back]
  rw [map_add, d_avg, h.d_anti hr.1, zero_add, hr.osc_self,
    ← h.body_response hz, sub_sub_cancel, SingleAngleGeometry.wave, add_sub_cancel,
    h.extract _ (h.anti_tone hr.1),
    h.d_anti hz.2, h.avg hz.2, Cell.osc, add_sub_cancel]

theorem back_body (hz : DifferentialLayer.SPred post z) : u.back (u.body z) = z := by
  have hz' := h.body_pref hz
  apply sub_eq_zero.mp
  apply h.body_kernel (h.inv.subS (h.back_pref hz') hz)
  rw [body_sub, h.body_back hz', sub_self]

/-- Specialized source: wave momentum. The determinant lift
and the mean vanish; velocity is tangent solve. -/
theorem back_tangent (ha : Tones s i a) : (u.back (a, 0)).1 = u.tangent a := by
  simp [SingleAngleGeometry.back, SingleAngleGeometry.response, SingleAngleGeometry.lift, SingleAngleGeometry.wave, h.pureV ha, linear_zero]

theorem tangent_shift (hx : Tone s i x) :
    u.tangent (a + x • u.k) = u.tangent a := by
  have z := h.recover (hx.scale h.k) Tones.zero (dotProduct_zero _)
    (x := -x) (by rw [linear_zero, zero_sub, neg_smul])
  rw [tangent_add, ← z, add_zero]

end Station
end SingleAngleGeometry
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
