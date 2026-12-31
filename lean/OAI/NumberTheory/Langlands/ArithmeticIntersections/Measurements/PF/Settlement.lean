module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Render
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Specialize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Settlement operations

Relabel, multiply, translate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith
open scoped Ac NNReal PrimeCentral
variable {B : Base} {N L M : Type}
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {X : Roster B N} {r : Account}

/-- A few elementary facts we factor out here for convenience. -/
class Desk (B : Base) : Prop where
  injective : Function.Injective B.prime
  weight (p) : (B.prime p).weight = 1
  zero : (0 : B.R.Twist).deg = 0
  add (a b : B.R.Twist) : (a + b).deg = a.deg + b.deg

namespace Settlement

variable (d : Settlement X r L)

def pull (g : M → L) : Settlement X r M :=
  { d with
    f := fun m => d.f (g m)
    legal := d.legal.pull g
    measured := fun p hp => (d.measured p hp).pull g
    budget := fun m => d.budget (g m) }

set_option backward.isDefEq.respectTransparency.types false in
def push [Finite L] (g : L → M) : Settlement X r M :=
  { d with
    f := fun m i => gather g (fun l => d.f l i) m
    legal := d.legal.push g
    measured := fun p hp => by
      convert (d.measured p hp).push g using 1
      funext m i
      exact atPlace_gather (post B p) g (fun l => d.f l i) m
    budget := fun m i => budget_finsum
      (f := fun l : {l // g l = m} => d.f l.val i) (fun l => d.budget _ _) }

abbrev localMotion (p : Nat.Primes) : Moving (B.prime p).L N L :=
  ⟨d.A,d.C,d.S,d.I,d.F,d.a,fun l i => atPlace (post B p) (d.f l i)⟩

abbrev motion : Moving (arena B) N L :=
  ⟨d.A,d.C,d.S,d.I,d.F,d.a,d.f⟩

abbrev painted : Moving (arena B) N L :=
  ⟨d.A.paint r.tint,d.C.paint r.tint,d.S,d.I,d.F,d.a,d.f⟩

theorem voucher_eq [Finite L] : d.voucher = d.painted.eval X.generic d.z :=
  X.generic.ofTrial_eq _

section
variable [Finite L] [Finite M] (S : Station X) {p : Nat.Primes}

theorem voucher_pull (g : M → L) : (d.pull g).voucher = d.voucher.pull g :=
  X.generic.ofTrial_pull g (d.play.paint r.tint)

theorem voucher_push (g : L → M) : (d.push g).voucher = d.voucher.push g :=
  X.generic.ofTrial_push g (d.play.paint r.tint)

theorem payment_pull (g : M → L) (hp : p ∈ r.E) (i) :
    (d.pull g).payment S p i = (d.payment S p i).pull g :=
  ((X.localD p i).pull_token ((d.localMotion p).legal (d.measured p hp)) g).symm

theorem payment_push (g : L → M) (hp : p ∈ r.E) (i) :
    (d.push g).payment S p i = (d.payment S p i).push g := by
  refine Eq.trans ?_
    ((X.localD p i).push_token ((d.localMotion p).legal (d.measured p hp)) g).symm
  apply congrArg ((X.localD p i).token _ _ _ _)
  exact funext fun l => funext fun j => atPlace_gather (post B p) g (fun l => d.f l j) l

end

section Mul

variable (e : Settlement X r L)


attribute [local simp] Prod.fst_sum Prod.snd_sum

set_option backward.isDefEq.respectTransparency.types false in
private lemma mul_layout :
    r.rate • (d.motion.joint e.motion d.z e.z).layout =
      ∑ p ∈ r.E, (d.motion.joint e.motion (d.x p) (e.x p)).layout := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    cases i with
    | inl i => simpa [Moving.joint, Config.layout, Config.tin] using
        congrArg (fun z => z.1 i) d.layout
    | inr i => simpa [Moving.joint, Config.layout, Config.tin] using
        congrArg (fun z => z.1 i) e.layout
  · funext i
    cases i with
    | inl i => simpa [Moving.joint, Config.layout, Config.tout] using
        congrArg (fun z => z.2.1 i) d.layout
    | inr i => simpa [Moving.joint, Config.layout, Config.tout] using
        congrArg (fun z => z.2.1 i) e.layout
  · funext i
    cases i with
    | inl i => simpa [Moving.joint, Config.layout, Config.coord] using
        congrArg (fun z => z.2.2 i) d.layout
    | inr i => simpa [Moving.joint, Config.layout, Config.coord] using
        congrArg (fun z => z.2.2 i) e.layout

private lemma mul_symmetric :
    (d.motion.pair e.motion).F.Symmetric (fun i => d.D i.1 + e.D i.2) := by
  apply Tensor.Format.Symmetric.add
  · apply d.symmetric.comp
    intro x
    refine ⟨Sum.inl x, fun i j h => ?_⟩
    exact h.1 x rfl
  · apply e.symmetric.comp
    intro x
    refine ⟨Sum.inr x, fun i j h => ?_⟩
    exact h.2 x rfl

variable [Desk B]

set_option backward.isDefEq.respectTransparency.types false in
@[no_expose]
def mul : Settlement X r L where
  A := d.A ⊗ₚ e.A
  C := d.C ⊗ₚ e.C
  I := d.I × e.I
  S := d.S ⊕ e.S
  F := (d.motion.pair e.motion).F
  a := (d.motion.pair e.motion).a
  f := (d.motion.pair e.motion).f
  z := d.motion.joint e.motion d.z e.z
  x p := d.motion.joint e.motion (d.x p) (e.x p)
  D i := d.D i.1 + e.D i.2
  b i p := d.b i.1 p + e.b i.2 p
  legal := d.motion.joint_valid e.motion d.legal e.legal
  measured p hp := by
    convert! (d.localMotion p).joint_valid (e.localMotion p)
      (d.measured p hp) (e.measured p hp) using 1
    funext l i
    exact atPlace_tensor (post B p) (d.f l i.1) (e.f l i.2)
  layout := d.mul_layout e
  symmetric := d.mul_symmetric e
  budget l i := (d.budget l i.1).tensor (e.budget l i.2)
  bounded i := by
    obtain ⟨a,ha,h⟩ := d.bounded i.1
    obtain ⟨b,hb,k⟩ := e.bounded i.2
    exact ⟨a + b, add_nonneg ha hb, add_le_add h k⟩
  split i p hp := (d.split i.1 p hp).add (e.split i.2 p hp)
  fees i := by
    simp only [Config.score, Moving.joint, Desk.add, Finset.sum_add_distrib]
    rw [add_sub_add_comm, mul_add, mul_add, add_add_add_comm]
    exact add_le_add (d.fees i.1) (e.fees i.2)

theorem voucher_mul [Finite L] : (d.mul e).voucher = d.voucher * e.voucher := by
  rw [voucher_eq, voucher_eq, voucher_eq]
  exact d.painted.pair_eval X.generic e.painted (d.legal.paint r.tint) (e.legal.paint r.tint)

theorem payment_mul [Finite L] (S : Station X) {p} (hp : p ∈ r.E) (i) :
    (d.mul e).payment S p i = d.payment S p i * e.payment S p i := by
  refine Eq.trans ?_ ((d.localMotion p).pair_eval (X.localD p i) (e.localMotion p)
    (d.measured p hp) (e.measured p hp))
  unfold payment Moving.eval
  apply congrArg ((X.localD p i).token _ _ _ _)
  exact funext fun l => funext fun j => atPlace_tensor (post B p) (d.f l j.1) (e.f l j.2)

end Mul

section

-- Movement helpers, as in BlendBasic.
variable {C : Ac.{0}} [Tensor C] {good : C → Prop} [Finite L]
  (p : Scene C (RayStar N) good)

private def up (P : Moving C N L) (t : ℝ) (x : P.Positions) : P.Positions :=
  (((P.A.retime x.tin).mapTime (· + t)).time, ((P.B.retime x.tout).mapTime (· + t)).time,
    (fun i => x.coord i + t • Complex.I), x.score)

omit [Finite L] in
private theorem valid_up (P : Moving C N L) (t : ℝ) (x : P.Positions)
    (h : P.Valid good x) : P.Valid good (up P t x) :=
  ⟨h.source, h.target, h.scores, fun _ _ => (h.runs ..).mapTime (r := (· + t))
    (fun _ _ h => add_le_add h le_rfl)⟩

private theorem eval_up (P : Moving C N L) (t : ℝ) (x : P.Positions)
    (h : P.Valid good x) :
    p.vert t (P.eval p x) = P.eval p (up P t x) := by
  rw [Moving.eval, Moving.eval, p.vert_token (P.legal h)]
  have e : (x.format P.F P.a).map (higher t) = (up P t x).format P.F P.a := by
    ext y i j
    rw [Trial.map_vert]
    rcases y with ⟨y, r⟩
    simp [up, Config.format, Config.coord, higher, Apt.site, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  rw [e]
  rfl

omit [Finite L] in
private theorem layout_up (P : Moving C N L) :
    ∃ v, ∀ t x, (up P t x).layout = x.layout + t • v := by
  refine ⟨(fun _ => 1, fun _ => 1, fun _ => Complex.I), fun t x => ?_⟩
  simp only [up, Config.layout, Config.tin, Config.tout, Config.coord,
    Ports.retime, Ports.vectors_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals funext; simp

end

variable {u : ℝ} {v : Nat.Primes → ℝ}

@[no_expose]
def rise (h : ∑ p ∈ r.E, v p = r.rate * u) : Settlement X r L :=
  { d with
    z := up d.motion u d.z
    x := fun p => up d.motion (v p) (d.x p)
    legal := valid_up d.motion _ _ d.legal
    measured := fun p hp => valid_up (d.localMotion p) _ _ (d.measured p hp)
    layout := by
      obtain ⟨w,e⟩ := layout_up d.motion
      simp only [e, Finset.sum_add_distrib, ← Finset.sum_smul, h]
      rw [smul_add, d.layout, smul_smul] }

variable [Finite L]

theorem voucher_rise (h : ∑ p ∈ r.E, v p = r.rate * u) :
    (d.rise h).voucher = X.generic.vert u d.voucher := by
  rw [voucher_eq, voucher_eq]
  exact (eval_up X.generic d.painted u d.z (d.legal.paint r.tint)).symm

theorem payment_rise (S : Station X) {p} (hp : p ∈ r.E) (i)
    (h : ∑ q ∈ r.E, v q = r.rate * u) :
    (d.rise h).payment S p i = (X.localD p i).vert (v p) (d.payment S p i) :=
  (eval_up (X.localD p i) (d.localMotion p) (v p) _ (d.measured p hp)).symm

end Settlement

namespace Station

variable [Finite L] [Finite M] (S : Station X)

theorem draw_mono {x y : S.samples.Pack L} (h : ∀ p ∈ r.E, x p ≤ y p) :
    S.bank.draw r x ≤ S.bank.draw r y := by
  intro p i
  rw [draw_eq]
  apply iSup₂_le
  rintro g ⟨ig,d,vg,c⟩
  have : S.Backed r y p g := ⟨ig,d,vg,fun q hq => (c q hq).trans (h q hq)⟩
  exact this.le_draw i

theorem draw_pull (f : M → L) (x : S.samples.Pack L) :
    S.samples.pull f (S.bank.draw r x) ≤ S.bank.draw r (S.samples.pull f x) := by
  intro p i
  rw [Samples.pull, draw_eq]
  simp only [Probe.pull_iSup, iSup_le_iff]
  rintro g ⟨ig,d,vg,c⟩
  have : S.Backed r (S.samples.pull f x) p (g.pull f) := by
    refine ⟨ig.pull f,d.pull f,?_,?_⟩
    · erw [d.voucher_pull, show (g.pull f).paint 0 = (g.paint 0).pull f from rfl,
        Scene.ofTrial_pull]
      exact Probe.pull_mono f vg
    · intro q hq j
      rw [d.payment_pull S f hq]
      exact Probe.pull_mono f (c q hq j)
  have h := this.le_draw i
  rw [render_pull] at h
  exact h

theorem draw_push (f : L → M) (x : S.samples.Pack L) :
    S.samples.push f (S.bank.draw r x) ≤ S.bank.draw r (S.samples.push f x) := by
  intro p i
  rw [Samples.push, draw_eq]
  simp only [Probe.push_iSup, iSup_le_iff]
  rintro g ⟨ig,d,vg,c⟩
  have : S.Backed r (S.samples.push f x) p (g.push f) := by
    refine ⟨ig.push f,d.push f,?_,?_⟩
    · erw [d.voucher_push, show (g.push f).paint 0 = (g.paint 0).push f from rfl,
        Scene.ofTrial_push]
      exact Probe.push_mono f vg
    · intro q hq j
      rw [d.payment_push S f hq]
      exact Probe.push_mono f (c q hq j)
  have h := this.le_draw i
  rw [render_push] at h
  exact h

theorem draw_mul [Desk B] (x y : S.samples.Pack L) :
    S.bank.draw r x * S.bank.draw r y ≤ S.bank.draw r (x*y) := by
  intro p i
  rw [Pi.mul_apply, Pi.mul_apply, draw_eq, draw_eq]
  simp_rw [Probe.iSup_mul]
  simp only [Probe.mul_iSup, iSup_le_iff]
  rintro g ⟨ig,d,vg,c⟩ h ⟨ih,e,vh,k⟩
  have : S.Backed r (x*y) p (g.mul h) := by
    refine ⟨ig.mul ih,d.mul e,?_,?_⟩
    · erw [d.voucher_mul, show (g.mul h).paint 0 = (g.paint 0).mul (h.paint 0) from rfl,
        Scene.ofTrial_mul]
      exact mul_le_mul' vg vh
    · intro q hq j
      rw [d.payment_mul e S hq]
      exact mul_le_mul' (c q hq j) (k q hq j)
  have t := this.le_draw i
  rw [render_mul] at t
  exact t

set_option backward.isDefEq.respectTransparency.types false in
theorem draw_vert (x : S.samples.Pack L) (u : ℝ) (v : Nat.Primes → ℝ)
    (h : ∑ p ∈ r.E, v p = r.rate * u) :
    S.samples.vert u (S.bank.draw r x) ≤
      S.bank.draw r (S.samples.mix fun p => S.samples.vert (v p) x) := by
  intro p i
  rw [Samples.vert, draw_eq]
  simp only [Scene.vert_iSup, iSup_le_iff]
  rintro g ⟨ig,d,vg,c⟩
  have : S.Backed r (S.samples.mix fun p => S.samples.vert (v p) x) p (g.vert u) := by
    refine ⟨ig,d.rise h,?_,?_⟩
    · rw [d.voucher_rise, show (g.vert u).paint 0 = (g.paint 0).vert u from rfl,
        ← Scene.vert_ofTrial]
      exact X.generic.vert_mono u vg
    · intro q hq j
      rw [d.payment_rise S hq]
      exact (X.localD q j).vert_mono _ (c q hq j)
  have t := this.le_draw i
  rw [render_vert] at t
  exact t

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
