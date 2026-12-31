module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Trial

/-!
# Quotient of sequences

Take the limit over trials with parameter M tending to infinity, eventually hitting
any requested degenerate output guard. Two rates:
* order error O(β) for the ring, +ω(β) for the null ideal;
* frequency error O(η), important to distinguish from guard padding M·η.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open Filter

structure Trials {ι T σ : Type} [Fintype ι] (K : ℝ) (B : T → Band ι)
    (E : Set (Word T)) (P : σ → Rect ι) where
  I : Type
  l : Filter I
  nonempty : l.NeBot
  s : I → Trial ι T σ
  fits (i) : (s i).Fits K B E P
  large (m : ℝ) : ∀ᶠ i in l, m < (s i).M
  guard (q : Rect ι) (h : q.lo = q.hi) (p) : ∀ᶠ i in l, (s i).Hits K q p

namespace Trials

variable {ι T σ : Type} [Fintype ι] {K : ℝ} {B : T → Band ι} {E : Set (Word T)}
    {P : σ → Rect ι} (N : Trials K B E P)

def GoodOrder (a : ℝ) (x : ∀ i, (N.s i).X.R) : Prop :=
  ∀ᶠ i in N.l, (N.s i).X.Tick (N.s i).c (a * (N.s i).β) (x i)

namespace GoodOrder
variable {N} {a b : ℝ} {x y : ∀ i, (N.s i).X.R}

theorem mono (h : N.GoodOrder a x) (hab : a ≤ b) : N.GoodOrder b x :=
  Eventually.mono h fun i hi => hi.mono (mul_le_mul_of_nonneg_right hab (N.fits i).β_pos.le)

theorem zero : N.GoodOrder a 0 := Eventually.of_forall fun _ => Gauge.Cap.zero

theorem one : N.GoodOrder 0 1 := by
  apply Eventually.of_forall
  intro
  rw [zero_mul]
  exact Gauge.Cap.one

theorem neg (h : N.GoodOrder a x) : N.GoodOrder a (-x) :=
  Eventually.mono h fun _ hi => hi.neg

theorem add (hx : N.GoodOrder a x) (hy : N.GoodOrder a y) : N.GoodOrder a (x+y) :=
  (hx.and hy).mono fun _ h => h.1.add h.2

theorem mul (hx : N.GoodOrder a x) (hy : N.GoodOrder b y) :
    N.GoodOrder (a+b) (x*y) := by
  apply (hx.and hy).mono
  intro i h
  rw [add_mul]
  exact h.1.mul h.2

end GoodOrder

def reps : Subring (∀ i, (N.s i).X.R) where
  carrier := {x | ∃ a, N.GoodOrder a x}
  zero_mem' := ⟨0, .zero⟩
  one_mem' := ⟨0, .one⟩
  add_mem' := by
    rintro x y ⟨a,hx⟩ ⟨b,hy⟩
    exact ⟨max a b, (hx.mono (le_max_left ..)).add (hy.mono (le_max_right ..))⟩
  neg_mem' := by rintro x ⟨a,h⟩; exact ⟨a,h.neg⟩
  mul_mem' := by rintro x y ⟨a,hx⟩ ⟨b,hy⟩; exact ⟨_,hx.mul hy⟩

def Rep := ↥N.reps

instance : CommRing N.Rep := inferInstanceAs (CommRing N.reps)

def eval (i : N.I) : N.Rep →+* (N.s i).X.R :=
  (Pi.evalRingHom _ i).comp N.reps.subtype

def nullIdeal : Ideal N.Rep where
  carrier := {x | ∀ a, N.GoodOrder a x.val}
  zero_mem' := fun _ => GoodOrder.zero
  add_mem' := fun hx hy a => (hx a).add (hy a)
  smul_mem' := by
    intro x y hy a
    obtain ⟨b,hb⟩ := x.property
    exact (hb.mul (hy (a-b))).mono (by linarith)

/-- Ring of the limit. -/
def R := N.Rep ⧸ N.nullIdeal

instance : CommRing N.R := inferInstanceAs (CommRing (N.Rep ⧸ N.nullIdeal))

def classOf : N.Rep →+* N.R := Ideal.Quotient.mk N.nullIdeal

theorem onto : Function.Surjective N.classOf := Ideal.Quotient.mk_surjective

theorem null (x : N.Rep) :
    N.classOf x = 0 ↔
      ∀ a : ℝ, ∀ᶠ i in N.l, (N.s i).X.Tick (N.s i).c (a * (N.s i).β) (N.eval i x) :=
  Ideal.Quotient.eq_zero_iff_mem

theorem eq_of_eventually {x y : N.Rep}
    (h : ∀ᶠ i in N.l, N.eval i x = N.eval i y) :
    N.classOf x = N.classOf y := by
  rw [← sub_eq_zero, ← map_sub, N.null]
  intro a
  filter_upwards [h] with i hi
  rw [map_sub, hi, sub_self]
  exact Gauge.Cap.zero

theorem sq (x : N.R) (h : x*x = 0) : x = 0 := by
  obtain ⟨x,rfl⟩ := N.onto x
  rw [← pow_two, ← map_pow, N.null] at h
  rw [N.null]
  intro a
  filter_upwards [h (2*a)] with i hi
  rw [map_pow, mul_assoc] at hi
  exact Sky.tick_root' (n:=2) (by decide) (by simpa using hi)

/-! Screening passes to the quotient. -/

def screenRep (L : N.I → Cuts ι) : N.Rep →+ N.Rep where
  toFun x := ⟨fun i => (N.s i).X.screen home (L i) (x.val i), by
    obtain ⟨a, ha⟩ := x.property
    exact ⟨a,Eventually.mono ha fun _ hi => hi.screen ..⟩⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

def screen (L : N.I → Cuts ι) : N.R →+ N.R :=
  QuotientAddGroup.lift N.nullIdeal.toAddSubgroup
    (N.classOf.toAddMonoidHom.comp (N.screenRep L)) (by
      intro x hx
      change N.classOf (N.screenRep L x) = 0
      apply (N.null _).mpr
      intro a
      exact Eventually.mono (hx a) fun _ hi => hi.screen ..)

theorem screen_class (L : N.I → Cuts ι) (x : N.Rep) :
    N.screen L (N.classOf x) = N.classOf (N.screenRep L x) := rfl

theorem eval_screen (L : N.I → Cuts ι) (x : N.Rep) (i) :
    N.eval i (N.screenRep L x) = (N.s i).X.screen home (L i) (N.eval i x) := rfl

def cut (b : ℝ) := N.screen (fun _ => [(radial,b)])

def cutRep (b : ℝ) := N.screenRep (fun _ => [(radial,b)])

theorem cut_class (b : ℝ) (x : N.Rep) :
    N.cut b (N.classOf x) = N.classOf (N.cutRep b x) := rfl

theorem eval_cut (b : ℝ) (x : N.Rep) (i) :
    N.eval i (N.cutRep b x) = (N.s i).X.slice home radial b (N.eval i x) := rfl

theorem cut_nonpos {b : ℝ} (hb : b ≤ 0) (x : N.R) : N.cut b x = 0 := by
  obtain ⟨x,rfl⟩ := N.onto x
  rw [cut_class, ← map_zero N.classOf]
  apply N.eq_of_eventually
  exact Eventually.of_forall fun i => (N.s i).X.slice_nonpos home hb _

/-- Screen padded by half the trial pad. -/
def pad (i : N.I) := (N.s i).M / 2 * (N.s i).η

def projectCuts (b : Face ι → ℝ) (i : N.I) :=
  tests (normal (N.s i).e) (fun j => b j + N.pad i)

def project (b : Face ι → ℝ) := N.screen (N.projectCuts b)

theorem project_cut (b : Face ι → ℝ) (a : ℝ) (x : N.R) :
    N.project b (N.cut a x) = N.cut a (N.project b x) := by
  obtain ⟨x,rfl⟩ := N.onto x
  simp only [project, cut_class, screen_class]
  apply N.eq_of_eventually
  exact Eventually.of_forall fun i => (N.s i).X.screen_slice ..

theorem pad_large (r : ℝ) : ∀ᶠ i in N.l, r * (N.s i).η < N.pad i :=
  (N.large (2*r)).mono fun i hi =>
    mul_lt_mul_of_pos_right (by linarith) (N.fits i).η_pos

theorem error_small (r : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in N.l, r * (N.s i).η < a := by
  filter_upwards [N.large (r/a)] with i hi
  calc
    r * (N.s i).η < ((N.s i).M * a) * (N.s i).η :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp hi) (N.fits i).η_pos
    _ = (N.s i).M * (N.s i).η * a := by ring
    _ ≤ 1 * a := mul_le_mul_of_nonneg_right (N.fits i).tight ha.le
    _ = a := one_mul _

end Trials
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
