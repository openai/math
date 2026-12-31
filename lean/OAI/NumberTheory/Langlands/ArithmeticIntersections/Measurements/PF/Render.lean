module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Registrar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Specialize

/-!
# Rendering plays

Some utilities for renders and integrality. We also prove a basic
domination lemma: rendered price ≤ zero-color generic price.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

open Analysis.Langlands
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith
open scoped Ac NNReal PrimeCentral
variable {B : Base} {N L M : Type}
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {X : Roster B N} {r : Account}

section

variable {R : Arith} [SlopeTensor R] {W : Set R.Place} (v : W) [v.val.Central]
variable {A C : R.boundCat W}

set_option backward.isDefEq.respectTransparency.types false in
lemma atPlace_finsum [Finite L] (f : L → Mor A C) :
    atPlace v (∑ᶠ l, f l) = ∑ᶠ l, atPlace v (f l) := by
  let g : Mor A C →+ @Mor v.val.L A C :=
    ⟨⟨_, atPlace_zero v⟩, atPlace_add v⟩
  let _ := Fintype.ofFinite L
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact map_sum g ..

set_option backward.isDefEq.respectTransparency.types false in
lemma atPlace_gather [Finite L] (g : L → M) (f : L → Mor A C) (m) :
    atPlace v (gather g f m) = gather g (fun l => atPlace v (f l)) m :=
  atPlace_finsum ..

private lemma closed_finsum {G : Type} [AddCommMonoid G]
    {P : G → Prop} [Finite L] {f : L → G}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y)) (h : ∀ l, P (f l)) :
    P (∑ᶠ l, f l) := by
  let _ := Fintype.ofFinite L
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_induction f P add zero (fun i _ => h i)

omit [SlopeTensor R] in
lemma budget_finsum [Finite L] {f : L → Mor A C} {D : R.Twist}
    (h : ∀ l, Bundle.Budget A C (f l).val D) :
    Bundle.Budget A C (∑ᶠ l, f l).val D :=
  closed_finsum (P := fun g : Mor A C => Bundle.Budget A C g.val D)
    Bundle.budget_bot (fun _ _ => Bundle.Budget.add) h

set_option backward.isDefEq.respectTransparency.types false in
lemma at_bound_finsum [Finite L] {f : L → Mor A C} {s : ℝ}
    (h : ∀ l, v.val.HasBound (atPlace v (f l)) s) :
    v.val.HasBound (atPlace v (∑ᶠ l, f l)) s := by
  rw [atPlace_finsum]
  exact closed_finsum (P := fun g => v.val.HasBound g s) (v.val.hasBound_zero ..)
    (fun _ _ => Place.HasBound.add) h

end

namespace IntegralAt

variable {p : Nat.Primes} {x y : Play B N L}

omit [SlopeTensor B.R] in
theorem of_integral (h : x.Integral) (p : Nat.Primes) : IntegralAt x p :=
  fun l i => (B.prime p).hasBound_showing (h l i) Twist.split_zero

theorem mul (h : IntegralAt x p) (k : IntegralAt y p) : IntegralAt (x.mul y) p := by
  intro l i
  change (B.prime p).HasBound (atPlace (post B p) (x.f l i.1 ⊗ₐ y.f l i.2)) 0
  rw [atPlace_tensor]
  simpa only [add_zero] using! (h l i.1).tensor (k l i.2)

omit [SlopeTensor B.R] in
theorem pull (h : IntegralAt x p) (f : M → L) : IntegralAt (x.pull f) p :=
  fun l => h (f l)

theorem push [Finite L] (h : IntegralAt x p) (f : L → M) : IntegralAt (x.push f) p :=
  fun m i => at_bound_finsum (post B p) (f := fun l : {l // f l = m} => x.f l.val i) (fun l => h l.val i)

end IntegralAt

lemma specialize_play (x : Play B N L) (p : Nat.Primes) :
    Legal (C := (B.prime p).L) Bundle.BoundedSlopes x.A x.B x.F x.s
      (fun l i => atPlace (post B p) (x.f l i)) :=
  { x.legal with runs := fun l i => (x.legal.runs l i).specialize _ }

namespace Station

variable [Finite L] [Finite M] (S : Station X)

theorem render_one : S.render (L := L) .one = 1 := by
  funext p i
  change (X.localD p i).token .. = (1 : Probe _ L)
  refine Eq.trans ?_ (X.localD p i).token_one
  exact congrArg ((X.localD p i).token .one .one .triv 0)
    (funext fun _ => funext fun _ => atPlace_id (post B p) _)

set_option backward.isDefEq.respectTransparency.types false in
theorem render_pull (x : Play B N L) (f : M → L) :
    S.render (x.pull f) = S.samples.pull f (S.render x) := by
  funext p i
  exact ((X.localD p i).pull_token (specialize_play x p) f).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem render_push (x : Play B N L) (f : L → M) :
    S.render (x.push f) = S.samples.push f (S.render x) := by
  funext p i
  refine Eq.trans ?_ ((X.localD p i).push_token (specialize_play x p) f).symm
  apply congrArg ((X.localD p i).token x.A x.B x.F x.s)
  exact funext fun l => funext fun j => atPlace_gather (post B p) f (fun l => x.f l j) l

set_option backward.isDefEq.respectTransparency.types false in
theorem render_mul (x y : Play B N L) : S.render (x.mul y) = S.render x * S.render y := by
  funext p i
  refine Eq.trans ?_
    ((X.localD p i).token_tensor (specialize_play x p) (specialize_play y p))
  apply congrArg ((X.localD p i).token _ _ _ _)
  exact funext fun l => funext fun j => atPlace_tensor (post B p) (x.f l j.1) (y.f l j.2)

set_option backward.isDefEq.respectTransparency.types false in
theorem render_vert (x : Play B N L) (v : ℝ) :
    S.render (x.vert v) = S.samples.vert v (S.render x) := by
  funext p i
  exact ((X.localD p i).vert_token (specialize_play x p) v).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem render_shift (x : Play B N L) (c : ℝ) :
    S.render (x.shift c) = S.samples.shift (S.render x) c := by
  funext p i
  exact (X.localD p i).token_shift (specialize_play x p) c

set_option backward.isDefEq.respectTransparency.types false in
/-- Domination by zero-color generic price for a rendered trial. -/
theorem price_render_le (x : Play B N L) (p : Nat.Primes) (i)
    (h : IntegralAt x p) :
    (S.render x p i).price ≤ (X.generic.ofTrial (x.paint 0)).price := by
  rw [Scene.price_ofTrial]
  change ((X.localD p i).token ..).price ≤ _
  rw [(X.localD p i).price_token (specialize_play x p)]
  simp_rw [← atPlace_finsum]
  exact wExtend_mono (X.law.dom (post B p) i x.legal.total
    (fun j => at_bound_finsum _ (fun l => h l j)))

end Station

section Spot

variable (B) (f : L → M)

def flag (l : L) : M → Mor (tUnit (arena B)) (tUnit (arena B)) :=
  spot (f l) (aid _)

variable {B}

omit [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] in
lemma flag_legal {U : Type} (F : Tensor.Format U M) {s} (h : F.LocalSum s) :
    Legal (C := arena B) Bundle.BoundedSlopes .one .one F s (flag B f) :=
  ⟨fun i => i.elim, fun i => i.elim, h, fun _ _ => .forward fun i => i.elim⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma flag_at (p : Nat.Primes) (l : L) (i : M) :
    atPlace (post B p) (flag B f l i) = spot (f l) (aid _) i := by
  unfold flag
  by_cases h : f l = i
  · rw [← h, spot_same, spot_same]
    exact atPlace_id (post B p) _
  · rw [spot_ne h, spot_ne h]
    exact atPlace_zero (post B p)

omit [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] in
lemma flag_budget (l : L) (i : M) :
    Bundle.Budget (tUnit (arena B)) (tUnit (arena B)) (flag B f l i).val 0 := by
  unfold flag
  by_cases h : f l = i
  · erw [← h, spot_same, Bundle.budget_zero]
    exact Bundle.integral_aid _
  · rw [spot_ne h]
    exact Bundle.budget_bot

variable [Finite M]

abbrev ticket (B : Base) (b : Book N) (s : M → ℝ) : Play B N L :=
  ⟨.one, .one, .single b, s, flag B f, flag_legal _ _ (.single b s)⟩

omit [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] in
theorem ticket_integral (b : Book N) (s : M → ℝ) : (ticket f B b s).Integral :=
  flag_budget f

theorem Station.render_ticket [Finite L] (S : Station X) (b : Book N) (s : M → ℝ) :
    S.render (ticket f B b s) = S.samples.score b f s := by
  funext p i
  exact congrArg ((X.localD p i).token .one .one (.single b) s)
    (funext fun l => funext fun j => flag_at f p l j)

end Spot

namespace Station

/-- Regulatory safety is witnessed by a single trial. -/
def Sheltered [Finite L] (S : Station X) (x : S.samples.Pack L) : Prop :=
  ∃ g : Play B N L, (∀ p, IntegralAt g p) ∧ x ≤ S.render g

/-- Allowed draw at the post: a trial backed by one settlement. -/
def Backed [Finite L] (S : Station X) (r : Account) (y : S.samples.Pack L)
    (p : Nat.Primes) (g : Play B N L) : Prop :=
  IntegralAt g p ∧ ∃ d : Settlement X r L,
    X.generic.ofTrial (g.paint 0) ≤ d.voucher ∧
    ∀ q ∈ r.E, d.payment S q ≤ y q

def bank (S : Station X) : Regulator S.samples where
  Safe := S.Sheltered
  draw r y p i := ⨆ g, ⨆ _ : S.Backed r y p g, S.render g p i

variable [Finite L] [Finite M] {S : Station X} {x y : S.samples.Pack L}

lemma shelter_render (S : Station X) {g : Play B N L} (h : g.Integral) :
    S.Sheltered (S.render g) :=
  ⟨_, .of_integral h, le_rfl⟩

lemma shelter_score (S : Station X) (b : Book N) (f : L → M) (s : M → ℝ) :
    S.Sheltered (S.samples.score b f s) := by
  rw [← S.render_ticket]
  exact S.shelter_render (ticket_integral f b s)

lemma shelter_one (S : Station X) : S.Sheltered (L := L) 1 := by
  rw [← S.render_one]
  apply S.shelter_render
  intro _ _
  exact Bundle.budget_zero.mpr (Bundle.integral_aid _)

namespace Sheltered

lemma mono (h : S.Sheltered x) (k : y ≤ x) : S.Sheltered y := by
  obtain ⟨g,hg,q⟩ := h
  exact ⟨g,hg,k.trans q⟩

lemma mul (h : S.Sheltered x) (k : S.Sheltered y) : S.Sheltered (x * y) := by
  obtain ⟨g,hg,q⟩ := h
  obtain ⟨a,ha,t⟩ := k
  refine ⟨_, fun p => (hg p).mul (ha p), ?_⟩
  rw [render_mul]
  exact fun p i => mul_le_mul' (q p i) (t p i)

lemma pull (h : S.Sheltered x) (f : M → L) : S.Sheltered (S.samples.pull f x) := by
  obtain ⟨g,hg,q⟩ := h
  refine ⟨_, fun p => (hg p).pull f, ?_⟩
  rw [render_pull]
  exact fun p i => Probe.pull_mono f (q p i)

lemma push (h : S.Sheltered x) (f : L → M) : S.Sheltered (S.samples.push f x) := by
  obtain ⟨g,hg,q⟩ := h
  refine ⟨_, fun p => (hg p).push f, ?_⟩
  rw [render_push]
  exact fun p i => Probe.push_mono f (q p i)

lemma vert (h : S.Sheltered x) (v : ℝ) : S.Sheltered (S.samples.vert v x) := by
  obtain ⟨g,hg,q⟩ := h
  refine ⟨g.vert v, hg, ?_⟩
  rw [render_vert]
  exact fun p i => (X.localD p i).vert_mono v (q p i)

lemma shift (h : S.Sheltered x) (c : ℝ) : S.Sheltered (S.samples.shift x c) := by
  obtain ⟨g,hg,q⟩ := h
  refine ⟨g.shift c, hg, ?_⟩
  rw [render_shift]
  exact fun p i => Probe.shift_mono (q p i) le_rfl

lemma lt_top (h : S.Sheltered x) : S.samples.price x < ⊤ := by
  obtain ⟨g,hg,q⟩ := h
  have : S.samples.price x ≤ (X.generic.ofTrial (g.paint 0)).price :=
    S.samples.price_le fun p i => (Probe.price_mono (q p i)).trans (S.price_render_le g p i (hg p))
  erw [Scene.price_ofTrial] at this
  exact this.trans_lt (wExtend_lt_top _)

end Sheltered

lemma Backed.le_draw {p : Nat.Primes} {g : Play B N L} (h : S.Backed r y p g) :
    S.render g p ≤ S.bank.draw r y p :=
  fun _ => le_iSup₂_of_le g h le_rfl

lemma draw_eq (S : Station X) (r) (y : S.samples.Pack L) (p i) :
    S.bank.draw r y p i = ⨆ g, ⨆ _ : S.Backed r y p g, S.render g p i :=
  rfl

lemma draw_settle (S : Station X) (d : Settlement X r L) (x : Play B N L) (p : Nat.Primes)
    (h : IntegralAt x p) (k : X.generic.ofTrial (x.paint 0) ≤ d.voucher) :
    S.render x p ≤ S.bank.draw r (d.payment S) p :=
  Backed.le_draw ⟨h,d,k,fun _ _ => le_rfl⟩

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
