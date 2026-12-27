module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Path
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
## Per-short-tape assembly

A history comprises

* address permutation (receiver → sender),
* first labels, per sender,
* second labels, per path (stripe).

The permutation and first labels suffice to fix a layout and thus
also determine path colors (profiles) suitable for cutting.

The kernel for that history requires the address to be correct
and plugs in path kernels (product). It is accompanied by a report:
both stage stamps merged, and the hardware bill — enabled count.
Crucial relation with discount: the masks along tiles and final
join edge determine traffic and thus a bound on this count.

The `closed` kernel for any report sums over compatible histories.
The two obligations for this kernel are accuracy and pricing.
The hardware proof will recover it as a contraction.
-/

set_option synthInstance.maxSize 4096

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
namespace BSD.Flat.Dim.Layer.Kit
noncomputable section
open Motif BSD.H
open Fintype (card)

variable (s : Kit)

/-- Catalyst slots for short tape. -/
abbrev Cat := Bool × s.Raw × Bool × s.Pin

/-- Boundary. -/
abbrev External := s.Pins s.Cat

theorem catCount : card s.Cat = s.cats := by
  simp [Cat, Base.Raw, Pin, Base.cats]
  ring

/-- A permutation. -/
abbrev Addr := Equiv.Perm s.Raw

def Correct (x : s.External) (σ : s.Addr) : Prop :=
  x.1.addr = ⇑σ

/-- For either side, raw slot participating in each tile. -/
def rawAt (σ : s.Addr) : Bool → s.Addr
  | false => Equiv.refl _
  | true => σ.symm

def records (x : s.Tape) : Bool → s.Raw → BitVec s.p
  | false => x.send
  | true => x.recv

/-- Raw pins per endpoint. -/
def rawEnd (x : s.External) (b : Bool) (i : s.Raw) : s.Endpoint :=
  (s.records x.1 b i, fun h j d t ↦ x.2 j d (b,i,h,t))

def pair (σ : s.Addr) (x : s.External) (i : s.Raw) : s.Pair :=
  fun b ↦ s.rawEnd x b (s.rawAt σ b i)

theorem raw_morph (b i) :
    (s.fmt s.Cat).Morph s.endpointFmt (fun x ↦ s.rawEnd x b i) := by
  intro p x y h
  rw [Base.fmt_agrees] at h
  rw [s.endpointFmt_agrees]
  exact ⟨fun e ↦ congrArg (fun t ↦ s.records t b i) (h.1 e),
    fun _ j d e ↦ funext fun _ ↦ congrFun (h.2 j d e) _⟩

theorem correct_ideal {x σ} (h : s.Correct x σ) :
    ∏ i, s.ideal (s.pair σ x i) = s.target x := by
  have dat : x.1.Valid ↔ ∀ i, s.DataOk (s.pair σ x i) := by
    rw [TagTape.Valid,h]
    change (Function.Bijective (α:=s.Raw) (β:=s.Raw) σ ∧
      ∀ i, s.records x.1 true i = s.records x.1 false (σ i)) ↔
      ∀ i, s.records x.1 false i = s.records x.1 true (σ.symm i)
    rw [and_iff_right σ.bijective]
    exact ⟨fun k i ↦ by simpa using (k (σ.symm i)).symm,
      fun k i ↦ by simpa using (k (σ i)).symm⟩
  have cat : (∀ j, x.2 j false = x.2 j true) ↔ ∀ i t, s.SameCat t (s.pair σ x i) := by
    constructor
    · intro k i t b j; funext a; exact congrFun (k j) _
    · intro k j; funext ⟨b,u,t,a⟩
      obtain ⟨i,rfl⟩ := (s.rawAt σ b).surjective u
      exact congrFun (k i t b j) a
  have e : s.target x = test x.1.Valid * test (∀ j, x.2 j false = x.2 j true) := by
    unfold Base.target TagTape.wt railId test
    congr
  rw [e]
  rw [dat,cat, ← test_and, ← forall_and, test_all]
  rfl

theorem target_sum (x) :
    ∑ σ, test (s.Correct x σ) * ∏ i, s.ideal (s.pair σ x i) = s.target x := by
  by_cases h : Function.Bijective x.1.addr
  · let σ : s.Addr := Equiv.ofBijective x.1.addr h
    have hc : s.Correct x σ := rfl
    rw [Fintype.sum_eq_single σ, test_pos hc, one_mul]
    · exact s.correct_ideal hc
    · intro τ hτ
      rw [test_neg (fun k ↦ hτ (Equiv.ext (congrFun k.symm))), zero_mul]
  · have q (σ) : ¬s.Correct x σ := fun a ↦ h (by rw [a]; exact σ.bijective)
    have k : ¬x.1.Valid := fun k ↦ h k.1
    simp [q,Base.target,TagTape.wt,k]

/-- First labels. -/
abbrev First := s.Raw → s.Label
/-- Second labels. -/
abbrev Second := s.Stripe → s.Label
/-- Histories. -/
abbrev Hist := s.Addr × s.First × s.Second

def entropy := s.g*s.N + (s.reps*s.bits*s.N + s.reps*s.bits*s.stripes)

theorem addr_card : card s.Addr ≤ 2^(s.g*s.N) := by
  exact (Fintype.card_le_of_injective (fun e : s.Addr ↦ ⇑e)
    (fun _ _ h ↦ Equiv.ext (congrFun h))).trans
    (by rw [Fintype.card_fun,Fintype.card_fin,pow_mul]; exact le_rfl)

theorem first_card : card s.First = 2^(s.reps*s.bits*s.N) := by
  rw [Fintype.card_fun, s.card_Label, ← pow_mul, Fintype.card_fin]

theorem second_card : card s.Second = 2^(s.reps*s.bits*s.stripes) := by
  rw [Fintype.card_fun, s.card_Label, ← pow_mul, Fintype.card_fin]

theorem hist_card : card s.Hist ≤ 2^s.entropy := by
  rw [Fintype.card_prod,Fintype.card_prod,s.first_card,s.second_card,
    entropy,pow_add,pow_add]
  exact Nat.mul_le_mul_right _ s.addr_card

/-- Entropy is very small by design. -/
theorem entropy_cost : s.entropy * (s.k * 2 * s.M) ≤ s.R := by
  kit_bounds s (unfold := [entropy])

structure Factory where
  m : s.Material
  planner : s.Planner

namespace Factory

variable {s : Kit} (f : s.Factory)

def keys (μ : s.First) := fun i ↦ f.m.key (μ i)

def layout (σ μ) := f.planner.plan σ (f.keys μ)

def color (σ μ) := (f.layout σ μ).color

/-- Tile labels along path. -/
def row (σ : s.Addr) (μ : s.First) (a : s.Stripe) : s.Labels :=
  fun j ↦ μ ((f.layout σ μ).entry false (j,a))

theorem fits (σ μ a) :
    f.m.FitsPath (f.color σ μ a) (f.row σ μ a) := by
  intro j
  cases h : f.color σ μ a with
  | none => exact .inl rfl
  | some c =>
    exact .inr (congrArg some (f.planner.good _ _ _ _ h j).symm)

/-- Path boundaries. -/
def boundary (σ : s.Addr) (μ : s.First) (x : s.External) (a : s.Stripe) : s.Boundary :=
  fun j b ↦ s.rawEnd x b ((f.layout σ μ).entry b (j,a))

theorem boundary_pair (σ μ x a j) :
    f.boundary σ μ x a j = s.pair σ x ((f.layout σ μ).entry false (j,a)) := by
  funext b; cases b
  · rfl
  · have k : (f.layout σ μ).entry true (j,a) =
        σ.symm ((f.layout σ μ).entry false (j,a)) :=
      σ.eq_symm_apply.mpr (f.planner.address ..)
    exact congrArg (s.rawEnd x true) k

theorem boundary_morph (σ μ a) :
    (s.fmt s.Cat).Morph s.boundaryFmt (fun x ↦ f.boundary σ μ x a) :=
  fun {_ _ _} h ↦ (s.boundaryFmt_agrees ..).mpr fun _ b ↦ s.raw_morph b _ h

/-- Kernel for a history (without address test). -/
def kernel (σ μ) (ν : s.Second) (x) :=
  ∏ a, f.m.kernel (f.color σ μ a) (f.row σ μ a) (ν a) (f.boundary σ μ x a)

/-- Tile masks. -/
def tiles (σ μ) (ν : s.Second) (i : s.Grid) :=
  f.m.tileMask (f.color σ μ i.2) (f.row σ μ i.2 i.1) (ν i.2) i.1

/-- Join masks. -/
def joins (σ μ) (ν : s.Second) (i : s.Grid) :=
  f.m.joinMask (f.color σ μ i.2) (ν i.2) i.1

/-- Just the probe join. -/
def probes (σ μ ν) (i : s.Grid) :=
  if i.1 = s.last then f.joins σ μ ν i else fun _ ↦ false

/-- Hardware bill except raw address anchor. -/
def bill (σ μ ν) :=
  2 + s.exchangeBill (f.tiles σ μ ν) + s.exchangeBill (f.probes σ μ ν)

/-- Stage one stamp. -/
def early (μ : s.First) : Stamp Bool := ∑ i, (f.m.one (μ i)).stamp

/-- Stage two stamp. -/
def lateStamp (σ : s.Addr) (μ : s.First) (ν : s.Second) : Stamp Bool :=
  ∑ a, (f.m.two (f.color σ μ a) (ν a)).stamp

def stamp (σ μ ν) := Stamp.zip (f.early μ) (f.lateStamp σ μ ν)

theorem early_le (μ i) : f.early μ i ≤ (s.R₁^3+1)*s.V := by
  rw [early,Finset.sum_apply]
  exact (Finset.sum_le_sum (fun _ _ ↦ f.m.bound₁ _ i)).trans (by
    simp [Base.V,Base.Raw,mul_left_comm s.N])

theorem lateStamp_le (σ μ ν i) : f.lateStamp σ μ ν i ≤ (s.R₂^3+1)*s.V := by
  rw [lateStamp,Finset.sum_apply]
  refine (Finset.sum_le_sum (fun _ _ ↦ f.m.bound₂ _ _ i)).trans ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by kit_bounds s))

theorem stamp_le (σ μ ν i) : f.stamp σ μ ν i ≤ s.limit := by
  have h : (s.R₁^3+1)*s.V + (s.R₂^3+1)*s.V ≤ s.limit := by kit_bounds s [s.limit_ge]
  rcases i with ⟨(_|_), c⟩|b
  · exact (f.early_le μ (.inl c)).trans (by omega)
  · exact (f.lateStamp_le σ μ ν (.inl c)).trans (by omega)
  · exact (Nat.add_le_add (f.early_le μ (.inr b)) (f.lateStamp_le _ _ _ _)).trans h

theorem bill_le (σ μ ν) : f.bill σ μ ν + 1 ≤ s.limit := by
  kit_bounds s (unfold := [lanes,bill]) [s.limit_ge,
    s.exchangeBill_le (f.tiles σ μ ν), s.exchangeBill_le (f.probes σ μ ν)]

/-- Report. -/
def report (σ μ ν) :=
  Report.make (f.bill σ μ ν + 1) (f.stamp σ μ ν) (f.bill_le ..) (f.stamp_le σ μ ν)

theorem report_stamp (σ μ ν) :
    (f.report σ μ ν).stamp = f.stamp σ μ ν := Report.stamp_make ..

def term (h : s.Hist) (x : s.External) :=
  test (s.Correct x h.1) * f.kernel h.1 h.2.1 h.2.2 x

/-- The closed kernel. -/
def closed (r) (x : s.External) :=
  Report.push (fun h : s.Hist ↦ f.report h.1 h.2.1 h.2.2) (fun h ↦ f.term h x) r

/-- Properties for `closed`. -/
structure Lower : Prop where
  accurate : Accurate s.D s.A s.V (s.B^1001)
    s.target (fun x ↦ Report.poly (fun r ↦ f.closed r x))
  price (r) : Cheap (s.fmt s.Cat) (s.price r) (f.closed r)

/-! Enabled bound. -/

def traffic (σ μ) (ν : s.Second) :=
  ∑ a, f.m.traffic (f.color σ μ a) (f.row σ μ a) (ν a)

theorem traffic_eq (σ μ ν) :
    f.traffic σ μ ν =
      ∑ i, pop (f.tiles σ μ ν i) + ∑ i, pop (f.probes σ μ ν i) := by
  simp only [traffic,Material.traffic,Finset.sum_add_distrib,
    Fintype.sum_prod_type_right]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_eq_single s.last]
  · simp [probes, joins]
  · intro j hj; simp [probes,hj,pop]

theorem enabled_le (σ μ ν) :
    (f.report σ μ ν).enabled * s.R ≤ f.traffic σ μ ν + 9*s.R := by
  have h := s.exchangeBill_cost s.card_Grid (f.tiles σ μ ν)
  have k := s.exchangeBill_cost s.card_Grid (f.probes σ μ ν)
  rw [report,Report.enabled_make,mul_comm,bill,mul_add,mul_add,mul_add,traffic_eq]
  omega

end Factory
end
end BSD.Flat.Dim.Layer.Kit
end
/-!
## Short tape closed kernel: accuracy and price

For any address, pairs of sender/receiver records are replaced tilewise
by the first batch. At each resulting choice μ of the tile labels,
we have the path layout; this lets us match the left-hand side for
the second batch. Combined, then summed over addresses (with address
test), we get the closed kernel with its weights.

For price, adding path prices gives a discount for total traffic.
This absorbs charging back the enabled tags of our hardware. Exceptional
paths are few enough. Summing over histories with given report is also
affordable (low entropy); do it *after* bounding prices in terms of
that report.
-/

namespace BSD.Flat.Dim.Layer.Kit.Factory
noncomputable section
open BSD.H
open Fintype (card)

variable {s : Kit} (f : s.Factory)

/-! Accuracy -/

/-- Interim scalar, on address, first labels and pins. -/
def stems (σ) (μ : s.First) (x) :=
  ∏ i, f.m.stem (μ i) (s.pair σ x i)

/-- Palette after path replacement. -/
def pathSum (σ μ x) :=
  ∑ ν, (f.lateStamp σ μ ν).term * sc (f.kernel σ μ ν x)

/-- Path batch item. -/
def item (σ : s.Addr) (μ : s.First) (x : s.External) (a : s.Stripe) :
    f.m.Item where
  c := f.color σ μ a
  μ := f.row σ μ a
  fits := f.fits _ _ _
  x := f.boundary σ μ x a

theorem batch₂ (h : f.m.Batches) :
    Accurate s.D s.A s.V (late s.B s.R₁)
      (fun t : s.Addr × s.First × s.External ↦ f.stems t.1 t.2.1 t.2.2)
      (fun t ↦ f.pathSum t.1 t.2.1 t.2.2) := by
  have v : s.V = card s.Stripe * (s.F.L * s.p) := by
    rw [Base.V,Fintype.card_fin, ← mul_assoc,s.stripe_eq]
  rw [v]
  refine (h.second.replicate (fun t ↦ f.item t.1 t.2.1 t.2.2)).congr ?_ ?_
  · rintro ⟨σ,μ,x⟩
    simp only [item,boundary_pair,row]
    simpa only [Fintype.prod_prod_type_right,stems] using
      ((f.layout σ μ).entry false).prod_comp (fun i ↦ f.m.stem (μ i) (s.pair σ x i))
  · rintro ⟨σ,μ,x⟩
    rw [Fintype.prod_sum,pathSum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [lateStamp, kernel, Stamp.term_sum, map_prod, ← Finset.prod_mul_distrib]
    rfl

theorem batch₁ (h : f.m.Batches) :
    Accurate s.D s.A s.V (s.B^1010)
      (fun t : s.Addr × s.External ↦ ∏ i, s.ideal (s.pair t.1 t.2 i))
      (fun t ↦ ∑ μ, (f.early μ).term * sc (f.stems t.1 μ t.2)) := by
  rw [show s.V = card s.Raw*s.p by rw [Base.V,Fintype.card_fin]]
  refine (h.first.replicate (fun t ↦ s.pair t.1 t.2)).congr (fun _ ↦ rfl) ?_
  intro t
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [early,stems,Stamp.term_sum,map_prod, ← Finset.prod_mul_distrib]

theorem early_tame (μ) :
    Tame ((s.R₁^3+1)*s.V) (2^(f.early μ).exponent) := by
  have a := f.early_le μ (.inr false)
  have b := f.early_le μ (.inr true)
  exact Tame.two (by unfold Stamp.exponent Stamp.pos Stamp.neg; omega)

theorem side_sc (b) (x) : side (C:=Bool) b (sc x) = sc x := by
  change side b (AddMonoidAlgebra.single 0 x) = _
  rw [side_single,map_zero]; rfl

theorem combine_poly (σ μ x) :
    side false (f.early μ).term * side true (f.pathSum σ μ x) =
    ∑ ν, (f.stamp σ μ ν).term * sc (f.kernel σ μ ν x) := by
  simp_rw [pathSum,map_sum,map_mul,side_sc,Finset.mul_sum,stamp,
    Stamp.term_zip,mul_assoc]

/-- Combined batch, address still given. -/
theorem merged (h : f.m.Batches) :
    Accurate s.D s.A s.V (s.B^1005)
      (fun t : s.Addr × s.External ↦ ∏ i, s.ideal (s.pair t.1 t.2 i))
      (fun t ↦ ∑ μ, ∑ ν, (f.stamp t.1 μ ν).term * sc (f.kernel t.1 μ ν t.2)) := by
  have hc : card s.First ≤ 2^(1*s.V) := by
    rw [s.first_card]
    exact Nat.pow_le_pow_right (by decide) (by kit_bounds s)
  have one := (f.batch₁ h).mono (v' := s.V) (r' := s.B^1005+1) le_rfl (by kit_bounds s)
  have both := (f.batch₂ h).combine (r' := s.B^1005) (by kit_bounds s)
    (fun (t : s.Addr × s.External) μ ↦ (t.1,μ,t.2))
    (fun _ μ ↦ (f.early μ).f) (fun _ μ ↦ 2^(f.early μ).exponent)
    (fun _ μ ↦ f.early_tame μ) hc (by kit_bounds s (unfold := [late])) one
  exact both.congr (fun _ ↦ rfl)
    (fun _ ↦ Finset.sum_congr rfl fun μ _ ↦ f.combine_poly _ μ _)

theorem accurate (h : f.m.Batches) :
    Accurate s.D s.A s.V (s.B^1001)
      s.target (fun x ↦ Report.poly (fun r ↦ f.closed r x)) := by
  have hc : card s.Addr ≤ 2^(1*s.V) :=
    s.addr_card.trans (Nat.pow_le_pow_right (by decide) (by kit_bounds s))
  have endgame := (f.merged h).contract (r' := s.B^1001) (b:=0)
    (fun x σ ↦ (σ,x)) (fun x σ ↦ test (s.Correct x σ))
    (fun _ _ ↦ by rw [zero_mul]; exact Tame.dig (test_dig _)) hc
    (by kit_bounds s)
  refine endgame.congr s.target_sum fun x ↦ ?_
  simp only [closed,Report.poly_push,report_stamp,Fintype.sum_prod_type,
    Finset.mul_sum,term,map_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..

/-! Price -/

/-- Total up path prices. -/
def fee (σ μ) (ν : s.Second) :=
  ∑ a, f.m.cost (f.color σ μ a) (f.row σ μ a) (ν a)

/-- Number of exceptional paths. -/
def bad (σ μ) :=
  pop (fun a ↦ decide (f.color σ μ a = none))

theorem bad_cost (σ μ) :
    f.bad σ μ * (s.B*s.p) ≤ s.R := by
  have h : f.bad σ μ ≤ card s.F.Profile := (f.layout σ μ).bad
  kit_bounds s [h]

theorem bad_eq (σ μ) :
    (∑ a, if f.color σ μ a = none then (s.B : ℝ)*s.p else 0) =
      f.bad σ μ * ((s.B : ℝ)*s.p) := by
  rw [bad,pop,Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split <;> simp [*]

theorem base_fee (s : Kit) :
    (∑ _a : s.Stripe, (8*(s.k : ℝ)*s.M*s.r*s.p + s.v)*s.F.L) = s.stretch + s.R := by
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  unfold Base.stretch Base.cats Base.R
  rw [← s.stripe_eq]
  push_cast
  ring

theorem early_charge (σ μ) :
    ∑ a, ∑ j, ((f.m.one (f.row σ μ a j)).stamp.charge : ℝ) =
      (f.early μ).charge := by
  rw [early,Stamp.charge_sum,Nat.cast_sum]
  simpa only [row,Fintype.sum_prod_type_right] using
    ((f.layout σ μ).entry false).sum_comp (fun i ↦ ((f.m.one (μ i)).stamp.charge : ℝ))

theorem late_charge (σ μ ν) :
    ∑ a, ((f.m.two (f.color σ μ a) (ν a)).stamp.charge : ℝ) =
      (f.lateStamp σ μ ν).charge := by
  rw [lateStamp,Stamp.charge_sum,Nat.cast_sum]

theorem fee_eq (σ μ ν) :
    f.fee σ μ ν =
      s.stretch + s.R - f.traffic σ μ ν +
        s.B * (f.report σ μ ν).stamp.charge +
        f.bad σ μ * ((s.B : ℝ)*s.p) := by
  simp only [fee,Material.cost,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    traffic,Nat.cast_sum]
  rw [bad_eq,base_fee, ← Finset.mul_sum,Finset.sum_add_distrib,
    early_charge,late_charge,report_stamp,stamp,Stamp.charge_zip,Nat.cast_add]

theorem fee_le (σ μ ν) :
    f.fee σ μ ν ≤ s.price (f.report σ μ ν) - s.R := by
  rw [fee_eq,Base.price]
  let r := f.report σ μ ν
  have hc : ∑ c, (r.f c : ℝ) = r.stamp.charge :=
    (Nat.cast_sum _ _).symm
  rw [hc]
  have charge : (s.B : ℝ)*r.stamp.charge ≤ (s.B : ℝ)^100*r.stamp.charge :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.B ≤ s.B^100 by kit_bounds s))
      (Nat.cast_nonneg _)
  have bill : (r.enabled : ℝ)*s.R ≤ f.traffic σ μ ν + 9*(s.R : ℝ) := by
    exact_mod_cast f.enabled_le σ μ ν
  have cap : f.bad σ μ * ((s.B : ℝ)*s.p) ≤ s.R := by exact_mod_cast f.bad_cost σ μ
  linarith only [charge,bill,cap,
    Nat.cast_nonneg (α:=ℝ) (f.traffic σ μ ν),Nat.cast_nonneg (α:=ℝ) s.R]

theorem kernel_cheap (h : f.m.Priced) (σ μ ν) :
    Cheap (s.fmt s.Cat) (f.fee σ μ ν) (f.kernel σ μ ν) :=
  Cheap.prod fun a ↦ (h _ _ _).pre _ (f.boundary_morph σ μ a)

theorem addr_cheap (s : Kit) (σ) :
    Cheap (s.fmt s.Cat) 0 (fun x ↦ test (s.Correct x σ)) := by
  refine Cheap.of_local (p:=0) fun x y h ↦ ?_
  rw [Base.fmt_agrees] at h
  rw [Correct,Correct,h.1 rfl]

theorem per_history (h : f.m.Priced) (r) (i : s.Hist) :
    Cheap (s.fmt s.Cat) (s.price r - s.R)
      (fun x ↦ if f.report i.1 i.2.1 i.2.2 = r then f.term i x else 0) := by
  split
  · subst r
    exact ((addr_cheap s _).mul (f.kernel_cheap h _ _ _)).mono
      (by rw [zero_add]; exact f.fee_le ..)
  · exact Cheap.zero

theorem price (h : f.m.Priced) (r) :
    Cheap (s.fmt s.Cat) (s.price r) (f.closed r) := by
  refine (fmt_sum s.hist_card (f.per_history h r)).mono ?_
  rw [sub_add]
  exact sub_le_self _ (sub_nonneg.mpr (by exact_mod_cast s.entropy_cost))

public theorem lower (b : f.m.Batches) (p : f.m.Priced) :
    f.Lower :=
  ⟨f.accurate b,f.price p⟩

end
end BSD.Flat.Dim.Layer.Kit.Factory

end OAI.NumberTheory.BirchSwinnertonDyer
