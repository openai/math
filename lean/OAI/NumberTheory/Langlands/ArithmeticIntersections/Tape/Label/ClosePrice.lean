module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThinWire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalDebt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition

/-!
# Early box credit pays both ways

For strips matched across a bin, the evaluated gap from the
specialization of the thicker-strip kernel to that of the thinner
is bounded by **early frequency** debt. If the thinner strip is
at late frequency, its own debt still charges to early debt because
crossing maps are epic.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open _root_.MeasureTheory Packet TimeGroup Multiplicative
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}

variable {p : Nat.Primes} {h : P.Eval p → G}
variable [LengthComplete R.G] [EvalRank]

namespace ValidAt

variable (v : l.ValidAt p h) (i : l.Interpolates)
include v i
variable {w : ℝ}

omit [LengthComplete R.G] i in
lemma len_sp (e : P.Eval p) (a b) (A : R.Bundle) (X : A.Cut) :
    e.len (P.sp p a b A X).obj = width a b * rk X := by
  have := v.tape.places.spec v.mem
  exact e.len_sp (P.spec p) ..

omit [LengthComplete R.G] i in
lemma len_top (e : P.Eval p) (a b) (A : R.Bundle) :
    e.len (⊤ : Sb (P.reduce p a b A.obj)).obj = width a b * A.rank := by
  rw [← v.tape.places.sp_top v.mem,v.len_sp,Sb.rk_top]
  rfl

lemma debt_plus (e : P.Eval p) {f : Profile G} (fit : f.mass ≤ w) (a b) :
    l.evalDebt p w a b f e + e.gap ⊤ (l.actual p w a b f) =
      width a b * t.mult * f.mass := by
  have hw := (mass_nonneg _).trans fit
  rw [v.evalDebt_eq hw,spKernel,Place.Eval.gap,top_inf_eq,v.len_top,v.len_sp,
    v.tape.rank hw,i hw,max_eq_left (sub_nonneg.mpr fit)]
  ring

lemma debt_profile_mono (e : P.Eval p) {f g : Profile G} (fit : g.mass ≤ w)
    (le : f ≤ g) (a b) :
    l.evalDebt p w a b f e ≤ l.evalDebt p w a b g e := by
  have hw := (mass_nonneg _).trans fit
  have act := (e.gap_triangle (P.isLocal ..) ⊤ (l.actual p w a b f)
    (l.actual p w a b g)).trans (add_le_add le_rfl (v.actual_eval_gap_le e hw ..))
  rw [mass_sub_of_le le] at act
  linarith only [act,v.debt_plus i e fit a b,
    v.debt_plus i e ((mass_le_mass le).trans fit) a b]

lemma debt_profile (e : P.Eval p) {B : Box L} (fit : B.mass ≤ w) (a b) :
    l.evalDebt p w a b B.profile e = e.gap ⊤ (t.evR p B w a b).range := by
  have hw := B.mass_pos.le.trans fit
  have fit' : (B.profile (G := G)).mass ≤ w := by simpa [Box.mass_profile] using fit
  have ch := v.debt_plus i e fit' a b
  have z : e.len (⊥ : Sb (P.reduce p a b (t.S B w).obj)).obj = 0 := by
    rw [← v.tape.places.sp_bot v.mem,v.len_sp,rk_bot,mul_zero]
  rw [Box.mass_profile,v.actual_profile hw,← Mor.pull_bot,
    ← e.gap_gc (P.isLocal ..) (P.isLocal ..),Mor.push_top,Place.Eval.gap,inf_bot_eq,z] at ch
  rw [Place.Eval.gap,top_inf_eq,v.len_top,v.tape.rankS]
  linarith only [ch]

lemma debt_cross (e : P.Eval p) {B C : Box L} {a b j} (c : Cross p j B C a b)
    (fit : B.mass ≤ w) (fit' : C.mass ≤ w) :
    l.evalDebt p w a b C.profile e ≤ l.evalDebt p w a b B.profile e := by
  have hw := B.mass_pos.le.trans fit
  have eq : t.evR p B w a b ≫ₐ t.cross p B C w a b = t.evR p C w a b :=
    v.tape.ev_cross v.mem c hw
  have top : (t.cross p B C w a b).push ⊤ = ⊤ := by
    rw [Mor.push_top]
    exact (v.tape.cross_epi v.mem c w).range
  rw [v.debt_profile i e fit,v.debt_profile i e fit',← eq,← Mor.push_top,Mor.seq_push,Mor.push_top,
    ← top]
  exact e.gap_push (P.isLocal ..) (P.isLocal ..) ..

end ValidAt

section geometry

omit [EvalRank]

variable {n r d : ℝ} {x y : Strip G} {bin : Packet.Cell G} {g : G}

@[expose] public section

def lifted (x : Strip G) (u : ℝ) : Profile G :=
  x.profile.right (ofAdd u,1)

def host (x : Strip G) (X : x.cell.Band L) (u : ℝ) : Box L :=
  ⟨X.I.shift u, x.age, x.pos⟩

end

lemma lifted_fit (X : x.cell.Band L) (u : ℝ) :
    lifted x u ≤ (host x X u).profile :=
  (X.shifted_le x.pos u).trans (Box.bar_le_profile _)

def pos (z : TimeGroup G) (u : ℝ) := z * (ofAdd u,1)⁻¹

lemma lifted_mem {z : TimeGroup G} {u} (hz : pos z u ∈ x.cell.set) :
    lifted x u z = x.age := by
  unfold pos at hz
  rw [lifted,right_apply,Strip.profile,Packet.Cell.strip,coe_strip,
    indicator_of_mem hz, Real.coe_toNNReal _ x.pos.le]

lemma of_lifted_pos {z : TimeGroup G} {u} (hz : 0 < lifted x u z) :
    pos z u ∈ x.cell.set := by
  by_contra h
  unfold pos at h
  rw [lifted,right_apply,Strip.profile,Packet.Cell.strip,coe_strip,
    indicator_of_notMem h] at hz
  exact lt_irrefl _ hz

def pushPoint (p : Nat.Primes) (g : G) : TimeGroup G :=
  (ofAdd (logPrime p),g)

def rot (p : Nat.Primes) (n : ℝ) (g : G) : TimeGroup G :=
  (ofAdd (logPrime p - n),g)

omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [CompactSpace G] in
lemma pos_push {zZ z : TimeGroup G} (h : zZ = z * pushPoint p g) :
    pos zZ r = pos z (r-n) * rot p n g := by
  rw [h]
  apply Prod.ext
  · apply toAdd.injective
    change z.1.toAdd + logPrime p + -r = z.1.toAdd + -(r-n) + (logPrime p - n)
    ring
  · change z.2 * g * 1⁻¹ = z.2 * 1⁻¹ * g
    simp

lemma pexp (p : Nat.Primes) : Real.exp (logPrime p) = (p : ℕ) :=
  Real.exp_log (by exact_mod_cast p.property.pos)

lemma cost_eq (p : Nat.Primes) (lo hi r : ℝ) (eq : hi = lo + logPrime p) :
    logPrime p * min (Real.exp lo) (Real.exp hi) =
      Real.exp (hi - r) * (Real.exp r * deltaPrime p) := by
  have ne : ((p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast p.property.pos.ne'
  rw [← mul_assoc (Real.exp (hi-r)),← Real.exp_add, sub_add_cancel,eq,
    min_eq_left (Real.exp_le_exp.mpr (le_add_of_nonneg_right (logPrime_pos _).le)),
    Real.exp_add, pexp, deltaPrime]
  field_simp

omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [CompactSpace G] in
lemma at_aperture {zZ z : TimeGroup G} (h : zZ = z * pushPoint p g)
    {u : ℝ} (le : d < scale (pos zZ r) * u) :
    d * (Real.exp r * deltaPrime p) ≤ u * aperture p z zZ := by
  have eq : zZ.1.toAdd = z.1.toAdd + logPrime p := h ▸ rfl
  rw [aperture,cost_eq _ _ _ r eq,← mul_assoc u]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_pos (Real.exp_pos _) (deltaPrime_positive _)).le
  rw [mul_comm]
  exact le.le

variable (mask : (rot p n g)⁻¹ ∈ bin.set)
include mask

lemma early_align (me : MatchEarly x y bin d) :
    Aligned p (pushPoint p g ^ (-1:ℤ)) (d * (Real.exp r * deltaPrime p))
      (lifted y r) (lifted x (r-n)) := by
  rw [zpow_neg,zpow_one]
  intro z hz
  have xz := of_lifted_pos hz
  have eq : z = z * (pushPoint p g)⁻¹ * pushPoint p g := by simp
  have yz : pos z r ∈ y.cell.set := by
    have hit := me.1 _ (subset_closure mask) (subset_closure xz)
    rw [pos_push (n := n) eq]
    simpa only [inv_inv] using hit
  rw [lifted_mem xz,lifted_mem yz]
  have ap (z' : TimeGroup G) : aperture p z z' = aperture p z' z := by
    rw [aperture,aperture,min_comm]
  rw [ap]
  exact at_aperture eq (me.2 _ (subset_closure yz))

lemma late_align (ml : MatchLate y x bin d) :
    Aligned p (pushPoint p g ^ (1:ℤ)) (d * (Real.exp r * deltaPrime p))
      (lifted x (r-n)) (lifted y r) := by
  rw [zpow_one]
  intro z hz
  have yz := of_lifted_pos hz
  have xz : pos z (r-n) ∈ x.cell.set := by
    have hit := ml.1 _ (subset_closure mask) (subset_closure yz)
    rw [pos_push (n := n) rfl] at hit
    simpa using hit
  rw [lifted_mem xz,lifted_mem yz]
  exact at_aperture rfl (ml.2 _ (subset_closure yz))

lemma late_cross (ml : MatchLate y x bin d) (hd : 0 < d)
    (X : x.cell.Band L) (Y : y.cell.Band L)
    {a b : ℝ} (dep : b-a = d * (Real.exp r * deltaPrime p)) :
    ∃ B ≤ host x X (r-n), Cross p 1 B (host y Y r) a b := by
  let B : Box L := ⟨Y.I.shift (r-logPrime p), x.age, x.pos⟩
  obtain ⟨s,hs⟩ := Y.in_closure ⟨le_rfl,Y.I.lt.le⟩
  obtain ⟨t,ht⟩ := Y.in_closure ⟨Y.I.lt.le,le_rfl⟩
  have sx := ml.1 _ (subset_closure mask) hs
  have tx := ml.1 _ (subset_closure mask) ht
  rw [X.eq] at sx tx
  have lo : X.I.lo < Y.I.lo + -(logPrime p-n) := sx.1.1
  have hi : Y.I.hi + -(logPrime p-n) < X.I.hi := tx.1.2
  have le : d < Real.exp (Y.I.lo) * (x.age-y.age) := ml.2 _ hs
  have dp := mul_pos (Real.exp_pos r) (deltaPrime_positive p)
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · change (_ ∧ _) ∧ x.age ≤ x.age
    refine ⟨⟨?_,?_⟩, le_rfl⟩
    · change X.I.lo + (r-n) ≤ Y.I.lo + (r-logPrime p)
      linarith only [lo]
    · change Y.I.hi + (r-logPrime p) ≤ X.I.hi + (r-n)
      linarith only [hi]
  · change Y.I.shift r = (Y.I.shift _).shift _
    rw [← Y.I.shift_add]
    congr 1
    simp
  · exact sub_pos.mp (pos_of_mul_pos_right (hd.trans le) (Real.exp_pos _).le)
  · exact sub_nonneg.mp (dep.symm ▸ (mul_pos hd dp).le)
  · rw [dep,crossDepth,mul_assoc]
    change _ ≤ (x.age-y.age) * (logPrime p * min
      (Real.exp (Y.I.lo + (r-logPrime p))) (Real.exp (Y.I.lo + r)))
    rw [cost_eq _ _ _ r (by ring),add_sub_cancel_right,← mul_assoc (x.age-y.age),
      mul_comm (x.age-y.age)]
    exact mul_le_mul_of_nonneg_right le.le dp.le

end geometry

namespace ValidAt

variable (v : l.ValidAt p h) (i : l.Interpolates)
include v i

public lemma both_paid {w n r d : ℝ} {x y : Strip G} {bin : Packet.Cell G}
    (X : x.cell.Band L) (Y : y.cell.Band L)
    (fx : x.age * X.I.len ≤ w) (fy : y.age * Y.I.len ≤ w)
    (e : P.Eval p)
    (mask : ((ofAdd (logPrime p-n),h e) : TimeGroup G)⁻¹ ∈ bin.set)
    (hd : 0 < d) {a b} (dep : b-a = d * (Real.exp r * deltaPrime p)) :
    let A := (host x X (r-n)).profile
    let E := l.evalDebt p w a b A e
    let U := l.spKernel p w a b (lifted x (r-n))
    let V := l.spKernel p w a b (lifted y r)
    (MatchEarly x y bin d → e.gap V U ≤ E) ∧
    (MatchLate y x bin d → e.gap U V ≤ E) := by
  have fit : (host x X (r-n)).mass ≤ w := by simpa [host,Box.mass] using fx
  have fit' : (host y Y r).mass ≤ w := by simpa [host,Box.mass] using fy
  have f : ((host x X (r-n)).profile (G := G)).mass ≤ w := by
    rwa [Box.mass_profile]
  have hw := (mass_nonneg _).trans f
  have loc := P.isLocal p a b (t.T w).obj
  change (rot p n (h e))⁻¹ ∈ _ at mask
  dsimp only
  constructor
  · intro me
    refine (e.gap_triangle loc _ (l.actual p w a b (lifted x (r-n))) _).trans ?_
    rw [v.sp_actual_aligned e hw (-1), zero_add]
    · exact v.debt_profile_mono i e f (lifted_fit X _) a b
    · rw [dep]
      exact early_align mask me
  · intro ml
    obtain ⟨B,hB,c⟩ := late_cross mask ml hd X Y dep
    have mono : (B.profile (G := G)) ≤ (host x X (r-n)).profile := Box.profile_mono hB
    have bf : B.mass ≤ w := by
      have le := (mass_le_mass mono).trans f
      rwa [Box.mass_profile] at le
    refine (e.gap_triangle loc _ (l.actual p w a b (lifted y r)) _).trans ?_
    rw [v.sp_actual_aligned e hw 1,zero_add]
    · refine le_trans ?_ ((v.debt_cross i e c bf fit').trans
        (v.debt_profile_mono i e f mono a b))
      exact v.debt_profile_mono i e (by rwa [Box.mass_profile]) (lifted_fit Y _) a b
    · rw [dep]
      exact late_align mask ml

end ValidAt

omit [EvalRank] in
public lemma Phase.host_price [T2Space G] [SecondCountableTopology G]
    [R.Excess] [HaveTapeRank] (v : l.Phase m)
    {w} {x : Strip G} (X : x.cell.Band L)
    (fx : x.age * X.I.len ≤ w) :
    ∃ C : ℝ, ∀ p ∈ m.retained, ∀ u a b : ℝ,
      (∫ e, l.evalDebt p w a b (host x X u).profile e ∂P.law p) ≤ C * Real.exp u := by
  obtain ⟨c,price⟩ := v.tape.price
  let H := w + c * x.age * Real.log (2 / X.I.len)
  refine ⟨t.mult * (x.age * X.I.moment) * H, fun p hp u a b => ?_⟩
  let B := host x X u
  have fit : B.mass ≤ w := by simpa [B,host,Box.mass] using fx
  have hw := B.mass_pos.le.trans fit
  have tariff : l.Tariff w B.profile ((t.S B w).deg / t.mult) := by
    refine .single (v.label.regular_profile v.tape B) B fit le_rfl ?_
    rw [qdeg, (v.label.slot_laws v.tape B w).profile, Bundle.d_bot]
    simp
  have atp : l.ValidAt p (m.h p) := ⟨v.tape,v.label,v.subset hp,v.localAt hp⟩
  rw [atp.integral_evalDebt hw]
  have charge := tariff.sum_debt_le v.label v.tape v.interpolates hw {p}
    (fun _ => a) (fun _ => b) (by simp only [Finset.mem_singleton]; rintro _ rfl; exact ⟨_,atp⟩)
  rw [Finset.sum_singleton,div_mul_cancel₀ _ v.tape.mult_pos.ne'] at charge
  refine (charge.trans (price B w)).trans_eq ?_
  simp only [B,host,Box.moment,FBand.shift_moment,FBand.shift_len,H]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
