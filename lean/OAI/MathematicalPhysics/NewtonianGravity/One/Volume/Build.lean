module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.MissSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Stage
public import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Defs
import OAI.MathematicalPhysics.NewtonianGravity.One.Border
import OAI.MathematicalPhysics.NewtonianGravity.TameGrowth
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.Carries
import Mathlib.MeasureTheory.Measure.Real

/-!
# Completing the construction of transfers

Paper I §ZD. Combine supplied link estimates, processor correctness and
physical step estimates to get all the through and stop steps on
the full links. We splice along dither bands, supporting
dither-assisted schedules (for Paper IV). Confine through
transfers to their respective bands and pay a small additional
loss near band boundaries.

The three parts of this file:

* Abstract gluing for bands. We don't ask for coherence between
  band partitions used for adjacent transfers. We just need the
  full-link objects to agree.
* Build each piece in **one** raw system. All the input
  estimates are available even at this fixed schedule.
* Choose the bands and splice. We can run with sufficient dither
  accuracy on each band, with only a controlled total loss after
  counting bands. Also, our spliced link at the center reduces to
  the raw link from **any** tape (important for sweeps).
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Volume

/-!
## Splicing along dither bands

Finite gluing lemmas for using possibly different tapes on different dither
intervals at a given step. See `join_link`, `join_step`.

* Link laws (near-uniform dither-score marginal) also apply after
  restricting to bands. Thus we can paste along a partition in the score.
* For pasting transfers we will discard the borders so dither drift can't
  take us across an interval boundary. At each edge we are free to change
  the partition.
-/

section Gluing
open Set MeasureTheory

variable {ι : Type} {d r : ℕ} {tab : Table r} {α : Type} [MeasurableSpace α]
  {L : Link ι d α}

def Link.clip (L : Link ι d α) (S : Set ℝ) : Link ι d α :=
  { L with cuts := L.band S }

/-- Inner band. -/
def inner (S : Set ℝ) (ρ : ℝ) : Set ℝ :=
  Ioo (sInf S + ρ) (sSup S - ρ)

variable {S : Set ℝ}

lemma inner_move (h : OrdConnected S) (hs : S ⊆ Icc 0 1) {ρ a b : ℝ}
    (ha : a ∈ inner S ρ) (hb : |b - a| ≤ ρ) : b ∈ S := by
  have incl : Ioo (sInf S) (sSup S) ⊆ S := by
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp
    exact (IsConnected.Ioo_csInf_csSup_subset ⟨ne, h.isPreconnected⟩
      (bddBelow_Icc.mono hs) (bddAbove_Icc.mono hs))
  apply incl
  obtain ⟨u, v⟩ := abs_le.mp hb
  constructor <;> linarith [ha.1, ha.2]

lemma inner_subset (h : OrdConnected S) (hs : S ⊆ Icc 0 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : inner S ρ ⊆ S :=
  fun _ ha => inner_move h hs ha (by simpa)

namespace Link.Valid
variable {ε : ℝ}

lemma trim (v : L.Valid tab ε)
    (conn : OrdConnected S) (hs : S ⊆ Icc 0 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    L.μ.real (L.band S \ L.band (inner S ρ)) ≤ 2 * ε + tab.flux * (2 * ρ) := by
  have sub := inner_subset conn hs hρ
  rw [measureReal_sdiff (show L.band (inner S ρ) ⊆ L.band S from
      inter_subset_inter_right _ (preimage_mono sub))
    (v.cuts_meas.inter (v.zeta_meas measurableSet_Ioo))
    (measure_ne_top_of_subset inter_subset_left v.finite)]
  have one := (abs_le.mp (v.error conn.measurableSet hs)).2
  have two := (abs_le.mp (v.error (S := inner S ρ) measurableSet_Ioo (sub.trans hs))).1
  have diff : volume.real S - volume.real (inner S ρ) ≤ 2 * ρ := by
    have up := measureReal_mono (μ := volume) (subset_Icc_csInf_csSup
      (bddBelow_Icc.mono hs) (bddAbove_Icc.mono hs)) measure_Icc_lt_top.ne
    rw [Real.volume_real_Icc] at up
    rw [inner, Real.volume_real_Ioo, sub_le_iff_le_add]
    refine up.trans (max_le ?_ (add_nonneg (mul_nonneg (by norm_num) hρ) (le_max_right ..)))
    linear_combination le_max_left (sSup S - ρ - (sInf S + ρ)) (0 : ℝ)
  linear_combination one + two + mul_le_mul_of_nonneg_left diff tab.flux_pos.le

end Link.Valid

/-- Score partition into bands. -/
structure Bands {β : Type} (b : β → Set ℝ) : Prop where
  conn i : OrdConnected (b i)
  sub i : b i ⊆ Icc 0 1
  cover ⦃x : ℝ⦄ : x ∈ Icc 0 1 → ∃ i, x ∈ b i
  unique ⦃x : ℝ⦄ ⦃i j⦄ : x ∈ b i → x ∈ b j → i = j

/-- Mass law on one band. -/
structure Link.GoodBand (L : Link ι d α) (S : Set ℝ) (tab : Table r) (ε : ℝ) : Prop where
  meas : MeasurableSet (L.band S)
  finite : L.μ (L.band S) ≠ ⊤
  error ⦃T⦄ : MeasurableSet T → T ⊆ S →
    |L.μ.real (L.band T) - tab.flux * volume.real T| ≤ ε

variable {β : Type} [Fintype β] {b : β → Set ℝ}

omit [Fintype β] in
lemma Bands.union (p : Bands b) (hz : MapsTo L.ζ L.cuts (Icc 0 1)) :
    (⋃ i, L.band (b i)) = L.cuts := by
  refine Subset.antisymm (iUnion_subset (fun _ => inter_subset_left)) ?_
  intro x hx
  obtain ⟨i, hi⟩ := p.cover (hz hx)
  exact mem_iUnion.mpr ⟨i, hx, hi⟩

lemma join_link (p : Bands b) {ε fee : ℝ}
    (hz : MapsTo L.ζ L.cuts (Icc 0 1)) (hm : Measurable L.ζ)
    (hc : MapsTo L.χ L.cuts (Icc tab.C⁻¹ tab.C))
    (pieces : ∀ i, L.GoodBand (b i) tab ε)
    (budget : Fintype.card β * ε ≤ fee) :
    L.Valid tab fee := by
  have union := p.union hz
  have cuts : MeasurableSet L.cuts := union ▸ .iUnion fun i => (pieces i).meas
  have fin : L.μ L.cuts ≠ ⊤ := by
    rw [← union]
    apply ne_top_of_le_ne_top _ (measure_iUnion_le _)
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun i _ => (pieces i).finite
  refine ⟨fin, cuts, hm, hz, hc, ?_⟩
  intro S ms hs
  let c i := b i ∩ S
  have ci i : MeasurableSet (c i) := (p.conn i).measurableSet.inter ms
  have set : (⋃ i, c i) = S := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_
    intro x hx
    obtain ⟨i, hi⟩ := p.cover (hs hx)
    exact mem_iUnion.mpr ⟨i, hi, hx⟩
  have len : volume.real S = ∑ i, volume.real (c i) := by
    rw [← measureReal_iUnion_fintype _ ci _, set]
    · exact fun _ _ h => disjoint_left.mpr fun _ x y => h (p.unique x.1 y.1)
    · exact fun _ =>
        measure_ne_top_of_subset (inter_subset_right.trans hs) measure_Icc_lt_top.ne
  have set' : L.band S = ⋃ i, L.band (c i) := by
    unfold Link.band
    rw [← set, preimage_iUnion, inter_iUnion]
  rw [len, set', measureReal_iUnion_fintype _ _ _, Finset.mul_sum, ← Finset.sum_sub_distrib]
  · refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ ε
      (fun i _ => (pieces i).error (ci i) inter_subset_left)).trans ?_)
    rwa [Finset.card_univ, nsmul_eq_mul]
  · exact fun _ _ h => disjoint_left.mpr fun _ x y => h (p.unique x.2.1 y.2.1)
  · exact fun i => cuts.inter (hm (ci i))
  · exact fun _ => measure_ne_top_of_subset inter_subset_left fin

/-- Through domains from distinct bands map to cuts with disjoint
dither bands on the target link. So we retain not just volume
preservation per patch, but also injectivity on the union. -/
lemma join_step [Fintype ι] (p : Bands b) {m : Mass ι} {L' : Link ι d α}
    {G : Album r} {e : Edge} {q ε fee : ℝ} {past : Bool} {i i' : ι}
    (hz : MapsTo L.ζ L.cuts (Icc 0 1)) (fin : L.μ L.cuts ≠ ⊤)
    (pieces : ∀ j, ∃ w : Step α, w.Valid m (L.clip (b j)) (L'.clip (b j)) tab G e q past i i' ε)
    (budget : Fintype.card β * ε ≤ fee) :
    ∃ w : Step α, w.Valid m L L' tab G e q past i i' fee := by
  classical
  choose part ok using pieces
  let f (x : α) :=
    if h : ∃ j, x ∈ (part j).through then (part h.choose).send x else x
  have send {j x} (hx : x ∈ (part j).through) : f x = (part j).send x := by
    have h : ∃ j, x ∈ (part j).through := ⟨j, hx⟩
    rw [show f x = _ from dite_eq_left h,
      p.unique ((ok _).through_cuts h.choose_spec).2 ((ok _).through_cuts hx).2]
  let S := ⋃ j, (part j).through
  let T := ⋃ j, (part j).miss
  have carries j : Carries L.μ L'.μ f (part j).through :=
    (ok j).carries.congr (fun _ hx => (send hx).symm)
  have maps {j x} (hx : x ∈ (part j).through) : f x ∈ L'.band (b j) := by
    rw [send hx]
    exact (ok j).maps hx
  have inj : InjOn f S := by
    intro x hx y hy h
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    obtain ⟨k, hy⟩ := mem_iUnion.mp hy
    have u := (maps hx).2
    rw [h] at u
    cases p.unique u (maps hy).2
    exact (carries j).injOn hx hy h
  have loss : L.μ.real (L.cuts \ (S ∪ T)) ≤ fee := by
    let A j := L.band (b j) \ ((part j).through ∪ (part j).miss)
    have sub : L.cuts \ (S ∪ T) ⊆ ⋃ j, A j := by
      rintro x ⟨hx, h⟩
      obtain ⟨j, hj⟩ := p.cover (hz hx)
      refine mem_iUnion.mpr ⟨j, ⟨hx, hj⟩, ?_⟩
      rintro (u | u)
      · exact h (.inl (mem_iUnion.mpr ⟨j, u⟩))
      · exact h (.inr (mem_iUnion.mpr ⟨j, u⟩))
    have small := measure_ne_top_of_subset
      (show (⋃ j, A j) ⊆ L.cuts from iUnion_subset fun _ _ hx => hx.1.1) fin
    refine (measureReal_mono sub small).trans ((measureReal_iUnion_fintype_le A).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => (ok j).loss)).trans ?_
    rwa [Finset.card_univ, nsmul_eq_mul]
  refine ⟨⟨S, f, T⟩, ?_, ?_, ?_, Carries.iUnion carries inj, loss, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro x hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
  · exact ((ok j).through_cuts hx).1
  · exact (maps hx).1
  · exact ((ok j).miss_cuts hx).1
  · exact (ok j).miss_below hx
  · dsimp only
    rw [send hx]
    exact (ok j).through_next hx
  · dsimp only
    rw [send hx]
    exact (ok j).drift hx
  · dsimp only
    rw [send hx]
    exact (ok j).dither hx
  · dsimp only
    rw [send hx]
    exact (ok j).segment hx
  · exact (ok j).signal hx
  · dsimp only
    rw [send hx]
    exact (ok j).past_signal hx

end Gluing

/-!
## The individual transfers

Freeze the song (ghost), the query, and a band on which processing has its
dither guard and the link data agree with the intended mix. We give the
contribution of the band to the spliced system.

See `offer`: transport on the inner band, cutting off a bit more
than the dither can possibly drift on steps farther out. (Order
of transfer is always chronological, even for this outward argument;
we trim at the source.)
-/

open Set Filter MeasureTheory Problem
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord

variable {P : Problem}

section Pieces

/-!
### Budgeting errors

As powers of h⁻¹:

* Step score drift better than 40th power; the listening guard in
  the program asks for stability on the 60th-power scale.
* Trim wider than both the drift sum and that guard: 36th power.
* With full-link price error of 30th-power order we can charge all
  trims and other losses on one band at the 29th-power rate.
* Multiply by the number of bands (O(h^7)); comfortably within
  the 20th-power final allowance.
-/

def fee (q : P.Query) := ((q.h : ℝ) ^ 29)⁻¹

def trim (q : P.Query) := ((q.h : ℝ) ^ 36)⁻¹

/-- Bit depth in the processor listening guard. -/
def depth (q : P.Query) := 7 * q.h.size

def base (q : P.Query) := q.x.c + (edge q.i).i

@[mk_iff margin_iff]
structure Margin (q : P.Query) : Prop where
  gap : 0 < q.next.gap
  guard : ((q.next.h : ℝ) ^ 60)⁻¹ + q.next.gap ≤ trim q
  see : tolerance (base q) ≤ trim q
  drift : q.next.gap ≤ changeBound (base q)
  drift_trim : q.next.gap ≤ trim q
  delay : q.priceError + q.next.gap / 4 ≤ err (base q)
  loss : (2 * q.priceError + P.link.mass * (2 * trim q)) + (q.priceError + q.next.L⁻¹) ≤ fee q
  cost_link : 2 ^ (depth q.next) * q.priceError ≤ err q.h
  cost_step : 2 ^ (depth q.next) * fee q ≤ err (base q)
  price : q.priceError ≤ err q.h

lemma sizes (q : P.Query) :
    base q ≤ q.h ∧ q.h ≤ base q + 1 ∧
    q.next.h ≤ q.h + 1 ∧ q.h ≤ q.next.h + 1 := by
  change _ ≤ q.x.c + q.i.natAbs ∧ q.x.c + q.i.natAbs ≤ _ ∧
    q.x.c + (q.i + 1).natAbs ≤ q.x.c + q.i.natAbs + 1 ∧
    q.x.c + q.i.natAbs ≤ q.x.c + (q.i + 1).natAbs + 1
  unfold base
  cases q.i with
  | ofNat n =>
    change _ + n ≤ _ ∧ _ ≤ _ + n + 1 ∧ _
    rw [Int.ofNat_eq_natCast]
    omega
  | negSucc n =>
    change _ + n ≤ _ ∧ _ ≤ _ + n + 1 ∧ _
    omega

lemma exp_depth : ∀ᶠ q in P.queries, (2 : ℝ) ^ depth q ≤ (2 * q.h : ℝ) ^ 7 := by
  filter_upwards [P.tendsto_h.eventually (eventually_gt_atTop 0)] with q h
  unfold depth
  rw [mul_comm, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  norm_cast
  have hp := Nat.size_pos.mpr h
  have lo : 2 ^ (q.h.size - 1) ≤ q.h :=
    not_lt.mp fun he => (show q.h.size - 1 < q.h.size by omega).not_ge (Nat.size_le.mpr he)
  nth_rw 1 [← Nat.sub_add_cancel hp]
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ lo

lemma margins : ∀ᶠ q in P.queries, Margin q := by
  simp only [margin_iff, Query.gap, trim, tolerance, changeBound, err, Query.priceError, fee]
  growth [P.tendsto_h, sizes (P := P), P.tendsto_next.eventually exp_depth,
    (((P.sep_h_u.trans P.sep_u_a).trans P.sep_a_L).comp_tendsto P.tendsto_next),
    P.tendsto_L.comp P.tendsto_next]

/-- Successful digital passage also preserves group statistics
to better than guard accuracy. -/
def Careful (q : P.Query) : Prop :=
  ∀ x ∈ q.success, x.1.gr ∈ Gr.rim _ → (q.exec x).1.gr ∈ Gr.rim _ →
    |(q.exec x).score - x.score| ≤ q.gap / 4 ∧
    |(q.exec x).delay - x.delay| ≤ q.gap / 4

lemma careful (hd : P.GoodDigital) : ∀ᶠ q in P.queries, Careful q := by
  unfold Careful
  apply OAI.MathematicalPhysics.NewtonianGravity.One.Link.every
  intro α l q x s h
  let g := fun i => (x i).1.gr
  let g' := fun i => ((q i).exec (x i)).1.gr
  have hm : Tiny l (fun i => (q i).h) (fun i => g' i - g i) :=
    (hd.drift s.query h).fst.fst.scale
      ((((P.sep_h_u.trans P.sep_u_a).trans P.sep_a_L).comp_tendsto s.query).subscale)
  obtain ⟨K, hk⟩ := Gr.lip_of_smooth (Gr.time_smooth (d := P.D.d))
  have small : ∀ᶠ i in l,
      500 * dist (g' i) (g i) ≤ (q i).gap / 4 ∧
      K * dist (g' i) (g i) ≤ (q i).gap / 4 := by
    simp only [dist_eq_norm, Query.gap]
    growth [hm, P.tendsto_h.comp s.query]
  exact small.mono fun i he h₁ h₂ =>
    ⟨(Gr.dye_lip _ _).trans he.1, (hk.dist_le_mul _ h₂ _ h₁).trans he.2⟩

/-!
### Freeze one transfer

At a query q the transfer means flight, possible past shift,
then processing (at q.next). For a raw candidate at fixed ghost,
take the whole core on which processing succeeds as domain. Split
it by the requested quota, into future misses and through transfers.
We can cost this before restricting to a band.

These transfers only have to land as intended when processing
has its listening guard. In that case the quota split is enforced:
miss lands on shifted track; through lands on track with next
score still beyond the quota threshold.
-/

def entered (q : P.Query) := P.link.core q ∩ q.input ⁻¹' q.next.success

def transfer (q : P.Query) : Step (Tile P.D) where
  through := entered q ∩ {x | q.decision ≤ x.score}
  miss := entered q ∩ {x | x.score < q.decision}
  send := q.output

structure Loaded (ε C : ℝ) (q : P.Query) : Prop where
  valid : q.x.Valid
  cost : Margin q
  care : Careful q.next
  here : P.link.At q
  there : P.link.At q.next
  phys : PhysicalAt ε C q
  cpu : P.engine.Step q.next
  pos : 0 < q.x.c
  works : ∀ x ∈ P.link.core q, q.input x ∈ q.next.success →
    q.next.listens (P.link.arrive q x).1.gr.zeta →
    (x.score < q.decision → q.next.unshift (q.output x) ∈ P.link.track q.next) ∧
    (q.decision ≤ x.score → q.output x ∈ P.link.track q.next)

namespace Loaded

variable {ε C : ℝ} {q : P.Query} (h : Loaded ε C q) {x : Tile P.D}

lemma past_input (hp : q.next.past = true) (x) :
    q.input x = q.next.shiftPast (P.link.arrive q x) := ite_eq_left hp

lemma reg_input (hp : q.next.past = false) (x) :
    q.input x = P.link.arrive q x := ite_eq_right (Bool.eq_false_iff.mp hp)

lemma input_fst (q : P.Query) (x) :
    (q.input x).1 = (P.link.arrive q x).1 := by
  cases hp : q.next.past
  · rw [reg_input hp]
  · rw [past_input hp]; rfl

include h

lemma cuts (hx : x ∈ entered q) : x ∈ P.link.track q :=
  h.here.sub hx.1

lemma input_carries :
    Carries q.flux q.next.flux q.input (P.link.core q) := by
  have hc := h.here.carries.mono h.here.core h.here.sub
  cases hp : q.next.past
  · exact hc.congr (fun x _ => (reg_input hp x).symm)
  · exact (h.phys.shift_carries.comp hc (fun _ _ => trivial)).congr
      (fun x _ => (past_input hp x).symm)

lemma eligible (hx : x ∈ P.link.track q) : q.input x ∈ q.next.eligible := by
  cases hp : q.next.past
  · rw [reg_input hp]; exact (h.here.passage hx).dst.eligible
  · rw [past_input hp]; exact h.phys.shift_eligible hx

lemma carries :
    Carries q.flux q.next.flux q.output (transfer q).through := by
  have hc : Carries q.flux q.next.flux q.output (entered q) :=
    h.cpu.carries.comp_inter h.input_carries
  have hm : Measurable (Tile.score (D := P.D)) :=
    Gr.continuous_dye.measurable.comp measurable_fst.fst.fst
  exact hc.mono (hc.measurableSet.inter (measurableSet_le measurable_const hm)) inter_subset_left

lemma loss :
    q.flux.real (P.link.track q \ ((transfer q).through ∪ (transfer q).miss)) ≤
      q.priceError + q.next.L⁻¹ := by
  let A := P.link.track q \ P.link.core q
  let B := P.link.core q ∩ q.input ⁻¹' (q.next.eligible \ q.next.success)
  have fin : q.flux (A ∪ B) ≠ ⊤ :=
    measure_ne_top_of_subset (union_subset sdiff_subset (inter_subset_left.trans h.here.sub))
      h.here.finite
  have cost : q.flux.real B ≤ q.next.L⁻¹ := by
    rw [measureReal_def]
    apply (ENNReal.toReal_le_of_le_ofReal (inv_nonneg.mpr q.next.L_pos.le))
    rw [h.input_carries.measure_preimage]
    exact (measure_mono inter_subset_right).trans h.cpu.loss
  refine le_trans (measureReal_mono ?_ fin)
    ((measureReal_union_le ..).trans (add_le_add h.here.loss cost))
  rintro x ⟨hx, hbad⟩
  by_cases hc : x ∈ P.link.core q
  · refine Or.inr ⟨hc, h.eligible hx, fun hs => hbad ?_⟩
    rcases le_or_gt q.decision x.score with l | l
    · exact Or.inl ⟨⟨hc, hs⟩, l⟩
    · exact Or.inr ⟨⟨hc, hs⟩, l⟩
  · exact Or.inl ⟨hx, hc⟩

omit h in
lemma guard_arith {q g x y z : ℝ} (pg : 0 < g) (le : q ≤ x)
    (guard : g ≤ |x - q|) (dye : 4 * |x - y| ≤ g) (care : |z - y| ≤ g / 4) :
    q < x ∧ q < z := by
  rw [abs_of_nonneg (sub_nonneg.mpr le)] at guard
  constructor
  · linarith
  · linarith [le_abs_self (x - y), neg_le_abs (z - y)]

lemma forward (hx : x ∈ (transfer q).through)
    (hy : q.output x ∈ P.link.track q.next) :
    (q.decision < x.score ∧ q.decision < (q.output x).score) ∧
    |(q.output x).delay - x.delay| ≤ err (base q) ∧
    |(q.output x).score - x.score| ≤ q.next.gap := by
  have s := h.here.passage (h.cuts hx.1)
  have t := h.there.passage hy
  have rim : (q.input x).1.gr ∈ Gr.rim _ := by
    rw [input_fst]
    exact Gr.patch_rim s.dst.patch
  obtain ⟨hue, time⟩ := h.care _ hx.1.2 rim (Gr.patch_rim t.src.patch)
  unfold Tile.score at hue
  unfold Tile.delay at time
  rw [input_fst] at hue time
  refine ⟨?_, ?_, ?_⟩
  · exact guard_arith h.cost.gap hx.2 (h.here.guard hx.1.1) s.dither hue
  · exact (abs_sub_le ..).trans ((add_le_add time s.drift).trans
      ((add_comm ..).le.trans h.cost.delay))
  · refine (abs_sub_le _ (P.link.arrive q x).score _).trans ?_
    refine (add_le_add_left hue _).trans ?_
    rw [abs_sub_comm]
    linarith only [s.dither, h.cost.gap]

lemma not_past (hx : x ∈ (transfer q).miss) : q.next.past = false := by
  have hd : 0 < q.decision := (h.here.passage (h.cuts hx.1)).src.score.1.trans_lt hx.2
  have hi : ¬ q.next.i ≤ 0 := by
    intro hi
    rw [Query.decision, Int.toNat_of_nonpos hi, h.valid.quota.zero] at hd
    exact lt_irrefl _ hd
  rw [Query.past, decide_eq_false hi, Bool.false_and]

end Loaded

lemma load (hd : P.GoodDigital) (hl : P.Linked) (hp : P.Physical)
    (hg : P.Programmed) (ε : ℝ) (hε : ε ∈ Ioo 0 1) :
    ∃ (prog : P.Outer → ℕ) (B : P.Outer → ℝ),
      ∀ᶠ q in P.queries, q.x.prog = prog q.o → ∀ C ≥ B q.o, Loaded ε C q := by
  obtain ⟨B, hB⟩ := hp ε hε
  obtain ⟨prog, works⟩ := hg
  refine ⟨prog, B, ?_⟩
  filter_upwards [P.query_valid, margins, P.tendsto_next.eventually (careful hd),
    hl.local_properties, P.tendsto_next.eventually hl.local_properties, hB,
    P.tendsto_next.eventually hd.step,
    P.query_x.eventually (P.run_c.eventually (eventually_gt_atTop 0)), works]
    with q hv hm hc h₁ h₂ hp' cpu pos ok hprog C hC
  exact ⟨hv, hm, hc, h₁, h₂, hp' C hC, cpu, pos, ok hprog⟩

/-! ### Partitioning by the dither reading -/

def album (x : P.Run) : Album P.r :=
  ⟨x.song.toTheme, x.c, fun ξ => x.o.test.sched x.z x.c (Echo.ghost P.m x.z ξ)⟩

def tune (q : P.Query) (ξ : ℝ) : P.Query :=
  q.withGhost (Echo.ghost P.m q.x.z ξ)

def raw (q : P.Query) : Link P.D.Body P.D.d (Tile P.D) where
  cuts := P.link.track q
  μ := q.flux
  point := q.point
  ζ := Tile.score
  χ := Tile.delay

/-- Spliced station. Actual track, density and point selected by dither.
Only its pairing with the adjacent station will require choosing a
common partition. -/
def mix (q : P.Query) : Link P.D.Body P.D.d (Tile P.D) where
  cuts := {x | x ∈ P.link.track (tune q x.score)}
  μ := volume.withDensity (fun x => ENNReal.ofReal ((tune q x.score).density x.1))
  point x := (tune q x.score).point x
  ζ := Tile.score
  χ := Tile.delay

/-- Throughout S, raw station can on this band act as mixed,
with intended cues. -/
structure Uniform (q : P.Query) (S : Set ℝ) : Prop where
  track ξ : ξ ∈ S → P.link.track (tune q ξ) = P.link.track q
  density ξ : ξ ∈ S → (tune q ξ).density = q.density
  point ξ : ξ ∈ S → (tune q ξ).point = q.point
  V ξ : ξ ∈ S → (tune q ξ).V = q.V
  time ξ : ξ ∈ S → (tune q ξ).time = q.time

/-- Compatibility of a table with all runs at this outer choice. -/
structure Fit (P : Problem) (o : P.Outer) (tab : Table P.r) : Prop where
  wide : 100 ≤ tab.C
  flux : tab.flux = P.link.mass
  center : tab.center = 1
  pad : tab.pad = P.link.pad
  timing : ∀ (s : Song P.r), s.toTheme = P.theme o.k → ∀ e,
    tab.edgeDur s e = (P.blueprint o.k).time P.sep s.tape e

variable {tab : Table P.r} {q : P.Query} {S : Set ℝ}

lemma score_measurable (P : Problem) : Measurable (Tile.score (D := P.D)) :=
  Gr.continuous_dye.measurable.comp measurable_fst.fst.fst

lemma Fit.chi (b : Fit P q.o tab) (l : P.link.At q)
    {x} (hx : x ∈ P.link.track q) :
    x.delay ∈ Icc tab.C⁻¹ tab.C := by
  rw [← one_div]
  exact Icc_subset_Icc (one_div_le_one_div_of_le (by norm_num) b.wide) b.wide
    (l.passage hx).src.delay

lemma Fit.valid (b : Fit P q.o tab) (l : P.link.At q) :
    (raw q).Valid tab q.priceError := by
  refine ⟨l.finite, l.track, score_measurable P, fun _ hx => (l.passage hx).src.score,
    fun _ hx => b.chi l hx, ?_⟩
  intro S m h
  rw [b.flux]
  exact l.law m h

namespace Uniform
variable (u : Uniform q S)
include u

lemma band {T : Set ℝ} (h : T ⊆ S) :
    (mix q).band T = (raw q).band T := by
  ext x
  change x ∈ P.link.track (tune q x.score) ∧ x.score ∈ T ↔
    x ∈ P.link.track q ∧ x.score ∈ T
  by_cases hx : x.score ∈ T
  · rw [u.track _ (h hx)]
  · simp [hx]

lemma flux (m : MeasurableSet S) :
    (mix q).μ.restrict (Tile.score ⁻¹' S) = q.flux.restrict (Tile.score ⁻¹' S) :=
  restrict_withDensity_congr _ (score_measurable P m) (fun x hx => by
    rw [u.density _ hx])

lemma measure (m : MeasurableSet S) {A} (h : A ⊆ Tile.score ⁻¹' S) :
    (mix q).μ A = q.flux A := by
  have e := Measure.restrict_apply' (score_measurable P m) (t := A) (μ := (mix q).μ)
  rw [u.flux m, Measure.restrict_apply' (score_measurable P m),
    inter_eq_self_of_subset_left h] at e
  exact e.symm

lemma goodBand (hm : MeasurableSet S) (hs : S ⊆ Icc 0 1)
    (b : Fit P q.o tab) (l : P.link.At q) :
    (mix q).GoodBand S tab q.priceError := by
  constructor
  · rw [u.band Subset.rfl]
    exact l.track.inter (score_measurable P hm)
  · rw [u.band Subset.rfl, u.measure hm (A := (raw q).band S) inter_subset_right]
    exact measure_ne_top_of_subset inter_subset_left l.finite
  · intro T c h
    rw [u.band h, measureReal_def, u.measure hm (A := (raw q).band T)
      (inter_subset_right.trans (preimage_mono h))]
    exact (b.valid l).error c (h.trans hs)

lemma cue (ξ) (h : ξ ∈ S) :
    let s := (album q.x).play ξ
    s.V q.i = q.V ∧ s.T q.i = q.song.T q.i ∧ s.D q.i = q.song.D q.i := by
  let s := (album q.x).play ξ
  have e : s.V q.i = q.song.V q.i := u.V ξ h
  change _ ∧ s.T q.i = _ ∧ s.D q.i = _
  refine ⟨e, ?_, ?_⟩
  · rw [Song.T, e]; rfl
  · rw [Song.D, e]; rfl

lemma point_mix {x} (hx : x.score ∈ S) :
    (mix q).point x = q.point x :=
  congrFun (u.point _ hx) x

end Uniform

lemma Uniform_univ (u : Uniform q univ) : mix q = raw q := by
  have cuts : (mix q).cuts = (raw q).cuts := by
    simpa only [Link.band, preimage_univ, inter_univ] using u.band Subset.rfl
  have flux : (mix q).μ = q.flux := by
    simpa only [preimage_univ, Measure.restrict_univ] using u.flux MeasurableSet.univ
  have point := funext fun x => u.point_mix (x := x) (mem_univ _)
  exact Link.mk.injEq .. |>.mpr ⟨cuts, flux, point, rfl, rfl⟩

/-!
### The offer

We can therefore make a per-band offer of transfers, with one
extra cost only: we trim to that band's sufficiently wide interior.
Even for a tiny band this works (it may just trim away everything).
The band assumptions are on *all* dither values in it:
in particular we can replay physical data as needed throughout.

Proof of `step` below: a departure cut on the transfer or miss
track after trimming ensures listening guard on arrival.
So, in particular, through transfers land on track, hence
have small dither drift, hence remain in this band (even if
not in its trimmed interior). The trim and the score drift
also allow for interpreting physical data at all nearby songs
within tolerance.
-/

def offer (q : P.Query) (S : Set ℝ) : Step (Tile P.D) where
  send := q.output
  through := (transfer q).through ∩ Tile.score ⁻¹' inner S (trim q)
  miss := (transfer q).miss ∩ Tile.score ⁻¹' inner S (trim q)

structure SameBand (tab : Table P.r) (q : P.Query) (S : Set ℝ) : Prop where
  fit : Fit P q.o tab
  load : Loaded tab.recession tab.C q
  here : Uniform q S
  there : Uniform q.next S
  conn : OrdConnected S
  sub : S ⊆ Icc 0 1
  ghost ξ : ξ ∈ S →
    (Echo.ghost P.m q.x.z ξ).take (depth q.next) = q.x.ghost.take (depth q.next)

namespace SameBand
variable (b : SameBand tab q S) {x : Tile P.D}
include b

lemma inner_mem (h : x.score ∈ inner S (trim q)) : x.score ∈ S :=
  inner_subset b.conn b.sub (by unfold trim; positivity) h

lemma listens (hx : x ∈ entered q) (hs : x.score ∈ inner S (trim q)) :
    q.next.listens (P.link.arrive q x).1.gr.zeta := by
  intro ξ hξ
  have hd := (b.load.here.passage (b.load.cuts hx)).dither
  have close : |ξ - x.score| ≤ trim q := by
    refine (abs_sub_le _ (P.link.arrive q x).score _).trans ?_
    refine le_trans (add_le_add hξ ?_) b.load.cost.guard
    rw [abs_sub_comm]
    linarith only [hd, b.load.cost.gap]
  have h := inner_move b.conn b.sub hs close
  exact ⟨b.sub h, b.ghost _ h⟩

lemma maps (hx : x ∈ (offer q S).through) :
    q.output x ∈ P.link.track q.next :=
  (b.load.works x hx.1.1.1 hx.1.1.2 (b.listens hx.1.1 hx.2)).2 hx.1.2

lemma stop (hx : x ∈ (offer q S).miss) :
    q.next.unshift (q.output x) ∈ P.link.track q.next :=
  (b.load.works x hx.1.1.1 hx.1.1.2 (b.listens hx.1.1 hx.2)).1 hx.1.2

lemma lands (hx : x ∈ (offer q S).through) :
    (q.output x).score ∈ S :=
  inner_move b.conn b.sub hx.2
    ((b.load.forward hx.1 (b.maps hx)).2.2.trans b.load.cost.drift_trim)

lemma carries : Carries (mix q).μ (mix q.next).μ q.output (offer q S).through := by
  have hc : Carries q.flux q.next.flux q.output (offer q S).through :=
    b.load.carries.mono (b.load.carries.measurableSet.inter
      (score_measurable P measurableSet_Ioo)) inter_subset_left
  refine ⟨hc.measurableSet, hc.embedding, ?_⟩
  intro T hT m
  rw [b.there.measure b.conn.measurableSet, b.here.measure b.conn.measurableSet]
  · exact hc.measure_image' hT m
  · exact fun _ hx => b.inner_mem (hT hx).2
  · rintro _ ⟨_, hx, rfl⟩
    exact b.lands (hT hx)

lemma loss :
    (mix q).μ.real ((mix q).band S \ ((offer q S).through ∪ (offer q S).miss)) ≤ fee q := by
  rw [b.here.band Subset.rfl, measureReal_def, b.here.measure b.conn.measurableSet]
  swap
  · exact fun _ hx => hx.1.2
  have trim_loss := (b.fit.valid b.load.here).trim b.conn b.sub
    (ρ := Volume.trim q) (by unfold trim; positivity)
  rw [b.fit.flux] at trim_loss
  refine le_trans (measureReal_mono ?_ ?_) ((measureReal_union_le ..).trans
    ((add_le_add trim_loss b.load.loss).trans b.load.cost.loss))
  · rintro x ⟨hx, bad⟩
    by_cases h : x.score ∈ inner S (Volume.trim q)
    · right
      refine ⟨hx.1, ?_⟩
      rintro (r | r)
      · exact bad (.inl ⟨r, h⟩)
      · exact bad (.inr ⟨r, h⟩)
    · exact Or.inl ⟨hx, fun r => h r.2⟩
  · exact measure_ne_top_of_subset (union_subset (fun _ h => h.1.1) sdiff_subset) b.load.here.finite

lemma travels (hx : x ∈ (offer q S).through) (hp : q.next.past = false)
    (ξ) (hs : ξ ∈ S) :
    Travels P.m tab ((album q.x).play ξ) (edge q.i)
      ((mix q).point x) ((mix q.next).point (q.output x)) x.delay (P.t.bin 0) (P.t.bin 1) := by
  let g := (album q.x).play ξ
  have time : tab.edgeDur g (edge q.i) = q.time := by
    rw [b.fit.timing g rfl]
    exact b.here.time _ hs
  rw [b.here.point_mix (b.inner_mem hx.2), b.there.point_mix (b.lands hx)]
  unfold Travels
  rw [src_edge, (b.here.cue _ hs).2.1, (b.here.cue _ hs).2.2, time]
  dsimp only
  intro nc
  have seg := b.load.phys.segment (b.load.cuts hx.1.1)
  rw [← Loaded.reg_input hp] at seg
  obtain ⟨t, ht, m, e, v, hv, hline⟩ := seg hx.1.1.2 (b.maps hx) nc
  have up := err_anti (show 0 < base q from Nat.add_pos_left b.load.pos _) (sizes q).1
  refine ⟨t, ht, m, e.trans up, v, hv, fun _ hu => ?_⟩
  have l := hline _ hu
  exact ⟨⟨l.far, l.pair.trans up⟩, fun k => (l.transverse k).trans
    (mul_le_mul_of_nonneg_right up (diameter_nonneg _))⟩

lemma signal (hx : x ∈ (offer q S).miss) :
    let g := (album q.x).play x.score
    Miss.NoCollision P.m ((mix q).point x) →
    Miss.Signal P.m .future tab.C (g.T (edge q.i).src) (g.V (edge q.i).src) ((mix q).point x) := by
  have hm := b.inner_mem hx.2
  dsimp only
  rw [b.here.point_mix hm, src_edge, (b.here.cue _ hm).1, (b.here.cue _ hm).2.1]
  have go := b.load.phys.signal (b.load.cuts hx.1.1)
  rw [← Loaded.reg_input (b.load.not_past hx.1)] at go
  exact go hx.1.1.2 (b.stop hx)

lemma signalPast (hx : x ∈ (offer q S).through) (hp : q.next.past = true) :
    let g := (album q.x).play x.score
    let y := (mix q.next).point (q.output x)
    Miss.NoCollision P.m y →
    Miss.Signal P.m .past tab.C (g.T (edge q.i).dst) (g.V (edge q.i).dst) y := by
  have hm := b.inner_mem hx.2
  have cue := b.there.cue _ hm
  dsimp only
  rw [b.there.point_mix (b.lands hx), dst_edge]
  change _ → Miss.Signal _ _ _ ((album q.next.x).play _ |>.T q.next.i)
    ((album q.next.x).play _ |>.V q.next.i) _
  rw [cue.1, cue.2.1]
  have go := b.load.phys.signalPast (b.load.cuts hx.1.1)
  rw [← Loaded.past_input hp] at go
  exact go hx.1.1.2 (b.maps hx)

lemma from_here {x} (hx : x ∈ entered q) (h : x.score ∈ inner S (Volume.trim q)) :
    x ∈ (mix q).band S := by
  rw [b.here.band Subset.rfl]
  exact ⟨b.load.cuts hx, b.inner_mem h⟩

lemma step :
    ∃ w : Step (Tile P.D),
      w.Valid P.m ((mix q).clip S) ((mix q.next).clip S) tab (album q.x)
        (edge q.i) q.decision q.next.past (P.t.bin 0) (P.t.bin 1) (fee q) := by
  refine ⟨offer q S, {
    through_cuts := fun _ h => b.from_here h.1.1 h.2
    maps := ?_
    miss_cuts := fun _ h => b.from_here h.1.1 h.2
    carries := b.carries
    loss := b.loss
    miss_below := fun _ h => h.1.2
    through_next := fun _ h => (b.load.forward h.1 (b.maps h)).1
    drift := fun _ h => (b.load.forward h.1 (b.maps h)).2.1
    dither := fun _ h => (b.load.forward h.1 (b.maps h)).2.2.trans b.load.cost.drift
    segment := fun _ h hp _ _ close => b.travels h hp _
      (inner_move b.conn b.sub h.2 (close.trans b.load.cost.see))
    signal := fun _ h => b.signal h
    past_signal := fun _ h hp => b.signalPast h hp
  }⟩
  intro x hx
  change _ ∈ (mix q.next).band S
  rw [b.there.band Subset.rfl]
  exact ⟨b.maps hx, b.lands hx⟩

end SameBand

end Pieces

/-! ## Making the splice -/

/-!
### Sufficient bit depth for replay

Link and layout construction may use fixed-multiple lookahead
beyond the current index. But ghost depths for those lookaheads
are eventually (on our filter) within the bit budget reserved.
So any ghost giving the right bits, through this query's or the
next query's required depth, can equally well be used here
for the data covered by replay.

Center query is special: no bits needed there for replay, thanks to
the exponentially delayed start of ghosting. Thus we will not need
a special sweep estimate with pieces.
-/

def close (q : P.Query) (τ : Ghost) : Prop :=
  q.i = 0 ∨
  τ.take (depth q) = q.x.ghost.take (depth q) ∨
  τ.take (depth q.next) = q.x.ghost.take (depth q.next)

lemma agrees {τ τ' : Ghost} {k c j} (le : ghostDepth c j ≤ k)
    (h : τ.take k = τ'.take k) : τ.label c j = τ'.label c j := by
  unfold Ghost.label
  rw [← Ghost.take_take τ le, ← Ghost.take_take τ' le, h]

lemma enough (B : Three.Knobs → ℕ) :
    ∀ᶠ q in P.queries, ∀ τ, close q τ →
      τ.label q.x.c (B q.k * q.n) = q.x.ghost.label q.x.c (B q.k * q.n) := by
  have db (f : P.Outer → ℕ) : ∀ᶠ q in P.queries, ghostBits (f q.o * q.h) ≤ depth q :=
    P.at_h (F := fun o h => ghostBits (f o * h) ≤ 7 * h.size)
      (Eventually.of_forall fun o => Echo.depth_le _)
  let f (o : P.Outer) := B o.k * P.l o.k
  have early : ∀ᶠ q in P.queries, f q.o * q.x.c < 2 ^ q.x.c := by
    apply P.at_c (F := fun o c => f o * c < 2 ^ c)
    refine Eventually.of_forall fun o => ?_
    have lim := (isLittleO_pow_const_const_pow_of_one_lt 1 one_lt_two).const_mul_left (f o : ℝ)
    refine (lim.eventuallyLT_norm_of_eventually_pos
      (Eventually.of_forall fun _ => norm_pos_iff.mpr (by positivity))).mono fun c h => ?_
    rw [pow_one, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
    exact_mod_cast h
  filter_upwards [early, db f, P.tendsto_next.eventually
      ((db (fun o => f o * 2)).and (P.tendsto_h.eventually (eventually_ge_atTop 1)))]
    with q he dh ⟨dn, pn⟩ τ h
  have eq : B q.k * q.n = f q.o * q.h := (Nat.mul_assoc ..).symm
  rw [eq]
  rcases h with h | h | h
  · have : q.h = q.x.c := by
      change _ + q.i.natAbs = _
      rw [h]; rfl
    simp [Ghost.label, this, ghostDepth, he.not_ge, Ghost.take]
  · exact agrees ((ghostDepth_le ..).trans dh) h
  · refine agrees ?_ h
    refine (ghostDepth_mono _ ?_).trans ((ghostDepth_le ..).trans dn)
    rw [Nat.mul_assoc _ 2]
    apply Nat.mul_le_mul_left (f q.o)
    have := (sizes q).2.2.2
    omega

def Mirror (q : P.Query) : Prop :=
  ∀ S : Set ℝ, (∀ ξ ∈ S, close q (Echo.ghost P.m q.x.z ξ)) → Uniform q S

lemma mirrors (hr : P.link.Replays) (hs : P.Replicates) : ∀ᶠ q in P.queries, Mirror q := by
  obtain ⟨B, hb⟩ := hr
  obtain ⟨C, hc⟩ := hs
  filter_upwards [hb, hc, enough B, enough C] with q hb hc b c S h
  exact ⟨fun ξ hξ => (hb _ (b _ (h ξ hξ))).1,
    fun ξ hξ => (hb _ (b _ (h ξ hξ))).2.2,
    fun ξ hξ => (hb _ (b _ (h ξ hξ))).2.1,
    fun ξ hξ => (hc _ (c _ (h ξ hξ))).V,
    fun ξ hξ => (hc _ (c _ (h ξ hξ))).time⟩

/-! ### Use the band offers -/

structure All (tab : Table P.r) (x : P.Run) : Prop where
  fit : Fit P x.o tab
  any (i : ℤ) (τ : Ghost) :
    let q := Query.mk (x.withGhost τ) i
    Loaded tab.recession tab.C q ∧ Mirror q

def band (q : P.Query) (w : List.Vector Bool (depth q.next)) : Set ℝ :=
  {ξ ∈ Icc 0 1 | (Echo.ghost P.m q.x.z ξ).take (depth q.next) = w.1}

lemma bands (q : P.Query) : Bands (band q) where
  conn _ := Echo.ordConnected_ghost ..
  sub _ _ h := h.1
  cover _ h := ⟨⟨_, Ghost.length_take ..⟩, h, rfl⟩
  unique _ _ _ h h' := Subtype.ext (h.2.symm.trans h'.2)

namespace All
variable {tab : Table P.r} {q : P.Query} (a : All tab q.x)
include a

lemma load : Loaded tab.recession tab.C q :=
  (a.any q.i q.x.ghost).1

/-- Freeze one ghost per band, just for this edge.
Use replay at both ends. -/
lemma pieces (w) :
    ∃ τ, SameBand tab (q.withGhost τ) (band q w) := by
  have hit : ∃ τ : Ghost, ∀ ξ ∈ band q w,
      (Echo.ghost P.m q.x.z ξ).take (depth q.next) = τ.take (depth q.next) := by
    rcases (band q w).eq_empty_or_nonempty with empty | ⟨ξ, h⟩
    · rw [empty]; exact ⟨default, fun _ h => h.elim⟩
    · exact ⟨Echo.ghost P.m q.x.z ξ, fun _ hy => hy.2.trans h.2.symm⟩
  obtain ⟨τ, hit⟩ := hit
  exact ⟨τ, a.fit, (a.any q.i τ).1,
    (a.any q.i τ).2 _ (fun _ h => Or.inr (Or.inr (hit _ h))),
    (a.any q.next.i τ).2 _ (fun _ h => Or.inr (Or.inl (hit _ h))),
    (bands q).conn w, (bands q).sub w, hit⟩

lemma valid : (mix q).Valid tab (err q.h) := by
  refine join_link (bands q) ?_ (score_measurable P) ?_ ?_
    (ε := q.priceError) ?_
  · intro x hx
    have h : x ∈ P.link.track (tune q x.score) := hx
    exact ((a.any q.i _).1.here.passage h).src.score
  · intro x hx
    exact Fit.chi (q := tune q x.score) a.fit (a.any q.i _).1.here hx
  · intro w
    obtain ⟨_, b⟩ := a.pieces w
    exact b.here.goodBand b.conn.measurableSet b.sub b.fit b.load.here
  · rw [card_vector, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    exact a.load.cost.cost_link

lemma step :
    ∃ w : Step (Tile P.D),
      w.Valid P.m (mix q) (mix q.next) tab (album q.x)
        (edge q.i) q.decision q.next.past (P.t.bin 0) (P.t.bin 1) (err (base q)) := by
  refine join_step (bands q) a.valid.zeta_mem a.valid.finite (ε := fee q) ?_ ?_
  · intro j
    obtain ⟨_, b⟩ := a.pieces j
    exact b.step
  · rw [card_vector, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    exact a.load.cost.cost_step

lemma silent (hi : q.i = 0) : mix q = raw q :=
  Uniform_univ ((a.any q.i q.x.ghost).2 _ (fun _ _ => Or.inl hi))

end All

lemma threshold_dst {q : ℕ → ℝ} (h : Quota q) (e : Edge) :
    threshold q e = q e.dst.toNat := by
  rcases e with ⟨_ | _, i⟩
  · rw [Edge.dst_future, Int.toNat_natCast]
    rfl
  · rw [Edge.dst_past, Int.toNat_of_nonpos (neg_nonpos.mpr (Int.natCast_nonneg _)), h.zero]
    rfl

lemma turn_dst (x : P.Run) (e : Edge) :
    turn x.p e = (Problem.Query.mk x e.dst).past := by
  rcases e with ⟨_ | _, i⟩ <;> simp [turn, Problem.Query.past]

lemma pack (x : P.Run) (hb : P.BlueprintsAt x.k (P.blueprint x.k)) {tab : Table P.r} (a : All tab x) :
    HasSystem P.m tab (album x) x.q x.p (P.m.vol (.joint x.E x.J)) := by
  let q (i : ℤ) := Query.mk x i
  choose w ok using fun i => All.step (q := q i) a
  refine ⟨Tile P.D, inferInstance, ⟨{
    link := fun i => mix (q i)
    step := fun e => w e.src
    valid := fun i => All.valid a
    i := P.t.bin 0
    i' := P.t.bin 1
    ne := fun h => zero_ne_one (Sum.inl.inj (P.t.lab.injective h))
    visits := ?_
    transfer := ?_
    window := ?_
    sweep := ?_
  }⟩⟩
  · intro s k
    obtain ⟨j, hj⟩ := P.station_name k
    refine (hb.strong.visits s j).mono fun n hn y hy => ?_
    rw [hj, ← hn, ← congrArg ((album x).c + ·) (s.natAbs_enc n)]
    exact (a.any (s.enc n) (Echo.ghost P.m x.z y.score)).1.phys.visit hy
  · intro e
    have t := ok e.src
    have eq : edge (q e.src).i = e := Edge.edge_src _
    rw [base, eq] at t
    rw [threshold_dst (All.load (q := q 0) a).valid.quota, turn_dst, Edge.dst_eq]
    exact t
  · rw [All.silent a rfl]
    intro δ h
    have f := All.load (q := q 0) a
    rw [a.fit.pad, a.fit.center]
    exact (sub_le_sub_left f.cost.price _).trans (f.here.window h)
  · rw [All.silent a rfl]
    have s := (All.load (q := q 0) a).phys.sweep rfl
    rw [Song.T, Song.D, Song.V_zero] at s ⊢
    exact s

/-! ### A table for the whole outer choice -/

lemma fit (o : P.Outer) (hb : P.BlueprintsAt o.k (P.blueprint o.k))
    (hl : P.Linked) (ε B : ℝ) :
    ∃ tab, Fit P o tab ∧ tab.recession = ε ∧ B ≤ tab.C := by
  obtain ⟨D, hd, f, hf, h⟩ := hb.strong.times
  let C := max 100 (max D B)
  have hw : 100 ≤ C := le_max_left ..
  have he : D ≤ C := (le_max_left ..).trans (le_max_right ..)
  let tab : Table P.r :=
    { recession := ε
      C := C
      one_le := le_trans (by norm_num) hw
      dur := f
      dur_mem := fun _ _ _ => Icc_subset_Icc (inv_anti₀ hd he) he (hf ..)
      flux := P.link.mass
      flux_pos := hl.mass_pos
      center := 1
      center_pos := zero_lt_one
      pad := P.link.pad
      pad_pos := hl.pad_pos }
  exact ⟨tab, ⟨hw, rfl, rfl, rfl, fun s hs e => (h s hs e).symm⟩, rfl,
    (le_max_right ..).trans (le_max_right ..)⟩

/-! ### The run envelope includes arbitrary bounded joints -/

lemma for_level {o : P.Outer} {prog : ℕ} {F : P.Run → Prop}
    (hf : ∀ᶠ x in o.fiber, F x) (B : ℝ) :
    ∀ᶠ c in atTop, ∀ (E : ℝ) (J : Biv P.D.d), ‖(E, J)‖ ≤ B →
      centeredInput E J ∈ o.test.good → Quota (o.test.stop (centeredInput E J) c) →
      F ⟨o, c, prog, E, J, default⟩ := by
  have lim := tendsto_pow_atTop_atTop_of_one_lt ((P.theme o.k).one_lt_R (P.l_pos o.k))
  filter_upwards [o.eventually_fiber.mp hf, eventually_ge_atTop prog,
    lim.eventually ((tendsto_rpow_atTop P.margin.δpos).eventually (eventually_ge_atTop B))]
    with c hc hp h E J hj good quota
  refine hc _ ⟨rfl, rfl, good, hp, ?_, quota⟩
  rw [Song.L_zero]
  exact hj.trans h

/-!
### Put together

Use the loaded and mirror properties simultaneously for all query
indices and ghosts, take the program provided at this outer choice,
then allow the whole bounded set of central levels.
-/

open Filter in
/-- All systems for each outer choice (design and test) on the filter. -/
@[expose] public def Result (P : Problem) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ o in P.outer,
    SystemsForTest (d := P.D.d) P.m (P.theme o.k) o.test ε

public theorem stage :
    ∀ P : Problem, P.Blueprints → P.GoodDigital → P.Linked → P.Physical →
      P.Programmed → P.Replicates → Result P := by
  intro P hb hd hl hp hg hs ε hε
  obtain ⟨prog, B, loaded⟩ := load hd hl hp hg ε hε
  have all := P.eventually_run.mp
    (P.eventually_queries.mp (P.query_all_ghost (loaded.and (mirrors hl.replay hs))))
  filter_upwards [P.outer_k.eventually hb, all] with o hb' hall
  obtain ⟨tab, hf, he, le⟩ := fit o hb' hl ε (B o)
  refine ⟨tab, he, fun K => ?_⟩
  filter_upwards [for_level (prog := prog o) hall K] with c hc E J hj good quota
  apply pack (Problem.Run.mk o c (prog o) E J default) hb'
  refine ⟨hf, fun i τ => ?_⟩
  have hm := hc E J hj good quota i τ
  dsimp only
  rw [he]
  exact ⟨hm.1 rfl tab.C le, hm.2⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Volume
