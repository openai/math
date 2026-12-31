module

public import OAI.ArithmeticGeometry.Langlands.Pack.FF.Robust
public import OAI.ArithmeticGeometry.Langlands.Pack.FF.Layers
public import OAI.ArithmeticGeometry.Langlands.Pack.Ledger
public import OAI.ArithmeticGeometry.Langlands.Pack.Spill
import OAI.ArithmeticGeometry.Langlands.Pack.FF.Machines
import OAI.ArithmeticGeometry.Langlands.Pack.Escarp
import OAI.ArithmeticGeometry.Langlands.Pack.Ledger.Tipping
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Function-field caps

Whether we are in the Paper 7 (tight: spill forces low LCM cost) or
Paper 8 (wider depth budget) case, rule out sweeping configurations
of poles. This yields fixed ceilings as in the number case.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.FF.Atlas
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands NumberTheory.Langlands
open Filter Real

variable {K k E : Type} [NontriviallyNormedField K] [Field k] [Field E]
    [Algebra (RatFunc k) E] (a : Atlas k E)

@[expose] public section

def ledger (t : Seq E) : Ledger a.ι (Letter k) where
  r := tariff k
  bill i p := a.tag (t p 1) i

def lev (t : Seq E) (x : a.ι × Place k) (p : Nat.Primes) :=
  level x.2 (a.coord x.1 (t p 1))

def Volley (t : Seq E) (tight : Prop) (N : ℕ) (c : Bell) (T : ℝ) (d : ℕ) : Prop :=
  (tight → c.around N T ⊆ window T) ∧
    ∃ i station upper weak, Layers station upper weak d ∧
      (∀ q ∈ c.station, station (a.coord i (t q 1))) ∧
      ∀ q ∈ c.around N T, upper (a.coord i (t q 1)) ∧
        (stamp q ≤ T-2*c.w → weak (a.coord i (t q 1)))

structure Block [CharZero E] [Algebra k E]
    (b : PhaseBase K) (s : Seq K) (t : Seq E) (tight : Prop) (N : ℕ) : Prop where
  world : World b s k t
  cheap : tight → (a.ledger t).Cheap Set.univ
  count : 2 ≤ N
  no : ∀ (I : Type) (U : UFrame I) (T : I → ℝ) (p : I → Pad K),
    Deep U T p → Far U T p s (2*a.dim) →
    (tight → ∀ᶠ i in U.f, (p i).depth ≤ 2*a.fee * (p i).size) →
    ¬ Sweep (¬tight) U T b s N p

theorem one_B (t : Seq E) (T) : 1 ≤ a.B t T := peak_one ..

theorem first_height (t : Seq E) (p) : (a.H (t p 1) : ℝ) ≤ a.B t (stamp p) :=
  a.le_B ⟨one_pos, (tau_one p).le⟩

end

theorem fee_pos : 0 < a.fee := by linarith only [a.fee_lower, a.dim_lower]

variable [CharZero k] [CharZero E] [Algebra k E] [IsScalarTower k (RatFunc k) E]
    {t : Seq E} {s : Seq K} {b : PhaseBase K}

theorem fit (h : World b s k t) : (a.ledger t).Fit (a.B t) where
  mono := peak_mono _
  one := a.one_B t
  bound i p := (a.tag_cost _ i).trans (a.first_height t p)
  poly := (a.doubles h).poly

omit [CharZero k] in
theorem spill (h : World b s k t) : (a.ledger t).CanSpill (a.B t) b s := by
  have fp := a.fee_pos
  refine ⟨2*a.fee, by positivity, fun T ε _ =>
    ⟨1, ∅, le_rfl, by simp [(exp_pos _).le], fun x _ => ?_, ?_⟩⟩
  · change 1 ≤ ((root x).natDegree:ℝ)
    exact_mod_cast root_deg x
  intro i c v M _ _ hB hw hn
  have mp := (a.one_B _ _).trans hB
  have incl : band (T-1) (T+1) ⊆ window T :=
    band_mono (by linarith) (by linarith)
  have spot : a.Spot (fun p => t p 1) (band (T-1) (T+1)) M :=
    ⟨mp, fun _ hp => (a.le_B (band_range (incl hp))).trans hB,
     _, hw, fun _ hp j => (a.ledger t).bill_le j (incl hp)⟩
  obtain ⟨σ,valid,eq⟩ := (paired h).spill spot i v
  refine ⟨σ,valid,?_⟩
  have pos : 0 < c.amount (tariff k) := v.positive
  have mp' := lt_of_lt_of_le one_pos mp
  rw [eq, abs_of_nonneg (by positivity)]
  change _ ≤ _ / c.amount (tariff k)
  change c.amount (tariff k) ≤ M at hn
  exact div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left hn fp.le]) pos.le

public theorem block (h : World b s k t)
    (no : NoDeep True b s ∨ (NoSpill b s ∧ NoTight b s)) :
    ∃ (tight : Prop) (N : ℕ), a.Block b s t tight N := by
  rcases no with hh | ⟨hs,ht⟩
  · obtain ⟨N,hn,no⟩ := hh (2*a.dim) (by linarith only [a.dim_lower])
    refine ⟨False, N, h, False.elim, hn, fun I U T p dp far _ => ?_⟩
    simpa using no I U T p dp far
  · obtain ⟨N,hn,no⟩ := ht (2*a.fee) (by linarith only [a.fee_lower, a.dim_lower])
    refine ⟨True, N, h, fun _ => (a.spill h).cheap (a.fit h) hs,
      hn, fun I U T p dp _ price => ?_⟩
    simpa using no I U T p dp (price trivial)

variable {a} {tight : Prop} {N : ℕ}

omit [CharZero k] in
theorem fire (h : World b s k t)
    (c : Bell) (T S W : ℝ) (d : ℕ)
    (ht : N + 10 ≤ T) (hl : 1 ≤ log T) (hs : 2*T ≤ S)
    (bf : a.B t S ≤ W) (bw : W ≤ exp (4*T))
    (crude : (a.ledger t).price (band 0 (2*T)) ≤ exp (4*T))
    (price : tight → (a.ledger t).price (window T) ≤ W)
    (v : c.Valid T)
    (vol : a.Volley t tight N c T d) :
    ∃ (p : Pad K) (B : Box K) (cost : ℝ),
      p.Valid ∧ p.linear ∧ c.Plays N T b s p ∧
      (exp (T^2) ≤ p.g ∧ p.margin = p.g ∧
        (p.layers:ℝ) ≤ W * log T / d + 1 ∧ 1 ≤ d) ∧
      (0 < p.size ∧ p.size ≤ p.g^2 ∧
        0 < p.depth ∧ p.depth ≤ 2*a.fee * exp (4*T) * p.size) ∧
      (0 < B.m ∧ 0 < cost ∧ log T * cost ≤ a.fee * B.m ∧
        0 < B.err ∧ B.err ≤ exp (-(T^2)) * B.m) ∧
      (tight → p.depth ≤ 2*a.fee * p.size) ∧
      B.Valid ∧ p.size ≤ B.m ∧ B.m ≤ 2*a.dim*p.size ∧ 4*B.m ≤ p.depth ∧
      (∀ x, p.shift x ∈ B.pts) ∧
      ∀ q ∈ band 0 S, B.Small p.depth cost (s q 1) B.carrier := by
  obtain ⟨near,i,station,upper,weak,layers,here,there⟩ := vol
  let Y := c.station ∪ c.around N T
  have incl : Y ⊆ band 0 (2*T) := by
    have step : 10*N*c.w ≤ T := by
      linarith only [mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg (α := ℝ) N), ht,
        Nat.cast_nonneg (α := ℝ) N]
    exact Finset.union_subset
      (v.time.trans (band_mono (by linarith) (by linarith [v.le])))
      (Finset.sdiff_subset.trans (band_mono (by linarith) (by linarith)))
  have sub : tight → Y ⊆ window T := fun htight =>
    Finset.union_subset
      (v.time.trans (band_mono (by linarith) (by linarith [v.le]))) (near htight)
  let F := a.B t S
  let M := max F ((a.ledger t).price Y)
  have fp : 1 ≤ F := a.one_B ..
  have far q (hq : q ∈ band 0 S) : (a.H (t q 1) : ℝ) ≤ F := a.le_B (band_range hq)
  have spot : a.Spot (fun q => t q 1) Y M :=
    ⟨le_max_of_le_left fp,
      fun q hq => le_max_of_le_left (far q (band_mono le_rfl hs (incl hq))),
      (a.ledger t).total Y, le_max_right .., fun _ hq j => (a.ledger t).bill_le j hq⟩
  have upper_bound : M ≤ exp (4*T) :=
    max_le (bf.trans bw) (((a.ledger t).price_mono incl).trans crude)
  have tight_bound (htight : tight) : M ≤ W :=
    max_le bf (((a.ledger t).price_mono (sub htight)).trans (price htight))

  have wp := fp.trans bf
  have wp' := lt_of_lt_of_le one_pos wp
  have lp := lt_of_lt_of_le one_pos hl
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr layers.1
  let L := ⌈W * log T / d⌉₊
  let n := (L:ℝ)*d
  have lpos : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have lcost : (L:ℝ) ≤ W * log T / d + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have width : W * log T ≤ n := (div_le_iff₀ dp).mp (Nat.le_ceil _)
  have width' : W ≤ n := (le_mul_of_one_le_right wp'.le hl).trans width
  have np := wp'.trans_le width'

  obtain ⟨u,p,B,valid,linear,cnt,scale,gu,mg,size,sz,depth,box,fits,fits',boxcost,
      err,covers,small,read⟩ :=
    (paired h).pad spot fp far (exp_pos (-(T^2)))
      (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ..))) (exp (T^2)) lpos layers i
  have up := lt_of_lt_of_le (exp_pos _) (scale.trans gu)
  have fee := a.fee_pos
  change p.size = n*u at size
  change p.depth = a.fee*(n+M)*u at depth
  have depth_le (r : ℝ) (rp : 1 ≤ r) (m : M ≤ n*r) :
      p.depth ≤ 2*a.fee*r*p.size := by
    have e := add_le_add (le_mul_of_one_le_right np.le rp) m
    rw [depth,size]
    calc
      _ ≤ a.fee*(n*r+n*r)*u := by gcongr
      _ = _ := by ring

  refine ⟨p,B,_,valid,linear,?_,⟨scale,mg,by rwa [cnt],layers.1⟩, ?_, ?_, ?_,
          box,fits,fits',boxcost,covers,small⟩
  · intro j
    obtain ⟨θ,permits,test⟩ := read j
    refine ⟨θ,permits,fun q hq => ?_, fun q hq => ?_⟩
    · exact (test q (Finset.mem_union_left _ hq)).1 (here q hq)
    · obtain ⟨_,stop,late⟩ := test q (Finset.mem_union_right _ hq)
      exact ⟨late (there q hq).1, fun e => stop ((there q hq).2 e)⟩
  · have mp := lt_of_lt_of_le one_pos spot.1
    exact ⟨by rw [size]; positivity, sz, by rw [depth]; positivity,
      depth_le _ (wp.trans bw)
        (upper_bound.trans (le_mul_of_one_le_left (exp_pos _).le (wp.trans width')))⟩
  · have us : u ≤ p.size := size ▸ le_mul_of_one_le_left up.le (wp.trans width')
    have fpos := lt_of_lt_of_le one_pos fp
    refine ⟨box.pos, by positivity, ?_, lt_of_lt_of_le one_pos box.slack,
      err.trans (mul_le_mul_of_nonneg_left (us.trans fits) (exp_pos _).le)⟩
    calc
      _ = a.fee * (F * log T * u) := by ring
      _ ≤ a.fee * (W * log T * u) := by gcongr
      _ ≤ a.fee * (n*u) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (size.ge.trans fits) fee.le
  · intro htight
    simpa using depth_le 1 le_rfl (by simpa using (tight_bound htight).trans width')

variable {I : Type} {U : UFrame I} {T : I → ℝ}

-- A far comparator can reach T log T at little extra cost.
theorem stretch (h : World b s k t) (ht : Huge (U.cls T)) :
    Subpower (U.cls T) (U.cls (fun i => a.B t (T i * log (T i)) / a.B t (T i))) := by
  obtain ⟨e,g⟩ := (a.doubles h).stretch
  have step : ∀ᶠ i in U.f, T i ≤ T i * log (T i) := by growth [ht]
  have bd := ((at_large ht g).and step).mono fun _ hi => hi.1 _ hi.2
  have bp : ∀ᶠ i in U.f, 1 ≤ a.B t (T i) ∧ 1 ≤ a.B t (T i * log (T i)) :=
    Eventually.of_forall fun _ => ⟨a.one_B .., a.one_B ..⟩
  growth [ht, bd, bp]

public theorem Block.noVolley (blk : a.Block b s t tight N)
    {c : I → Bell} {d : I → ℕ}
    (run : Bell.Run U T c)
    (vol : ∀ᶠ i in U.f, a.Volley t tight N (c i) (T i) (d i))
    (reach : Bell.Dense U T c ∨
      (¬tight ∧ (∀ᶠ i in U.f, (c i).w = 1/100) ∧
        U.cls (fun i => a.B t (T i)) ≼ₙ U.cls (fun i => (d i : ℝ)))) :
    False := by
  let S i := T i * log (T i)
  have ht := run.huge
  have hs : Huge (U.cls S) := by growth [ht]
  have fit := a.fit blk.world
  have small : Subpower (U.cls T).exp (U.cls (fun i => a.B t (S i))) := by
    have md := fit.poly.moderate (fun _ => zero_le_one.trans (a.one_B ..)) hs
    growth [md,ht]

  -- Row budget. In tight mode, large enough to swamp window LCM cost;
  -- otherwise based only on far heights.
  obtain ⟨W,slow,bf,price,slim⟩ : ∃ W : I → ℝ,
      Subpower (U.cls T).exp (U.cls W) ∧
      (∀ i, a.B t (S i) ≤ W i) ∧
      (∀ i, tight → (a.ledger t).price (window (T i)) ≤ W i) ∧
      (¬tight → Subpower (U.cls T) (U.cls (fun i => W i / a.B t (T i)))) := by
    by_cases ti : tight
    · have cheap := blk.cheap ti I U T ht
      simp only [masked_univ] at cheap
      exact ⟨fun i => max (a.B t (S i)) ((a.ledger t).price (window (T i))),
        by growth [ht, cheap, small], fun _ => le_max_left .., fun _ _ => le_max_right ..,
        fun n => (n ti).elim⟩
    · exact ⟨_,small,fun _ => le_rfl, fun _ t => (ti t).elim, fun _ => stretch blk.world ht⟩

  have crude : ∀ᶠ i in U.f,
      (a.ledger t).price (band 0 (2*T i)) ≤ exp (4*T i) := by
    have ht' : Huge (U.cls (fun i => 2*T i)) := by growth [ht]
    filter_upwards [at_large ht' fit.crude] with i hi
    rw [show 4*T i = 2*(2*T i) by ring]
    exact hi 0
  have ready : ∀ᶠ i in U.f, N + 10 ≤ T i ∧ 1 ≤ log (T i) ∧ 2*T i ≤ S i ∧
      W i ≤ exp (4*T i) := by
    rw [eventually_and, eventually_and, eventually_and]
    exact ⟨by growth [ht], by growth [ht], by growth [ht], by growth [ht,slow]⟩
  obtain ⟨p,h⟩ := witness ((ready.and (crude.and (run.valid.and vol))).mono fun i hi =>
    fire blk.world _ _ _ _ _ hi.1.1 hi.1.2.1 hi.1.2.2.1
      (bf i) hi.1.2.2.2 hi.2.1 (price i) hi.2.2.1 hi.2.2.2)
  obtain ⟨B,h⟩ := witness h
  obtain ⟨cost,h⟩ := witness h
  obtain ⟨valid,h⟩ := eventually_and.mp h
  obtain ⟨linear,h⟩ := eventually_and.mp h
  obtain ⟨plays,h⟩ := eventually_and.mp h
  obtain ⟨scale,h⟩ := eventually_and.mp h
  obtain ⟨depth,h⟩ := eventually_and.mp h
  obtain ⟨box,h⟩ := eventually_and.mp h
  obtain ⟨bound,far⟩ := eventually_and.mp h
  obtain ⟨g,scale⟩ := eventually_and.mp scale
  obtain ⟨mg,layers⟩ := eventually_and.mp scale
  have fee := a.fee_pos
  have wp : ∀ᶠ i in U.f, 1 ≤ W i := Eventually.of_forall fun i =>
    (a.one_B ..).trans (bf i)

  refine blk.no I U T p ?_ ?_ (fun ti => bound.mono fun _ hi => hi ti) (run.sweep plays ?_)
  · refine ⟨⟨ht,valid,?_,?_⟩, linear, ?_, ?_, ?_⟩
    · growth [layers, wp, slow, ht]
    · growth [g, mg, ht]
    · growth [depth, ht, fee]
    · growth [g, ht]
    · growth [g, depth, ht, fee]
  · refine ⟨S,cost,B,hs,?_,?_,?_,far⟩
    · growth [ht]
    · growth [box, ht]
    · growth [box, ht, fee]
  · rcases reach with dense | ⟨ti,w,big⟩
    · exact Or.inl dense
    · refine Or.inr ⟨ti,w,?_⟩
      have bp : ∀ᶠ i in U.f, 1 ≤ a.B t (T i) := Eventually.of_forall fun _ => a.one_B ..
      growth [layers, slim ti, wp, big, bp, ht]

public theorem Block.caps (blk : a.Block b s t tight N) :
    Caps Set.univ (a.lev t) := by
  have db := a.doubles blk.world
  refine caps_of_no_run _ db.mono (fun _ => zero_le_one.trans (db.one _)) db.poly ?_
    (timely_univ _) N blk.count ?_
  · intro x p
    refine le_trans ?_ (a.first_height t p)
    exact_mod_cast (level_le x.2 _).trans (a.ht_le _ x.1)
  intro I U T c run dense strike
  simp only [masked_univ] at strike
  have can : ∀ᶠ i in U.f, ∃ d, a.Volley t tight N (c i) (T i) d := by
    filter_upwards [strike] with i hi
    obtain ⟨⟨j,q⟩,e,h⟩ := hi
    exact ⟨_,fun _ _ hp => (h.there _ hp).1,
      j, _, _, _, layers_single q h.high, fun p hp => (h.here p hp).2,
      fun p hp => (h.there p hp).2⟩
  obtain ⟨d,vol⟩ := witness can
  exact blk.noVolley run vol (Or.inl dense)

end OAI.ArithmeticGeometry.Langlands.Pack.FF.Atlas
