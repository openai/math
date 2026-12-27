module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.EventsDefs
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.Order.Filter.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Matches
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Freq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Dir
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Winding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Fee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic

/-!
# Finite subdivision calculus

Many calculations may be done on a sufficiently small phase event.
Precisely, an assertion on events holds "on tiles" if there is some
finite measurable partition such that the assertion holds on every
(nonempty measurable) subset of any part of the partition. This
calculus is convenient for:

* a single calculation which needs several quantities to be constant,
  small, etc., all on the same part;
* recombining equations between operators on the whole space from
  restrictions to tiles;
* clearing tile-dependent denominators, using finiteness.

This section has no dependence on measure; "measurable" refers just to
the measurable space structure.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open Filter Set MeasureTheory

namespace BSD.P4.Surf
open SharedCat

variable {Ω : Type} [MeasurableSpace Ω]

/-- Constant on a set. -/
def Constant (s : Set Ω) {α : Sort*} (f : Ω → α) :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → f x = f y

def tiles (s : Set Ω) : Filter (Set Ω) where
  sets := { A | ∃ (α : Type) (f : SimpleFunc Ω α),
    ∀ t, MeasurableSet t → t.Nonempty → t ⊆ s → Constant t f → t ∈ A }
  univ_sets := ⟨Unit,SimpleFunc.const Ω (),by simp⟩
  sets_of_superset := by
    rintro A B ⟨α,f,h⟩ incl
    exact ⟨α,f,fun _ m n l c => incl (h _ m n l c)⟩
  inter_sets := by
    rintro A B ⟨α,f,h⟩ ⟨β,g,k⟩
    exact ⟨_,f.pair g, fun _ m n l c =>
      ⟨h _ m n l fun _ x _ y => congrArg Prod.fst (c x y),
       k _ m n l fun _ x _ y => congrArg Prod.snd (c x y)⟩⟩

variable {s s' : Set Ω} {P : Set Ω → Prop}

lemma eventually_tiles_iff : (∀ᶠ t in tiles s, P t) ↔
    ∃ (α : Type) (f : SimpleFunc Ω α),
    ∀ t, MeasurableSet t → t.Nonempty → t ⊆ s → Constant t f → P t := Iff.rfl

lemma tiles_mono (h : s' ⊆ s) : tiles s' ≤ tiles s := by
  rintro _ ⟨α,f,H⟩
  exact ⟨α,f,fun t m n l => H t m n (l.trans h)⟩

lemma tiles_basic (s : Set Ω) :
    ∀ᶠ t in tiles s, MeasurableSet t ∧ t.Nonempty ∧ t ⊆ s :=
  ⟨_, SimpleFunc.const Ω (), fun _ m n l _ => ⟨m,n,l⟩⟩

lemma tiles_simple (s : Set Ω) {α : Type} (f : SimpleFunc Ω α) :
    ∀ᶠ t in tiles s, Constant t f :=
  ⟨_,f,fun _ _ _ _ c => c⟩

lemma tiles_split (s : Set Ω) (hm : MeasurableSet s') :
    ∀ᶠ t in tiles s, t ⊆ s' ∨ Disjoint t s' := by
  classical
  filter_upwards [tiles_simple s (SimpleFunc.piecewise s' hm
    (SimpleFunc.const Ω true) (SimpleFunc.const Ω false))] with t c
  by_cases h : Disjoint t s'
  · exact .inr h
  · obtain ⟨x,xt,xs⟩ := not_disjoint_iff.mp h
    refine .inl (fun y yt => ?_)
    by_contra ys
    have := c xt yt
    simp [xs,ys] at this

lemma tiles_cover {ι : Type*} [Finite ι] (u : ι → Set Ω) (hu : ∀ i, MeasurableSet (u i))
    (hc : ∀ x ∈ s, ∃ i, x ∈ u i) :
    ∀ᶠ t in tiles s, ∃ i, t ⊆ u i := by
  filter_upwards [tiles_basic s, eventually_all.mpr fun i => tiles_split s (hu i)] with t ht h
  obtain ⟨x,xt⟩ := ht.2.1
  obtain ⟨i,xu⟩ := hc x (ht.2.2 xt)
  exact ⟨i,(h i).resolve_right (not_disjoint_iff.mpr ⟨x,xt,xu⟩)⟩

lemma tile_glue (hs : MeasurableSet s) (zero : P ∅)
    (union : ∀ ⦃s t⦄, MeasurableSet s → MeasurableSet t → Disjoint s t → P s → P t → P (s ∪ t))
    (h : ∀ᶠ t in tiles s, P t) : P s := by
  classical
  obtain ⟨α,f,H⟩ := eventually_tiles_iff.mp h
  let F (a : α) := s ∩ (f ⁻¹' {a})
  have m a : MeasurableSet (F a) := hs.inter (f.measurableSet_fiber a)
  have p a : P (F a) := by
    rcases eq_empty_or_nonempty (F a) with e|e
    · rwa [e]
    exact H _ (m _) e inter_subset_left
      (fun _ x _ y => Eq.trans x.2 (Eq.symm y.2))
  have induction_step (u : Finset α) : P (⋃ a ∈ u, F a) := by
    induction u using Finset.induction_on with
    | empty => simpa using zero
    | @insert a u h ih =>
      rw [Finset.set_biUnion_insert]
      refine union (m a) (u.measurableSet_biUnion fun i _ => m i) ?_ (p a) ih
      rw [disjoint_left]
      rintro x ⟨-,e : f x = a⟩ h'
      obtain ⟨b,hb,-,e' : f x = b⟩ := mem_iUnion₂.mp h'
      exact h ((e'.symm.trans e) ▸ hb)
  have : s = ⋃ a ∈ f.range, F a := by
    apply subset_antisymm
    · intro x hx
      rw [mem_iUnion₂]
      exact ⟨f x, f.mem_range_self x, hx, rfl⟩
    · exact iUnion₂_subset fun _ _ => inter_subset_left
  rw [this]
  exact induction_step _

variable {R : Type*} [Ring R] (E : Events Ω R)

lemma event_glue (hs : MeasurableSet s)
    (Q : R → Prop) (zero : Q 0)
    (add : ∀ ⦃a b⦄, Q a → Q b → Q (a+b))
    (h : ∀ᶠ t in tiles s, Q (E t)) : Q (E s) :=
  tile_glue hs (by rwa [E.empty])
    (fun _ _ m n d p q => E.union_of_disjoint m n d ▸ add p q)
    h

lemma event_eq (hs : MeasurableSet s) {a b : R}
    (h : ∀ᶠ t in tiles s, E t * a = E t * b) : E s * a = E s * b :=
  event_glue E hs (fun x => x * a = x * b) (by simp)
    (fun _ _ ha hb => by rw [add_mul, add_mul, ha, hb]) h

lemma eq_of_event_eq {a b : R} (h : ∀ᶠ t in tiles Set.univ, E t * a = E t * b) :
    a = b := by simpa [E.univ] using event_eq E .univ h

end BSD.P4.Surf

end

/-!
# Finite subdivision for edge transport

Take an oriented seam E in x units. Round physical cutoff at each end.
Our API permits transport either way but charges the duration fee in x
units, at x.

On any phase event s, the pointwise density profile has an envelope
`roof`. On sufficiently small events (`Surf.tiles`):
* each frequency is constant;
* in the alignment used for the two-frame calculation, the
  destination cutoff covers source cutoff and profile height, by
  `Margin`;
* degrees carrying thickness are constant. Thus their number is
  bounded by the winding bound.
* for the general fee bound: by taking the first phase-time in a
  sufficiently short interval we get the required slack for a single
  rational exponent both clearing transport on this whole profile and
  costing at most the fee on this event.
* for a crystalline free transport (single winding), profile
  concentrated in one degree.
-/

public noncomputable section

namespace BSD
open Filter MeasureTheory P2 P3 Set
open scoped Topology

variable {p : Nat.Primes}

namespace P2.Seam

variable (E : Seam)

private def bed (s : Set (PhasePair p)) (w : WeilGroup p) : Set ℝ :=
  insert 0 ((fun z => E.density z w) '' s)

private lemma bed_bounded (s : Set (PhasePair p)) (w : WeilGroup p) :
    BddAbove (bed E s w) := by
  obtain ⟨B,hB⟩ := E.bounded
  refine ⟨Real.exp (Phase.period p) * max B 0, ?_⟩
  rintro b (rfl|⟨z,-,rfl⟩)
  · exact mul_nonneg (Real.exp_nonneg _) (le_max_right ..)
  · exact mul_le_mul_of_nonneg
      (Real.exp_le_exp.mpr z.1.time_mem.2.le)
      ((le_abs_self _).trans ((hB _).trans (le_max_left ..)))
      (Real.exp_nonneg _) (le_max_right ..)

private def r (s : Set (PhasePair p)) (w : WeilGroup p) : ℝ :=
  sSup (bed E s w)

private lemma r_loc (s : Set (PhasePair p)) : IsLocallyConstant (r E s) :=
  E.density_loc_all.comp (fun f => sSup (insert 0 (f '' s)))

private lemma r_nonneg (s : Set (PhasePair p)) (w) : 0 ≤ r E s w :=
  le_csSup (bed_bounded E s w) (.inl rfl)

private lemma r_le {s : Set (PhasePair p)} {w} {b} (hb : 0 ≤ b)
    (h : ∀ z ∈ s, E.density z w ≤ b) :
    r E s w ≤ b := by
  refine csSup_le (show (bed E s w).Nonempty from ⟨0,.inl rfl⟩) ?_
  rintro b (rfl|⟨z,zs,rfl⟩)
  · exact hb
  · exact h _ zs

private lemma r_pos_imp {s : Set (PhasePair p)} {w}
    (h : r E s w ≠ 0) : ∃ z ∈ s, 0 < E.density z w := by
  by_contra! bad
  exact h (le_antisymm (r_le E le_rfl bad) (r_nonneg ..))

/-- The supremum of zero and all density profiles on an event. -/
def roof (hc : E.Compact) (s : Set (PhasePair p)) : EdgeProfile p where
  toFun := r E s
  nonneg' := r_nonneg E s
  loc' := r_loc E s
  compact' := by
    obtain ⟨K,hK,H⟩ := E.density_on_compact p hc
    refine hK.of_isClosed_subset
      ((r_loc E s {0}).isClosed_compl) ?_
    intro w m
    obtain ⟨z,-,h⟩ := r_pos_imp E m
    exact H z h.ne'

variable (hc : E.Compact) {s : Set (PhasePair p)} {w : WeilGroup p}

lemma roof_le {b} (hb : 0 ≤ b) (h : ∀ z ∈ s, E.density z w ≤ b) :
    E.roof hc s w ≤ b :=
  r_le E hb h

lemma le_roof {z : PhasePair p} (m : z ∈ s) :
    E.density z w ≤ E.roof hc s w :=
  le_csSup (bed_bounded ..) (.inr ⟨_,m,rfl⟩)

lemma mem_roof_support : w ∈ (E.roof hc s).support ↔
    ∃ z ∈ s, 0 < E.density z w := by
  refine ⟨r_pos_imp E, ?_⟩
  rintro ⟨z,zs,h⟩
  exact (h.trans_le (E.le_roof hc zs)).ne'

lemma mem_roof_degrees {d} : d ∈ (E.roof hc s).degrees ↔
    ∃ z ∈ s, E.Matches z d := by
  rw [EdgeProfile.mem_degrees]
  simp only [mem_roof_support, Matches]
  exact ⟨fun ⟨w,⟨z,zs,h⟩,d⟩ => ⟨z,zs,w,d,h⟩,
    fun ⟨z,zs,w,d,h⟩ => ⟨w,⟨z,zs,h⟩,d⟩⟩

lemma roof_mono {E' : Seam} (hc' : E'.Compact)
    (h : E ≤ E') {t} (k : s ⊆ t) : E.roof hc s ≤ E'.roof hc' t :=
  fun _ => E.roof_le hc (EdgeProfile.nonneg ..)
    fun _ m => (density_mono h ..).trans (E'.le_roof hc' (k m))

lemma roof_mono_event {t} (k : s ⊆ t) : E.roof hc s ≤ E.roof hc t :=
  roof_mono _ _ _ le_rfl k

lemma covers_roof (s : Set (PhasePair p)) : (E.roof hc s).Covers E s :=
  Eventually.of_forall fun _ m _ => E.le_roof hc m

end P2.Seam

namespace P4.Disk.Dir

variable {E : Seam} {cx cy : ℝ}

/-- Cutoff condition for orientation. Both x and y cutoffs are logarithmic. -/
@[expose]
def Margin (o : Dir) (E : Seam) (cx cy : ℝ) :=
  o.dest (Forward E cx cy) (Forward E.transpose cy cx)

private lemma advance (h : Forward E cx cy)
    (z : PhasePair p) (w) (pos : 0 < E.density z w) :
    freq p cy z.2 - w.deg ≤ freq p cx z.1 ∧
    E.density z w ≤ (p : ℝ) ^ (freq p cx z.1) := by
  obtain ⟨e,c⟩ := h _ ((Seam.density_pos ..).mp pos)
  rw [Phase.label_t] at c
  have m := (freqVal_mem z.1 cx).1
  constructor
  · rw [sub_le_iff_le_add, freq_apply_le]
    simp only [freqVal, Int.cast_add] at *
    linarith
  · have := e.trans (Real.exp_le_exp.mpr m)
    rw [exp_freqVal] at this
    rw [Seam.density, mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp this

lemma Margin.covered {o : Dir} (h : o.Margin E cx cy)
    (z : PhasePair p) (w) (pos : 0 < E.density z w) :
    o.src (freq p cx z.1) (freq p cy z.2 - w.deg) ≤
      o.dest (freq p cx z.1) (freq p cy z.2 - w.deg) ∧
    E.density z w ≤ (p : ℝ) ^ o.dest (freq p cx z.1) (freq p cy z.2 - w.deg) := by
  cases o
  · exact advance h z w pos
  · have p0 : (0:ℝ) < p := by exact_mod_cast p.2.pos
    have pw : (0:ℝ) < p ^ w.deg := zpow_pos p0 _
    change Forward E.transpose cy cx at h
    have m := advance h z.swap w⁻¹
    rw [Seam.density_transpose, WeilGroup.deg_inv, Prod.fst_swap, Prod.snd_swap,
      sub_neg_eq_add] at m
    obtain ⟨h₁,h₂⟩ := m (mul_pos pw pos)
    simp only [src_toY, dest_toY]
    rw [zpow_sub₀ p0.ne']
    exact ⟨le_sub_iff_add_le.mpr h₁, (le_div_iff₀' pw).mpr h₂⟩

/-- Expansion of [`Dir.Covers`](DiskTransport.lean). -/
lemma Margin.covers_roof {o : Dir} (h : o.Margin E cx cy) (hc : E.Compact)
    {s : Set (PhasePair p)} {i j : ℤ}
    (x : ∀ z ∈ s, freq p cx z.1 = i)
    (y : ∀ z ∈ s, freq p cy z.2 = j) :
    ∀ d ∈ (E.roof hc s).degrees,
      o.src i (j-d) ≤ o.dest i (j-d) ∧
      (E.roof hc s).height d ≤ (p : ℝ) ^ o.dest i (j-d) := by
  intro d hd
  constructor
  · obtain ⟨z,zs,w,rfl,pos⟩ := (Seam.mem_roof_degrees ..).mp hd
    rw [← x z zs, ← y z zs]
    exact (h.covered z w pos).1
  · rw [EdgeProfile.height_le]
    rintro w rfl
    have p0 : 0 ≤ (p : ℝ) ^ o.dest i (j-w.deg) :=
      (zpow_pos (by exact_mod_cast p.2.pos) _).le
    refine E.roof_le hc p0 fun z zs => ?_
    rcases le_or_gt (E.density z w) 0 with l|l
    · exact l.trans p0
    rw [← x z zs, ← y z zs]
    exact (h.covered z w l).2

lemma Margin.restrict {o : Dir} (h : o.Margin E cx cy)
    {F : Seam} (le : F ≤ E) : o.Margin F cx cy := by
  cases o
  · exact Forward.restrict h le
  · exact Forward.restrict h (edgeOrient_mono (w := false) le)

end P4.Disk.Dir

namespace P4.Surf
open Disk

variable {E : Seam}

@[expose]
def Fixed (t : Set (PhasePair p)) (cx cy : ℝ) (i j : ℤ) : Prop :=
  (∀ z ∈ t, freq p cx z.1 = i) ∧ ∀ z ∈ t, freq p cy z.2 = j

lemma tiles_fixed (s : Set (PhasePair p)) (cx cy : ℝ) :
    ∀ᶠ t in tiles s, ∃ i j, Fixed t cx cy i j := by
  filter_upwards [tiles_basic s,
    tiles_simple s ((freq p cx).comp _ measurable_fst),
    tiles_simple s ((freq p cy).comp _ measurable_snd)] with t ht x y
  obtain ⟨z,zs⟩ := ht.2.1
  exact ⟨_,_, fun _ m => x m zs, fun _ m => y m zs⟩

lemma tiles_degrees (hc : E.Compact) (s : Set (PhasePair p)) :
    ∀ᶠ t in tiles s, ∃ z : PhasePair p, ∀ d ∈ (E.roof hc t).degrees, E.Matches z d := by
  let U := (E.roof hc s).degrees
  filter_upwards [tiles_basic s, eventually_all.mpr fun d : U =>
    tiles_split s (E.measurableSet_matches p d)] with t ht h
  obtain ⟨z,zs⟩ := ht.2.1
  refine ⟨z, fun d md => ?_⟩
  obtain ⟨u,us,m⟩ := (E.mem_roof_degrees hc).mp md
  have dU : d ∈ U := (E.mem_roof_degrees hc).mpr ⟨u,ht.2.2 us,m⟩
  exact ((h ⟨d,dU⟩).resolve_right (not_disjoint_iff.mpr ⟨u,us,m⟩)) zs

lemma tiles_card (hc : E.Compact) {m} (h : Winding E p m) (s : Set (PhasePair p)) :
    ∀ᶠ t in tiles s, (E.roof hc t).degrees.card ≤ m := by
  filter_upwards [tiles_degrees hc s] with t ht
  obtain ⟨z,hz⟩ := ht
  obtain ⟨U,hc,hU⟩ := h (z.1.time - z.2.time)
  refine (Finset.card_le_card ?_).trans hc
  intro d md
  obtain ⟨_,g⟩ := (hz _ md).spoke
  exact hU _ _ g

private lemma onDegree (h : EdgeProfile p) (hc : h.degrees.card ≤ 1) :
    ∃ d, h.OnDegree d := by
  have mem w m : _ := (h.mem_degrees).mpr ⟨w,m,rfl⟩
  rcases h.degrees.eq_empty_or_nonempty with e|⟨d,md⟩
  · refine ⟨0,fun w m => ?_⟩
    have := mem w m
    simp [e] at this
  · exact ⟨d, fun w m => Finset.card_le_one.mp hc _ (mem w m) _ md⟩

lemma tiles_single (hc : E.Compact) (h : SingleWinding E p) (s : Set (PhasePair p)) :
    ∀ᶠ t in tiles s, ∃ d, (E.roof hc t).OnDegree d := by
  filter_upwards [tiles_card hc (winding_one_iff.mpr h) s] with t ht
  exact onDegree _ ht

private lemma tiles_cost_local (s : Set (PhasePair p)) {m b d : ℝ}
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hd : m * b < d) :
    ∀ᶠ t in tiles s,
      ∃ (r : ℚ≥0) (H : ℝ), 0 ≤ H ∧ m*H < r ∧
        ∀ z ∈ t, Real.exp z.1.time * b ≤ H ∧ r ≤ Real.exp z.1.time * d := by
  let I := {q : ℚ≥0 × ℝ // 0 ≤ q.2 ∧ m * q.2 < q.1}
  let U (i : I) :=
    {x | Real.exp x * b < i.1.2} ∩ {x | i.1.1 < Real.exp x * d}
  have u (i) : IsOpen (U i) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have cover : Icc 0 (Phase.period p) ⊆ ⋃ i, U i := by
    intro x _
    have lt := mul_lt_mul_of_pos_left hd (Real.exp_pos x)
    rw [mul_left_comm] at lt
    obtain ⟨q,l,r⟩ := exists_rat_btwn lt
    have qp : 0 ≤ q := by
      exact_mod_cast (show (0:ℝ) ≤ q from (le_trans (by positivity) l.le))
    obtain ⟨H,lo,hi⟩ : ∃ H, Real.exp x * b < H ∧ m * H < q := by
      have : ∀ᶠ y in 𝓝[>] (Real.exp x * b), m * y < q :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds l)
      exact ((eventually_mem_nhdsWithin).and this).exists
    have nh : 0 ≤ H := le_trans (by positivity) lo.le
    rw [mem_iUnion]
    exact ⟨⟨(⟨q,qp⟩,H),nh,hi⟩, lo,r⟩
  obtain ⟨is,c⟩ := isCompact_Icc.elim_finite_subcover U u cover
  let V (i : is) : Set (PhasePair p) := (fun z => z.1.time) ⁻¹' U i
  have vm : ∀ i, MeasurableSet (V i) :=
    fun i => (u i).measurableSet.preimage (by fun_prop)
  have vc : ∀ z ∈ s, ∃ i, z ∈ V i := by
    intro z _
    obtain ⟨i,h,m⟩ := mem_iUnion₂.mp (c (Ico_subset_Icc_self z.1.time_mem))
    exact ⟨⟨i,h⟩,m⟩
  filter_upwards [tiles_cover V vm vc] with t ht
  obtain ⟨⟨⟨⟨r,H⟩,n,m⟩,_⟩,h⟩ := ht
  exact ⟨r,H,n,m,fun _ e => ⟨le_of_lt (h e).1,le_of_lt (h e).2⟩⟩

lemma tiles_cost (hc : E.Compact) {n : ℕ} {b C F : ℝ}
    (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hw : Winding E p n) (thick : ∀ t, E t ≤ b)
    (paid : diskCharge p n C b < F)
    (s : Set (PhasePair p)) :
    ∀ᶠ t in tiles s, ∃ (r : ℚ≥0) (H : ℝ),
      (∀ d, (E.roof hc t).height d ≤ H) ∧
      ((E.roof hc t).mass + C * H < r ∨
        ∃ d, (E.roof hc t).OnDegree d ∧ C * (E.roof hc t).height d < r) ∧
      ∀ z ∈ t, r * (Phase.period p * Real.exp (-z.1.time)) ≤ F := by
  have hp := Phase.period_pos p
  have m : 0 ≤ (if n ≤ 1 then 0 else (n : ℝ)) + C := by split <;> positivity
  have d : ((if n ≤ 1 then 0 else (n : ℝ)) + C)*b < F / Phase.period p := by
    rw [mul_comm, lt_div_iff₀ hp]
    exact paid
  filter_upwards [tiles_cost_local s m hb d, tiles_card hc hw s] with t h card
  obtain ⟨r,H,hH,rlo,rhi⟩ := h
  have hi (d) : (E.roof hc t).height d ≤ H := by
    rw [EdgeProfile.height_le]
    exact fun w _ => E.roof_le hc hH fun _ m =>
      (mul_le_mul_of_nonneg_left (thick _) (Real.exp_nonneg _)).trans (rhi _ m).1
  refine ⟨r,H,hi,?_,?_⟩
  · by_cases h : n ≤ 1
    · obtain ⟨d,hd⟩ := onDegree _ (card.trans h)
      rw [_root_.ite_eq_left h,zero_add] at rlo
      exact .inr ⟨d,hd,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hi d) hC) rlo⟩
    left
    rw [_root_.ite_eq_right h,add_mul] at rlo
    refine lt_of_le_of_lt (add_le_add_left ?_ _) rlo
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) hH)
    rw [← nsmul_eq_mul]
    exact le_trans (EdgeProfile.mass_le _) (Finset.sum_le_card_nsmul _ _ _ (fun d _ => hi d))
  intro z m
  rw [Real.exp_neg]
  calc
    _ ≤ (Real.exp z.1.time * (F / Phase.period p)) * _ := by
      exact mul_le_mul_of_nonneg_right (rhi _ m).2 (by positivity)
    _ = F := by field_simp

end P4.Surf
end BSD

end

/-!
# Job description for scalar transport

Representation, cutoffs and direction; uses the chosen Frobenius-compatible
family of [frames](P4/MatRep/Frame.lean). Costs stated for just
this place, as fees in ordinary duration in x units.
-/

@[expose] public noncomputable section

namespace BSD.P4.Surf

open Disk P2

/-- Transport data, independent of edge thickness and fee. -/
@[ext] structure Job (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] where
  X : LocalRep p ι
  o : Dir
  cx : ℝ
  cy : ℝ

namespace Job

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (j : Job p ι)

/-- Geometry hypotheses. -/
structure Valid (E : Seam) : Prop where
  effective : ∃ m : ℕ, j.X.DRWeights 0 m
  margin : j.o.Margin E j.cx j.cy

/-- Fee criterion. The free case is crucial. -/
structure Paid (E : Seam) (F : ℝ) : Prop where
  nonneg : 0 ≤ F
  charge : (j.X.IsCris ∧ SingleWinding E p) ∨
    (∀ t, E t ≤ 0) ∨
    ∃ (m : ℕ) (b : ℝ), Winding E p m ∧ 0 ≤ b ∧ (∀ t, E t ≤ b) ∧
      diskCharge p m j.X.fee b < F

variable {E E' : Seam} {F F' b : ℝ} {m : ℕ}

lemma paid_of_strict (hw : Winding E p m) (hb : 0 ≤ b)
    (ht : ∀ t, E t ≤ b) (h : diskCharge p m j.X.fee b < F) : j.Paid E F :=
  ⟨(diskCharge_nonneg _ _ j.X.fee_nonneg hb).trans h.le, .inr (.inr ⟨m,b,hw,hb,ht,h⟩)⟩

variable {j}

lemma Valid.restrict (h : j.Valid E) (le : E' ≤ E) : j.Valid E' :=
  ⟨h.effective,h.margin.restrict le⟩

lemma Paid.mono (h : j.Paid E F) (le : E' ≤ E) (f : F ≤ F') :
    j.Paid E' F' := by
  rcases h.charge with ⟨c,w⟩|T|⟨m,b,w,hb,thick,fee⟩
  · exact ⟨h.nonneg.trans f,.inl ⟨c,w.restrict le⟩⟩
  · exact ⟨h.nonneg.trans f,.inr (.inl fun t => (le t).trans (T t))⟩
  · exact j.paid_of_strict (w.restrict le) hb (fun t => (le t).trans (thick t)) (fee.trans_le f)

lemma Paid.restrict (h : j.Paid E F) (le : E' ≤ E) : j.Paid E' F :=
  h.mono le le_rfl

lemma Paid.raise (h : j.Paid E F) (f : F ≤ F') : j.Paid E F' :=
  h.mono le_rfl f

lemma exists_paid (X : LocalRep p ι) (hc : E.Compact) :
    ∃ F : ℝ, ∀ o cx cy, (Job.mk X o cx cy).Paid E F := by
  obtain ⟨c,hc⟩ := hc
  let s := 2*|c| + 1
  have span : HasSpan E s := by
    intro t u tp up
    dsimp [s]
    linarith [(abs_le.mp (hc _ tp.ne')).2,(abs_le.mp (hc _ up.ne')).1,le_abs_self c]
  obtain ⟨b,hb⟩ := E.bounded
  have thick : ∀ t, E t ≤ |b| :=
    fun t => (le_abs_self _).trans ((hb t).trans (le_abs_self _))
  obtain ⟨F,h⟩ := exists_gt (diskCharge p ⌈s / Real.log p⌉₊ X.fee |b|)
  exact ⟨F, fun _ _ _ => paid_of_strict _ (span.winding p) (abs_nonneg _) thick h⟩

/-- Charge coverage by a global pole. The x endpoint here is the paying
endpoint of the `WAtom`; if the original paying endpoint was second,
use `Pays.transpose` first. -/
lemma paid_of_pays {A : Primary}
    (cris : A.obj.GoodAt p → j.X.IsCris) (fee : 2 + j.X.fee ≤ A.edgeC p)
    {P : Pole} (h : Pays A E true P) :
    ∃ F : ℝ, j.Paid E F ∧ F • Pole.atBase (.finite (ratPlace p)) ≤ P := by
  obtain ⟨s,b,h⟩ := h
  rcases h.finite p with q|q
  · exact ⟨0,⟨le_rfl,.inl ⟨cris q.1,q.2⟩⟩,by simpa using h.nonneg⟩
  rcases h.b_nonneg.eq_or_lt with rfl|hb
  · exact ⟨0,⟨le_rfl,.inr (.inl h.height)⟩,by simpa using h.nonneg⟩
  refine ⟨_,j.paid_of_strict (h.span.winding p) hb.le h.height ?_,q⟩
  refine lt_of_le_of_lt (diskCharge_le_basic _ _ _ hb.le) ?_
  refine lt_of_le_of_lt (priced_le_span p h.s_nonneg hb.le le_rfl le_rfl) ?_
  have hp : 0 < Real.log p := P3.Phase.period_pos p
  gcongr
  linarith

end Job
end BSD.P4.Surf

end
end OAI.NumberTheory.BirchSwinnertonDyer
