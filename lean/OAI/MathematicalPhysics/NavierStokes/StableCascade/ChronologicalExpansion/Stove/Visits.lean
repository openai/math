module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Galley
import OAI.Analysis.AsymptoticField.ValuationHistory.Slice
import OAI.Analysis.AsymptoticField.Material
import OAI.Analysis.NormEstimates.Absorption

/-!
# Instantaneous generator & tight support

Fine lanes as sharp fields; velocity and primitives.
Frozen-input histories witness exact integration to the spark.
Part of the adapter between real shots and sharp Wick propagation.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ChronologicalExpansion.Stove
open Analysis.AsymptoticField Set Function CascadeTransport CapsuleExposure RegularStages
open ParabolicEvolution Galley
open scoped FastVector ContDiff
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Rates -/

section

abbrev Time := Hyper ℝ
abbrev Rail := Col Lane

/-- Witness for a Fine lane: a representative with through-all-orders price. -/
def HoldsLane (X : RepresentativeSequence Lane) (x : Rail) :=
  Represents X x ∧ EvenBreeze X

lemma HoldsLane.fine {X x} (h : HoldsLane X x) : Fine x := ⟨X, h⟩

def gustAt (x : Rail) (t : Time) (u) := gust x u t

lemma gustAt_le (x : Rail) (t u) : ‖gustAt x t u‖ ≤ ‖x‖ :=
  (MCad.norm_apply_le ..).trans (gust_le ..)

lemma HoldsLane.slice {X x} (h : HoldsLane X x) {T t} (ht : Represents T t) :
    Paper (fun i => X i (T i)) (gustAt x t) ∧ Soft univ (gustAt x t) := by
  obtain ⟨hx, a, ha⟩ := h
  have hf : Flat (fun i => X i (T i)) 1 a := by
    intro k b hb
    exact ((ha k).lt_scalePower hb).mono fun i hi =>
      (((X i).atOrder k (T i)).norm_le_iff).mp
        ((Breeze.norm_apply_le ..).trans hi.le)
  have hp : Paper (fun i => X i (T i)) (gustAt x t) :=
    hf.paper (fun _ _ hu => gust_represents hx hu ht)
  exact ⟨hp, hp.soft hf⟩

variable {x : Rail}

lemma soft_gustAt (hx : Fine x) (t) : Soft univ (gustAt x t) := by
  obtain ⟨_, h⟩ := hx
  exact (HoldsLane.slice h (represents_reprSeq t)).2

lemma jet_gustAt (hx : Fine x) (t u) : JetBound pitch (gustAt x t) u ‖x‖ :=
  (soft_gustAt hx t).reprice isOpen_univ Subset.rfl JetThick.univ
    (fun _ _ => gustAt_le ..) u trivial

/-- Joint regularity in the history space as target: by
uniform jets and regularity of every time slice. -/
lemma regular_gust (hx : Fine x) : Regular (gust x) :=
  MCad.regularOn_of_slices (fun _ _ => subset_univ _) zero_lt_one zero_lt_one
    (ni_two gust_ni (NearlyInternalOn.const x) NearlyInternalOn.id)
    (fun t => (soft_gustAt hx t).reg)
    (fun t u _ => (jet_gustAt hx t u).mono_set fun _ hv => mem_closedBall_zero_iff.mp hv)

lemma jet_gust (hx : Fine x) (u) : JetBound pitch (gust x) u ‖x‖ :=
  MCad.cjet_of_slices ((regular_gust hx).regAt Filter.univ_mem) (fun t => jet_gustAt hx t u)

def pulse (x : Rail) (s t : 𝓡) (u) := MCad.ii s t (gust x u)

lemma soft_pulse (hx : Fine x) (s t) : Soft univ (pulse x s t) :=
  let h := regular_dcLinear _ (MCad.iLinear_ii (X := AsymptoticVector3) s t).ni
  ⟨h.after (regular_gust hx), _, fun u _ => (jet_gust hx u).clm_regular _ h⟩

def draft (w : Dot Motor) (t : Time) : Flame :=
  light (gustAt w.1.1 t) (gustAt w.2.1 t)

def mist (w : Dot Motor) (t : Time) :=
  (CascadeTransport.matrix w.1 t, CascadeTransport.matrix w.2 t)

/-- The instantaneous analogue of `spark`. -/
def rate (w : Dot Motor) (t : Time) := sear (draft w t) (mist w t)

section
variable [Params] {l : Leg} {w : Dot Motor} {d e : ℝ} (h : Mild l w d e)
include h

lemma e_nonneg : 0 ≤ e := (dm_nonneg ..).trans h.bound

lemma gas (t) : Gas (draft w t) :=
  ⟨(soft_gustAt h.fine t).mono (subset_univ _),
    (soft_gustAt h.fine_vel t).mono (subset_univ _)⟩

lemma glow (t u) : Glow d (draft w t) u e :=
  let hb := (dm_le_iff h.weight).mp h.bound
  ⟨(jet_gustAt h.fine t u).mono ((le_max_left ..).trans hb.1),
    (jet_gustAt h.fine_vel t u).mono ((le_max_left ..).trans hb.2)⟩

lemma mist_le (t) : dm d (mist w t) ≤ e :=
  let hb := (dm_le_iff h.weight).mp h.bound
  (dm_le_iff h.weight).mpr
    ⟨(MCad.norm_apply_le ..).trans ((matrix_le _).trans hb.1),
      (MCad.norm_apply_le ..).trans ((matrix_le _).trans hb.2)⟩

lemma torch (t) : Torch (rate w t) :=
  Torch.sear (gas h t) _

lemma watt (t) : Watt d (rate w t) e :=
  Watt.sear h.weight (gas h t)
    (fun u _ => (glow h t u).dm_le h.weight) (mist_le h t)

/-- Integrated coefficients already satisfy tight smallness conditions. -/
lemma softly : (flue w).Softly d e (leg l) where
  weight := h.weight
  nonneg := e_nonneg h
  small := h.small
  unit := leg_sub
  interval := ordConnected_Icc
  smoke := {
    gas t _ :=
      ⟨(soft_pulse h.fine 0 t).mono (subset_univ _),
        (soft_pulse h.fine_vel 0 t).mono (subset_univ _)⟩
    bound := by
      refine ⟨dm 1 w, fun t ht u _ => ?_⟩
      have hv := dm_flue_drift (w := w) zero_lt_one le_rfl 0 t u
      rw [flue_drift, sub_zero] at hv
      exact hv.trans (mul_le_of_le_one_right (dm_nonneg ..)
        (by simpa using col_step (Icc_subset_uIcc (leg_sub ht))))
    ni := ni_flue_b (NearlyInternalOn.const w) NearlyInternalOn.id.fst NearlyInternalOn.id.snd
  }
  ni := ni_flue_a (NearlyInternalOn.const w) NearlyInternalOn.id
  drift _ _ _ _ _ _ := dm_flue_drift h.weight h.bound _ _ _
  covar _ _ _ _ := dm_flue_covar h.weight h.bound _ _

end

/-! ### Frozen histories -/

/-- Test for being an actual history, with given integral. -/
def HasBill (s t : 𝓡) (f : Time → AsymptoticVector3) (b : AsymptoticVector3) : Prop :=
  ∃ H : MCad AsymptoticVector3, (∀ τ, H τ = f τ) ∧ MCad.ii s t H = b

variable {s t : 𝓡}

section
variable {f g : Time → AsymptoticVector3} {b c : AsymptoticVector3}

lemma HasBill.add (h : HasBill s t f b) (k : HasBill s t g c) :
    HasBill s t (fun τ => f τ + g τ) (b + c) := by
  obtain ⟨F, hF, rfl⟩ := h
  obtain ⟨G, hG, rfl⟩ := k
  exact ⟨F + G, fun _ => by rw [MCad.add_apply, hF, hG], map_add ..⟩

lemma HasBill.sub (h : HasBill s t f b) (k : HasBill s t g c) :
    HasBill s t (fun τ => f τ - g τ) (b - c) := by
  obtain ⟨F, hF, rfl⟩ := h
  obtain ⟨G, hG, rfl⟩ := k
  exact ⟨F - G, fun _ => by rw [MCad.sub_apply, hF, hG], map_sub ..⟩

lemma bill_clm {X : Type} {E : RepresentativeSequence Type}
    [Model X E] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
    [FiniteDimensional 𝓡 X] [∀ i, CompleteSpace (E i)]
    (L : X →L[𝓡] AsymptoticVector3) (H : MCad X) :
    HasBill s t (fun τ => L (H τ)) (L (MCad.ii s t H)) := by
  obtain ⟨_, h, k⟩ := MCad.exists_map_ii (ILinear.clm L) H
  exact ⟨_, h, k _ _⟩

lemma HasBill.cross (h : HasBill s t f b) (z : AsymptoticVector3) :
    HasBill s t (fun τ => z ⨯₃ f τ) (z ⨯₃ b) := by
  obtain ⟨F, hF, rfl⟩ := h
  rw [← funext hF]
  exact bill_clm (crossBiLinear z) F

end

lemma bill_gust (x : Rail) (u) :
    HasBill s t (fun τ => gustAt x τ u) (pulse x s t u) :=
  ⟨gust x u, fun _ => rfl, rfl⟩

lemma bill_dirDerivWithin (hx : Fine x) (v u) :
    HasBill s t (fun τ => dirDerivWithin univ v (gustAt x τ) u)
      (dirDerivWithin univ v (pulse x s t) u) :=
  let h := ((regular_gust hx).regAt (x := u) Filter.univ_mem).cdr
  ⟨dirDerivWithin univ v (gust x) u,
   fun τ => (h.dirDerivWithin_clm (MCad.eval τ) v).symm, (h.dirDerivWithin_clm (MCad.ii s t) v).symm⟩

variable {z : Plume}

lemma dirDerivWithin_stir (hz : Regular z) {b : Plume} (hb : Soft univ b) (v u) :
    dirDerivWithin univ v (stir b z) u =
      dirDerivWithin univ v z u ⨯₃ b u + z u ⨯₃ dirDerivWithin univ v b u :=
  (hz.regAt Filter.univ_mem).cdr.dirDerivWithin_cross (hb.reg.regAt Filter.univ_mem).cdr v

lemma bill_vector (hz : Regular z) (hx : Fine x) (v u) :
    HasBill s t (fun τ => dirDerivWithin univ v (stir (gustAt x τ) z) u)
      (dirDerivWithin univ v (stir (pulse x s t) z) u) := by
  rw [funext fun τ => dirDerivWithin_stir hz (soft_gustAt hx τ) v u,
    dirDerivWithin_stir hz (soft_pulse hx s t)]
  exact ((bill_gust x u).cross _).add ((bill_dirDerivWithin hx v u).cross _)

lemma bill_lie (hz : Regular z) (hx : Fine x) (u) :
    HasBill s t (fun τ => lie (gustAt x τ) z u)
      (lie (pulse x s t) z u) := by
  simp only [lie, Material.curl_eq_sum, Fin.sum_univ_three]
  have h (i) := (bill_vector (s := s) (t := t) hz hx
    (asymptoticUnitVec i) u).cross (asymptoticUnitVec i)
  exact ((h 0).add (h 1)).add (h 2)

def mistMap (z : Plume) (u : AsymptoticVector3) : AsymptoticMatrix3 →ₗ[𝓡] AsymptoticVector3 where
  toFun A := diffuse A z u
  map_add' _ _ := congrFun (diffuse_add_left ..) u
  map_smul' _ _ := congrFun (diffuse_smul_left ..) u

lemma bill_diffuse (H : MCad AsymptoticMatrix3) (z : Plume) (u) :
    HasBill s t (fun τ => diffuse (H τ) z u)
      (diffuse (MCad.ii s t H) z u) :=
  bill_clm (mistMap z u).toContinuousLinearMap H

lemma draft_integral (w) (s t) :
    (flue w).drift s t = light (pulse w.1.1 s t) (pulse w.2.1 s t) :=
  funext (flue_drift w s t)

variable [Params]

/-- At a fixed point, the two rates with frozen input `Z` are histories,
with total bills given by the integrated-coefficient generator `spark`.
Even though differentiating coefficient fields: evaluation and time integral
both commute with derivative of the history-valued field (`bill_dirDerivWithin`). -/
lemma bills {l w d e Z} (h : Mild l w d e) (hz : Lit Z) (s t u) :
    HasBill s t (fun τ => (rate w τ Z u).1) (((flue w).spark s t Z u).1) ∧
    HasBill s t (fun τ => (rate w τ Z u).2) (((flue w).spark s t Z u).2) := by
  rw [Flue.spark, draft_integral, flue_covar]
  let a := CascadeTransport.matrix w.1
  constructor
  · exact (bill_diffuse a (stem Z) u).sub (bill_lie hz.stem.reg h.fine u)
  · exact ((bill_diffuse a (tip Z) u).add (bill_diffuse (CascadeTransport.matrix w.2) (stem Z) u)).sub
      ((bill_lie hz.tip.reg h.fine u).add (bill_lie hz.stem.reg h.fine_vel u))

end

/-!
## The hyper-time support argument

A right-derivative MVT principle on all subintervals (against frozen input)
makes support exact, and yields a carrier on sharp time.
-/

variable {l : Leg} {a b s t : Time}

/-! ### Hyper times vs Col times -/

/-- Subinterval of the leg in Hyper time. -/
structure Span (l : Leg) (a b : Time) : Prop where
  left : a ∈ watch l
  right : b ∈ watch l
  order : a ≤ b

section

omit [Scale]

lemma fullSpan (l) : Span l (Hyper.std l.start) (Hyper.std l.stop) :=
  ⟨left_mem_Icc.mpr (watch_le _), watch_stop, watch_le _⟩

lemma Span.mem (h : Span l a b) : Icc a b ⊆ watch l :=
  Icc_subset_Icc h.left.1 h.right.2

lemma Span.lo (h : Span l a b) : a ∈ Icc a b :=
  left_mem_Icc.mpr h.order

lemma Span.hi (h : Span l a b) : b ∈ Icc a b :=
  right_mem_Icc.mpr h.order

end

lemma Span.col (h : Span l a b) (ht : t ∈ Icc a b) : t.col ∈ leg l :=
  watch_leg (h.mem ht)

lemma Span.mod (h : Span l a b) (ht : t ∈ Icc a b) : t.Moderate :=
  (Hyper.moderate_std _).between (Hyper.moderate_std _) (h.mem ht).1 (h.mem ht).2

lemma Span.image (h : Span l a b) : Hyper.col '' Icc a b = Icc a.col b.col := by
  have ha := h.mod h.lo
  have hb := h.mod h.hi
  simpa only [uIcc_of_le h.order, uIcc_of_le (ha.col_le hb h.order)]
    using ha.image_col_uIcc hb

lemma Span.lift_pair (h : Span l a b) {x y}
    (hx : x ∈ Icc a.col b.col) (hy : y ∈ Icc a.col b.col) (hle : x ≤ y) :
    ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s ≤ t ∧ s.col = x ∧ t.col = y := by
  rw [← h.image] at hx hy
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  rcases le_total s t with hst | hts
  · exact ⟨s, hs, t, ht, hst, rfl, rfl⟩
  · exact ⟨s, hs, s, hs, le_rfl, rfl, hle.antisymm ((h.mod ht).col_le (h.mod hs) hts)⟩

lemma span_of_leg {x y} (hx : x ∈ leg l) (hy : y ∈ leg l) (hle : x ≤ y) :
    ∃ a b, Span l a b ∧ a.col = x ∧ b.col = y := by
  obtain ⟨a, ha, b, hb, hab, hx, hy⟩ := (fullSpan l).lift_pair
    (by rw [Hyper.col_std, Hyper.col_std]; exact hx)
    (by rw [Hyper.col_std, Hyper.col_std]; exact hy) hle
  exact ⟨a, b, ⟨ha, hb, hab⟩, hx, hy⟩

lemma Span.duration (h : Span l a b) (ht : t ∈ Icc a b) :
    ‖t.col - a.col‖ ≤ 1 := by
  simpa using col_span (uIcc_subset_uIcc
    (Icc_subset_uIcc (leg_sub (h.col h.lo))) (Icc_subset_uIcc (leg_sub (h.col ht))))

/-- For NI data descending to Col times, clamp into original interval. -/
lemma Span.descend {X Y : Type} {X₀ Y₀ : RepresentativeSequence Type}
    [Model X X₀] [Model Y Y₀] (h : Span l a b)
    {G : Time × X → Y} (hg : NearlyInternal G)
    {z : 𝓡 × X → Y} (hz : ∀ t ∈ Icc a b, ∀ x, z (t.col, x) = G (t, x)) :
    NearlyInternalOn z (Icc a.col b.col ×ˢ univ) := by
  obtain ⟨H, hH⟩ := hg
  refine ⟨fun i p => H i (max (a.seq i) (min (b.seq i) p.1), p.2), ?_⟩
  rintro p ⟨r, x⟩ ⟨⟨h₁, h₂⟩, _⟩ hr
  let T i := max (a.seq i) (min (b.seq i) (p i).1)
  have ht : Represents T r := by
    have ht := (h.mod h.lo).rep.max ((h.mod h.hi).rep.min hr.fst)
    rw [min_eq_right h₂, max_eq_right h₁] at ht
    exact ht
  have hm : Hyper.mk T ∈ Icc a b := by
    have hle := h.order
    transfer i [hle]
    exact ⟨le_max_left .., max_le hle (min_le_left ..)⟩
  rw [← (Hyper.projectsTo_mk.mpr ht).col, hz _ hm]
  have e : Represents T (Hyper.mk T) := rfl
  exact hH trivial (e.prod hr.snd)

/-! ### Trajectories -/

variable [Params]

/-- Test at fixed cell point: if through the interval the rate discrepancy is
at most δ there, then total increment discrepancy is at most δ times length.
Comparison is against a frozen Lit input: its increments computed by generator
with integrated coefficients; the reference rate uses current coefficients. -/
def RateTest (a b : Time) (w : Dot Motor) (d : ℝ) (Y : Time → Flame) : Prop :=
  ∀ ⦃s t Z δ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → Lit Z →
    ∀ u, (∀ r ∈ Ico s t, dm d (rate w r (Y r) u - rate w r Z u) ≤ δ) →
      dm d (Y t u - Y s u - (flue w).spark s.col t.col Z u) ≤ δ * ‖t.col - s.col‖

/-- An untrimmed evolution interpreted at sharp scale. -/
structure Visits (l : Leg) (a b : Time) (w : Dot Motor) (d e M : ℝ)
    (Y : Time → Flame) : Prop where
  span : Span l a b
  mild : Mild l w d e
  ni : NearlyInternal (uncurry Y)
  stem : ∀ t, Soft univ (stem (Y t))
  tip : ∀ t, Soft univ (tip (Y t))
  closed : ∀ t u, cdiv univ (ChronologicalExpansion.stem (Y t)) u =
    0 ∧ cdiv univ (ChronologicalExpansion.tip (Y t)) u = 0
  bound : ∀ t u, dm d (Y t u) ≤ M
  start : Lit (Y a)
  test : RateTest a b w d Y

lemma pitch_exterior : JetThick tightᶜ pitch := by
  intro u hu v hv t ht h
  exact hu (by simpa using pitch_tight _ h v hv (-t) (by simpa))

namespace Visits

variable {w : Dot Motor} {d e M : ℝ} {Y : Time → Flame}
    (h : Visits l a b w d e M Y)
include h

lemma nonneg : 0 ≤ M := (dm_nonneg ..).trans (h.bound a 0)

/-- Regional price: reprice jets and test against zero. -/
lemma regional {B : ℝ} {u : AsymptoticVector3}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {S} (hS : JetThick S pitch) (hu : u ∈ S)
    (hb : ∀ r ∈ Icc a b, ∀ v ∈ S, dm d (Y r v) ≤ B) :
    dm d (Y t u - Y s u) ≤ e * B * ‖t.col - s.col‖ := by
  have hd := h.mild.weight
  have ha := h.test (δ := e * B) hs ht hst Lit.zero u
  rw [((softly h.mild).torch_spark (h.span.col hs) (h.span.col ht)).map_zero,
      Pi.zero_apply, sub_zero] at ha
  apply ha
  intro r hr
  rw [(torch h.mild r).map_zero, Pi.zero_apply, sub_zero]
  have hb' := hb r (Icc_subset_Icc hs.1 ht.2 (Ico_subset_Icc_self hr))
  have hy : Glow d (Y r) u B :=
    ⟨(h.stem _).reprice isOpen_univ (subset_univ _) hS
        (fun v hv => ((dm_le_iff hd).mp (hb' v hv)).1) u hu,
     (h.tip _).reprice isOpen_univ (subset_univ _) hS
        (fun v hv => ((dm_le_iff hd).mp (hb' v hv)).2) u hu⟩
  exact (hy.sear (glow h.mild ..) (mist_le h.mild _) hd).dm_le hd

/-- Exact support by absorbing `e` times exterior price. -/
lemma out (ht : t ∈ Icc a b) {u} (hu : u ∉ tight) : Y t u = 0 := by
  rw [← dm_le_zero_iff h.mild.weight]
  have test : AbsorptionTest (fun B => ∀ r ∈ Icc a b, ∀ u ∉ tight, dm d (Y r u) ≤ B) :=
    .all fun _ => .all fun _ => .all fun _ => .all fun _ => .bound _
  refine test.absorb_zero h.mild.small ⟨M, fun _ _ _ _ => h.bound ..⟩ ?_ t ht u hu
  intro B hb hyp r hr v hv
  have k := h.regional h.span.lo hr hr.1 pitch_exterior hv hyp
  rw [h.start.out hv, sub_zero] at k
  exact k.trans (mul_le_of_le_one_right (mul_nonneg (e_nonneg h.mild) hb.le) (h.span.duration hr))

lemma lit (ht : t ∈ Icc a b) : Lit (Y t) :=
  ⟨⟨h.stem _, fun _ hu => congrArg Prod.fst (h.out ht hu), fun u => (h.closed t u).1⟩,
    ⟨h.tip _, fun _ hu => congrArg Prod.snd (h.out ht hu), fun u => (h.closed t u).2⟩⟩

lemma lip (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    Price d (Y t - Y s) (e * M * ‖t.col - s.col‖) :=
  fun _ _ => h.regional hs ht hst JetThick.univ trivial (fun _ _ _ _ => h.bound ..)

lemma aligned (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (he : s.col = t.col) : Y s = Y t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs he.symm (not_le.mp hst).le).symm
  have hx := h.lip hs ht hst
  rw [he, sub_self, norm_zero, mul_zero] at hx
  exact (sub_eq_zero.mp (hx.eq_zero h.mild.weight ((h.lit ht).sub (h.lit hs)))).symm

/-- Now test against frozen value at start. -/
lemma remainder (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    Price d (Y t - Y s - (flue w).spark s.col t.col (Y s))
      (e * (e * M) * ‖t.col - s.col‖ ^ 2) := by
  have he := e_nonneg h.mild
  have hm := mul_nonneg he h.nonneg
  rw [sq, ← mul_assoc, mul_assoc e _ ‖_‖]
  intro u hu
  refine h.test hs ht hst (h.lit hs) u fun r hr => ?_
  have hr' : r ∈ Icc a b := Icc_subset_Icc hs.1 ht.2 (Ico_subset_Icc_self hr)
  rw [← Pi.sub_apply, ← (torch h.mild r).sub (h.lit hr') (h.lit hs)]
  refine watt h.mild r ((h.lit hr').sub (h.lit hs))
    ((h.lip hs hr' hr.1).mono ?_) u hu
  exact mul_le_mul_of_nonneg_left (col_step (Icc_subset_uIcc
    ⟨(h.span.mod hs).col_le (h.span.mod hr') hr.1,
     (h.span.mod hr').col_le (h.span.mod ht) hr.2.le⟩)) hm

/-- Descend to Col time for sharp propagation. -/
lemma descent :
    ∃ Z, (flue w).Carries Z (Icc a.col b.col) ∧ ∀ t ∈ Icc a b, Z t.col = Y t := by
  have fact : FactorsThrough (fun x : Icc a b => Y x) (fun x => x.val.col) :=
    fun x y => h.aligned x.2 y.2
  obtain ⟨Z, hz⟩ : ∃ Z : 𝓡 → Flame, ∀ t ∈ Icc a b, Z t.col = Y t :=
    ⟨_, fun _ ht => fact.extend_apply (fun _ => 0) ⟨_, ht⟩⟩
  have hl : Lantern Z (Icc a.col b.col) := by
    refine ⟨?_, ⟨max M (|1| * (M / d)), ?_⟩, h.span.descend h.ni
      (fun _ ht => congrFun (hz _ ht))⟩
    · rw [← h.span.image]
      rintro _ ⟨t, ht, rfl⟩
      rw [hz _ ht]; exact h.lit ht
    · rw [← h.span.image]
      rintro _ ⟨t, ht, rfl⟩
      rw [hz _ ht]
      exact Price.reweight (fun _ _ => h.bound ..) h.mild.weight _
  let B := e * (e * M)
  refine ⟨Z, ⟨hl, max B (|1| * (B / d)), fun x hx y hy hle => ?_⟩, hz⟩
  obtain ⟨s, hs, t, ht, hst, rfl, rfl⟩ := h.span.lift_pair hx hy hle
  rw [hz _ hs, hz _ ht, max_mul_of_nonneg _ _ (sq_nonneg _), mul_assoc _ (B / d),
      div_mul_eq_mul_div]
  exact (h.remainder hs ht hst).reweight h.mild.weight _

end Visits
end StableCascade.ChronologicalExpansion.Stove

end

end OAI.MathematicalPhysics.NavierStokes
