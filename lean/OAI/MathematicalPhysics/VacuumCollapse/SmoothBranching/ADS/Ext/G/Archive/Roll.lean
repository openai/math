module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Checkpoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Topology.Algebra.Order.Floor

/-!
# G archive: rolling fields

Encoding and decoding global analytic fields in real finite-frequency data.
We have fixed periods on each of finitely many coordinates, and the
fields are exactly periodic on both sides. We keep bookends:

* on one side a liftable symbol of good price and rate;
* on the other side another such specification a bit weaker.
* In between we keep real fields which have gone through a filter.

This allows unbounded increases of frequency with concomitant changes of
zoom; we need transfer only at a single zoom at a time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra AxK
open scoped FastInstances Matrix ContDiff

/-! ## Periodicizing continuous functions -/

section Rolling
open scoped RealArith
namespace FoldAxis

variable {ι S : Type} [DecidableEq ι]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- One axis at a time, interpolate over two representatives. -/
def fold (p : ι → ℝ) (i : ι) (g : (ι → ℝ) → S) (x : ι → ℝ) : S :=
  let f := Int.fract (x i / p i)
  (1-f) • g (Function.update x i (f * p i)) +
    f • g (Function.update x i ((f-1) * p i))

variable {p : ι → ℝ} {g : (ι → ℝ) → S}

theorem fold_continuous (i : ι) (hg : Continuous g) : Continuous (fold p i g) := by
  let F (x : ι → ℝ) (f : ℝ) :=
    (1-f) • g (Function.update x i (f * p i)) +
    f • g (Function.update x i ((f-1) * p i))
  have h : Continuous (Function.uncurry F) := by
    dsimp only [F, Function.uncurry]
    fun_prop
  exact h.continuousOn.comp_fract ((continuous_apply i).div_const _) (by simp [F])

def Done (p : ι → ℝ) (l : List ι) (g : (ι → ℝ) → S) : Prop :=
  Continuous g ∧ ∀ ⦃t⦄, Slides p t → (∀ j, j ∉ l → t j = 0) → ∀ x, g (x+t) = g x

theorem done_fold (hp : ∀ i, 0 < p i) {l : List ι} (i : ι) (hg : Done p l g) :
    Done p (i :: l) (fold p i g) := by
  refine ⟨fold_continuous i hg.1, ?_⟩
  intro t ht hs x
  let u := Function.update t i 0
  have hu : Slides p u := by
    intro j
    by_cases hj : j = i
    · exact ⟨0, by simp [u,hj]⟩
    · simpa [u,hj] using ht j
  have hus (j : ι) (hj : j ∉ l) : u j = 0 := by
    by_cases h : j = i
    · simp [u,h]
    simpa [u,h] using hs j (by simp [h,hj])
  have hshift (z : ℝ) :
      g (Function.update (x + t) i z) = g (Function.update x i z) := by
    have : Function.update (x + t) i z = Function.update x i z + u := by
      ext j
      by_cases h : j = i <;> simp [u,h]
    rw [this,hg.2 hu hus]
  obtain ⟨k,hk⟩ := ht i
  simp only [fold, Pi.add_apply, hk, add_div, mul_div_cancel_right₀ _ (hp i).ne',
    Int.fract_add_intCast, hshift]

theorem done_list (hp : ∀ i, 0 < p i) (hg : Continuous g) (l : List ι) :
    Done p l (l.foldr (fold p) g) := by
  induction l with
  | nil =>
    refine ⟨hg, fun t _ h => ?_⟩
    have ht : t = 0 := funext fun j => h j (by simp)
    simp [ht]
  | cons i l ih => exact done_fold hp i ih

variable [Fintype ι]

def tile (p : ι → ℝ) (g : (ι → ℝ) → S) :=
  Finset.univ.toList.foldr (fold p) g

theorem tile_spec (hp : ∀ i, 0 < p i) (hg : Continuous g) :
    Continuous (tile p g) ∧ Tiles p (tile p g) :=
  let h := done_list hp hg Finset.univ.toList
  ⟨h.1, fun _ ht => h.2 ht (by simp)⟩

variable [Zoom] {B : Type} [AddCommGroup B] [Module K B]
  [Reps B S] [RepsGroup B S] [RepsSMul K ℝ B S]

theorem moderate_fract (x : Hy ℝ) : Moderate (Int.fract x) :=
  (Moderate.const 1).of_bound (.of_le (.of_forall (Int.fract_nonneg _))
    (.of_forall (Int.fract_lt_one _).le))

variable {P : ι → K} {f : (ι → K) → B}

omit [Fintype ι] in
theorem fold_models {p : Hy (ι → ℝ)} {g : Hy ((ι → ℝ) → S)}
    (hP : ∀ i, 0 < P i) (hp : Reads P p) (hf : Tiles P f)
    (hg : ModelsOn f g Set.univ) (i : ι) : ModelsOn f (fold p i g) Set.univ := by
  intro a _ x hx
  have shift {b : K} {y : Hy ℝ} (hy : Reads b y) (hb : IntK (a i / P i - b)) :
      Reads (f a) (g (Function.update x i (y * p i))) := by
    let c := Function.update a i (b * P i)
    have hc : Slides P (a - c) := by
      intro j
      by_cases h : j = i
      · exact ⟨_, hb, by simp [h,c,sub_mul, (hP i).ne']⟩
      · exact ⟨0, .zero, by simp [h,c]⟩
    have he := hf hc c
    rw [add_sub_cancel] at he
    rw [he]
    apply hg (Set.mem_univ _)
    intro j
    by_cases h : j = i
    · simpa [h,c] using hy.mul (hp i)
    · simpa [h,c] using hx j
  obtain ⟨b, hy⟩ := (moderate_fract (x i / p i)).exists_value
  have hb : IntK (a i / P i - b) :=
    ⟨⌊x i / p i⌋, (((hx i).div (hp i) (hP i).ne').sub hy).congr (.of_forall (sub_sub_cancel _ _))⟩
  have hb' : IntK (a i / P i - (b - 1)) := by
    rw [sub_sub_eq_add_sub, ← sub_add_eq_add_sub]
    exact hb.add .one
  have h := ((Reads.one.sub hy).smul (shift hy hb)).add
    (hy.smul (shift (hy.sub .one) hb'))
  simpa only [fold, ← add_smul, sub_add_cancel, one_smul] using h

theorem tile_models {p : Hy (ι → ℝ)} {g : Hy ((ι → ℝ) → S)}
    (hP : ∀ i, 0 < P i) (hp : Reads P p) (hf : Tiles P f)
    (hg : ModelsOn f g Set.univ) : ModelsOn f (tile p g) Set.univ := by
  suffices ∀ l : List ι, ModelsOn f (l.foldr (fold p) g) Set.univ from this _
  intro l
  induction l with
  | nil => exact hg
  | cons i _ ih => exact fold_models hP hp hf ih i

end FoldAxis

/-! ## Storage in coordinates -/

class Sheet (R : Type) [AddCommGroup R] [Module ℝ R] where
  Axis : Type
  finite : Finite Axis
  coord : R ≃ₗ[ℝ] Axis → ℝ

attribute [instance] Sheet.finite

namespace Sheet

instance : Sheet ℝ where
  Axis := Unit
  finite := inferInstance
  coord := {
    toFun := fun a _ => a
    invFun := fun f => f ()
    left_inv := fun _ => rfl
    right_inv := fun _ => funext fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

instance {ι : Type} [Finite ι] : Sheet (ι → ℝ) where
  Axis := (_ : ι) × Axis ℝ
  finite := inferInstance
  coord := (LinearEquiv.piCongrRight (fun _ => coord (R:=ℝ))).trans
    (LinearEquiv.piCurry ℝ (fun _ _ => ℝ)).symm

instance {R S : Type} [AddCommGroup R] [Module ℝ R] [Sheet R]
    [AddCommGroup S] [Module ℝ S] [Sheet S] : Sheet (R × S) where
  Axis := Axis R ⊕ Axis S
  finite := inferInstance
  coord := (LinearEquiv.prodCongr (coord (R:=R)) (coord (R:=S))).trans
    (LinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ)).symm

end Sheet

section Pairing

variable [Zoom]
variable (A R : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [Reps A R] [RepsCart A R]

@[instance_reducible] def cartSheet : Sheet R :=
  ⟨Cart.Index A, inferInstance, RepsCart.coord (A:=A)⟩

class Port [Deck A] [Deck R] [s : Sheet R] : Prop where
  align : s = cartSheet A R
  slides (P t : A) : Slides P t ↔ Slides (Cart.coord P) (Cart.coord t)
  raw (p u : R) :
    Slides p u ↔ Slides (RepsCart.coord (A:=A) p) (RepsCart.coord (A:=A) u)

instance : Port K ℝ where
  align := rfl
  slides _ _ := ⟨fun h _ => h, fun h => h ()⟩
  raw _ _ := ⟨fun h _ => h, fun h => h ()⟩

instance {ι : Type} [Finite ι] : Port (ι → K) (ι → ℝ) where
  align := rfl
  slides _ _ := ⟨fun h i => h i.1, fun h i => h ⟨i,()⟩⟩
  raw _ _ := ⟨fun h i => h i.1, fun h i => h ⟨i,()⟩⟩

theorem align [Deck A] [Deck R] [s : Sheet R] [Port A R] : s = cartSheet A R := Port.align

instance [Deck A] [Deck R] [Sheet R] [Port A R]
    {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [Reps B S] [RepsCart B S]
    [Deck B] [Deck S] [Sheet S] [Port B S] : Port (A × B) (R × S) where
  align := by
    rw [align A R, align B S]
    rfl
  slides P t := by
    constructor
    · rintro h (i|j)
      · exact (Port.slides R _ _).mp h.1 i
      · exact (Port.slides S _ _).mp h.2 j
    · exact fun h => ⟨(Port.slides R _ _).mpr fun i => h (.inl i),
        (Port.slides S _ _).mpr fun j => h (.inr j)⟩
  raw p u := by
    constructor
    · rintro h (i|j)
      · exact (Port.raw (A:=A) _ _).mp h.1 i
      · exact (Port.raw (A:=B) _ _).mp h.2 j
    · exact fun h => ⟨(Port.raw (A:=A) _ _).mpr fun i => h (.inl i),
        (Port.raw (A:=B) _ _).mpr fun j => h (.inr j)⟩

end Pairing

/-- Filter scale exponent. -/
def scale := σG / 1500

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

def Roll {ι : Type} [Fintype ι] (F q : ℝ) (g : (ι → ℝ) → S) : Prop :=
  ∃ G, Continuous G ∧ (∀ x, ‖G x‖ ≤ F ^ (-q)) ∧
    g = filterRaw F (fun _ => F ^ (-scale)) G

/-- Storage condition. -/
structure Boxed {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [Deck R] [Sheet R]
    (F q : ℝ) (p : R) (g : R → S) : Prop extends Tiled p g where
  roll :
    letI := Fintype.ofFinite (Sheet.Axis R)
    Roll F q (fun x => g (Sheet.coord.symm x))

/-! ## Frequency and bounds -/

variable [Zoom]

variable {r q h : ℝ}

theorem freq_pos [UIdx] (r : ℝ) : 0 < freqR r := Real.rpow_pos_of_pos Zoom.big_pos r

theorem freq_pow [UIdx] (r q : ℝ) : freqR r ^ (-q) = stepR (r*q) := by
  rw [freqR, ← Real.rpow_mul Zoom.big_pos.le, mul_neg, stepR]

theorem freq_step [UIdx] (r : ℝ) : freqR r = stepR (-r) := by
  rw [freqR, stepR, neg_neg]

theorem freq_mod (r : ℝ) : Moderate (freqR r) := by
  simp only [freq_step]
  exact moderate_stepR _

theorem freq_unlimited (hr : 0 < r) (c : ℝ) : Ev (c < freqR r) := by
  simp only [freq_step]
  have h : c ≲[thin] stepR 0 := by
    simp only [stepR_zero]
    exact .const _
  exact (thin_lt h (neg_neg_of_pos hr)).mono fun lt => (le_abs_self _).trans_lt lt

omit [Zoom] in
theorem scaled_rate (hr : 0 < r) :
    0 < r * scale ∧ Check.rate true r < r * scale ∧ r * scale < Check.rate false r := by
  unfold scale Check.rate
  simp only [Bool.cond_true, Bool.cond_false]
  refine ⟨mul_pos hr ?_, mul_lt_mul_of_pos_left ?_ hr, mul_lt_mul_of_pos_left ?_ hr⟩ <;>
    rarith

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [RepsCart B S]

/-- Bounds going to K. -/
theorem price_in {a : B} {x : Hy S} (hx : Reads a x) (hq : h ≤ r*q)
    (he : Ev (‖x‖ ≤ freqR r ^ (-q))) : Price h a := by
  simp only [freq_pow] at he
  exact hx.price_norm_iff.mpr ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) he).trans
    (stepR_thin_iff.mpr hq))

/-- Bounds going to ℝ. -/
theorem price_out {a : B} {x : Hy S} (hx : Reads a x) (hq : r*q < h)
    (ha : Price h a) : Ev (‖x‖ ≤ freqR r ^ (-q)) := by
  simp only [freq_pow]
  exact (hx.price_norm_raw_iff.mp ha _ hq).mono fun e => e.le

/-! ## Periods at a zoom -/

section Coord

variable {ι : Type}
variable {P : ι → K} {p : Hy (ι → ℝ)}

theorem lift_slide (hp : Reads P p) {t : ι → K} (ht : Slides P t) :
    ∃ u : Hy (ι → ℝ), Reads t u ∧ Ev (Slides p u) := by
  choose k hK H using ht
  choose n hn using hK
  refine ⟨fun i => (n i : ℝ) * p i, fun i => ?_, .of_forall fun i => ⟨_, rfl⟩⟩
  rw [H i]
  exact (hn i).mul (hp i)

omit [Zoom] in
theorem ev_fin [Finite ι] {P : Hy (ι → Prop)} : Ev (∀ i, P i) ↔ ∀ i, Ev (P i) :=
  Filter.eventually_all (p := fun i j => @P j i)

theorem mod_slide_scalar {P : K} {p : Hy ℝ} (hP : 0 < P) (hp : Reads P p) (x : Hy ℝ) :
    ∃ a : K, ∃ u : Hy ℝ, Reads a (x-u) ∧ Ev (Slides p u) := by
  obtain ⟨b,hy⟩ := (FoldAxis.moderate_fract (x/p)).exists_value
  refine ⟨_, ⌊x/p⌋ * p, (hy.mul hp).congr ?_, .of_forall ⟨_,rfl⟩⟩
  filter_upwards [hp.ev_pos hP] with _ h
  rw [Int.fract, sub_mul, div_mul_cancel₀ _ h.ne']

theorem mod_slide_coords [Finite ι] (hP : ∀ i, 0 < P i) (hp : Reads P p) (x : Hy (ι → ℝ)) :
    ∃ a : ι → K, ∃ u : Hy (ι → ℝ), Reads a (x-u) ∧ Ev (Slides p u) := by
  choose a u hr hs using fun i => mod_slide_scalar (hP i) (hp i) (x i)
  exact ⟨a, fun i => u i, hr, ev_fin.mpr hs⟩

/-! ## Rolling in coordinates -/

variable [FilterTheory] [Fintype ι]

omit [Zoom] in
theorem filter_tiled [FiniteDimensional ℝ S] {p σ : ι → ℝ} {g : (ι → ℝ) → S}
    (F : ℝ) (hσ : ∀ i, 0 < σ i) (hc : Continuous g) (ht : Tiles p g) :
    Tiled p (filterRaw F σ g) := by
  refine ⟨filterRaw_contDiff _ hσ hc, ?_⟩
  intro t hu x
  refine filterRaw_covariant _ (.refl ..) .id (fun _ => rfl) hc hc ?_
  intro v _
  rw [add_right_comm, ht hu]
  rfl

theorem encoder_coord (hr : 0 < r) (hq : r*q < h) (hP : ∀ i, 0 < P i) (hp : Reads P p) :
    ∃ op : Hy (((ι → ℝ) → S) → (ι → ℝ) → S),
      ∀ {f : (ι → K) → B} {g : Hy ((ι → ℝ) → S)}, ModelsOn f g Set.univ →
        (∀ a, Hol f (disc (Check.rate true r) a)) → (∀ a, Price h (f a)) → Tiles P f →
        ModelsOn f (op g) Set.univ ∧ Ev (Roll (freqR r) q (op g) ∧ Tiled p (op g)) := by
  classical
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=B)
  let η : Hy ℝ := RawRender.tiny (stepR r)
  let σ : Hy (ι → ℝ) := fun _ => freqR r ^ (-scale)
  refine ⟨fun g => filterRaw (freqR r) σ (FoldAxis.tile p (continuousizeRaw η g)), ?_⟩
  intro f g hm ha hb ht
  let G : Hy ((ι → ℝ) → S) := FoldAxis.tile p (continuousizeRaw η g)
  have ⟨he,hη⟩ := FilterTheory.tiny_spec hr (.of_forall (stepR_pos r)) ⟨.refl _,.refl _⟩
  have hpos := ev_fin.mpr fun i => (hp i).ev_pos (hP i)
  have htG : Ev (Continuous G ∧ Tiles p G) := by
    filter_upwards [he,hpos] with _ he hp
    exact FoldAxis.tile_spec hp (continuousizeRaw_spec he _).1
  have hG : ModelsOn f G Set.univ := FoldAxis.tile_models hP hp ht
    (FilterTheory.continuousized hm he hη)
  constructor
  · intro a _ x hx
    refine FilterTheory.filtered (r := fun _ => Check.rate true r)
      (a := a) (fun _ _ => hG trivial) ?_ htG.left (freq_unlimited hr) ?_ ?_ hx
    · rw [box_const]; exact ha _
    · intro i
      simpa only [σ,freq_pow] using stepR_thin_strict_iff.mpr (scaled_rate hr).2.1
    · exact mem_box_self
  · have unif : Ev (∀ x, ‖G x‖ ≤ freqR r ^ (-q)) := by
      refine ev_forall.mpr fun x => ?_
      obtain ⟨a,u,hx,hu⟩ := mod_slide_coords hP hp x
      apply price_out _ hq (hb a)
      refine (hG trivial hx).congr ?_
      filter_upwards [htG.right,hu] with _ ht hu
      simpa using (ht hu (x-u)).symm
    filter_upwards [htG,unif] with _ ht he
    exact ⟨⟨_,ht.1,he,rfl⟩,
      filter_tiled _ (fun _ => Real.rpow_pos_of_pos (freq_pos _) _) ht.1 ht.2⟩

end Coord

/-! ## Return from coordinates -/

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [Deck R] [Sheet R]
  {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [RepsCart A R] [Deck A] [Port A R]

local notation "I" => Cart.Index A
local notation "ck" => Cart.coord (A:=A)
local notation "cr" => RepsCart.coord (A:=A) (R:=R)

variable {p : Hy R} {P : A} {g : Hy (R → S)}

theorem boxed_rate [FilterTheory] [TransferTheory] [FiniteDimensional ℝ S]
    (hr : 0 < r) (hg : Ev (Boxed (freqR r) q p g)) :
    RateZ g (Set.univ : Set A) (r*q) (Check.rate false r) := by
  let := Fintype.ofFinite I
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A:=A)
  rw [align A R] at hg
  let := cartSheet A R
  let σ : Hy (I → ℝ) := fun _ => freqR r ^ (-scale)
  let L := (cr).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨G,hG⟩ := ev_exists.mp (show Ev (∃ G, Continuous G ∧
      (∀ x, ‖G x‖ ≤ freqR r ^ (-q)) ∧ g = filterRaw (freqR r) σ G ∘ L) from by
    filter_upwards [hg] with _ h
    obtain ⟨G,hc,hb,he⟩ := h.roll
    exact ⟨G,hc,hb, funext fun x =>
      (congrArg g ((cr).symm_apply_apply x).symm).trans (congrFun he (cr x))⟩)
  have hp : Ev (∀ i, 0 < σ i) := .of_forall fun _ => Real.rpow_pos_of_pos (freq_pos _) _
  let f : Hy ((I → ℝ) → S) := filterRaw (freqR r) σ G
  have hrate : RateZ f (Set.univ : Set (I → K)) (r*q) (Check.rate false r) := by
    apply boxRateZ_const_iff.mp
    refine filterRaw_boxRate (freq_mod r) hp hG.left (fun i => ?_) ?_
    · simpa only [σ,freq_pow] using stepR_thin_iff.mpr (scaled_rate hr).2.2.le
    · intro _ _ _ _ _ _
      apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
      simpa only [← freq_pow] using hG.right.left.all _
  intro a _ x hx n
  have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine ⟨hg.mono fun h => (h.smooth.of_le hn).contDiffAt, ?_⟩
  have hb := (hrate trivial (RepsCart.reads_coord.mpr hx) n).2
  refine Budget.Bound.trans ?_ (hb.mul_right (.const (∏ _i : Fin n, ‖L‖)))
  apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
  filter_upwards [hG,hp] with _ h hp
  rw [h.2.2,L.iteratedFDeriv_comp_right (filterRaw_contDiff _ hp h.1) _ hn]
  exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _

/-- Period correspondence. -/
structure Loop {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] (P : A) (p : Hy R) : Prop where
  reads : Reads P p
  pos : ∀ i, 0 < Cart.coord P i

omit [Deck A] [Port A R] [Deck R] [Sheet R] in
theorem reads_symm {a : I → K} {x : Hy (I → ℝ)} (h : Reads a x) :
    Reads ((ck).symm a) ((cr).symm x) := by
  apply RepsCart.reads_coord.mp
  simpa only [LinearEquiv.apply_symm_apply]

theorem raw_slide {u : I → ℝ} {p : R} (h : Slides (cr p) u) :
    Slides p ((cr).symm u) := by
  apply (Port.raw (A:=A) ..).mpr
  rwa [LinearEquiv.apply_symm_apply]

theorem lift_slide' (hp : Reads P p) {t : A} (ht : Slides P t) :
    ∃ u : Hy R, Reads t u ∧ Ev (Slides p u) := by
  obtain ⟨u,hu,hs⟩ := lift_slide (RepsCart.reads_coord.mpr hp) ((Port.slides R ..).mp ht)
  have hm := reads_symm (R:=R) hu
  rw [LinearEquiv.symm_apply_apply] at hm
  exact ⟨_,hm,hs.mono fun h => raw_slide h⟩

/-- Bring back any raw argument into reading range. -/
theorem Loop.mod_slide (hp : Loop P p) (x : Hy R) :
    ∃ a : A, ∃ u : Hy R, Reads a (x-u) ∧ Ev (Slides p u) := by
  obtain ⟨a,u,hx,hs⟩ := mod_slide_coords hp.pos (RepsCart.reads_coord.mpr hp.reads) (cr x)
  refine ⟨(ck).symm a, (cr).symm u, ?_, hs.mono fun h => raw_slide h⟩
  simpa only [map_sub,LinearEquiv.symm_apply_apply] using reads_symm (R:=R) hx

variable [TransferTheory] [FilterTheory]

theorem decode (hr : 0 < r) (hq : h ≤ r*q) (hp : Loop P p)
    (hg : Ev (Boxed (freqR r) q p g)) :
    ∃ f : A → B, Matches f g ∧ Stored h (Check.rate false r) P f := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=B)
  let f := shadowZ A B g
  have H := boxed_rate (A:=A) hr hg
  have hm : ModelsOn f g Set.univ := H.tame.models_shadowZ
  refine ⟨f, ⟨hm,H.tame⟩, ?_, ?_, ?_, g, hm⟩
  · exact fun _ => (H.price_shadowZ trivial).mono hq
  · exact fun _ => (H.mono (Set.subset_univ _)).hol_shadowZ
  · intro t ht a
    obtain ⟨u,hu,hs⟩ := lift_slide' hp.reads ht
    obtain ⟨x,hx⟩ := exists_reads a
    refine (hm trivial (hx.add hu)).eq (hm trivial hx) ?_
    filter_upwards [hg,hs] with _ h hs using h.tile hs x

theorem encoder (hr : 0 < r) (hq : r*q < h) (hp : Loop P p) :
    ∃ op : Hy ((R → S) → R → S),
      ∀ {f : A → B} {g : Hy (R → S)}, Stored h (Check.rate true r) P f →
        ModelsOn f g Set.univ → Matches f (op g) ∧ Ev (Boxed (freqR r) q p (op g)) := by
  let := Fintype.ofFinite I
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A:=A)
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=B)
  obtain ⟨op,H⟩ := encoder_coord (B:=B) hr hq hp.pos (RepsCart.reads_coord.mpr hp.reads)
  refine ⟨fun g x => op (fun y => g ((cr).symm y)) (cr x), ?_⟩
  intro f g hf hm
  let G : Hy ((I → ℝ) → S) := fun y => g ((cr).symm y)
  let F := fun a => f ((ck).symm a)
  have hmF : ModelsOn F G Set.univ :=
    fun _ _ _ hx => hm trivial (reads_symm hx)
  have ha : ∀ a, Hol F (disc (Check.rate true r) a) := by
    intro a v hv hd
    refine hf.hol ((ck).symm a) ?_ ?_
    · apply Cart.arc_coord.mp
      simpa only [LinearEquiv.apply_symm_apply]
    · intro t ht
      apply Cart.high_coord.mp
      simp only [map_sub, LinearEquiv.apply_symm_apply]
      exact hd ht
  have ht : Tiles (ck P) F := by
    intro t ht a
    unfold F
    rw [map_add]
    apply hf.tile
    apply (Port.slides R _ _).mpr
    rwa [LinearEquiv.apply_symm_apply]
  obtain ⟨hmG,hg⟩ := H hmF ha (fun _ => hf.price _) ht
  have hb : Ev (Boxed (freqR r) q p (fun x => op G (cr x))) := by
    filter_upwards [hg] with _ h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact h.2.smooth.comp (cr).toContinuousLinearEquiv.contDiff
    · intro u hu x
      dsimp only
      rw [map_add,h.2.tile ((Port.raw (A:=A) ..).mp hu)]
    · rw [align A R]
      change Roll _ _ (fun x => op G (cr ((cr).symm x)))
      simpa only [LinearEquiv.apply_symm_apply] using h.1
  refine ⟨⟨?_, (boxed_rate hr hb).tame⟩, hb⟩
  intro a _ x hx
  simpa only [F, LinearEquiv.symm_apply_apply] using
    hmG trivial (RepsCart.reads_coord.mpr hx)

theorem encode {f : A → B} (hr : 0 < r) (hq : r*q < h) (hp : Loop P p)
    (hf : Stored h (Check.rate true r) P f) :
    ∃ g : Hy (R → S), Matches f g ∧ Ev (Boxed (freqR r) q p g) := by
  obtain ⟨g,hm⟩ := hf.lift
  obtain ⟨op,H⟩ := encoder (B:=B) hr hq hp
  exact ⟨_, H hf hm⟩

end Rolling

/-! ## Sized differences of fields -/

variable {R S : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Uniform bound, derivatives through n. -/
def Cap (n : ℕ) (r : ℝ) (g : R → S) : Prop :=
  ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ r

def Diff (n : ℕ) (r : ℝ) (g g' : R → S) : Prop :=
  ∀ i ≤ n, ∀ x, dist (iteratedFDeriv ℝ i g x) (iteratedFDeriv ℝ i g' x) ≤ r

section
variable {m n : ℕ} {r s t : ℝ} {f g h : R → S}

theorem Cap.mono (hc : Cap n r f) (hm : m ≤ n) (hs : r ≤ s) : Cap m s f :=
  fun i hi x => le_trans (hc i (le_trans hi hm) x) hs

theorem Cap.val (hc : Cap n r f) (x : R) : ‖f x‖ ≤ r := by
  simpa only [norm_iteratedFDeriv_zero] using hc 0 (Nat.zero_le _) x

theorem Diff.mono (hd : Diff n r f g) (hm : m ≤ n) (hs : r ≤ s) : Diff m s f g :=
  fun i hi x => le_trans (hd i (le_trans hi hm) x) hs

theorem Diff.refl (hr : 0 ≤ r) : Diff n r f f :=
  fun _ _ _ => (dist_self _).trans_le hr

theorem Diff.symm (hd : Diff n r f g) : Diff n r g f :=
  fun i hi x => (dist_comm ..).trans_le (hd i hi x)

theorem Diff.trans (hd : Diff n r f g) (he : Diff n s g h) (ht : r+s ≤ t) : Diff n t f h :=
  fun i hi x => (dist_triangle ..).trans ((add_le_add (hd i hi x) (he i hi x)).trans ht)

theorem Cap.grow (hc : Cap m r f) (hd : Diff n s f g) (hm : m ≤ n) (ht : r+s ≤ t) :
    Cap m t g := by
  intro i hi x
  have aux {a b : R [×i]→L[ℝ] S} (ha : ‖a‖ ≤ r) (hb : dist a b ≤ s) : ‖b‖ ≤ t := by
    rw [← dist_zero_left] at ha ⊢
    exact (dist_triangle ..).trans ((add_le_add ha hb).trans ht)
  exact aux (hc i hi x) (hd i (hi.trans hm) x)

theorem nat_inf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

theorem diff_iff (n : ℕ) (r : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Diff n r f g ↔ Cap n r (f-g) := by
  simp only [Diff, Cap, dist_eq_norm, iteratedFDeriv_sub (hf.of_le (nat_inf _))
    (hg.of_le (nat_inf _)), Pi.sub_apply]

end

/-! ## Smooth limits -/

/-- Decay and smoothness schedule. -/
structure Plan (n : ℕ → ℕ) (r : ℕ → ℝ) : Prop where
  mono : Monotone n
  deep : ∀ k, ∃ j, k ≤ n j
  half (j : ℕ) : r (j+1) ≤ r j / 2

section

variable {n : ℕ → ℕ} {r : ℕ → ℝ}

theorem half_sum (a : ℝ) : HasSum (fun i => (1/2)^i * a) (2*a) := by
  have h : HasSum (fun i => (1/2:ℝ)^i) 2 := by
    convert hasSum_geometric_of_lt_one (r:=1/2) (by norm_num) (by norm_num) using 1
    norm_num
  exact h.mul_right a

theorem Plan.tail (H : Plan n r) (j i : ℕ) : r (i+j) ≤ (1/2)^i * r j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add,pow_succ]
    exact (H.half _).trans ((div_le_div_of_nonneg_right ih (by norm_num)).trans_eq (by ring))

def finish (f : ℕ → S) : S :=
  f 0 + ∑' i, (f (i+1) - f i)

variable [CompleteSpace S]

omit [NormedSpace ℝ S] in
theorem Plan.finish_sub (H : Plan n r) (f : ℕ → S)
    (hd : ∀ j, ‖f (j+1) - f j‖ ≤ r j) (j : ℕ) :
    finish f - f j = ∑' i, (f (i+j+1) - f (i+j)) := by
  have h : Summable (fun i => f (i+1) - f i) :=
    (half_sum (r 0)).summable.of_norm_bounded fun i => (hd i).trans (H.tail 0 i)
  rw [finish, ← h.sum_add_tsum_nat_add j, Finset.sum_range_sub]
  abel

omit [NormedSpace ℝ S] in
theorem Plan.finish_dist (H : Plan n r) (f : ℕ → S)
    (hd : ∀ j, dist (f j) (f (j+1)) ≤ r j) (j : ℕ) :
    dist (f j) (finish f) ≤ 2*r j := by
  have h (j) : ‖f (j+1) - f j‖ ≤ r j := by rw [← dist_eq_norm, dist_comm]; exact hd j
  rw [dist_comm, dist_eq_norm, H.finish_sub f h]
  exact tsum_of_norm_bounded (half_sum _) fun i => (h _).trans (H.tail j i)

def finishField (f : ℕ → R → S) (x : R) := finish (fun j => f j x)

theorem Plan.field [Deck R] (H : Plan n r) {p : R} {f : ℕ → R → S}
    (ht : ∀ j, Tiled p (f j)) (hd : ∀ j, Diff (n j) (r j) (f j) (f (j+1))) :
    Tiled p (finishField f) ∧ ∀ j, Diff (n j) (2*r j) (f j) (finishField f) := by
  let g := fun i => f (i+1) - f i
  have hg (i) : Cap (n i) (r i) (g i) :=
    (diff_iff _ _ (ht _).smooth (ht _).smooth).mp (hd i).symm
  have aux (j) : ContDiff ℝ (n j) (finishField f - f j) ∧
      Cap (n j) (2*r j) (finishField f - f j) := by
    rw [show finishField f - f j = (fun x => ∑' i, g (i+j) x) from
      funext fun x => H.finish_sub _ (fun i => (hg i).val x) j]
    have hc (i : ℕ) : ContDiff ℝ (n j : ℕ∞) (g (i+j)) :=
      ((ht _).smooth.sub (ht _).smooth).of_le (nat_inf _)
    have hb (k i : ℕ) (x : R) (hk : (k : ℕ∞) ≤ n j) :
        ‖iteratedFDeriv ℝ k (g (i+j)) x‖ ≤ (1/2)^i * r j :=
      (hg _ k ((show k ≤ n j by exact_mod_cast hk).trans (H.mono (Nat.le_add_left ..))) x).trans
        (H.tail j i)
    have hv : ∀ k : ℕ, (k : ℕ∞) ≤ n j → Summable (fun i : ℕ => (1/2)^i * r j) :=
      fun _ _ => (half_sum _).summable
    refine ⟨contDiff_tsum hc hv hb, ?_⟩
    intro k hk x
    have hk' : (k : ℕ∞) ≤ n j := by exact_mod_cast hk
    rw [iteratedFDeriv_tsum hc hv hb hk']
    exact tsum_of_norm_bounded (half_sum _) fun i => hb k i x hk'
  have he : ContDiff ℝ ∞ (finishField f) := by
    refine contDiff_infty.mpr fun k => ?_
    obtain ⟨j,hj⟩ := H.deep k
    have hc := (aux j).1.add ((ht j).smooth.of_le (nat_inf _))
    simp only [Pi.sub_apply, sub_add_cancel] at hc
    exact hc.of_le (by exact_mod_cast hj)
  refine ⟨⟨he, ?_⟩, fun j =>
    ((diff_iff _ _ he (ht j).smooth).mpr (aux j).2).symm⟩
  intro u hu x
  exact congrArg finish (funext fun j => (ht j).tile hu x)

end

theorem tile_iter [Deck R] {p : R} {g : R → S} (ht : Tiled p g) (i : ℕ) :
    Tiles p (iteratedFDeriv ℝ i g) := by
  intro u hu x
  rw [← iteratedFDeriv_comp_add_right, funext (ht.tile hu)]

/-! ## Field transfer estimates -/

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [RepsCart A R]

section Tame

local notation "I" => Cart.Index A
local notation "cr" => RepsCart.coord (A:=A) (R:=R)

theorem tame_fixed [Deck R] [Sheet R] [Deck A] [Port A R]
    {P : A} {p : R} (hp : Loop P p) {g : R → S} (ht : Tiled p g) :
    TameZ g (Set.univ : Set A) := by
  let := Fintype.ofFinite I
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A:=A)
  have hpos (i) : 0 < cr p i :=
    ev_const.mp ((RepsCart.reads_coord.mpr hp.reads i).ev_pos (hp.pos i))
  intro _ _ _ _ i
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=0) (b:=cr p)).exists_bound_of_continuousOn
    ((ht.smooth.continuous_iteratedFDeriv (nat_inf i)).comp
      (cr).symm.toContinuousLinearEquiv.continuous).continuousOn
  have hb (x : R) : ‖iteratedFDeriv ℝ i g x‖ ≤ C := by
    let y (j) := Int.fract (cr x j / cr p j) * cr p j
    have hs : Slides p (x - (cr).symm y) := by
      apply (Port.raw (A:=A) ..).mpr
      rw [map_sub,LinearEquiv.apply_symm_apply]
      intro j
      refine ⟨⌊cr x j / cr p j⌋, ?_⟩
      dsimp only [Pi.sub_apply, y]
      rw [Int.fract,sub_mul,div_mul_cancel₀ _ (hpos j).ne',sub_sub_cancel]
    have he := tile_iter ht i hs ((cr).symm y)
    rw [add_sub_cancel] at he
    rw [he]
    exact hC y ⟨fun j => mul_nonneg (Int.fract_nonneg _) (hpos j).le,
      fun j => mul_le_of_le_one_left (hpos j).le (Int.fract_lt_one _).le⟩
  exact ⟨.of_forall ((ht.smooth.of_le (nat_inf _)).contDiffAt),
    (Moderate.const C).of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall (hb _)))⟩

end Tame

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [RepsCart B S]

variable {f f' : A → B} {g g' : Hy (R → S)} {n : ℕ}

variable [Deck R] {p p' : Hy R}

theorem reads_replace {b : B} {x y : Hy S} (hx : Reads b x)
    (hd : ∀ n : ℕ, Ev (dist x y ≤ stepR n)) : Reads b y := by
  apply hx.of_flat_norm
  refine flat_iff.mpr fun r => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt r
  filter_upwards [hd n, stepR_lt hn] with _ hd h
  rw [abs_of_nonneg (norm_nonneg _), ← dist_eq_norm, dist_comm]
  exact hd.trans_lt h

omit [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [RepsCart A R] in
theorem matches_replace (hm : Matches f g) (ht : Ev (Tiled p g)) (ht' : Ev (Tiled p' g'))
    (hd : ∀ n : ℕ, Ev (Diff n (stepR n) g g')) : Matches f g' := by
  constructor
  · intro a _ x hx
    refine reads_replace (hm.models trivial hx) fun n => ?_
    filter_upwards [ht,ht',hd n] with _ h h' hd
    rw [dist_eq_norm]
    exact ((diff_iff _ _ h.smooth h'.smooth).mp hd).val x
  · intro a _ x hx n
    refine ⟨ht'.mono (fun h => (h.smooth.of_le (nat_inf n)).contDiffAt), ?_⟩
    refine ((hm.tame trivial hx n).2.add (moderate_stepR n)).of_bound
      (.of_le (.of_forall (norm_nonneg _)) ?_)
    filter_upwards [hd n] with _ hd
    rw [← dist_zero_left, ← dist_zero_left]
    exact (dist_triangle ..).trans (add_le_add le_rfl (hd n le_rfl x))

omit [Deck R] in
theorem calm_of_cap [TransferTheory] {d : Hy ℝ} (hm : Matches f g)
    (hc : Ev (Cap 1000 d g)) (hd : d ≲[thin] 1) :
    (∀ a, Price 0 (f a)) ∧ Calm f := by
  constructor
  · intro a
    obtain ⟨x,hx⟩ := exists_reads a
    apply (hm.models trivial hx).price_norm_iff.mpr
    simp only [stepR_zero]
    refine Budget.Bound.trans ?_ hd
    exact .of_le (.of_forall (norm_nonneg _)) (hc.mono fun h => h.val _)
  · intro i hi a
    obtain ⟨x,hx⟩ := exists_reads a
    intro v hv
    refine (hm.models.price_iter_iff hm.tame .univ hx).mp ?_ v hv
    simp only [stepR_zero]
    refine Budget.Bound.trans ?_ hd
    exact .of_le (.of_forall (norm_nonneg _)) (hc.mono fun h => h i hi _)

variable [Deck A] [Sheet R] [Port A R]
variable {P P' : A} {q h r : ℝ}

theorem cap_of_hol [TransferTheory] (hp : Loop P p) (ht : Ev (Tiled p g)) (hm : Matches f g)
    (ha : ∀ a, Hol f (disc r a)) (hb : ∀ a, Price h (f a))
    (hs : ∀ (i : ℕ), i ≤ n → q < h-i*r) : Ev (Cap n (stepR q) g) := by
  suffices Ev (∀ i : Fin (n+1), ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ stepR q) from
    this.mono fun h i hi => h ⟨i,Nat.lt_succ_iff.mpr hi⟩
  refine ev_fin.mpr fun i => ev_forall.mpr fun x => ?_
  obtain ⟨a,u,hx,hu⟩ := hp.mod_slide x
  have hh : RateZ g (disc r a) h r :=
    TransferTheory.rate_of_hol (fun _ _ => hm.models trivial)
      (hm.tame.mono (Set.subset_univ _)) (ha a) (fun b _ => hb b)
  have e := thin_lt (hh mem_disc_self hx i).2 (hs i (Nat.lt_succ_iff.mp i.isLt))
  filter_upwards [ht,hu,e] with _ t s e
  have he := tile_iter t i s (x-u)
  rw [sub_add_cancel] at he
  rw [he]
  exact (le_abs_self _).trans e.le

theorem diff_of_price [TransferTheory] (hp : Loop P p) (he : Ev (p = p'))
    (ht : Ev (Tiled p g)) (ht' : Ev (Tiled p' g')) (hm : Matches f g) (hm' : Matches f' g')
    {w w' r₁ r₂ : ℝ}
    (ha : Stored w r₁ P f) (ha' : Stored w' r₂ P' f') (hr : r₁ ≤ r) (hr' : r₂ ≤ r)
    (hb : ∀ a, Price h (f a - f' a))
    (hs : ∀ (i : ℕ), i ≤ n → q < h-i*r) : Ev (Diff n (stepR q) g g') := by
  have t : Ev (Tiled p (g - g')) := by
    filter_upwards [ht,ht',he] with _ t t' e
    refine ⟨t.smooth.sub t'.smooth, ?_⟩
    rw [← e] at t'
    intro u hu x
    simp only [Pi.sub_apply,t.tile hu,t'.tile hu]
  have m : Matches (f-f') (g-g') :=
    ⟨(fun _ ha _ hx => (hm.models ha hx).sub (hm'.models ha hx)), hm.tame.sub hm'.tame⟩
  have a (x) : Hol (f-f') (disc r x) := by
    intro v hv hd
    exact (ha.hol x hv (fun _ h => disc_anti hr (hd h))).sub
      (ha'.hol x hv (fun _ h => disc_anti hr' (hd h)))
  filter_upwards [ht, ht', cap_of_hol hp t m a hb hs] with _ t t' d
  exact (diff_iff _ _ t.smooth t'.smooth).mpr d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive
