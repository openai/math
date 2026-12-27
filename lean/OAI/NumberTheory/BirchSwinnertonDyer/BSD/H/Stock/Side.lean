module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Facts


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {A B : Type}

namespace Stock
open scoped RealInnerProductSpace
variable {X Y : Stock F A} {e : Axis}

/-- A direction witnessed at some ancestor.
This gives spectral vanishing on cells horizontally bounded,
pairing positively by a margin with the direction. -/
def Shade (X : Stock F A) (e : Axis) (P : Page) (d : Plane) : Prop :=
  ∃ Z, Witness Z P d ∧ Continues Z e X

lemma Witness.shade {P d} (h : X.Witness P d) (e) : X.Shade e P d :=
  ⟨X,h, .refl X e⟩

lemma Shade.cont {P d} (h : X.Shade e P d) (hc : X.Continues e Y) : Y.Shade e P d := by
  obtain ⟨Z,h,g⟩ := h; exact ⟨Z,h,g.trans hc⟩

lemma Shade.map {P d} (h : X.Shade e P d) (f : A → B) : (X.map f).Shade e P d := by
  obtain ⟨Z,h,g⟩ := h; exact ⟨_,h.map f,g.map f⟩

lemma Shade.same {P P' d d'} (h : X.Shade e P d)
    (he : P.place d = P'.place d') : X.Shade e P' d' := by
  obtain ⟨Z,⟨i,h⟩,g⟩ := h
  refine ⟨Z, ⟨i,fun s => ?_⟩, g⟩
  rw [← P'.dilate_place (s i).coe_nonneg, ← he, P.dilate_place (s i).coe_nonneg]
  exact h s

/-- Direction for a tripod slope inequality. -/
def legDir (e : Axis) (i : Fin 7) (t σ : ℝ) : Plane :=
  WithLp.toLp 2 (-t • e.val, PiLp.single 2 i σ)

lemma inner_legDir (e : Axis) (i : Fin 7) (t σ : ℝ) (q : Plane) :
    ⟪legDir e i t σ, q⟫ = σ * q.snd i - t * horizontal e q := by
  rw [horizontal_fst, WithLp.prod_inner_apply, legDir]
  simp [real_inner_smul_left, EuclideanSpace.inner_single_left]
  ring

/-- Shade for tripod leg `a`. This gives `q_i ≤ t ⟪e,q⟫` where `a` is
the positive leg, and `−q_i ≤ t ⟪e,q⟫` where it is the negative leg. -/
structure LegShade (X : Stock F A) (e : Axis) (i : Fin 7) (a : Fin 3) (t : ℝ) : Prop where
  pos (P : Page) (h : (P i).pos = a) : X.Shade e P (legDir e i t 1)
  neg (P : Page) (h : (P i).neg = a) : X.Shade e P (legDir e i t (-1))

lemma LegShade.cont {i a t} (h : X.LegShade e i a t) (hc : X.Continues e Y) :
    Y.LegShade e i a t :=
  ⟨fun P g => (h.pos P g).cont hc, fun P g => (h.neg P g).cont hc⟩

lemma LegShade.map {i a t} (h : X.LegShade e i a t) (f : A → B) :
    (X.map f).LegShade e i a t :=
  ⟨fun P g => (h.pos P g).map f, fun P g => (h.neg P g).map f⟩

lemma Shade.leg {P i t} (h : X.Shade e P (legDir e i t 1)) :
    X.LegShade e i (P i).pos t := by
  constructor <;> intro P' hP <;> apply h.same <;> refine Space.ext rfl ?_ <;>
    apply PiLp.ext <;> intro j <;> by_cases he : j = i
  all_goals simp [legDir, he, TLine.place, hP]

/-! ## The cost of a side copy -/

private lemma through_triangle (X : Stock F A) {W : Config F A} {f : A → B} {P : Page} {x y : Plane}
    (hx : W.Holds (P.place x) f) (hy : W.Holds (P.place y) f) (z : Plane) :
    X.through none (Obs.record (P.place z) f ::ₘ W) - X.through none W ≤
      (dist x z + dist y z - dist x y) / 2 * Real.log (Nat.card (X.map f).values) := by
  refine le_of_tendsto ((X.tendsto_through _ _).sub (X.tendsto_through _ _)) (.of_forall fun s => ?_)
  rw [Config.pull_cons, Obs.pull_record, Multiset.add_cons, sub_sub_sub_cancel_right]
  exact price_triangle none ((hx.pull X.sym).mono (Multiset.le_add_left ..))
    ((hy.pull X.sym).mono (Multiset.le_add_left ..)) z

private lemma add_record_le (X : Stock F A) (W : Config F A) (x : Point) (f : A → B) :
    X.through none W ≤ X.through none (Obs.record x f ::ₘ W) := by
  refine le_of_tendsto_of_tendsto' (X.tendsto_through _ _) (X.tendsto_through _ _) (fun s => ?_)
  rw [Config.pull_cons, Obs.pull_record, Multiset.add_cons]
  exact sub_le_sub_right (price_le_record ..) _

private lemma side_pre (h : X.Ready e) (P : Page) (x : Plane) (f : A → B) :
    X.entropy e.val ≤
      (X.through none ({Obs.record (P.place x) f} + {Obs.record e.val.place id}) -
        X.through none {Obs.record (P.place x) f}) +
      (1 + ‖x‖ - dist x (Base.plane e)) / 2 * Real.log (Nat.card (X.map f).values) := by
  rw [sub_add_eq_add_sub, le_sub_iff_add_le', Multiset.singleton_add]
  have a := h.free_shift none {Obs.record (P.place x) f} zero_le_one
  rw [one_smul, Config.shift_singleton, Obs.shift_record, ← P.place_add_ofBase, one_mul] at a
  rw [← a]
  refine (add_record_le X _ (P.place x) f).trans ?_
  rw [← sub_le_iff_le_add', ← Multiset.cons_zero, Multiset.cons_swap (Obs.record _ id),
    Multiset.cons_swap (Obs.record (P.place x) f)]
  have hx : dist x (x + Base.plane e) = 1 := by simp [dist_eq_norm, e.property]
  have hy : dist (Base.plane e) (x + Base.plane e) = ‖x‖ := by simp [dist_eq_norm]
  rw [← congrArg₂ (· + ·) hx hy, Multiset.cons_zero]
  exact through_triangle X (Config.holds_record (by simp)) (by
    rw [P.place_ofBase]
    exact fun a b g => congrArg f (Config.holds_record (f := id) (by simp [Base.place]) a b g)) _

private lemma cosine (d y : Plane) (hd : d ≠ 0) (s : ℝ) (hs : 0 ≤ s) :
    ‖s • d‖ - dist (s • d) y ≤ ⟪d,y⟫ / ‖d‖ := by
  rw [norm_smul, Real.norm_of_nonneg hs, dist_eq_norm, le_div_iff₀ (norm_pos_iff.mpr hd)]
  have h := real_inner_le_norm d (s • d - y)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  linarith

/-- The effect of a side copy. Add it on a fresh scale, paying (in entropy)
at most `(1 + cos(d,e)) / 2` times the log alphabet size. Promote. -/
lemma side (X : Stock F A) (he : X.Ready e) (P : Page) (d : Plane) (hd : d ≠ 0) (f : A → B) :
    ∃ Y : Stock F A, Y.Ready e ∧ X.Continues e Y ∧ Y.height ≤ X.height ∧
      (Y.map f).Shade e P d ∧
      X.entropy e.val ≤ Y.entropy e.val +
        (1 + ⟪d, Base.plane e⟫ / ‖d‖) / 2 * Real.log (Nat.card (X.map f).values) := by
  let W : Config F A := {Obs.record (P.place d) f}
  refine ⟨_, ready_promote (X.adjoin W) e, (X.continues_adjoin W e).trans (continues_promote ..),
    (height_promote ..).trans (X.height_record ..), ?_, ?_⟩
  · exact ⟨_, X.witness_adjoin W P d f (by simp [W]), (continues_promote ..).map f⟩
  rw [entropy_promote]
  refine ge_of_tendsto ((X.tendsto_through_adjoin W {Obs.record e.val.place id} none).add_const _)
    (.of_forall fun s => ?_)
  have hw : W.dilate s = {Obs.record (P.place ((s : ℝ) • d)) f} := by
    simp [W, Config.dilate, Obs.record, Obs.dilate, Pose.dilate, P.dilate_place s.coe_nonneg]
  rw [hw]
  have hl : 0 ≤ Real.log (Nat.card (X.map f).values) :=
    Real.log_nonneg (by exact_mod_cast Nat.card_pos)
  refine (side_pre he P ((s : ℝ) • d) f).trans ?_
  gcongr
  rw [add_sub_assoc]
  exact add_le_add le_rfl (cosine _ _ hd _ s.coe_nonneg)

namespace Side

/-- Fractional side-copy entropy cost. -/
def r (t : ℝ) : ℝ := (1 - t / Real.sqrt (1+t^2)) / 2

lemma r_nonneg (t : ℝ) : 0 ≤ r t := by
  apply div_nonneg _ (by norm_num)
  refine sub_nonneg.mpr (div_le_one_of_le₀ ?_ (by positivity))
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma r_le_inv {t : ℝ} (ht : 0 < t) : r t ≤ t⁻¹ := by
  have h : t ≤ Real.sqrt (1+t^2) := Real.le_sqrt_of_sq_le (by linarith)
  have h' : Real.sqrt (1+t^2) - t ≤ 1 :=
    sub_le_iff_le_add.mpr ((Real.sqrt_le_iff).mpr ⟨by positivity, by linarith⟩)
  calc
    r t ≤ 1 - t / Real.sqrt (1+t^2) := by
      have := r_nonneg t
      unfold r at *; linarith
    _ = (Real.sqrt (1+t^2) - t) / Real.sqrt (1+t^2) := by field_simp
    _ ≤ t⁻¹ := by rw [← one_div]; gcongr

lemma r_neg (t : ℝ) : r (-t) = 1 - r t := by
  unfold r
  rw [neg_sq, neg_div]
  ring

private lemma r_lip_pos {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    r x ≤ r y + (y-x)/2 := by
  have a : x / Real.sqrt (1+y^2) ≤ x / Real.sqrt (1+x^2) := by gcongr
  have b : (y-x) / Real.sqrt (1+y^2) ≤ y-x :=
    div_le_self (by linarith) (Real.le_sqrt_of_sq_le (by nlinarith))
  rw [sub_div] at b
  unfold r
  linarith

private lemma r_lip_neg {x y : ℝ} (hy : y ≤ 0) (h : x ≤ y) :
    r x ≤ r y + (y-x)/2 := by
  have := r_lip_pos (neg_nonneg.mpr hy) (neg_le_neg h)
  rw [r_neg, r_neg] at this
  linarith

lemma r_lip {x y : ℝ} (h : x ≤ y) : r x ≤ r y + (y-x)/2 := by
  rcases le_total 0 x with hx|hx
  · exact r_lip_pos hx h
  rcases le_total y 0 with hy|hy
  · exact r_lip_neg hy h
  linarith [r_lip_neg le_rfl hx, r_lip_pos le_rfl hy]

lemma r_pair (t : ℝ) {δ : ℝ} (h : 0 ≤ δ) :
    r (t-δ) + r (-t-δ) ≤ 1 + δ := by
  linarith [r_neg t, r_lip (sub_le_self t h), r_lip (sub_le_self (-t) h)]

end Side
open Side

lemma side_leg (X : Stock F A) (he : X.Ready e)
    (f : A → B) (i : Fin 7) (a : Fin 3) (t : ℝ) :
    ∃ Y : Stock F A, Y.Ready e ∧ X.Continues e Y ∧ Y.height ≤ X.height ∧
      (Y.map f).LegShade e i a t ∧
      X.entropy e.val ≤ Y.entropy e.val + r t * Real.log (Nat.card (X.map f).values) := by
  obtain ⟨b,hb⟩ := exists_ne a
  let P : Page := fun _ => ⟨a,b,hb.symm⟩
  have hnorm : ‖legDir e i t 1‖ = Real.sqrt (1 + t^2) := by
    rw [WithLp.prod_norm_eq_of_L2, legDir]
    simp [norm_smul, e.property, add_comm]
  have hn : legDir e i t 1 ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; positivity)
  obtain ⟨Y,hr,hc,hh,hs,h⟩ := X.side he P _ hn f
  refine ⟨Y,hr,hc,hh,hs.leg,?_⟩
  rw [inner_legDir, hnorm, horizontal_apply, real_inner_self_eq_norm_sq] at h
  simpa [Side.r, e.property, neg_div, sub_eq_add_neg] using h

/-- Compact tripod support with slope bound `T`. -/
def CompactShade (X : Stock F A) (e : Axis) (T : ℝ) : Prop :=
  ∀ i a, X.LegShade e i a T

lemma CompactShade.cont {T} (h : X.CompactShade e T) (hc : X.Continues e Y) :
    Y.CompactShade e T :=
  fun i a => (h i a).cont hc

lemma CompactShade.map {T} (h : X.CompactShade e T) (f : A → B) :
    (X.map f).CompactShade e T :=
  fun i a => (h i a).map f

lemma side_compact (X : Stock F A) (he : X.Ready e) (f : A → B) (T : ℝ) :
    ∃ Y : Stock F A, Y.Ready e ∧ X.Continues e Y ∧ Y.height ≤ X.height ∧
      (Y.map f).CompactShade e T ∧
      X.entropy e.val ≤ Y.entropy e.val +
        21 * r T * Real.log (Nat.card (X.map f).values) := by
  suffices h : ∀ s : Finset (Fin 7 × Fin 3), ∃ Y : Stock F A,
      Y.Ready e ∧ X.Continues e Y ∧ Y.height ≤ X.height ∧
      (∀ j ∈ s, (Y.map f).LegShade e j.1 j.2 T) ∧
      X.entropy e.val ≤ Y.entropy e.val +
        s.card * r T * Real.log (Nat.card (X.map f).values) by
    simpa [CompactShade, Finset.card_univ, show (7:ℝ) * 3 = 21 by norm_num]
      using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨X,he,.refl X e,le_rfl,by simp, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨Y,yr,yc,yh,ys,yl⟩ := ih
    obtain ⟨Z,zr,zc,zh,zs,zl⟩ := Y.side_leg yr f j.1 j.2 T
    refine ⟨Z,zr,yc.trans zc,zh.trans yh,?_,?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact zs
      · exact (ys k hk).cont (zc.map f)
    rw [(yc.map f).values] at zl
    rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    linarith

private lemma side_both (X : Stock F A) (he : X.Ready e)
    (f : A → B) {M : ℝ} (hM : (Nat.card (X.map f).values : ℝ) ≤ M)
    (i : Fin 7) (a : Fin 3) (t T : ℝ) :
    ∃ Y : Stock F A, Y.Ready e ∧ X.Continues e Y ∧ Y.height ≤ X.height ∧
      (Y.map f).LegShade e i a t ∧ (Y.map f).CompactShade e T ∧
      X.entropy e.val ≤ Y.entropy e.val + (r t + 21*r T) * Real.log M := by
  obtain ⟨Y,yr,yc,yh,ys,yl⟩ := X.side_leg he f i a t
  obtain ⟨Z,zr,zc,zh,zs,zl⟩ := Y.side_compact yr f T
  refine ⟨Z,zr,yc.trans zc,zh.trans yh,ys.cont (zc.map f),zs,?_⟩
  rw [(yc.map f).values] at zl
  have h : 0 ≤ r t + 21*r T := add_nonneg (r_nonneg _) (mul_nonneg (by norm_num) (r_nonneg _))
  linarith [mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast Nat.card_pos) hM) h]

/-! ## Compactification and splitting with budgets -/

namespace Side
variable {b β : ℝ}

/-- Aperture parameter for a budgeted split. -/
def window (b β : ℝ) := 10000 * (1 + Real.log b) / β^2

lemma window_pos (hb : 1 ≤ b) (hβ : 0 < β) : 0 < window b β := by
  have := Real.log_nonneg hb
  unfold window; positivity

/- Estimate scaled log range, for the compactification (and gap) costs.
Use `log (15*b/β) = log b + log (15/β) ≤ log b + 15/β`. -/
private lemma cost (hb : 1 ≤ b) (hβ : 0 < β) (hu : β ≤ 1)
    {M : ℝ} (hM : 0 < M) (h : M ≤ 15*b/β) :
    43 * (window b β)⁻¹ * Real.log M ≤ β/2 := by
  have bpos : 0 < b := by linarith
  have l := Real.log_nonneg hb
  have l' : Real.log M ≤ 15/β + Real.log b := by
    refine (Real.log_le_log hM h).trans ?_
    rw [mul_div_right_comm, Real.log_mul (by positivity) bpos.ne']
    gcongr
    exact Real.log_le_self (by positivity)
  rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (window_pos hb hβ)]
  refine (mul_le_mul_of_nonneg_left l' (by norm_num)).trans ?_
  unfold window
  field_simp
  nlinarith

end Side

lemma card_int_le (X : Stock F A) (f : A → ℤ) (lo hi : ℝ)
    (h : ∀ x ∈ X.values, lo ≤ f x ∧ (f x : ℝ) ≤ hi) :
    (Nat.card (X.map f).values : ℝ) ≤ hi - lo + 1 := by
  have sub : (X.map f).values ⊆ (Finset.Icc ⌈lo⌉ ⌊hi⌋ : Set ℤ) := by
    rw [values_map]
    rintro _ ⟨x,hx,rfl⟩
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (h x hx).1, Int.le_floor.mpr (h x hx).2⟩
  obtain ⟨x,hx⟩ := (X.map f).nonempty_values
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp (sub hx)
  have p : _ ≤ Nat.card (Finset.Icc ⌈lo⌉ ⌊hi⌋) :=
    Nat.card_le_card_of_injective _ (Set.inclusion_injective sub)
  rw [Nat.card_eq_finsetCard] at p
  replace p : (Nat.card (X.map f).values : ℤ) ≤ ⌊hi⌋ + 1 - ⌈lo⌉ :=
    (Int.ofNat_le.mpr p).trans_eq (Int.card_Icc_of_le _ _ (by omega))
  replace p := (Int.cast_le (R := ℝ)).mpr p
  push_cast at p
  linarith [Int.floor_le hi, Int.le_ceil lo]

variable {b β : ℝ}

/-- Compactification within budget. -/
lemma compactify (X : Stock F A) (he : X.Ready e) (f : A → ℤ)
    (hb : 1 ≤ b) (hf : ∀ x ∈ X.values, |(f x : ℝ)| ≤ b)
    (hβ : 0 < β) (hu : β ≤ 1) :
    ∃ Y : Stock F A, Y.Ready e ∧ X.Continues e Y ∧ Y.height ≤ X.height ∧
      X.entropy e.val ≤ Y.entropy e.val + β ∧
      (Y.map f).CompactShade e (window b β) := by
  obtain ⟨Y,yr,yc,yh,ys,yl⟩ := X.side_compact he f (window b β)
  refine ⟨Y,yr,yc,yh,yl.trans (add_le_add le_rfl ?_),ys⟩
  let n : ℝ := Nat.card (X.map f).values
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Nat.card_pos
  have hn' : n ≤ 15*b/β := (X.card_int_le f (-b) b fun x hx => abs_le.mp (hf x hx)).trans (by
    rw [le_div_iff₀ hβ]; nlinarith)
  refine le_trans ?_ ((Side.cost hb hβ hu (by linarith) hn').trans (by linarith))
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hn)
  linarith [r_le_inv (window_pos hb hβ), r_nonneg (window b β)]

/-- Install independent pad. -/
lemma with_pad (X : Stock F A) (e : Axis) (m : ℕ) (hm : 0 < m) :
    ∃ Y : Stock F (A × ℤ), Y.Ready e ∧ X.Continues e (Y.map Prod.fst) ∧
      Y.height ≤ X.height ∧
      Y.entropy e.val = X.entropy e.val + Real.log m ∧
      ∀ y ∈ Y.values, 0 ≤ y.2 ∧ y.2 < m := by
  have : NeZero m := ⟨hm.ne'⟩
  let D := X.prod (full F (Fin m))
  let f : A × Fin m → A × ℤ := Prod.map id fun i => i.val
  have hf : Function.Injective f := Function.injective_id.prodMap
    (Int.ofNat_injective.comp Fin.val_injective)
  refine ⟨(D.map f).promote e, ready_promote .., ?_, ?_, ?_, ?_⟩
  · exact (X.continues_prod_left _ e).trans (((D.map f).continues_promote e).map Prod.fst)
  · refine (height_promote ..).trans ((D.height_map f).trans ?_)
    simpa [height_full] using X.height_prod (full F (Fin m))
  · rw [entropy_promote, entropy_map_eq _ _ hf.injOn]
    simp [D, entropy_prod, entropy_full, e.property]
  · rw [values_promote, values_map]
    rintro _ ⟨⟨x,i⟩,_,rfl⟩
    exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr i.isLt⟩

private lemma pad_cost (hb : 1 ≤ b) (hβ : 0 < β) (hu : β ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) + 2*b ≤ 20*b/β ∧
      (1 + 43*(window b β)⁻¹) * Real.log (m + 2*b) ≤ Real.log m + β := by
  let m := ⌈10*b/β⌉₊
  have bp : 0 < b := by linarith
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  have mh : (m : ℝ) + 2*b ≤ 15*b/β := by
    have a : (m : ℝ) < 10*b/β + 1 := Nat.ceil_lt_add_one (by positivity)
    refine (add_le_add a.le le_rfl).trans ?_
    field_simp
    nlinarith
  refine ⟨m, hm, mh.trans (by gcongr; norm_num), ?_⟩
  have h := Side.cost hb hβ hu (by positivity) mh
  have l : Real.log (m + 2*b) - Real.log m ≤ β/2 := by
    rw [← Real.log_div (by positivity) mp.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have ml : 10*b ≤ (m : ℝ)*β := (div_le_iff₀ hβ).mp (Nat.le_ceil _)
    field_simp
    linarith
  linarith

private lemma pair_cost (t T M : ℝ) (hT : 0 < T) (hM : 1 ≤ M) :
    (r (t-T⁻¹) + 21*r T) * Real.log M +
      (r (-t-T⁻¹) + 21*r T) * Real.log M ≤
      (1 + 43*T⁻¹) * Real.log M := by
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hM)
  linarith [r_pair t (inv_nonneg.mpr hT.le), r_le_inv hT]

lemma slope_split (X : Stock F A) (e : Axis) (f : A → ℤ)
    (hb : 1 ≤ b) (hf : ∀ x ∈ X.values, |(f x : ℝ)| ≤ b)
    (hβ : 0 < β) (hu : β ≤ 1)
    (i : Fin 7) (L : TLine) (t : ℝ) :
    let T := window b β
    let g := fun y : A × ℤ => f y.1 - y.2
    ∃ Y : Stock F (A × ℤ), Y.Ready e ∧ X.Continues e (Y.map Prod.fst) ∧
      Y.height ≤ X.height ∧
      X.entropy e.val ≤ Y.entropy e.val + β ∧
      (∀ y ∈ Y.values, |(y.2 : ℝ)| ≤ 20*b/β ∧ |(g y : ℝ)| ≤ 20*b/β) ∧
      (Y.map Prod.snd).CompactShade e T ∧ (Y.map g).CompactShade e T ∧
      (Y.map Prod.snd).LegShade e i L.pos (t-T⁻¹) ∧
      (Y.map g).LegShade e i L.neg (-t-T⁻¹) := by
  intro T g
  obtain ⟨m,mp,mh,ml⟩ := pad_cost hb hβ hu
  obtain ⟨W,wr,wc,wh,we,wv⟩ := X.with_pad e m mp
  have w₁ : ∀ y ∈ W.values, 0 ≤ (y.2 : ℝ) ∧ (y.2 : ℝ) ≤ m - 1 := by
    intro y hy
    exact ⟨by exact_mod_cast (wv y hy).1, by exact_mod_cast Int.le_sub_one_of_lt (wv y hy).2⟩
  have w₂ : ∀ y ∈ W.values, -(m - 1) - b ≤ (g y : ℝ) ∧ (g y : ℝ) ≤ b := by
    intro y hy
    have hy' : y.1 ∈ X.values := by rw [← wc.values, values_map]; exact ⟨y,hy,rfl⟩
    obtain ⟨a,a'⟩ := abs_le.mp (hf y.1 hy')
    obtain ⟨d,d'⟩ := w₁ y hy
    rw [show (g y : ℝ) = f y.1 - y.2 from Int.cast_sub ..]
    constructor <;> linarith only [a,a',d,d']

  have h₁ : (Nat.card (W.map Prod.snd).values : ℝ) ≤ m + 2*b :=
    (W.card_int_le _ _ _ w₁).trans (by linarith only [hb])
  obtain ⟨V,vr,vc,vh,vs,vk,vl⟩ := side_both W wr _ h₁ i L.pos (t-T⁻¹) T
  have h₂ : (Nat.card (V.map g).values : ℝ) ≤ m + 2*b := by
    rw [(vc.map g).values]
    exact (W.card_int_le _ _ _ w₂).trans_eq (by ring)
  obtain ⟨Y,yr,yc,yh,ys,yk,yl⟩ := side_both V vr _ h₂ i L.neg (-t-T⁻¹) T
  have mp' : (0:ℝ) < m := by exact_mod_cast mp
  refine ⟨Y,yr,wc.trans ((vc.trans yc).map _),yh.trans (vh.trans wh),?_,?_,
    vk.cont (yc.map _), yk, vs.cont (yc.map _), ys⟩
  · have p := pair_cost t T (m + 2*b) (window_pos hb hβ) (by linarith only [hb, mp'])
    change (1 + 43*T⁻¹) * _ ≤ _ at ml
    linarith only [we,vl,yl,p,ml]
  rw [yc.values, vc.values]
  intro y hy
  obtain ⟨a,a'⟩ := w₁ y hy
  obtain ⟨d,d'⟩ := w₂ y hy
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith only [mh,a,a',d,d',hb,mp']

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
