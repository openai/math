module

public import OAI.NumberTheory.Langlands.BlochKato.Hedge.TransverseAPI
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Soft
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Gain

/-!
# Bounds in slabs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section Fam _root_.MeasureTheory Filter _root_.Topology Transverse Sheets
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {p : Nat.Primes}
  {R : Radar F} {M : F.Model} {L : Filter ℝ}
  {s c d : ℝ}
  {X Y Z : Strip F p}

structure Prime (R : Radar F) (M : F.Model) (p : Nat.Primes) : Prop where
  jet : R.JetLaws
  good : p ∈ B.good
  film (z) : Film (R.j p z) p M.val 1

structure Here (R : Radar F) (M : F.Model) (p : Nat.Primes) (s : ℝ) : Prop
    extends Prime R M p where
  pos : 0 < s

/-- A soft strip of subobjects. -/
structure Under (R : Radar F) (M : F.Model) (X : Strip F p) : Prop where
  soft (t) : Soft R (fun z => X z t)
  le : ∀ᵐ z ∂legMeasure G p, ∀ t, X z t ≤ M.val

lemma Box.under (h : Box R M c s X) : Under R M X :=
  ⟨h.soft, h.housed.mono fun _ e => e.le⟩

lemma Box.mono (h : Box R M c s X) (le : c ≤ d) : Box R M d s X :=
  ⟨h.soft, h.housed.mono fun _ e => e.mono le⟩

lemma area (f : Here R M p s) (z t) :
    R.j p z M.val (F.triangle p s t M.val) =
      ENNReal.ofReal (max t 0 ^ 2 / (2*s)) := by
  rcases le_total 0 t with ht|ht
  · rw [max_eq_left ht, (f.film z).triangle f.pos ht, one_mul]
  · rw [max_eq_right ht, F.triangle_nonpos p s ht]; simp

lemma cap (f : Here R M p s) {x y : F} (z) (le : x ≤ M.val)
    {t} (h : F.triangle p s t M.val ≤ y) :
    R.j p z x y ≤ ENNReal.ofReal (max t 0 ^ 2 / (2*s)) :=
  (R.j p z |>.mono le h).trans_eq (area f z t)

lemma bounded (f : Here R M p s) {x y : F} (z) (le : x ≤ M.val)
    {t} (h : F.triangle p s t M.val ≤ y) : R.j p z x y ≠ ⊤ :=
  ((cap f z le h).trans_lt ENNReal.ofReal_lt_top).ne

lemma gap_int (f : Here R M p s) (h : Under R M X) (e : Box R M c s Y) (t) :
    Integrable (gap R s X Y t) (legMeasure G p) := by
  have a := ((h.soft t).gap (e.soft t) f.jet f.good).ennreal_toReal
  refine Integrable.const_mul ?_ _
  refine Integrable.of_bound a.aestronglyMeasurable (max (t+c) 0 ^ 2 / (2*s)) ?_
  filter_upwards [h.le,e.housed] with z hz he
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hs := f.pos
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (cap f z (hz t) (he t).1)

lemma gap_nonneg (hs : 0 < s) {t} (ht : 0 < t) (z) : 0 ≤ gap R s X Y t z :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

lemma charge_int (f : Here R M p s) (h : Box R M c s X) (t) :
    Integrable (charge R M s X t) (legMeasure G p) :=
  (gap_int f (X := fun _ _ => M.val) ⟨fun _ => Soft.const _,
    Eventually.of_forall fun _ _ => le_rfl⟩ h t).sub (integrable_const _)

lemma charge_bound (f : Here R M p s) (h : Box R M c s X) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∀ᵐ z ∂legMeasure G p, ‖charge R M s X t z‖ ≤ C := by
  let d := max c 0
  have hd : 0 ≤ d := le_max_right ..
  refine ⟨2*d, ?_⟩
  filter_upwards [eventually_gt_atTop d] with t ht
  filter_upwards [(h.mono (le_max_left .. : c ≤ d)).housed] with z hz
  unfold charge
  rw [Real.norm_eq_abs, abs_le]
  have hs := f.pos
  have ht0 := lt_of_le_of_lt hd ht
  have sq : d^2 ≤ d*t := by rw [sq]; gcongr
  constructor
  · have lo := ENNReal.toReal_mono (bounded f z le_rfl (hz t).1)
      ((R.j p z).anti_right (hz t).2)
    rw [area f, max_eq_left (sub_nonneg.mpr ht.le), ENNReal.toReal_ofReal (by positivity)] at lo
    refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left lo (by positivity)) le_rfl)
    field_simp
    nlinarith
  · have up := ENNReal.toReal_le_of_le_ofReal (by positivity) (cap f z le_rfl (hz t).1)
    rw [max_eq_left (add_nonneg ht0.le hd)] at up
    refine (sub_le_sub (mul_le_mul_of_nonneg_left up (by positivity)) le_rfl).trans ?_
    field_simp
    nlinarith

lemma gap_eq (f : Here R M p s) (h : Box R M c s X) (e : Box R M d s Y) (t) :
    ∀ᵐ z ∂legMeasure G p, gap R s X Y t z =
      gap R s Y X t z + charge R M s Y t z - charge R M s X t z := by
  filter_upwards [h.housed,e.housed] with z u v
  let g := R.j p z
  have eq : g M.val (X z t) + g (X z t) (Y z t) =
      g M.val (Y z t) + g (Y z t) (X z t) := by
    rw [← g.inf (X z t), g.add (u.le t) inf_le_left, inf_comm,
      ← g.inf (Y z t), g.add (v.le t) inf_le_left]
  replace eq := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_add (bounded f z le_rfl (u t).1) (bounded f z (u.le t) (v t).1),
    ENNReal.toReal_add (bounded f z le_rfl (v t).1) (bounded f z (v.le t) (u t).1)] at eq
  unfold gap charge
  linear_combination s/t * eq

lemma fits_of_bound (deep : L ≤ atTop) (hs : 0 < s) {b : ℝ → ℝ}
    (lim : Tendsto b L (𝓝 0))
    (h : ∀ᶠ t in atTop, 0 < t → (∫ z, gap R s X Y t z ∂legMeasure G p) ≤ b t) :
    Fits R L s X Y := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (((eventually_gt_atTop 0).mono fun _ ht =>
      integral_nonneg (gap_nonneg hs ht)).filter_mono deep) ?_
  exact ((eventually_gt_atTop 0).mp h).filter_mono deep

lemma Fits.smaller (f : Here R M p s) (deep : L ≤ atTop)
    (x : Under R M X) (y : Under R M Y) (z : Box R M c s Z)
    (h : Fits R L s X Z)
    (le : ∀ᵐ w ∂legMeasure G p, ∀ t, Y w t ≤ X w t) : Fits R L s Y Z := by
  refine fits_of_bound deep f.pos h (Eventually.of_forall fun t ht =>
    integral_mono_ae (gap_int f y z t) (gap_int f x z t) ?_)
  filter_upwards [x.le,z.housed,le] with w u v l
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (bounded f w (u t) (v t).1) ((R.j p w).mono_left (l t)))
    (div_nonneg f.pos.le ht.le)

lemma Under.sup (x : Under R M X) (y : Under R M Y) : Under R M (X ⊔ Y) :=
  ⟨fun t => (x.soft t).sup (y.soft t),
    (x.le.and y.le).mono fun _ ⟨a,b⟩ t => sup_le (a t) (b t)⟩

lemma Fits.sup (f : Here R M p s) (deep : L ≤ atTop)
    (x : Under R M X) (y : Under R M Y) (z : Box R M c s Z)
    (h : Fits R L s X Z) (e : Fits R L s Y Z) : Fits R L s (X ⊔ Y) Z := by
  unfold Fits at h e
  replace h := h.add e
  rw [add_zero] at h
  refine fits_of_bound deep f.pos h (Eventually.of_forall fun t ht => ?_)
  rw [← integral_add (gap_int f x z t) (gap_int f y z t)]
  refine integral_mono_ae (gap_int f (x.sup y) z t)
    ((gap_int f x z t).add (gap_int f y z t)) ?_
  filter_upwards [x.le,y.le,z.housed] with w u v a
  have bx := bounded f w (u t) (a t).1
  have by' := bounded f w (v t) (a t).1
  dsimp [gap]
  rw [← mul_add, ← ENNReal.toReal_add bx by']
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨bx,by'⟩)
    ((R.j p w).sup_left ..)) (div_nonneg f.pos.le ht.le)

lemma Fits.transfer (f : Here R M p s) (deep : L ≤ atTop)
    (x : Box R M c s X) (y : Box R M d s Y)
    (h : Fits R L s Y X) (u : Set (PhasePair G p)) {a b}
    (hx : Tendsto (fun t => ∫ z in u, charge R M s X t z ∂legMeasure G p) L (𝓝 a))
    (hy : Tendsto (fun t => ∫ z in u, charge R M s Y t z ∂legMeasure G p) L (𝓝 b)) :
    Tendsto (fun t => ∫ z in u, gap R s X Y t z ∂legMeasure G p) L (𝓝 (b-a)) := by
  have hg : Tendsto (fun t => ∫ z in u, gap R s Y X t z ∂legMeasure G p) L (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_ <;>
      filter_upwards [(eventually_gt_atTop 0).filter_mono deep] with t ht
    · exact integral_nonneg (gap_nonneg f.pos ht)
    · exact setIntegral_le_integral (gap_int f y.under x t)
        (Eventually.of_forall (gap_nonneg f.pos ht))
  have lim := (hg.add hy).sub hx
  rw [zero_add] at lim
  refine lim.congr fun t => ?_
  have ig := (gap_int f y.under x t).integrableOn (s := u)
  have iy := (charge_int f y t).integrableOn (s := u)
  rw [← integral_add ig iy]
  refine (integral_sub (ig.add iy) (charge_int f x t).integrableOn).symm.trans ?_
  exact (integral_congr_ae (ae_restrict_of_ae (gap_eq f x y t))).symm

end OAI.NumberTheory.Langlands.BlochKato.Hedge
