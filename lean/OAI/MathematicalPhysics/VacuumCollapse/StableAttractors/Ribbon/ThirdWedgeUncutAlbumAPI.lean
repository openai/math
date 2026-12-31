module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbum

/-!
# Reading an album locally

Main lemmas `Album.SoundAt.absent`, `here`, `clear` for plots and
`Album.Sound.absent`, `here`, `clear` without parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology Set Wedge

/-! ## Taper support in tube coordinates -/

namespace Case

section
variable {Y : Type*} [TopologicalSpace Y] {x : Y} {f g : Y → ℝ}
  {B B' : Y → Prop} {U U' : Prop}

/-- Germ support is internal to B; at core U the germ is one. -/
private structure Cert (f : Y → ℝ) (x : Y) (B : Y → Prop) (U : Prop) : Prop where
  van : ¬ (∀ᶠ y in 𝓝 x, B y) → ∀ᶠ y in 𝓝 x, f y = 0
  one : U → ∀ᶠ y in 𝓝 x, f y = 1

private theorem Cert.mul (hf : Cert f x B U) (hg : Cert g x B' U') :
    Cert (fun y => f y * g y) x (fun y => B y ∧ B' y) (U ∧ U') where
  van h := by
    by_cases hf' : ∀ᶠ y in 𝓝 x, B y
    · exact (hg.van (fun hg' => h (hf'.and hg'))).mono fun _ hy => mul_eq_zero_of_right _ hy
    · exact (hf.van hf').mono fun _ hy => mul_eq_zero_of_left hy _
  one h := ((hf.one h.1).and (hg.one h.2)).mono fun y ⟨h1, h2⟩ => by rw [h1, h2, one_mul]

private theorem Cert.mono (hf : Cert f x B U)
    (h : ∀ y, B y → B' y) (hu : U' → U) :
    Cert f x B' U' :=
  ⟨fun he => hf.van fun h0 => he (h0.mono h), fun he => hf.one (hu he)⟩

private theorem cert_rise (h : ContinuousAt f x) :
    Cert (fun y => rise (f y)) x (fun y => 0.12 ≤ f y) (1 / 2 ≤ f x) where
  van he := by
    have hle : f x ≤ 0.12 :=
      le_of_not_gt fun hx => he (h (le_mem_nhds hx))
    have : ∀ᶠ y in 𝓝 x, f y ≤ 1 / 8 := h (ge_mem_nhds (by linarith only [hle]))
    exact this.mono fun y hy => Real.smoothTransition.zero_of_nonpos (by linarith only [hy])
  one he := by
    have : ∀ᶠ y in 𝓝 x, 1 / 4 ≤ f y := h (le_mem_nhds (by linarith only [he]))
    exact this.mono fun y hy => Real.smoothTransition.one_of_one_le (by linarith only [hy])

private theorem cert_stamp (h : ContinuousAt f x) {a : ℝ} (ha : 0 < a) :
    Cert (fun y => stamp (f y / a)) x (fun y => |f y| ≤ 0.88 * a) (|f x| ≤ a / 2) := by
  have h' := h.div_const a
  have hm := cert_rise ((continuousAt_const (y := (1 : ℝ))).sub h')
  have hp := cert_rise ((continuousAt_const (y := (1 : ℝ))).add h')
  simp only [Pi.add_apply, Pi.sub_apply] at hm hp
  apply (hm.mul hp).mono
  · rintro y ⟨m, p⟩
    rw [← div_le_iff₀ ha, ← abs_of_pos ha, ← abs_div]
    exact abs_le.mpr ⟨by linarith only [p], by linarith only [m]⟩
  · intro hy
    have hq : |f x / a| ≤ 1 / 2 := by
      rwa [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_div_mul_eq_div]
    obtain ⟨h1, h2⟩ := abs_le.mp hq
    exact ⟨by linarith only [h2], by linarith only [h1]⟩

end

variable {c : Case} (hr : 0 < c.s.r) (hw : 0 < c.s.width) {x : X 4}

private theorem xx_le {a : ℝ} (ha : 0 ≤ a) :
    ‖xx x‖ ≤ a ↔ |x 1| ≤ a ∧ |x 2| ≤ a := by
  rw [pi_norm_le_iff_of_nonneg ha, Fin.forall_fin_two]
  rfl

include hr hw

omit hr in
private theorem cert_end :
    Cert (fun y => rise ((c.hi - c.s.width - y 3) / c.s.width)) x
      (fun y => y 3 ≤ c.hi - c.s.width) (x 3 ≤ c.hi - 2 * c.s.width) := by
  have cont : ContinuousAt (fun y => (c.hi - c.s.width - y 3) / c.s.width) x :=
    (continuousAt_const.sub (continuous_apply 3).continuousAt).div_const _
  apply (cert_rise cont).mono
  · intro y t
    linarith only [hw, (le_div_iff₀ hw).mp t]
  · intro t
    exact (le_div_iff₀ hw).mpr (by linarith only [hw, t])

private theorem cert_tape :
    Cert c.tape x (fun y => y ∈ c.box ∧
      |y 0| < 7.1 * c.s.r ∧ ‖xx y‖ < 0.9 * c.s.width) (c.Clear x) := by
  have cont (i) : ContinuousAt (fun x : X 4 => x i) x := (continuous_apply _).continuousAt
  have u := cert_stamp (cont 0) (show 0 < 8 * c.s.r from mul_pos (by norm_num) hr)
  have side := u.mul ((cert_stamp (cont 1) hw).mul (cert_stamp (cont 2) hw))
  have cont' : ContinuousAt (fun y => (y 3 - c.s.lo) / c.s.width) x :=
    ((cont 3).sub continuousAt_const).div_const _
  apply ((side.mul (cert_rise cont')).mul (cert_end hw)).mono
  · rintro y ⟨⟨⟨h, h'⟩, t⟩, e⟩
    have low : c.s.lo ≤ y 3 := by linarith only [hw, (le_div_iff₀ hw).mp t]
    have xy := (xx_le (by positivity)).mpr h'
    refine ⟨⟨⟨?_, ?_⟩, low, e⟩, ?_, ?_⟩ <;> linarith only [hr, h, hw, xy]
  · rintro ⟨⟨h, h'⟩, t, e⟩
    exact ⟨⟨⟨by linarith only [h], (xx_le (half_pos hw).le).mp h'⟩,
      (le_div_iff₀ hw).mpr (by linarith only [hw, t])⟩, e⟩

theorem tape_germ_zero (hx : x ∉ interior c.box) : c.tape =ᶠ[𝓝 x] 0 :=
  (cert_tape hr hw).van (fun h => hx (mem_interior_iff_mem_nhds.mpr (h.mono fun _ => And.left)))

theorem tape_border (hx : 7.1 * c.s.r ≤ |x 0| ∨ 0.9 * c.s.width ≤ ‖xx x‖) :
    c.tape =ᶠ[𝓝 x] 0 := by
  refine (cert_tape hr hw).van fun h => ?_
  obtain ⟨_, a, b⟩ := h.self_of_nhds
  exact hx.elim a.not_ge b.not_ge

theorem tape_germ_one (hx : c.Clear x) : c.tape =ᶠ[𝓝 x] 1 :=
  (cert_tape hr hw).one hx

theorem clear_interior (hx : c.Clear x) : x ∈ interior c.box := by
  by_contra h
  exact zero_ne_one ((tape_germ_zero hr hw h).symm.trans (tape_germ_one hr hw hx)).eq_of_nhds

omit hr in
theorem tape_germ_openTape (hx : x 3 ≤ c.hi - 2 * c.s.width) : c.tape =ᶠ[𝓝 x] c.openTape := by
  filter_upwards [(cert_end hw).one hx] with y hy
  rw [tape, hy, mul_one]

omit hr in
theorem box_compact : IsCompact c.box := by
  let lo : X 4 := ![-(8 * c.s.r), -c.s.width, -c.s.width, c.s.lo]
  let up : X 4 := ![8 * c.s.r, c.s.width, c.s.width, c.hi - c.s.width]
  suffices c.box = Icc lo up from this ▸ isCompact_Icc
  ext x
  change ((|x 0| ≤ _ ∧ ‖xx x‖ ≤ _) ∧ _ ∧ _) ↔ lo ≤ x ∧ x ≤ up
  rw [xx_le hw.le, abs_le, abs_le, abs_le]
  change _ ↔ (∀ i, lo i ≤ x i) ∧ ∀ i, x i ≤ up i
  rw [← forall_and, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two, and_assoc]
  exact and_congr_right' and_assoc

end Case

/-! ## Verifying `Pockets.GoodAt` -/

namespace Album

variable {ι P : Type*} {A : Album ι}

private theorem box_eq {i} (hi : i ∈ A.active) :
    A.pockets.box i = (A i).box :=
  Set.ext fun _ => ⟨And.right, And.intro hi⟩

private theorem Legit.compact (h : A.Legit) (i) : IsCompact (A.pockets.box i) := by
  by_cases hi : i ∈ A.active
  · rw [box_eq hi]
    exact Case.box_compact (h.width i hi)
  · have : A.pockets.box i = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx => hi hx.1
    rw [this]
    exact isCompact_empty

private theorem Legit.finite (h : A.Legit) : LocallyFinite A.pockets.buffer := by
  intro x
  refine ⟨{z | |z 0| < |x 0| + 1}, ?_, ?_⟩
  · exact (isOpen_lt (continuous_apply 0).abs continuous_const).mem_nhds
      (show |x 0| < |x 0| + 1 from lt_add_of_pos_right _ zero_lt_one)
  apply (h.fin (|x 0| + 1 + A.radius)).subset
  rintro i ⟨z, ⟨hi, hb⟩, hz⟩
  refine ⟨hi, ?_⟩
  rw [← sub_sub_cancel (z 0) (A i).center]
  exact (abs_sub _ _).trans (add_le_add (le_of_lt hz) hb.le)

namespace Spaced
variable {g : ι → Tube}

private theorem buffered (h : A.Spaced g) (i) :
    MapsTo (A.place g i) (A.pockets.box i) (interior (A.pockets.buffer i)) := by
  rintro x ⟨hi, hx⟩
  have hb : A.pockets.buffer i = {z : X 4 | |z 0 - (A i).center| < A.radius} :=
    Set.ext fun _ => ⟨And.right, And.intro hi⟩
  have ho : IsOpen {z : X 4 | |z 0 - (A i).center| < A.radius} :=
    isOpen_lt ((continuous_apply 0).sub continuous_const).abs continuous_const
  rw [hb, ho.interior_eq]
  change |(g i).emb x 0 + (A i).center - (A i).center| < A.radius
  rw [add_sub_cancel_right]
  exact h.bound i hi x hx

private theorem exclusive (h : A.Spaced g) : A.pockets.Exclusive (A.place g) := by
  rintro z i j ⟨⟨x, ⟨hi, hx⟩, ex⟩, -⟩ ⟨⟨y, ⟨hj, hy⟩, ey⟩, -⟩
  exact h.apart hi hj ⟨x, hx, ex⟩ ⟨y, hy, ey⟩

end Spaced

namespace SoundAt

variable [TopologicalSpace P] {g : P → ι → Tube} {p : P} {i : ι} {x : X 4}

private theorem shift :
    Tendsto (fun z => (z.1, z.2 - (A i).offset))
      (𝓝 (p, A.place (g p) i x)) (𝓝 (p, (g p i).emb x)) := by
  have h : ContinuousAt (fun z => (z.1, z.2 - (A i).offset)) (p, A.place (g p) i x) :=
    continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_const)
  simpa only [ContinuousAt, place, add_sub_cancel_right] using h

private theorem pre (h : A.SoundAt g p) (hi : i ∈ A.active) (hx : x ∈ (A i).box) :
    Tendsto (fun z => (g z.1 i).back (z.2 - (A i).offset))
      (𝓝 (p, A.place (g p) i x)) (𝓝 x) := by
  have t := ((h.pocket i hi).back x hx).tendsto.comp (shift (A := A) (g := g) (i := i) (x := x))
  simpa only [Function.comp_def, (h.pocket i hi).left x hx] using t

private theorem good (h : A.SoundAt g p) :
    A.pockets.GoodAt (fun p => A.place (g p)) p where
  compact := h.legit.compact
  finite := h.legit.finite
  cont := by
    rintro i x ⟨hi, hx⟩
    exact ((h.pocket i hi).emb x hx).add continuousAt_const
  buffered := h.spaced.buffered
  exclusive := h.spaced.exclusive
  pers i x hx := by
    obtain ⟨hi, hx'⟩ := interior_subset hx
    have ht : ∀ᶠ z in 𝓝 (p, A.place (g p) i x),
        (g z.1 i).back (z.2 - (A i).offset) ∈ A.pockets.box i :=
      h.pre hi hx' (mem_interior_iff_mem_nhds.mp hx)
    filter_upwards [ht, shift.eventually ((h.pocket i hi).right x hx')] with z ht hr
    exact ⟨_, ht, sub_eq_iff_eq_add.mp hr.symm |>.symm⟩

variable {E : Type*} [Zero E] [MulActionWithZero ℝ E]

/-! ## Reading the germ -/

/-- Zero joint germ outside all pockets. -/
theorem absent (h : A.SoundAt g p) {z : X 4} (hz : z ∉ A.zone (g p))
    (f : P → ι → X 4 → E) :
    (fun w => A.write (g w.1) (f w.1) w.2) =ᶠ[𝓝 (p, z)] 0 := by
  apply h.good.germ_zero (f := fun p i z => (A i).record (g p i) (f p i) (z - (A i).offset))
  rintro i ⟨x, ⟨hi, hx⟩, e⟩
  exact hz (mem_iUnion₂.mpr ⟨i, hi, x, hx, e⟩)

/-- Prescribed tape germ on a pocket. -/
theorem here (h : A.SoundAt g p) (hi : i ∈ A.active) (hx : x ∈ (A i).box)
    (f : P → ι → X 4 → E) :
    (fun w => A.write (g w.1) (f w.1) w.2) =ᶠ[𝓝 (p, A.place (g p) i x)]
      (fun w => (A i).record (g w.1 i) (f w.1 i) (w.2 - (A i).offset)) := by
  apply h.good.germ ⟨hi, hx⟩
    (f := fun p i z => (A i).record (g p i) (f p i) (z - (A i).offset))
  rw [box_eq hi]
  intro hb
  have vanish := Case.tape_germ_zero (h.legit.r i hi) (h.legit.width i hi) hb
  filter_upwards [(h.pre hi hx).eventually vanish] with z hz
  rw [Case.record, hz, Pi.zero_apply, zero_smul]
  rfl

/-- In particular, untapered germ on a core. -/
theorem clear (h : A.SoundAt g p) (hi : i ∈ A.active) (hx : (A i).Clear x)
    (f : P → ι → X 4 → E) :
    (fun w => A.write (g w.1) (f w.1) w.2) =ᶠ[𝓝 (p, A.place (g p) i x)]
      (fun w => f w.1 i (w.2 - (A i).offset)) := by
  have hr := h.legit.r i hi
  have hw := h.legit.width i hi
  have hx' := interior_subset (Case.clear_interior hr hw hx)
  apply (h.here hi hx' f).trans
  filter_upwards [(h.pre hi hx').eventually (Case.tape_germ_one hr hw hx)] with z hz
  rw [Case.record, hz, Pi.one_apply, one_smul]

theorem comp {R : Type*} [TopologicalSpace R] {φ : R → P} {r : R}
    (h : A.SoundAt g (φ r)) (hφ : ContinuousAt φ r) :
    A.SoundAt (g ∘ φ) r where
  legit := h.legit
  spaced := h.spaced
  pocket i hi :=
    let ph := h.pocket i hi
    have ht (x : X 4) : Tendsto (fun z => (φ z.1, z.2)) (𝓝 (r, x)) (𝓝 (φ r, x)) :=
      ((hφ.comp continuousAt_fst).prodMk continuousAt_snd).tendsto
    { emb := fun x hx => ((ph.emb x hx).tendsto.comp (ht x) :)
      back := fun x hx => ((ph.back x hx).tendsto.comp (ht _) :)
      left := ph.left
      right := fun x hx => ((ht _).eventually (ph.right x hx) :) }

theorem sound (h : A.SoundAt g p) : A.Sound (g p) :=
  comp (φ := fun _ => p) h continuousAt_const

end SoundAt

namespace Sound

variable {g : ι → Tube} {E : Type*} [Zero E] [MulActionWithZero ℝ E] {i : ι} {x z : X 4}

theorem absent (h : A.Sound g) (hz : z ∉ A.zone g) (f : ι → X 4 → E) :
    A.write g f =ᶠ[𝓝 z] 0 :=
  (continuousAt_const.prodMk continuousAt_id).tendsto.eventually (SoundAt.absent h hz (fun _ => f))

theorem here (h : A.Sound g) (hi : i ∈ A.active) (hx : x ∈ (A i).box) (f : ι → X 4 → E) :
    A.write g f =ᶠ[𝓝 (A.place g i x)]
      (fun z => (A i).record (g i) (f i) (z - (A i).offset)) :=
  (continuousAt_const.prodMk continuousAt_id).tendsto.eventually (SoundAt.here h hi hx (fun _ => f))

theorem clear (h : A.Sound g) (hi : i ∈ A.active) (hx : (A i).Clear x) (f : ι → X 4 → E) :
    A.write g f =ᶠ[𝓝 (A.place g i x)] (fun z => f i (z - (A i).offset)) :=
  (continuousAt_const.prodMk continuousAt_id).tendsto.eventually (SoundAt.clear h hi hx (fun _ => f))

/-- Closedness despite the possibly infinite family; use local upper stability
of membership indices. -/
theorem closed_zone (h : A.Sound g) : IsClosed (A.zone g) := by
  refine isClosed_iff_frequently.mpr fun x hx => ?_
  have k := SoundAt.good h
  obtain ⟨y, hy, u⟩ := (hx.and_eventually
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually (k.upper x))).exists
  obtain ⟨i, hi, z, hz, yz⟩ := mem_iUnion₂.mp hy
  obtain ⟨v, ⟨_, hv⟩, xv⟩ := (u i (k.patch_iff.mpr ⟨z, ⟨hi, hz⟩, yz⟩)).1
  exact mem_iUnion₂.mpr ⟨i, hi, v, hv, xv⟩

end Sound

/-! ## Algebra and periodicity -/

section Algebra

variable {E : Type*} {g : ι → Tube}

/-- Inactive indices never count, even without geometry hypotheses. -/
theorem write_congr [Zero E] [SMul ℝ E] {g' : ι → Tube} {f f' : ι → X 4 → E}
    (hg : ∀ i ∈ A.active, g i = g' i) (hf : ∀ i ∈ A.active, f i = f' i) :
    A.write g f = A.write g' f' := by
  have e : A.pockets.patch (A.place g) = A.pockets.patch (A.place g') := by
    funext i
    by_cases hi : i ∈ A.active
    · have : A.place g i = A.place g' i := by funext x; rw [place, place, hg i hi]
      rw [Pockets.patch, this, Pockets.patch]
    · ext z
      exact iff_of_false (fun hz => hi hz.2.1) (fun hz => hi hz.2.1)
  funext z
  unfold write Pockets.join
  rw [e]
  split
  · next h =>
      dsimp only
      rw [hg _ h.choose_spec.2.1, hf _ h.choose_spec.2.1]
  · rfl

variable [AddMonoid E] [DistribMulAction ℝ E]

theorem write_zero : A.write g (0 : ι → X 4 → E) = 0 := by
  unfold write
  refine (congrArg (A.pockets.join (A.place g)) ?_).trans Pockets.join_zero
  funext i z
  exact smul_zero _

theorem write_add (f g' : ι → X 4 → E) :
    A.write g (f + g') = A.write g f + A.write g g' := by
  unfold write
  rw [← Pockets.join_add]
  congr 1
  funext i z
  exact smul_add _ _ _

end Algebra

/-- Echo assembly: periodicity from a pairing relation identifying the
centered data of a pocket with those of its translate. -/
theorem Sound.periodic {E : Type*} [Zero E] [MulActionWithZero ℝ E]
    {g : ι → Tube} {f : ι → X 4 → E} {v : X 4}
    (h : A.Sound g) (r : ι → ι → Prop)
    (up : ∀ i ∈ A.active, ∃ j ∈ A.active, r i j)
    (down : ∀ j ∈ A.active, ∃ i ∈ A.active, r i j)
    (data : ∀ i ∈ A.active, ∀ j ∈ A.active, r i j →
      (A j).s = (A i).s ∧ (A j).hi = (A i).hi ∧
      (A j).offset = (A i).offset + v ∧ g j = g i ∧ f j = f i) :
    Function.Periodic (A.write g f) v := by
  have place_shift : ∀ i ∈ A.active, ∀ j ∈ A.active, r i j →
      (A j).box = (A i).box ∧ ∀ x, A.place g j x = A.place g i x + v := by
    intro i hi j hj rij
    obtain ⟨s, t, o, u, -⟩ := data i hi j hj rij
    constructor
    · rw [Case.box, Case.box, s, t]
    · intro x
      rw [place, place, u, o, add_assoc]
  intro z
  by_cases hz : z ∈ A.zone g
  · obtain ⟨i, hi, x, hx, rfl⟩ := mem_iUnion₂.mp hz
    obtain ⟨j, hj, rj⟩ := up i hi
    obtain ⟨b, a⟩ := place_shift i hi j hj rj
    obtain ⟨s, t, o, u, e⟩ := data i hi j hj rj
    have hx' : x ∈ (A j).box := b.symm ▸ hx
    rw [← a, (h.here hj hx' f).eq_of_nhds, (h.here hi hx f).eq_of_nhds]
    rw [a, o, add_sub_add_right_eq_sub, u, e]
    unfold Case.record Case.tape Case.openTape
    rw [s, t]
  · have hv : z + v ∉ A.zone g := by
      intro he
      obtain ⟨j, hj, x, hx, hx'⟩ := mem_iUnion₂.mp he
      obtain ⟨i, hi, rj⟩ := down j hj
      obtain ⟨b, a⟩ := place_shift i hi j hj rj
      exact hz (mem_iUnion₂.mpr ⟨i, hi, x, b ▸ hx, add_right_cancel ((a x).symm.trans hx')⟩)
    exact (h.absent hv f).eq_of_nhds.trans (h.absent hz f).eq_of_nhds.symm

end Album

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
