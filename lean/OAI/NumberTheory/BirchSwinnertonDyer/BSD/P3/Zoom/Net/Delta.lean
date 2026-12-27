module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Zoom.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.StarCapacity

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Zoom.Net
open Probe Probe.RAb

variable {P : Probe.{0}} {L K : P.RAb} (N : Net L) (M : Net K)

def Slow : Prop := ∀ r, 0 < r →
  Tendsto (fun n : ℕ => h (N.cut (n*r)) 0 / n) atTop (𝓝 0)

lemma Profile.slow {N : Net L} (g : N.Profile) : N.Slow := by
  intro r hr
  have w := ENNReal.tendsto_ofReal
    ((g.sublinear.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hr)).mul_const r)
  rw [zero_mul,ENNReal.ofReal_zero] at w
  apply w.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply,← div_div,div_mul_cancel₀ _ hr.ne',
    ENNReal.ofReal_div_of_pos (by positivity), ← g.cost, ENNReal.ofReal_natCast]

abbrev band : Subobject (Star L) := (N.zoom 1).hull

abbrev flat (A : L.Part) := transfer fun _ => A

def delta (A : L.Part) := N.band.part ⊓ flat A

lemma flat_mono {A B : L.Part} (l : A ≤ B) : flat A ≤ flat B :=
  Part.star_mono fun _ => l

lemma flat_inf (A B : L.Part) : flat (A ⊓ B) = flat A ⊓ flat B :=
  Part.star_inf ..

lemma h_flat (A B : L.Part) : h (flat A) (flat B) = h A B := by
  simp [flat,transfer,h_star]
  exact tendsto_const_nhds.limUnder_eq

lemma band_part : N.band.part = ⨆ r, flat (N.cut r) := by
  simp [band,hull_part,cut_one]

lemma delta_slices (A : L.Part) : N.delta A = ⨆ r, flat (N.cut r ⊓ A) := by
  simp [delta,band_part,flat_inf,iSup_inf_eq]

lemma delta_flat {A : L.Part} {r : ℝ} (a : A ≤ N.cut r) :
    N.delta A = flat A := by
  rw [delta,inf_eq_right,band_part]
  exact le_iSup_of_le r (flat_mono a)

lemma delta_inf (A B : L.Part) : N.delta (A ⊓ B) = N.delta A ⊓ N.delta B := by
  rw [delta,delta,delta,flat_inf,inf_inf_inf_comm]
  simp

lemma h_delta {A : L.Part} (a : A ≤ N.hull.part) (B : L.Part) :
    h (N.delta A) (N.delta B) = h A B := by
  rw [show N.delta B = _ ⊓ flat B from rfl, h_inf_of_le (show N.delta A ≤ _ from inf_le_left),
    N.delta_slices,h_iSup]
  simp_rw [h_flat,← h_iSup,← iSup_inf_eq,← hull_part,inf_eq_right.mpr a]

variable {N}

lemma Slow.cover (g : N.Slow) {A : L.Part} (s : A.IsGroup)
    {ι : Sort*} [Nonempty ι] {B : ι → L.Part} (cover : A ≤ ⨆ i, B i) :
    N.delta A ≤ ⨆ i, flat (B i) := by
  let C r := N.cut r ⊓ A
  rw [delta_slices]
  refine iSup_le fun r => ?_
  rcases le_or_gt r 0 with hr|hr
  · simp [N.nonpos hr,flat,transfer]
  let p := h (flat (C r)) (⨆ i, flat (B i))
  have step (t) (ht : 0 ≤ t) : p + h (C t) 0 ≤ h (C (t+r)) 0 := by
    conv_lhs =>
      rhs
      rw [← inf_eq_left.mpr (show C t ≤ _ from inf_le_right.trans cover),inf_iSup_eq,h_iSup]
    rw [ENNReal.add_iSup]
    refine iSup_le fun i => ?_
    let T := C t ⊓ B i
    have sub : C r - T ≤ C (t+r) := by
      rw [add_comm t r]
      refine le_inf ?_ ((Part.sub_mono inf_le_right (inf_le_left.trans inf_le_right)).trans_eq
        s.sub_self)
      refine (Part.sub_mono inf_le_left (inf_le_left.trans inf_le_left)).trans ?_
      rw [sub_eq_add_neg,N.neg]
      exact N.add hr.le ht
    have pi : p ≤ h (C r) T :=
      (h_anti_right _ (le_iSup_of_le i (flat_mono (show T ≤ B i from inf_le_right)))).trans_eq
        (h_flat ..)
    exact (add_le_add pi le_rfl).trans ((h_add_le_sub ..).trans (h_mono_left sub _))
  have mul (n : ℕ) : p * n ≤ h (C (n*r)) 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [add_mul,one_mul,mul_add,mul_one,add_comm _ p]
      exact (add_le_add le_rfl ih).trans (step _ (by positivity))
  refine h_eq_zero.mp (bot_unique (show p ≤ 0 from ge_of_tendsto (g r hr) ?_))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp))).mpr
    ((mul n).trans (h_mono_left inf_le_left _))

lemma Slow.delta_iSup (g : N.Slow)
    {ι : Sort*} [Nonempty ι] (B : ι → L.Part) (s : (⨆ i, B i).IsGroup) :
    N.delta (⨆ i, B i) = ⨆ i, N.delta (B i) := by
  unfold delta
  rw [← inf_iSup_eq]
  exact le_antisymm (le_inf inf_le_left (g.cover s le_rfl))
    (inf_le_inf le_rfl (iSup_le fun i => flat_mono (le_iSup _ i)))

abbrev arrow {L K : P.RAb} (f : L ⟶ K) := transferMap fun _ => f

variable {M} {f : L ⟶ K}

lemma delta_hull (N : Net L) : N.delta N.hull.part = N.band.part := by
  rw [delta,inf_eq_left,N.band_part]
  exact iSup_le fun r => flat_mono (N.cut_le r)

lemma Slow.functor (g : N.Slow)
    (l : N.hull.part ≤ M.hull.part.preimage f) :
    N.band.part ≤ M.band.part.preimage (arrow f) := by
  rw [M.hull_part,Part.preimage_iSup] at l
  rw [← N.delta_hull,M.band_part,Part.preimage_iSup]
  exact (g.cover N.hull.isGroup_part l).trans_eq
    (iSup_congr fun _ => Part.star_preimage ..)

/-- In particular, kernels. -/
lemma Slow.delta_preimage (g : N.Slow)
    (l : N.hull.part ≤ M.hull.part.preimage f) (B : K.Part) :
    N.delta (B.preimage f) = N.band.part ⊓ (M.delta B).preimage (arrow f) := by
  rw [delta,delta,Part.preimage_inf,← inf_assoc,inf_eq_left.mpr (g.functor l)]
  congr 1
  exact Part.star_preimage ..

lemma Slow.delta_image_of_bounded (g : N.Slow)
    (l : N.hull.part ≤ M.hull.part.preimage f)
    {A : L.Part} {r : ℝ} (a : A ≤ N.cut r) :
    M.delta (A.image f) = (flat A).image (arrow f) := by
  have z : flat (A.image f) = (flat A).image (arrow f) := Part.star_image ..
  rw [delta,z,inf_eq_right,Part.image_le_iff_le_preimage,← N.delta_flat a]
  exact inf_le_left.trans (g.functor l)

lemma cap_slices (N : Net L) {A : L.Part} (a : A ≤ N.hull.part) :
    ⨆ r, N.cut r ⊓ A = A := by
  rw [← iSup_inf_eq,← hull_part,inf_eq_right.mpr a]

lemma Slow.delta_image (g : N.Slow) (k : M.Slow)
    (l : N.hull.part ≤ M.hull.part.preimage f)
    {A : L.Part} (s : A.IsGroup) (a : A ≤ N.hull.part) :
    M.delta (A.image f) = (N.delta A).image (arrow f) := by
  have w : (⨆ r, (N.cut r ⊓ A).image f) = A.image f := by
    rw [← Part.image_iSup,cap_slices N a]
  rw [← w,k.delta_iSup _ (w.symm ▸ s.image f),delta_slices,Part.image_iSup]
  exact iSup_congr fun _ => g.delta_image_of_bounded l inf_le_left

/-- Independence at subnets. -/
lemma Slow.delta_smaller (g : N.Slow) {M : Net L} (k : M.Slow)
    (a : M.hull.part ≤ N.hull.part) :
    N.delta M.hull.part = M.band.part := by
  simpa [arrow,transferMap,delta_hull] using k.delta_image g
    (f := 𝟙 _) (by simpa using a) M.hull.isGroup_part le_rfl

/-! Closure of slow-growth groups. -/

def through (N : Net L) (f : L ⟶ K) : Net K where
  cut r := (N.cut r).image f
  mono _ _ g := Part.image_mono _ (N.mono g)
  zero := by simp [N.zero]
  neg r := by rw [← Part.image_neg,N.neg]
  add g k := by rw [← Part.image_add]; exact Part.image_mono _ (N.add g k)

lemma through_hull (N : Net L) (f : L ⟶ K) :
    (N.through f).hull.part = N.hull.part.image f := by
  rw [hull_part,hull_part,Part.image_iSup]; rfl

lemma Slow.through (g : N.Slow) (f : L ⟶ K) : (N.through f).Slow := by
  intro r hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (g r hr)
    (fun _ => bot_le) fun n => ENNReal.div_le_div_right ?_ n
  simpa [Net.through] using h_image_le (N.cut (n*r)) 0 f

def induced (M : Net K) (f : L ⟶ K) [Mono f] : Net L where
  cut r := (M.cut r).preimage f
  mono _ _ g := Part.preimage_mono _ (M.mono g)
  zero := by rw [M.zero,← Part.image_bot f,Part.preimage_image_of_mono]
  neg r := by rw [← Part.preimage_neg,M.neg]
  add g k := (Part.add_preimage_le ..).trans (Part.preimage_mono _ (M.add g k))

lemma induced_hull (M : Net K) (f : L ⟶ K) [Mono f] :
    (M.induced f).hull.part = M.hull.part.preimage f := by
  rw [hull_part,hull_part,Part.preimage_iSup]; rfl

lemma Slow.induced (g : M.Slow) (f : L ⟶ K) [Mono f] : (M.induced f).Slow := by
  intro r hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (g r hr)
    (fun _ => bot_le) fun n => ENNReal.div_le_div_right ?_ n
  have e : Part.preimage 0 f = 0 := by rw [← Part.image_zero f,Part.preimage_image_of_mono]
  simpa [Net.induced,e] using h_preimage_le (M.cut (n*r)) 0 f

def merge (N M : Net L) : Net L where
  cut r := N.cut r + M.cut r
  mono _ _ g := add_le_add (N.mono g) (M.mono g)
  zero := by simp [N.zero,M.zero,Part.bot_eq_zero]
  neg r := by rw [neg_add,N.neg,M.neg]
  add g k := by rw [add_add_add_comm]; exact add_le_add (N.add g k) (M.add g k)

private lemma diagonal {a b : ℝ → L.Part} (ga : Monotone a) (gb : Monotone b) :
    ⨆ r, (a r + b r) = (⨆ r, a r) + (⨆ r, b r) := by
  refine le_antisymm (iSup_le fun _ => add_le_add (le_iSup ..) (le_iSup ..)) ?_
  simp_rw [Part.iSup_add,Part.add_iSup]
  exact iSup_le fun r => iSup_le fun s => le_iSup_of_le (max r s)
    (add_le_add (ga (le_max_left ..)) (gb (le_max_right ..)))

lemma merge_hull (N M : Net L) :
    (N.merge M).hull.part = N.hull.part + M.hull.part := by
  rw [hull_part,hull_part,hull_part]
  exact diagonal N.mono M.mono

lemma merge_band (N M : Net L) :
    (N.merge M).band.part = N.band.part + M.band.part := by
  rw [band_part,band_part,band_part]
  refine Eq.trans ?_ (diagonal (fun _ _ l => flat_mono (N.mono l)) (fun _ _ l => flat_mono (M.mono l)))
  exact iSup_congr fun _ => Part.star_add ..

lemma Slow.merge {M : Net L} (g : N.Slow) (k : M.Slow) : (N.merge M).Slow := by
  intro r hr
  have z := (g r hr).add (k r hr)
  rw [add_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z (fun _ => bot_le) ?_
  intro n
  dsimp only
  rw [← ENNReal.add_div]
  apply ENNReal.div_le_div_right
  simpa [Net.merge] using h_add_add_le (N.cut (n*r)) (M.cut (n*r)) 0 0

lemma Slow.band_eq {M : Net L} (g : N.Slow) (k : M.Slow)
    (e : N.hull.part = M.hull.part) :
    N.band.part = M.band.part := by
  rw [← N.delta_hull,e]
  exact g.delta_smaller k e.ge

lemma Slow.band_add {N₁ N₂ : Net L} (g : N.Slow) (g₁ : N₁.Slow) (g₂ : N₂.Slow)
    (e : N₁.hull.part + N₂.hull.part = N.hull.part) :
    N₁.band.part + N₂.band.part = N.band.part := by
  rw [← merge_band]
  exact (g₁.merge g₂).band_eq g ((merge_hull ..).trans e)

end BSD.P3.Zoom.Net

end OAI.NumberTheory.BirchSwinnertonDyer
