module

public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
public import OAI.NumberTheory.Beal.Profile.Laws
public import OAI.NumberTheory.Beal.SectorTap.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
open Filter

namespace ScaledModel.RealizesProfile
variable {L} {W : World L.series} {c : Cut}
variable {x y : W.Val (fun _ => 𝓞 K)} {f g : ℝ → ℝ}

theorem congr (hx : L.RealizesProfile W c f x) (h : ∀ᶠ j in L.U, x j = y j) :
    L.RealizesProfile W c f y :=
  ⟨hx.typed.congr h, hx.floor.congr h,
    hx.has.congr (h.mono fun _ hj => by dsimp; rw [hj])⟩

theorem const (a : L.ι → 𝓞 K) : L.RealizesProfile W c f (fun j _ => a j) :=
  ⟨W.typed_const _ _, W.at_const _ _, W.has_const _ _⟩

@[simp] theorem zero : L.RealizesProfile W c f 0 := const _

theorem add (hx : L.RealizesProfile W c f x) (hy : L.RealizesProfile W c f y) :
    L.RealizesProfile W c f (x+y) :=
  ⟨hx.typed.add hy.typed, hx.floor.add hy.floor,
    by simpa only [Pi.add_apply, map_add] using! hx.has.add hy.has⟩

theorem neg (hx : L.RealizesProfile W c f x) : L.RealizesProfile W c f (-x) :=
  ⟨hx.typed.neg, hx.floor.neg,
    by simpa only [Pi.neg_apply, map_neg] using! hx.has.neg⟩

theorem sub (hx : L.RealizesProfile W c f x) (hy : L.RealizesProfile W c f y) :
    L.RealizesProfile W c f (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem sum {ι : Type*} {s : Finset ι} {x : ι → W.Val (fun _ => 𝓞 K)}
    (hx : ∀ i ∈ s, L.RealizesProfile W c f (x i)) : L.RealizesProfile W c f (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s h ih =>
    rw [Finset.sum_insert h]
    exact (hx _ (by simp)).add (ih fun _ hj => hx _ (by simp [hj]))

variable [WindowLaws L]

theorem mono (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (hg : Radial 0 g)
    (h : ∀ r, 0 < r → g r ≤ f r) : L.RealizesProfile W c g x :=
  ⟨hx.typed, hx.floor, hx.has.mono (view_mono hg hf h)⟩

theorem sup (hxf : L.RealizesProfile W c f x) (hxg : L.RealizesProfile W c g x)
    (hf : Radial 0 f) (hg : Radial 0 g) :
    L.RealizesProfile W c (fun r => max (f r) (g r)) x :=
  ⟨hxf.typed, hxf.floor, by rw [← view_sup hf hg]; exact World.has_sup.mpr ⟨hxf.has, hxg.has⟩⟩

/-- An exact sector tap gives a window through that height. -/
theorem of_exact {d : ℝ} (hx : W.HasTapMod c d 0 x) (hf : Radial 0 f)
    (h : ∀ r, 0 < r → f r ≤ max 0 d) : L.RealizesProfile W c f x := by
  have he : W.HasTapMod c (max 0 d) 0 x := by
    rcases le_total 0 d with h|h
    · rwa [max_eq_right h]
    · exact World.hasTapMod_of_nonpos hx.typed hx.floor (max_le le_rfl h)
  refine ⟨hx.typed, hx.floor, World.Has.mono ?_ (view_le_mask hf h)⟩
  rw [up_zero]
  exact he.send (fun j => (L.glob j).toAddMonoidHom) (by simp)

theorem up_of_exact {d : ℝ} (hx : W.HasTapMod c d 0 x) (D : Band) :
    L.RealizesProfile W c (D.up 0 d) x := by
  apply of_exact hx (D.window_up ..).toRadial
  intro r hr
  by_cases h : r ∈ D
  · rw [D.up_of_mem _ _ h]
  · rw [D.up_of_notMem _ _ h]
    exact le_max_left ..

theorem of_at (ht : W.Typed c.I x) (h0 : W.At 0 x)
    {d : ℝ} (hd : W.At (up d) x) (hf : Radial 0 f)
    (h : ∀ r, 0 < r → f r ≤ max 0 d) : L.RealizesProfile W c f x :=
  of_exact (World.hasTapMod_of_at ht h0 hd (by simp)) hf h

theorem of_nonpos (ht : W.Typed c.I x) (h0 : W.At 0 x) (hf : Radial 0 f)
    (h : ∀ r, 0 < r → f r ≤ 0) : L.RealizesProfile W c f x :=
  of_exact (World.hasTapMod_of_nonpos ht h0 le_rfl) hf (by simpa)

theorem mul {I J : Sector} {h : ℝ → ℝ} (hx : L.RealizesProfile W (.full I) f x)
    (hy : L.RealizesProfile W (.full J) g y) (hf : Radial 0 f) (hg : Radial 0 g) (hh : Radial 0 h)
    (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h) :
    L.RealizesProfile W c h (x * y) := by
  obtain ⟨tx, fx, px⟩ := hx
  obtain ⟨ty, fy, py⟩ := hy
  rw [view_full] at px py
  refine ⟨(tx.mono hI).mul (ty.mono hJ), fx.mul fy, ?_⟩
  simp only [Pi.mul_apply, map_mul]
  exact has_view_mul hf hg hh hI hJ he px py

theorem smul (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (a : 𝓞 K) :
    L.RealizesProfile W c f (a • x) := by
  refine ⟨hx.typed.map (fun _ z => a*z), hx.floor.map (fun _ z => a*z), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  exact has_view_const_mul hf _ hx.has

/-- Change of scalar, exact including descent. -/
theorem smul_iff (hf : Radial 0 f) {a : 𝓞 K} (ha : a ≠ 0) :
    L.RealizesProfile W c f (a • x) ↔
      L.RealizesProfile W c (fun r => max 0 (f r - (κ * -Real.log (v.abv a)) / r)) x := by
  constructor
  · rintro ⟨tx, fx, px⟩
    have e : ∀ᶠ j in L.U, ∀ i k, (a • x) j i = (a • x) j k → x j i = x j k :=
      Eventually.of_forall fun _ _ _ => mul_left_cancel₀ ha
    have t := tx.of_factors e
    have u := fx.of_factors e
    refine ⟨t, u, ?_⟩
    rw [← view_pull_scale hf (L.val_glob ha), up_zero, World.has_pull, World.has_tap]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul] at px
    exact ⟨⟨t.map _, u.map _⟩, px⟩
  · rintro ⟨tx, fx, px⟩
    refine ⟨tx.map (fun _ z => a*z), fx.map (fun _ z => a*z), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact has_view_scale hf (L.val_glob ha) px

theorem smul_boost (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (hg : Radial 0 g)
    {a : 𝓞 K} (h : a ≠ 0 → ∀ r, 0 < r → 0 < g r →
      g r ≤ f r + (κ * -Real.log (v.abv a)) / r) :
    L.RealizesProfile W c g (a • x) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [smul_iff hg ha]
  have hd := (L.val_glob ha).nonneg
  refine hx.mono hf (hg.tilt hd)
    fun r hr => max_le (hf.le hr) (sub_le_iff_le_add.mpr ?_)
  rcases le_or_gt (g r) 0 with hn | hp
  · exact hn.trans (add_nonneg (hf.le hr) (div_nonneg hd hr.le))
  · exact h ha r hr hp

/-- Boost over the existing profile, without introducing new positive support. -/
private theorem boost (hg : Radial 0 g) {d : ℝ} (hd : 0 ≤ d) :
    ∃ h, Radial 0 h ∧ ∀ r, 0 < r → h r = if 0 < g r then g r + d / r else 0 := by
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · exact Measurable.ite (measurableSet_lt measurable_const hg.measurable)
      (hg.measurable.add (measurable_const.div measurable_id')) measurable_const
  · intro r hr
    split
    · exact add_nonneg (hg.le hr) (div_nonneg hd hr.le)
    · exact le_rfl
  · obtain ⟨l, hl, hl'⟩ := hg.lower
    obtain ⟨M, hM⟩ := hg.bdd
    refine ⟨M + d/l, fun r hr => ?_⟩
    split
    · next hp =>
        exact add_le_add (hM _ hr) (div_le_div_of_nonneg_left hd hl
          (le_of_not_gt fun h => hp.ne' (hl' _ hr h)))
    · exact add_nonneg ((hg.le hr).trans (hM _ hr)) (div_nonneg hd hl.le)
  · exact hg.near.mono fun r hr => by simp [hr]

/-- Windows propagate through `K`-linear combinations, whenever on the
support of the target profile each input profile, shifted by the valuation
of its nonzero coefficient, dominates the target.
No separate typing hypothesis on the output is needed. -/
theorem linearCombination {ι : Type*} (s : Finset ι) (a : ι → K)
    {x : ι → W.Val (fun _ => 𝓞 K)} {f : ι → ℝ → ℝ}
    (hx : ∀ i ∈ s, L.RealizesProfile W c (f i) (x i))
    (hy : ∀ j ω, (y j ω : K) = ∑ i ∈ s, a i * x i j ω)
    (hf : ∀ i ∈ s, Radial 0 (f i)) (hg : Radial 0 g)
    (h : ∀ i ∈ s, a i ≠ 0 → ∀ r, 0 < r → 0 < g r →
      g r ≤ f i r + (κ * -Real.log (v.abv (a i))) / r) :
    L.RealizesProfile W c g y := by
  obtain ⟨⟨b, hb⟩, hb'⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (𝓞 K)) s a
  have b_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have b_ne' : (b : K) ≠ 0 := by simpa
  have hnum : ∀ i ∈ s, ∃ n : 𝓞 K, (n : K) = b * a i := hb'
  choose! n hn using hnum
  have e : b • y = ∑ i ∈ s, n i • x i := by
    funext j ω
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    apply RingOfIntegers.ext
    push_cast
    change (b : K) * (y j ω : K) = ∑ i ∈ s, (n i : K) * (x i j ω : K)
    rw [hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hn _ hi, mul_assoc]
  have hd := (L.val_glob b_ne).nonneg
  obtain ⟨f', hf', ef'⟩ := boost hg hd
  suffices hs : L.RealizesProfile W c f' (b • y) by
    rw [smul_iff hf' b_ne] at hs
    refine hs.mono (hf'.tilt hd) hg fun r hr => ?_
    rcases le_or_gt (g r) 0 with hn | hp
    · exact le_max_of_le_left hn
    · apply le_max_of_le_right; rw [ef' r hr, ite_eq_left hp, add_sub_cancel_right]
  rw [e]
  refine sum fun i hi => (hx i hi).smul_boost (hf i hi) hf' ?_
  intro hn_ne r hr hp
  have ai_ne : a i ≠ 0 := by
    intro hz
    exact hn_ne (by simpa [hz] using hn _ hi)
  rw [ef' r hr] at hp ⊢
  split
  · next pos =>
      rw [hn _ hi, map_mul, Real.log_mul ((v.abv.pos b_ne').ne') ((v.abv.pos ai_ne).ne'),
        neg_add, mul_add, add_div, add_comm ((κ * _) / r), ← add_assoc]
      exact add_le_add_left (h i hi ai_ne r hr pos) _
  · next hn => simp [hn] at hp

/-- Piece together windows. -/
theorem of_cover {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    (hx : ∀ i ∈ s, L.RealizesProfile W c (f i) x)
    (hf : ∀ i ∈ s, Radial 0 (f i)) (hg : Radial 0 g)
    (h : ∀ r, 0 < r → ∃ i ∈ s, g r ≤ f i r) : L.RealizesProfile W c g x := by
  suffices ∃ f', Radial 0 f' ∧ L.RealizesProfile W c f' x ∧ ∀ i ∈ s, ∀ r, f i r ≤ f' r by
    obtain ⟨f', hf', hx', h'⟩ := this
    refine hx'.mono hf' hg fun r hr => ?_
    obtain ⟨i, hi, hi'⟩ := h r hr
    exact hi'.trans (h' i hi r)
  have hs : s.Nonempty := (h _ one_pos).imp fun _ hi => hi.1
  clear h
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact ⟨_, hf i (by simp), hx i (by simp), by simp⟩
  | cons i s _ _ ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at hf hx ⊢
    obtain ⟨f', hf', hx', h'⟩ := ih hx.2 hf.2
    exact ⟨_, hf.1.sup hf', hx.1.sup hx' hf.1 hf', fun _ => le_max_left ..,
      fun _ hj r => le_max_of_le_right (h' _ hj r)⟩

end ScaledModel.RealizesProfile
end OAI.NumberTheory.Beal
