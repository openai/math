module
public import OAI.NumberTheory.Beal.Profile.ProductSeparation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable [Bose] {T V : Shape} {D : Cut} {W : World L.series}
variable {a b u v t : ℝ} {f g h : ℝ → ℝ} {s : Set ℝ}

abbrev scale (c : B) (x : Val W S) : Val W S := fun i w => sc L S c i (x i w)
abbrev product (β : Shape.Bilin S T V) (x : Val W S) (y : Val W T) : Val W V :=
  fun i w => β.f (x i w) (y i w)

variable (β : Shape.Bilin S T V)
variable {x : Val W S} {y : Val W T}

lemma input (hI : I ≤ J) {j : Plane} (ht : 0 ≤ t)
    (hu : ∀ r ∈ I, temp r j ≤ u)
    (hx : W.Has (q L I S b u t) x) :
    W.Has (L.query J S (up b) j t) x := by
  refine ((World.has_res hI).mp (hx.mono ?_)).2
  rw [L.bose.res_query ht hI]
  exact L.bose.query_mono ht le_rfl (by simpa)

lemma output (hs : IsBand s)
    {j : Plane} (hu : ∀ r ∈ D.J, u ≤ temp r j)
    (ht : 0 < t) {c : B} {k : ℝ} (hc : Score L c k)
    (he : ∀ r ∈ s, t - k ≤ r * (u - v))
    (hx : W.Has (L.query D.I S (up b) j t) x) :
    W.Has (L.layer D S b (rise b v s)) (scale c x) := by
  refine (World.has_pull (f := sc L S c) (a := up b) |>.mp (hx.mono ?_)).2
  have h := (hs.window_rise b v).toRadial
  rw [layer_pull h le_rfl hc, layer, Probe.focus_le_iff D.le (L.bose.tap_le_query ht.le),
    L.bose.res_query ht.le D.le]
  apply le_trans (b := q L D.J S b u t) _ (L.bose.query_mono ht.le le_rfl (by simpa))
  rw [← raster_line ht]
  apply raster_mono (radial_bend h le_rfl hc.nonneg) (radial_line ht)
  intro r hr
  have hlo := sub_le_self b (div_nonneg hc.nonneg hr.le)
  unfold bend line
  by_cases hrs : r ∈ s
  · rw [rise_of_mem _ _ hrs, ← max_sub_sub_right, ← max_assoc, max_eq_left hlo]
    apply max_le_max_left
    have := (div_le_iff₀' hr).mpr (he r hrs)
    rw [sub_div] at this
    linarith only [this]
  rw [rise_of_notMem _ _ hrs, max_eq_left hlo]
  exact le_max_left ..

/-- One term of the localized product. -/
lemma term (hI : I ≤ D.I) (hJ : J ≤ D.I)
    (hs : IsBand s) (z : Pair I J D.J) (hz : ∀ r ∈ s, z.reaches r t)
    {c d : B} (hc : Score L c u) (hd : Score L d v)
    (hx : 0 < z.left.score + u ∧
      W.Has (q L I S b z.left.height (z.left.score + u)) x)
    (hy : 0 < z.right.score + v ∧
      W.Has (q L J T b z.right.height (z.right.score + v)) y) :
    W.Has (L.layer D V b (rise b t s)) (product β (scale c x) (scale d y)) := by
  have h := L.bose.has_query_bilin β hx.1.le hy.1.le
    (input hI hx.1.le z.temp_left hx.2)
    (input hJ hy.1.le z.temp_right hy.2)
  refine (output hs z.temp_lower (add_pos hx.1 hy.1) (hc.mul hd) ?_ h).congr ?_
  · intro r hr
    rw [add_add_add_comm, add_sub_cancel_right]
    exact (hz r hr).le
  · filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd
    funext w
    dsimp only [scale, sc, product]
    rw [β.scale_l, β.scale_r, L.red_mul hc hd, V.scale_mul_apply]

lemma local_term (hI : I ≤ D.I) (hJ : J ≤ D.I) (hf : Radial u f) (hg : Radial v g)
    (hx : W.Has (L.raster I S u f) x) (hy : W.Has (L.raster J T v g) y)
    (hs : IsBand s) {M : Set (Pair I J D.J)} (hM : M.Finite)
    (h : ∀ z ∈ M, ∀ r ∈ s, z.reaches r t)
    (hcov : ∀ x y, 0 ≤ x → 0 ≤ y → ∃ z ∈ M, z.left.eligible f x ∧ z.right.eligible g y) :
    ∀ᶠ b in atBot, W.Has (L.layer D V b (rise b t s)) (product β x y) := by
  have : Finite M := hM
  filter_upwards [localize hf (fun z : M => z.val.left) W I S,
    localize hg (fun z : M => z.val.right) W J T] with b h₁ h₂
  let P := L.layer D V b (rise b t s)
  refine h₁ (fun x => W.Has P (product β x y)) ?_ ?_ x hx
  · intro x z hx hz
    exact (hx.add hz).congr (Eventually.of_forall fun i => funext fun w => by simp [product])
  intro r hr c k hc x hx
  refine h₂ (fun y => W.Has P (product β (scale c x) y)) ?_ ?_ y hy
  · intro y z hy hz
    exact (hy.add hz).congr (Eventually.of_forall fun i => funext fun w => by simp [product])
  intro s hs' d l hd y hy
  obtain ⟨z, hz, h₁, h₂⟩ := hcov r s hr hs'
  exact term β hI hJ hs z (h z hz) hc hd (hx ⟨z, hz⟩ h₁) (hy ⟨z, hz⟩ h₂)

lemma tap_le (hf : Radial u f) (hu : a ≤ u) :
    Probe.tap (up a) ≤ L.raster I S u f :=
  (Probe.tap_mono (up_le hu)).trans (tap_le_raster hf)

lemma product_lsc (hf : Radial u f) (hg : Radial v g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v) (hI : I ≤ D.I) (hJ : J ≤ D.I)
    (he : EnergyLe I J D.J f g h)
    (hf' : LowerSemicontinuous f) (hg' : LowerSemicontinuous g)
    (hx : W.Has (L.raster I S u f) x) (hy : W.Has (L.raster J T v g) y) :
    W.Has (L.layer D V a h) (product β x y) := by
  have ht : W.Has (Probe.tap (up a) : L.Screen D.I V) (product β x y) := by
    obtain ⟨h₁, h₂⟩ := World.has_tap.mp (hx.mono (tap_le hf hu))
    obtain ⟨k₁, k₂⟩ := World.has_tap.mp (hy.mono (tap_le hg hv))
    exact World.has_tap.mpr ⟨(h₁.mono hI).map₂ (k₁.mono hJ) (fun _ x y => β.f x y),
      h₂.map₂ k₂ (fun _ x y => β.f x y)⟩
  refine World.has_of_approx ht.typed ?_
  intro ε hε
  let μ := L.μShape D.J V 1
  let p j := W.Has (L.layer D V a j) (product β x y)
  suffices ∃ j, Radial a j ∧ p j ∧ cost μ h j ≤ ε by
    obtain ⟨j, hj, hj', hne⟩ := this
    refine ⟨_, hj', ?_⟩
    rw [layer_defect hh hj, Asymptotic.const_le]
    exact hne
  refine approx_of_local μ hh p ?_ ?_ ?_ hε
  · unfold p; rw [layer_const]; exact ht
  · intro _ _ hi hj pi pj
    unfold p; rw [← layer_sup hi hj, World.has_sup]
    exact ⟨pi, pj⟩
  · intro r hr t _ ht'
    obtain ⟨s, M, hs, hs', hM, hz, hcov⟩ := finite_menu he hf hg hf' hg' hr ht'
    obtain ⟨b, hb, hb'⟩ := ((eventually_le_atBot a).and
      (local_term β hI hJ hf hg hx hy hs hM hz hcov)).exists
    have h := (hs.window_rise b t).toRadial
    refine ⟨_, h.raise hb, ?_, ?_⟩
    · unfold p; rw [← layer_raise h hb, World.has_sup]
      exact ⟨hb', ht⟩
    · filter_upwards [hs'] with x hx
      rw [rise_of_mem _ _ hx]
      exact (le_max_right ..).trans (le_max_right ..)

/-- Bilinear profile rule for measurable inputs. -/
theorem read_product_le (hf : Radial u f) (hg : Radial v g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v) (hI : I ≤ D.I) (hJ : J ≤ D.I)
    (he : EnergyLe I J D.J f g h)
    {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} {x : ∀ i, X i → S.X (L.R i)} {y : ∀ i, X i → T.X (L.R i)}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i))
    (hy : ∀ᶠ i in U B, (A i).Typed J (y i))
    (hz : ∀ᶠ i in U B, (A i).Typed D.I (fun w => β.f (x i w) (y i w))) :
    ((L.layer D V a h).read (fun i w => β.f (x i w) (y i w)) : Read L.series A) ≤
      (L.raster I S u f).read x ⊔ (L.raster J T v g).read y := by
  rw [Read.le_iff_ub_zero]
  refine Read.ub_of_approx fun ε hε => ?_
  obtain ⟨f', h₁, k₁, l₁, n₁⟩ := exists_lsc (L.μShape I S 1) hf (half_pos hε)
  obtain ⟨g', h₂, k₂, l₂, n₂⟩ := exists_lsc (L.μShape J T 1) hg (half_pos hε)
  have ub := (Probe.read_ub hx (L.raster I S u f') (L.raster I S u f)).sup
    (Probe.read_ub hy (L.raster J T v g') (L.raster J T v g))
  refine (ub.mono ?_ le_rfl).weaken ?_
  · rw [Read.le_iff]
    intro W x
    rw [World.sees_sup, World.sees_read hx, World.sees_read hy, World.sees_read hz]
    rintro ⟨⟨a, hx⟩, _, hy⟩
    exact ⟨a, product_lsc β h₁ h₂ hh hu hv hI hJ (he.mono l₁ l₂ (fun _ _ => le_rfl)) k₁ k₂ hx hy⟩
  · rw [raster_defect h₁ hf, raster_defect h₂ hg, zero_add, ← map_add, Asymptotic.const_le]
    exact (add_le_add n₁ n₂).trans_eq (add_halves _)

end OAI.NumberTheory.Beal.LocalModel.H
