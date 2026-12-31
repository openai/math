module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelHam
public import OAI.MathematicalPhysics.NewtonianGravity.CAt

/-!
# Jets in a tube

## Working around a compact piece of the seam

The cylinder filter `near` is useful to avoid repeated choices of small radii.
For Borel extension and infinite order flatness, we use similar filters around
a whole piece of D = 0, bundled here as `Tube`. Such a piece (the `core`) is
compact modulo deck translations. The uniformization lemma `Tube.uniform_prod`
expresses this. See also the applications to periodic functions.

## Vanishing jets of smooth functions; division by D

Pointwise algebra used to track finite orders and flatness. `Vanish n f x`
means the Taylor coefficients through degree n−1 are zero. Includes rules
for bilinear products, composition, composition differences and parametric
integrals (via continuous paths).

We then use this uniformly along the seam, in particular for division
by D with smooth or analytic quotient via averaged derivatives.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Real ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed

set_option maxSynthPendingDepth 3

/-! ## Tubes -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

variable {M Z : Type}

variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A uniform filter around a disk in the seam.

The filter is included so `near` is definitionally a tube filter. -/
structure Tube (P : Problem M Z) where
  r : ℝ
  nonneg : 0 ≤ r
  safe : ∃ s > r, ∀ x, P.radius x < s → P.Nice x
  l : Filter (Point M Z)
  basis : l.HasBasis (fun w : ℝ × ℝ => r < w.1 ∧ 0 < w.2)
    (fun w => {x | P.radius x < w.1 ∧ |P.D x| < w.2})

variable {P : Problem M Z}

/-- The tube of radius zero. -/
def Problem.tube (P : Problem M Z) : Tube P where
  r := 0
  nonneg := le_rfl
  safe := P.eventually_near.1 P.eventually_nice
  l := P.near
  basis := by
    refine ⟨fun s => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨r, hr, h⟩ := P.basis_near.mem_iff.mp h
      exact ⟨(r, r), ⟨hr, hr⟩, fun _ hx => h hx.1⟩
    · rintro ⟨⟨r, d⟩, ⟨hr, hd⟩, h⟩
      filter_upwards [P.eventually_radius_lt hr,
        P.tendsto_D.eventually (Ioo_mem_nhds (neg_neg_of_pos hd) hd)]
        with x hx hx'
      exact h ⟨hx, abs_lt.2 hx'⟩

namespace Tube

variable (T : Tube P)

/-- The piece of seam whose uniform neighborhood filter defines the tube. -/
def core : Set (Point M Z) := {x | P.radius x ≤ T.r ∧ P.D x = 0}

theorem radius {s : ℝ} (hs : T.r < s) : ∀ᶠ x in T.l, P.radius x < s :=
  T.basis.eventually_iff.2 ⟨(s, 1), ⟨hs, zero_lt_one⟩, fun _ hx => hx.1⟩

theorem smallD {d : ℝ} (hd : 0 < d) : ∀ᶠ x in T.l, |P.D x| < d :=
  T.basis.eventually_iff.2
    ⟨(T.r+1, d), ⟨lt_add_one _, hd⟩, fun _ hx => hx.2⟩

theorem tendsto_D : Tendsto P.D T.l (𝓝 0) :=
  Metric.tendsto_nhds.2 fun _ hd => (T.smallD hd).mono fun x hx => by
    rwa [Real.dist_eq, sub_zero]

theorem nice : ∀ᶠ x in T.l, P.Nice x :=
  let ⟨_, hs, h⟩ := T.safe
  (T.radius hs).mono h

theorem nice_of_le {x} (hx : P.radius x ≤ T.r) : P.Nice x :=
  let ⟨_, hs, h⟩ := T.safe
  h x (hx.trans_lt hs)

variable {Q : Point M Z → Prop}

theorem on_core (h : ∀ᶠ x in T.l, Q x) {x} (hx : x ∈ T.core) : Q x :=
  let ⟨_, ⟨hs, hd⟩, hQ⟩ := T.basis.eventually_iff.1 h
  hQ ⟨hx.1.trans_lt hs, by rwa [hx.2, abs_zero]⟩

theorem locally (h : ∀ᶠ x in T.l, Q x) : ∀ᶠ x in T.l, ∀ᶠ y in 𝓝 x, Q y := by
  obtain ⟨⟨s, d⟩, ⟨hs, hd⟩, hQ⟩ := T.basis.eventually_iff.1 h
  filter_upwards [T.radius hs, T.smallD hd, T.nice] with x hx hx' hnice
  filter_upwards [P.continuous_radius.continuousAt.eventually (gt_mem_nhds hx),
    hnice.continuous_D.abs.eventually (gt_mem_nhds hx')] with y hy hy'
  exact hQ ⟨hy, hy'⟩

theorem nhds_le {x} (hx : x ∈ T.core) : 𝓝 x ≤ T.l :=
  fun _ h => T.on_core (T.locally h) hx

theorem saturate (h : ∀ᶠ x in T.l, Q x) :
    ∀ᶠ x in T.l, ∀ y, P.radius y = P.radius x → P.D y = P.D x → Q y := by
  obtain ⟨_, ⟨hs, hd⟩, hQ⟩ := T.basis.eventually_iff.1 h
  filter_upwards [T.radius hs, T.smallD hd] with x hx hx' y hr hD
  exact hQ ⟨by rwa [hr], by rwa [hD]⟩

theorem add (h : ∀ᶠ x in T.l, Q x) : ∀ᶠ x in T.l, ∀ a b, Q (x.add a b) :=
  (T.saturate h).mono fun _ hx _ _ => hx _ rfl rfl

theorem deck (h : ∀ᶠ x in T.l, Q x) : ∀ᶠ x in T.l, ∀ n b, Q (x.deck n b) :=
  (T.add h).mono fun _ hx _ _ => hx _ _

theorem rev (h : ∀ᶠ x in T.l, Q x) : ∀ᶠ x in T.l, Q (P.rev x) :=
  (T.saturate h).mono fun x hx => hx _ (P.radius_rev x) (P.D_rev x)

theorem mapZ (h : ∀ᶠ x in T.l, Q x) :
    ∀ᶠ x in T.l, ∀ g : Z ≃ₗᵢ[ℝ] Z, Q (x.mapZ g) :=
  (T.saturate h).mono fun x hx g => hx _ (P.radius_mapZ x g) rfl

variable {T}

theorem mono {U : Tube P} (h : U.r ≤ T.r) : U.l ≤ T.l := by
  intro s hs
  obtain ⟨w, ⟨hr, hd⟩, hw⟩ := T.basis.mem_iff.1 hs
  exact U.basis.mem_iff.2 ⟨w, ⟨h.trans_lt hr, hd⟩, hw⟩

theorem near_le (T : Tube P) : P.near ≤ T.l :=
  mono (U := P.tube) T.nonneg

theorem of_core {U : Tube P} (h : U.r < T.r)
    (hQ : ∀ x ∈ T.core, Q x) : ∀ᶠ x in U.l, P.D x = 0 → Q x :=
  (U.radius h).mono fun x hr hd => hQ x ⟨hr.le, hd⟩

/-! ### Choosing a positive tube -/

private theorem exists_at {r : ℝ} (hr : 0 ≤ r)
    (hs : ∃ s > r, ∀ x, P.radius x < s → P.Nice x) :
    ∃ T : Tube P, T.r = r := by
  let S := {w : ℝ × ℝ | r < w.1 ∧ 0 < w.2}
  let b := fun w : ℝ × ℝ => {x | P.radius x < w.1 ∧ |P.D x| < w.2}
  refine ⟨⟨r, hr, hs, ⨅ w ∈ S, 𝓟 (b w), ?_⟩, rfl⟩
  refine hasBasis_biInf_principal (S := S) ?_ ⟨(r+1, 1), lt_add_one _, zero_lt_one⟩
  intro w hw v hv
  refine ⟨(min w.1 v.1, min w.2 v.2), ⟨lt_min hw.1 hv.1, lt_min hw.2 hv.2⟩, ?_, ?_⟩
  · exact fun x hx => ⟨(lt_min_iff.mp hx.1).1, (lt_min_iff.mp hx.2).1⟩
  · exact fun x hx => ⟨(lt_min_iff.mp hx.1).2, (lt_min_iff.mp hx.2).2⟩

theorem exists_smaller (hp : 0 < T.r) : ∃ U : Tube P, 0 < U.r ∧ U.r < T.r := by
  obtain ⟨r, hr, hr'⟩ := exists_between hp
  obtain ⟨s, hs, h⟩ := T.safe
  obtain ⟨U, rfl⟩ := exists_at hr.le ⟨s, hr'.trans hs, h⟩
  exact ⟨U, hr, hr'⟩

theorem of_near (h : ∀ᶠ x in P.near, Q x) :
    ∃ T : Tube P, 0 < T.r ∧ ∀ᶠ x in T.l, Q x := by
  obtain ⟨s, hs, h⟩ := P.eventually_near.1 (h.and P.eventually_nice)
  obtain ⟨r, hr, hr'⟩ := exists_between hs
  obtain ⟨T, rfl⟩ := exists_at hr.le (P := P) ⟨s, hr', fun x hx => (h x hx).2⟩
  exact ⟨T, hr, (T.radius hr').mono fun x hx => (h x hx).1⟩

/-! ### Compactness modulo the deck group -/

theorem limit_mem {α : Type*} {l : Filter α} [l.NeBot] {f : α → Point M Z} {x}
    (h : Tendsto f l T.l) (hx : Tendsto f l (𝓝 x)) : x ∈ T.core := by
  have hr : P.radius x ≤ T.r := le_of_forall_gt_imp_ge_of_dense fun s hs =>
    le_of_tendsto (P.continuous_radius.continuousAt.tendsto.comp hx)
      ((h.eventually (T.radius hs)).mono fun _ hy => hy.le)
  exact ⟨hr, tendsto_nhds_unique ((T.nice_of_le hr).continuous_D.tendsto.comp hx)
    (T.tendsto_D.comp h)⟩

private def center (P : Problem M Z) : Point M Z :=
  ((P.m₀, 0), ((0, P.L₀), 0), 0, P.h₀)

private theorem dist_center (x : Point M Z) {s : ℝ}
    (hr : P.radius x ≤ s) (hθ : |x.θ| ≤ s) (ht : |x.t| ≤ s) :
    dist x (center P) ≤ s := by
  rw [Problem.radius_eq, max_le_iff, max_le_iff, max_le_iff, max_le_iff] at hr
  obtain ⟨hm, hp, hL, hz, hh⟩ := hr
  simp only [center, Prod.dist_eq, max_le_iff, dist_zero_right, Real.norm_eq_abs, Real.dist_eq]
  exact ⟨⟨hm, hp⟩, ⟨⟨hθ, hL⟩, hz⟩, ht, hh⟩

omit [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
private theorem reduce_point (x : Point M Z) :
    ∃ y : Point M Z, (∃ n b, y.deck n b = x) ∧ |y.θ| ≤ 2*π ∧ |y.t| ≤ 2*π := by
  obtain ⟨m, h⟩ := (existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x.θ 0).exists
  rw [zsmul_eq_mul, mul_comm (m : ℝ), zero_add] at h
  refine ⟨x.deck m (-x.t), ⟨-m, x.t, ?_⟩, ?_, ?_⟩
  · rw [Point.deck_deck, add_neg_cancel, neg_add_cancel, Point.deck, Int.cast_zero,
      mul_zero, Point.add_zero]
  · exact (abs_of_nonneg h.1).le.trans h.2.le
  · change |x.t + -x.t| ≤ _
    rw [add_neg_cancel, abs_zero]
    exact Real.two_pi_pos.le

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

/-- A converging subnet modulo translations (in ultrafilter form). -/
theorem reduce {α : Type*} {f : α → Point M Z} {l : Ultrafilter α} (hf : Tendsto f l T.l) :
    ∃ x ∈ T.core, ∃ g : α → Point M Z,
      Tendsto g l (𝓝 x) ∧ ∀ i, ∃ n b, (g i).deck n b = f i := by
  choose g hg hθ ht using fun i => reduce_point (f i)
  have hl : Tendsto g l T.l := by
    intro s hs
    change ∀ᶠ i in l, g i ∈ s
    filter_upwards [hf.eventually (T.saturate hs)] with i hi
    obtain ⟨n, b, hb⟩ := hg i
    exact hi (g i) (by rw [← hb]; rfl) (by rw [← hb]; rfl)
  let s := max (T.r+1) (2*π)
  have hb : ∀ᶠ i in l, g i ∈ Metric.closedBall (center P) s :=
    (hl.eventually (T.radius (lt_add_one T.r))).mono fun i hi =>
      dist_center _ (hi.le.trans (le_max_left ..))
        ((hθ i).trans (le_max_right ..)) ((ht i).trans (le_max_right ..))
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (center P) s).ultrafilter_le_nhds
    (l.map g) (le_principal_iff.2 hb)
  exact ⟨x, limit_mem hl hx, g, hx, hg⟩

variable (T)

/-- Uniformization: to prove an eventuality on the tube, it suffices
to work locally around each core point, including all its translates. -/
theorem uniform_prod {α : Type*} {l : Filter α} {Q : α × Point M Z → Prop}
    (h : ∀ x ∈ T.core, ∀ᶠ z in l ×ˢ 𝓝 x, ∀ n b, Q (z.1, z.2.deck n b)) :
    ∀ᶠ z in l ×ˢ T.l, Q z := by
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  obtain ⟨x, hx, g, hg, hg'⟩ := reduce (tendsto_snd.mono_left hu)
  change ∀ᶠ z in u, Q z
  filter_upwards [((tendsto_fst.mono_left hu).prodMk hg).eventually (h x hx)]
    with z hz
  obtain ⟨n, b, hb⟩ := hg' z
  show Q (z.1, z.2)
  rw [← hb]
  exact hz n b

end Tube

namespace Tube
variable {E : Type*}

/-! ### Deck-equivariance -/

/-- Periodic in phase and invariant under clock translation, locally. -/
def Periodic (T : Tube P) (f : Point M Z → E) : Prop :=
  ∀ᶠ x in T.l, ∀ n b, f (x.deck n b) = f x

/-- Commutes with deck and clock translations, locally. -/
def Equivariant (T : Tube P) (f : Point M Z → Point M Z) : Prop :=
  ∀ᶠ x in T.l, ∀ n b, f (x.deck n b) = (f x).deck n b

variable {T : Tube P} {f : Point M Z → E} {a : Point M Z → Point M Z}

theorem Periodic.fderiv [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hf : T.Periodic f) : T.Periodic (fderiv ℝ f) := by
  filter_upwards [T.locally hf] with x hx n b
  rw [Point.deck_eq, ← fderiv_comp_add_right]
  exact EventuallyEq.fderiv_eq (hx.mono fun y hy => by
    change f _ = _
    rw [← Point.deck_eq]
    exact hy n b)

theorem Equivariant.sub (ha : T.Equivariant a) {g : Point M Z → Point M Z}
    (hg : T.Equivariant g) : T.Periodic (fun x => a x - g x) := by
  filter_upwards [ha, hg] with x hx hx' n b
  rw [hx, hx', Point.deck_eq, Point.deck_eq (g x), add_sub_add_right_eq_sub]

theorem Equivariant.disp (ha : T.Equivariant a) : T.Periodic (fun x => a x - x) :=
  ha.sub (Eventually.of_forall fun _ _ _ => rfl)

section Compact
variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

theorem Periodic.bounded [SeminormedAddCommGroup E] (hf : T.Periodic f)
    (h : ∀ x ∈ T.core, ContinuousAt f x) :
    ∃ C : ℝ, ∀ᶠ x in T.l, ‖f x‖ ≤ C := by
  have H : ∀ᶠ z in atTop ×ˢ T.l, ‖f z.2‖ ≤ z.1 := by
    refine T.uniform_prod fun x hx => ?_
    have hloc : ∀ᶠ y in 𝓝 x, ‖f y‖ < ‖f x‖+1 :=
      (h x hx).norm.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [tendsto_snd.eventually hloc,
      tendsto_snd.eventually (T.nhds_le hx hf),
      tendsto_fst.eventually (eventually_ge_atTop (‖f x‖+1))]
      with z hz hz' hz'' n b
    rw [hz']
    exact hz.le.trans hz''
  exact H.curry.exists

end Compact

/-! ### Periodic functions -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A periodic function of given regularity on a tube. -/
structure Reg (T : Tube P) (σ : WithTop ℕ∞) (f : Point M Z → E) : Prop where
  cd : ∀ᶠ x in T.l, ContDiffAt ℝ σ f x
  per : T.Periodic f

namespace Reg
variable {σ : WithTop ℕ∞}

theorem bounded [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]
    (hf : T.Reg σ f) : ∃ C : ℝ, ∀ᶠ x in T.l, ‖f x‖ ≤ C :=
  hf.per.bounded fun _ hx => (T.on_core hf.cd hx).continuousAt

theorem fderiv (hf : T.Reg σ f) {τ} (h : τ + 1 ≤ σ) : T.Reg τ (fderiv ℝ f) :=
  ⟨hf.cd.mono fun _ hx => hx.fderiv_right h, hf.per.fderiv⟩

theorem sub (hf : T.Reg σ f) {g : Point M Z → E} (hg : T.Reg σ g) :
    T.Reg σ (fun x => f x - g x) where
  cd := (hf.cd.and hg.cd).mono fun _ h => h.1.sub h.2
  per := (hf.per.and hg.per).mono fun _ h n b => congrArg₂ _ (h.1 n b) (h.2 n b)

end Reg

end Tube

end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

/-! ## Vanishing -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Vanishing to order n at a point. Includes smoothness. -/
structure Vanish (n : ℕ) (f : E → F) (x : E) : Prop where
  cd : ContDiffAt ℝ ∞ f x
  jet : ∀ k < n, iteratedFDeriv ℝ k f x = 0

namespace Vanish

variable {m n : ℕ} {f g : E → F} {x : E}

theorem order_zero (h : ContDiffAt ℝ ∞ f x) : Vanish 0 f x :=
  ⟨h, fun k hk => (k.not_lt_zero hk).elim⟩

theorem of_le (h : Vanish n f x) (l : m ≤ n) : Vanish m f x :=
  ⟨h.cd, fun k hk => h.jet k (hk.trans_le l)⟩

theorem zero : Vanish n (fun _ : E => (0:F)) x where
  cd := contDiffAt_const
  jet k _ := by rw [iteratedFDeriv_fun_zero]; rfl

theorem congr (hf : Vanish n f x) (h : f =ᶠ[𝓝 x] g) : Vanish n g x where
  cd := hf.cd.congr_of_eventuallyEq h.symm
  jet k hk := (h.symm.iteratedFDeriv ℝ k).self_of_nhds.trans (hf.jet k hk)

private theorem le_infty : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top

private theorem cd_nat (hf : Vanish n f x) (k : ℕ) :
    ContDiffAt ℝ k f x := hf.cd.of_le le_infty

theorem add (hf : Vanish n f x) (hg : Vanish n g x) :
    Vanish n (fun y => f y + g y) x where
  cd := hf.cd.add hg.cd
  jet k hk := (iteratedFDeriv_add_apply (hf.cd_nat k) (hg.cd_nat k)).trans
    (by rw [hf.jet k hk, hg.jet k hk, add_zero])

theorem sub (hf : Vanish n f x) (hg : Vanish n g x) :
    Vanish n (fun y => f y - g y) x where
  cd := hf.cd.sub hg.cd
  jet k hk := (iteratedFDeriv_sub_apply (hf.cd_nat k) (hg.cd_nat k)).trans
    (by rw [hf.jet k hk, hg.jet k hk, sub_zero])

theorem neg (hf : Vanish n f x) : Vanish n (fun y => -f y) x :=
  (zero.sub hf).congr (.of_forall fun _ => zero_sub _)

theorem trans {h : E → F}
    (h₁ : Vanish n (fun y => f y - g y) x)
    (h₂ : Vanish n (fun y => g y - h y) x) :
    Vanish n (fun y => f y - h y) x :=
  (h₁.add h₂).congr (.of_forall fun _ => sub_add_sub_cancel _ _ _)

private theorem jet_zero :
    iteratedFDeriv ℝ 0 f x = 0 ↔ f x = 0 :=
  norm_eq_zero.symm.trans (by rw [norm_iteratedFDeriv_zero]; exact norm_eq_zero)

private theorem jet_succ :
    iteratedFDeriv ℝ (n+1) f x = 0 ↔ iteratedFDeriv ℝ n (fderiv ℝ f) x = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  apply norm_eq_zero.symm.trans
  apply Iff.trans _ norm_eq_zero
  rw [Function.comp_apply, LinearIsometryEquiv.norm_map]

theorem eq (hf : Vanish n f x) (h : 0 < n) : f x = 0 :=
  jet_zero.mp (hf.jet 0 h)

theorem eq_succ (hf : Vanish (n+1) f x) : f x = 0 := hf.eq (Nat.succ_pos n)

theorem order_one (hf : ContDiffAt ℝ ∞ f x) (he : f x = 0) : Vanish 1 f x where
  cd := hf
  jet k hk := by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    exact jet_zero.mpr he

theorem succ (hf : ContDiffAt ℝ ∞ f x) (he : f x = 0)
    (hd : Vanish n (fderiv ℝ f) x) : Vanish (n+1) f x where
  cd := hf
  jet
    | 0, _ => jet_zero.mpr he
    | k+1, hk => jet_succ.mpr (hd.jet k (Nat.lt_of_succ_lt_succ hk))

private theorem cd_der (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by decide)

theorem der (hf : Vanish (n+1) f x) : Vanish n (fderiv ℝ f) x where
  cd := cd_der hf.cd
  jet k hk := jet_succ.mp (hf.jet (k+1) (Nat.succ_lt_succ hk))

/-! ### Linear and bilinear operations -/

private theorem jet_map (hf : ContDiffAt ℝ ∞ f x) (L : F →L[ℝ] G) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun y => L (f y)) x v = L (iteratedFDeriv ℝ n f x v) := by
  rw [show (fun y => L (f y)) = L ∘ f from rfl, L.iteratedFDeriv_comp_left hf le_infty]
  rfl

theorem clm (hf : Vanish n f x) (L : F →L[ℝ] G) :
    Vanish n (fun y => L (f y)) x where
  cd := L.contDiff.contDiffAt.comp x hf.cd
  jet k hk := ContinuousMultilinearMap.ext fun v => by
    rw [jet_map hf.cd, hf.jet k hk]
    exact L.map_zero

private theorem test {ι : Type} (L : ι → F →L[ℝ] G)
    (h : ∀ z, (∀ i, L i z = 0) → z = 0)
    (hf : ContDiffAt ℝ ∞ f x)
    (hv : ∀ i, Vanish n (fun y => L i (f y)) x) : Vanish n f x where
  cd := hf
  jet k hk := ContinuousMultilinearMap.ext fun v => by
    show _ = (0:F)
    apply h
    intro i
    rw [← jet_map hf, (hv i).jet k hk]
    rfl

theorem eval {a : E → F →L[ℝ] G} (ha : Vanish n a x) (v : F) :
    Vanish n (fun y => a y v) x :=
  ha.clm (ContinuousLinearMap.apply ℝ G v)

theorem dir (hf : Vanish (n+1) f x) (v : E) :
    Vanish n (fun y => fderiv ℝ f y v) x :=
  hf.der.eval v

theorem succ_dir (hf : ContDiffAt ℝ ∞ f x) (he : f x = 0)
    (hd : ∀ v, Vanish n (fun y => fderiv ℝ f y v) x) : Vanish (n+1) f x :=
  succ hf he (test (ContinuousLinearMap.apply ℝ F)
    (fun _ h => ContinuousLinearMap.ext h) (cd_der hf) hd)

private theorem diff (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (show 1 ≤ ∞ by decide)).eventually (by decide)).mono
    fun _ h => h.differentiableAt one_ne_zero

private theorem dir_pred (hf : Vanish n f x) (v : E) :
    Vanish (n-1) (fun y => fderiv ℝ f y v) x := by
  cases n with
  | zero => exact (order_zero (cd_der hf.cd)).eval v
  | succ n => exact hf.dir v

private theorem eval_ind {a : E → F →L[ℝ] G} {k}
    (ha : Vanish m a x) (hf : Vanish n f x) (h : k ≤ m+n) :
    Vanish k (fun y => a y (f y)) x := by
  induction k generalizing m n a f with
  | zero => exact order_zero (ha.cd.clm_apply hf.cd)
  | succ k ih =>
    refine succ_dir (ha.cd.clm_apply hf.cd) ?_ (fun v => ?_)
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [ha.eq (Nat.lt_of_le_of_lt (Nat.zero_le _) h)]
        rfl
      · rw [hf.eq hn]
        exact (a x).map_zero
    refine ((ih ha (hf.dir_pred v) ?_).add (ih (ha.dir_pred v) hf ?_)).congr ?_
    · omega
    · omega
    filter_upwards [diff ha.cd, diff hf.cd] with y ha' hf'
    rw [(ha'.hasFDerivAt.clm_apply hf'.hasFDerivAt).fderiv]
    rfl

theorem clm_apply {a : E → F →L[ℝ] G}
    (ha : Vanish m a x) (hf : Vanish n f x) :
    Vanish (m+n) (fun y => a y (f y)) x :=
  eval_ind ha hf le_rfl

theorem smul {c : E → ℝ}
    (hc : Vanish m c x) (hf : Vanish n f x) :
    Vanish (m+n) (fun y => c y • f y) x :=
  (hc.clm (ContinuousLinearMap.lsmul ℝ ℝ)).clm_apply hf

theorem mul {a b : E → ℝ}
    (ha : Vanish m a x) (hb : Vanish n b x) :
    Vanish (m+n) (fun y => a y * b y) x := ha.smul hb

/-! ### Composition and integrals -/

theorem comp {h : F → G}
    (hh : Vanish n h (f x)) (hf : ContDiffAt ℝ ∞ f x) :
    Vanish n (fun y => h (f y)) x := by
  induction n generalizing G with
  | zero => exact order_zero (hh.cd.comp x hf)
  | succ n ih =>
    refine succ_dir (hh.cd.comp x hf) hh.eq_succ (fun v => ?_)
    refine ((ih hh.der).clm_apply ((order_zero (cd_der hf)).eval v)).congr ?_
    filter_upwards [diff hf, hf.continuousAt.eventually (diff hh.cd)] with y hf' hh'
    change _ = fderiv ℝ (h ∘ f) y v
    rw [fderiv_comp y hh' hf']
    rfl

theorem comp_of_eq {h : F → G} {z}
    (hh : Vanish n h z) (hf : ContDiffAt ℝ ∞ f x) (e : f x = z) :
    Vanish n (fun y => h (f y)) x := (e.symm ▸ hh : Vanish n h (f x)).comp hf

open scoped unitInterval

/-- Integrating over the unit interval preserves vanishing. Only pointwise
vanishing for each t is needed in addition to joint smoothness. -/
theorem integral [CompleteSpace F] {u : E → ℝ → F}
    (hc : ∀ t ∈ I, ContDiffAt ℝ ∞ (Function.uncurry u) (x, t))
    (hv : ∀ t ∈ I, Vanish n (fun y => u y t) x) :
    Vanish n (fun y => ∫ t in (0 : ℝ)..1, u y t) x := by
  let ι : C(I, ℝ) := ⟨_, continuous_subtype_val⟩
  obtain ⟨g, hg, eq⟩ := Superpose.exists_param (u := ι) fun t => hc t t.prop
  have h : Vanish n g x := test (ContinuousMap.evalCLM ℝ)
    (fun _ h => ContinuousMap.ext h) hg fun t =>
      (hv t t.prop).congr (eq.mono fun _ hy => (hy t).symm)
  exact ((h.clm (primitiveL F)).clm (ContinuousMap.evalCLM ℝ (1:I))).congr
    (eq.mono fun y hy => primitiveL_congr (f := u y) hy 1)

/-- Version with joint vanishing. -/
theorem integral' [CompleteSpace F] {u : E → ℝ → F}
    (hv : ∀ t ∈ I, Vanish n (Function.uncurry u) (x,t)) :
    Vanish n (fun y => ∫ t in (0 : ℝ)..1, u y t) x :=
  integral (fun t ht => (hv t ht).cd) fun t ht =>
    (hv t ht).comp_of_eq (contDiffAt_id.prodMk contDiffAt_const) rfl

open AffineMap in
private theorem line (x : E) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : (E × E) × ℝ => lineMap p.1.1 p.1.2 p.2) ((x,x),t) := by
  simp only [lineMap_apply_module']
  exact (contDiffAt_snd.smul
    (contDiffAt_fst.snd.sub contDiffAt_fst.fst)).add contDiffAt_fst.fst

theorem secant [CompleteSpace F] (hd : Vanish n (fderiv ℝ f) x) :
    Vanish n (Function.uncurry (secantL f)) (x,x) :=
  integral' (u := fun (p : E × E) t =>
    fderiv ℝ f (AffineMap.lineMap p.1 p.2 t)) fun t _ =>
      hd.comp_of_eq (line x t) (AffineMap.lineMap_same_apply ..)

variable [CompleteSpace G] {h : F → G}

/-- Stability under smooth postcomposition. If additionally the derivative of
the outer function vanishes to order m, we gain m orders. -/
theorem post_gain
    (hd : Vanish n (fun y => f y - g y) x)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (e : f x = g x)
    (hh : ContDiffAt ℝ ∞ h (g x)) (hv : Vanish m (fderiv ℝ h) (g x)) :
    Vanish (m+n) (fun y => h (f y) - h (g y)) x := by
  have eq : (g x, f x) = (g x, g x) := congrArg _ e
  refine ((hv.secant.comp_of_eq (hg.prodMk hf) eq).clm_apply hd).congr ?_
  have ht : Tendsto (fun y => (g y, f y)) (𝓝 x) (𝓝 (g x, g x)) :=
    eq ▸ (hg.prodMk hf).continuousAt.tendsto
  exact ht.eventually (ContDiffAt.eventually_secantL_apply hh (by decide))

theorem post
    (hd : Vanish n (fun y => f y - g y) x)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (e : f x = g x)
    (hh : ContDiffAt ℝ ∞ h (g x)) :
    Vanish n (fun y => h (f y) - h (g y)) x :=
  (hd.post_gain hf hg e hh (order_zero (cd_der hh))).of_le (Nat.le_add_left _ _)

end Vanish

variable {M Z : Type}
variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {P : Problem M Z}

/-! ### Vanishing along the seam -/

namespace Tube

/-- On some possibly smaller neighborhood, vanishes along D = 0. -/
def Order (T : Tube P) (n : ℕ) (f : Point M Z → E) : Prop :=
  ∀ᶠ x in T.l, P.D x = 0 → Vanish n f x

namespace Order
variable {T : Tube P} {f g : Point M Z → E} {m n : ℕ}

theorem core (hf : T.Order n f) {x} (h : x ∈ T.core) : Vanish n f x :=
  T.on_core hf h h.2

theorem of_le (hf : T.Order n f) (h : m ≤ n) : T.Order m f :=
  Eventually.mono hf fun _ hx hd => (hx hd).of_le h

theorem congr (hf : T.Order n f) (h : f =ᶠ[T.l] g) : T.Order n g :=
  (hf.and (T.locally h)).mono fun _ hx hd => (hx.1 hd).congr hx.2

theorem add (hf : T.Order n f) (hg : T.Order n g) :
    T.Order n (fun x => f x + g x) :=
  (hf.and hg).mono fun _ h hd => (h.1 hd).add (h.2 hd)

theorem sub (hf : T.Order n f) (hg : T.Order n g) :
    T.Order n (fun x => f x - g x) :=
  (hf.and hg).mono fun _ h hd => (h.1 hd).sub (h.2 hd)

theorem trans {h : Point M Z → E}
    (hf : T.Order n (fun x => f x - g x))
    (hg : T.Order n (fun x => g x - h x)) :
    T.Order n (fun x => f x - h x) :=
  (hf.and hg).mono fun _ h hd => (h.1 hd).trans (h.2 hd)

theorem der (hf : T.Order (n+1) f) : T.Order n (fderiv ℝ f) :=
  hf.mono fun _ h hd => (h hd).der

end Order

end Tube

/-! ### Division by D -/

def hDir : Point M Z := (0, 0, 0, 1)

namespace Problem
variable (P)

theorem D_shift (x : Point M Z) (s : ℝ) :
    P.D (x + s • hDir) = P.D x + s := by
  have e : s • (hDir : Point M Z) = (0, 0, 0, s) :=
    Prod.ext (smul_zero s) (Prod.ext (smul_zero s)
      (Prod.ext (smul_zero s) (mul_one s)))
  rw [e]
  change (x.p + 0)^2/2 + (P.e (x.m + 0) (x.L + 0) + (x.h + s)) =
    (x.p^2/2 + (P.e x.m x.L + x.h)) + s
  rw [add_zero, add_zero, add_zero, ← add_assoc _ x.h, ← add_assoc]

private def proj (x : Point M Z) : Point M Z := x + (-P.D x) • hDir

private theorem D_proj (x : Point M Z) : P.D (P.proj x) = 0 := by
  rw [proj, P.D_shift, add_neg_cancel]

/-- Canonical extension of f/D. -/
def divD (f : Point M Z → E) (x : Point M Z) : E :=
  if P.D x = 0 then fderiv ℝ f x hDir else (P.D x)⁻¹ • f x

variable {P} {x : Point M Z} {σ : ℕ∞ω} {f : Point M Z → E}

private theorem proj_eq (h : P.D x = 0) : P.proj x = x := by
  rw [proj, h, neg_zero, zero_smul, add_zero]

private theorem Nice.cd_proj (hx : P.Nice x) :
    ContDiffAt ℝ σ P.proj x :=
  contDiffAt_id.add (hx.cd_D.neg.smul contDiffAt_const)

private theorem Nice.proj_tendsto (hx : P.Nice x) (hd : P.D x = 0) :
    Tendsto P.proj (𝓝 x) (𝓝 x) := by
  have h := (hx.cd_proj (σ := ∞)).continuousAt.tendsto
  rwa [proj_eq hd] at h

private theorem mul_divD (hf : P.D x = 0 → f x = 0) :
    P.D x • P.divD f x = f x := by
  by_cases hd : P.D x = 0
  · rw [hf hd, hd, zero_smul]
  rw [divD, ite_eq_right hd, smul_smul, mul_inv_cancel₀ hd, one_smul]

variable [CompleteSpace E]

private theorem divD_secant (hx : P.Nice x) (hd : P.D x = 0)
    (hf : ContDiffAt ℝ ∞ f x)
    (hz : ∀ᶠ y in 𝓝 x, P.D y = 0 → f y = 0) :
    P.divD f =ᶠ[𝓝 x] fun y => secantL f (P.proj y) y hDir := by
  have ht := hx.proj_tendsto hd
  filter_upwards [ht.eventually hz, (ht.prodMk_nhds tendsto_id).eventually
    (ContDiffAt.eventually_secantL_apply hf (by decide))] with y hy he
  by_cases h : P.D y = 0
  · rw [proj_eq h, secantL_self, divD, ite_eq_left h]
  have he : secantL f (P.proj y) y (y - P.proj y) = f y :=
    he.trans (by change f y - f (P.proj y) = _; rw [hy (P.D_proj _), sub_zero])
  have e : y - P.proj y = P.D y • hDir := by
    rw [proj, neg_smul, ← sub_eq_add_neg, sub_sub_cancel]
  rw [divD, ite_eq_right h, ← he, e, map_smul, smul_smul, inv_mul_cancel₀ h, one_smul]

end Problem

theorem add_one_le {σ : ℕ∞ω} (h : ∞ ≤ σ) : σ + 1 ≤ σ := by
  cases σ with
  | top => exact le_top
  | coe n =>
    obtain rfl : n = ⊤ := top_unique (WithTop.coe_le_coe.1 h)
    decide

namespace Tube
variable {T : Tube P} {f : Point M Z → E} {σ : ℕ∞ω} {n : ℕ}

theorem Order.zero_on (hf : T.Order n f) (hn : 0 < n) :
    ∀ᶠ x in T.l, P.D x = 0 → f x = 0 :=
  hf.mono fun _ hx hd => (hx hd).eq hn

theorem Order.mul_divD (hf : T.Order (n+1) f) :
    ∀ᶠ x in T.l, P.D x • P.divD f x = f x :=
  (hf.zero_on (Nat.succ_pos n)).mono fun _ h => Problem.mul_divD h

theorem Periodic.divD (hf : T.Periodic f) : T.Periodic (P.divD f) := by
  filter_upwards [hf, hf.fderiv] with x hx hx' m b
  rw [Problem.divD, Problem.divD, hx, hx']
  rfl

open Problem

variable [CompleteSpace E]

theorem Order.divD (hf : T.Order (n+1) f) : T.Order n (P.divD f) := by
  filter_upwards [T.nice, hf, T.locally (hf.zero_on (Nat.succ_pos n))]
    with x hx hv hz hd
  exact (((hv hd).der.secant.comp_of_eq (hx.cd_proj.prodMk contDiffAt_id)
    (Prod.ext (proj_eq hd) rfl)).eval hDir).congr
      (divD_secant hx hd (hv hd).cd hz).symm

theorem Reg.divD (hf : T.Reg σ f) (hs : ∞ ≤ σ) (ho : T.Order (n+1) f) :
    T.Reg σ (P.divD f) where
  per := hf.per.divD
  cd := by
    filter_upwards [T.nice, hf.cd, T.locally (ho.zero_on (Nat.succ_pos n))]
      with x hx hv hz
    by_cases hd : P.D x = 0
    · have sc : ContDiffAt ℝ σ (Function.uncurry (secantL f)) (P.proj x, x) := by
        rw [proj_eq hd]
        exact ContDiffAt.secantL hv (add_one_le hs)
      exact ((ContDiffAt.comp x (f := fun y => (P.proj y, y)) sc
        (hx.cd_proj.prodMk contDiffAt_id)).clm_apply (contDiffAt_const (c := hDir)))
          |>.congr_of_eventuallyEq (divD_secant hx hd (hv.of_le hs) hz)
    refine ((hx.cd_D.inv hd).smul hv).congr_of_eventuallyEq ?_
    filter_upwards [hx.continuous_D.eventually_ne hd] with y hy
    rw [Problem.divD, ite_eq_right hy]
    rfl

end Tube

/-- Canonical extension of f divided by D^n. -/
def Problem.quotient (P : Problem M Z) (n : ℕ) (f : Point M Z → E) : Point M Z → E :=
  P.divD^[n] f

namespace Tube

variable [CompleteSpace E]
variable {T : Tube P} {f : Point M Z → E} {σ : ℕ∞ω} {m n : ℕ}

theorem Reg.quotient (hf : T.Reg σ f) (hs : ∞ ≤ σ) (ho : T.Order n f) :
    T.Reg σ (P.quotient n f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact ih (hf.divD hs ho) ho.divD

theorem Order.quotient (hf : T.Order (m+n) f) : T.Order m (P.quotient n f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact ih hf.divD

theorem Order.mul_quotient (hf : T.Order n f) :
    ∀ᶠ x in T.l, P.D x ^ n • P.quotient n f x = f x := by
  induction n generalizing f with
  | zero =>
    exact Eventually.of_forall fun _ => by rw [pow_zero, one_smul]; rfl
  | succ n ih =>
    filter_upwards [hf.mul_divD, ih hf.divD] with x hx hv
    rw [pow_succ', mul_smul]
    exact (congrArg (P.D x • ·) hv).trans hx

/-- Uniform remainder estimate from vanishing, for periodic smooth functions. -/
theorem Order.isBigO [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]
    (ho : T.Order n f) (hf : T.Reg ∞ f) :
    f =O[T.l] (fun x => P.D x ^ n) := by
  obtain ⟨C,hC⟩ := (hf.quotient le_rfl ho).bounded
  refine Asymptotics.isBigO_iff.2 ⟨C, ?_⟩
  filter_upwards [ho.mul_quotient, hC] with x hx hb
  rw [← hx, norm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

end Tube

/-! ### Limits from negative D -/

theorem Problem.frequently_neg {x : Point M Z} (hd : P.D x = 0) :
    ∃ᶠ y in 𝓝 x, P.D y < 0 := by
  have h : Tendsto (fun s : ℝ => x + s • hDir) (𝓝[<] 0) (𝓝 x) := by
    have hc : ContinuousAt (fun s : ℝ => x + s • hDir) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have ht := hc.tendsto
    rw [zero_smul, add_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  refine Frequently.filter_mono (frequently_map.2 (Eventually.frequently ?_)) h
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [D_shift, hd, zero_add]
  exact hs

theorem Vanish.of_frequently {f : E → F} {x : E} {n}
    (hc : ContDiffAt ℝ ∞ f x) (h : ∃ᶠ y in 𝓝 x, Vanish n f y) :
    Vanish n f x where
  cd := hc
  jet k hk := tendsto_nhds_unique_of_frequently_eq
    (hc.continuousAt_iteratedFDeriv le_infty).tendsto tendsto_const_nhds
    (h.mono fun _ hy => hy.jet k hk)

theorem Tube.order_of_neg {T : Tube P} {f : Point M Z → E}
    (hc : ∀ᶠ x in T.l, ContDiffAt ℝ ∞ f x)
    (hz : ∀ᶠ x in T.l, P.D x < 0 → f x = 0)
    (n) : T.Order n f := by
  have hv : ∀ᶠ y in T.l, P.D y < 0 → Vanish n f y := by
    filter_upwards [T.nice, T.locally hz] with y hy hz' hd
    refine Vanish.zero.congr ?_
    filter_upwards [hz', hy.continuous_D.eventually (gt_mem_nhds hd)] with z he hn
    exact (he hn).symm
  filter_upwards [hc, T.locally hv] with x hx hv' hd
  exact Vanish.of_frequently hx
    (((P.frequently_neg hd).and_eventually hv').mono fun _ h => h.2 h.1)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel
