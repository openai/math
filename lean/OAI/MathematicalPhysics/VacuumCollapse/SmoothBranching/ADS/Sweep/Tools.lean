module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.WP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Drum

/-!
# Sweep regularity and halos

* `SmoothNear`, `Clean`: regularity at the germ level.
* `FlatAt` (a single function), `Agree` (two functions): all-order jets
  at a point. Useful e.g. for compatibility calculations.
* `Drum.Halo`: the habitually used relative halo of a compact subset of
  spacetime. Characterizations, uniformization and some tactics for
  dealing with internal properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open CEFE Set Filter Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section germ
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f g : E → F} {x : E} {s : Set E}

/-! ## Ambient regularity -/

namespace SmoothNear
open SmoothBranching.Extensions

lemma cd (h : SmoothNear f x) : ContDiffAt ℝ ∞ f x :=
  mem_of_mem_nhds h

lemma continuousAt (h : SmoothNear f x) : ContinuousAt f x :=
  h.cd.continuousAt

lemma eventually (h : SmoothNear f x) :
    ∀ᶠ y in 𝓝 x, SmoothNear f y :=
  eventually_eventually_nhds.mpr h

lemma isOpen (f : E → F) : IsOpen {y | SmoothNear f y} :=
  isOpen_iff_mem_nhds.mpr fun _ h => eventually h

lemma of_contDiff (h : ContDiff ℝ ∞ f) : SmoothNear f x :=
  Eventually.of_forall fun _ => h.contDiffAt

lemma const (a : F) : SmoothNear (fun _ => a) x :=
  of_contDiff contDiff_const

lemma id : SmoothNear (fun y => y) x :=
  of_contDiff contDiff_id

lemma congr (hf : SmoothNear f x) (he : f =ᶠ[𝓝 x] g) :
    SmoothNear g x := by
  filter_upwards [hf, he.symm.eventuallyEq_nhds] with _ hf he using hf.congr_of_eventuallyEq he

lemma comp {g : F → G} (hg : SmoothNear g (f x)) (hf : SmoothNear f x) :
    SmoothNear (fun y => g (f y)) x := by
  filter_upwards [hf, hf.continuousAt.eventually hg] with _ hf hg using hg.comp _ hf

lemma post {g : F → G} (hf : SmoothNear f x) (hg : ContDiff ℝ ∞ g) :
    SmoothNear (fun y => g (f y)) x :=
  (of_contDiff hg).comp hf

lemma pi_iff {ι : Type} [Fintype ι] {f : E → ι → F} :
    SmoothNear f x ↔ ∀ i, SmoothNear (fun y => f y i) x := by
  simp only [SmoothNear, contDiffAt_pi, eventually_all]

lemma prodMk {g : E → G} (hf : SmoothNear f x) (hg : SmoothNear g x) :
    SmoothNear (fun y => (f y, g y)) x := by
  filter_upwards [hf, hg] with _ hf hg using hf.prodMk hg

lemma add (hf : SmoothNear f x) (hg : SmoothNear g x) :
    SmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with _ hf hg using hf.add hg

lemma sub (hf : SmoothNear f x) (hg : SmoothNear g x) :
    SmoothNear (fun y => f y - g y) x := by
  filter_upwards [hf, hg] with _ hf hg using hf.sub hg

protected lemma fderiv (hf : SmoothNear f x) : SmoothNear (fderiv ℝ f) x := by
  filter_upwards [hf] with _ hf using hf.fderiv_right (by simp)

protected lemma pd {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → F} {x : ι → ℝ} (hf : SmoothNear f x) (i : ι) :
    SmoothNear (pd i f) x := by
  filter_upwards [hf] with _ hf using hf.pd i (by simp)

end SmoothNear

lemma cast_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma relative_congr {k : ℕ∞ω}
    (hf : ∀ᶠ y in 𝓝[s] x, ContDiffWithinAt ℝ k f s y)
    (he : f =ᶠ[𝓝[s] x] g) :
    ∀ᶠ y in 𝓝[s] x, ContDiffWithinAt ℝ k g s y := by
  filter_upwards [hf, he.symm, eventually_eventually_nhdsWithin.mpr he.symm]
    with _ hf he h using hf.congr_of_eventuallyEq h he

namespace Clean

lemma cd {k : ℕ} (hc : Clean s f) (hx : x ∈ s) (hf : ContDiffWithinAt ℝ k f s x) :
    ContDiffAt ℝ k f x := by
  refine (hc x hx k (cast_le_infty _) ?_).self_of_nhds
  simpa only [insert_eq_of_mem hx] using hf.eventually (by simp)

lemma cdInf (hc : Clean s f) (hx : x ∈ s) (hf : ContDiffWithinAt ℝ ∞ f s x) :
    ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun _ => hc.cd hx (hf.of_le (cast_le_infty _))

lemma smooth (hc : Clean s f) (hx : x ∈ s)
    (hf : ∀ᶠ y in 𝓝[s] x, ContDiffWithinAt ℝ ∞ f s y) :
    SmoothNear f x :=
  hc x hx ∞ le_rfl hf

lemma smoothOfEq (hc : Clean s f) (hx : x ∈ s) (hg : SmoothNear g x)
    (he : f =ᶠ[𝓝[s] x] g) :
    SmoothNear f x := by
  apply hc.smooth hx
  apply relative_congr _ he.symm
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [hg] with _ hg using hg.contDiffWithinAt

end Clean

/-! ## Comparing jets -/

lemma jnorm_congr_rel {k : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k g x) (he : f =ᶠ[𝓝[s] x] g) :
    jnorm k f x = jnorm k g x := by
  rw [← jnormWithin_eq_jnorm hs hx hf, ← jnormWithin_eq_jnorm hs hx hg]
  exact jnormWithin_congr he hx

lemma iter_congr_rel {k : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k g x) (he : f =ᶠ[𝓝[s] x] g) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs hf hx,
    ← iteratedFDerivWithin_eq_iteratedFDeriv hs hg hx]
  exact he.iteratedFDerivWithin_eq (he.eq_of_nhdsWithin hx) k

lemma fderiv_congr_rel
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (he : f =ᶠ[𝓝[s] x] g) :
    fderiv ℝ f x = fderiv ℝ g x := by
  rw [← fderivWithin_eq_fderiv (hs _ hx) hf, ← fderivWithin_eq_fderiv (hs _ hx) hg]
  exact he.fderivWithin_eq (he.eq_of_nhdsWithin hx)

namespace FlatAt

lemma finite (hf : FlatAt f x) (k : ℕ) : ContDiffAt ℝ k f x :=
  hf.cd.of_le (cast_le_infty _)

lemma val (hf : FlatAt f x) : f x = 0 :=
  norm_eq_zero.mp (by simpa only [jnorm_zero] using hf.jets 0)

lemma iter (hf : FlatAt f x) (k : ℕ) : iteratedFDeriv ℝ k f x = 0 :=
  norm_le_zero_iff.mp <| (iteratedFDeriv_le_jnorm le_rfl).trans (hf.jets k).le

lemma zero : FlatAt (fun _ => (0 : F)) x :=
  ⟨contDiffAt_const, fun _ => jnorm_zero_fun⟩

lemma of_iter (hf : ContDiffAt ℝ ∞ f x)
    (h : ∀ k, iteratedFDeriv ℝ k f x = 0) : FlatAt f x := by
  refine ⟨hf, fun k => (jnorm_nonneg ..).antisymm' ?_⟩
  exact jnorm_le_iff.mpr fun j _ => by rw [h j, norm_zero]

lemma congr (hf : FlatAt f x) (he : f =ᶠ[𝓝 x] g) : FlatAt g x :=
  ⟨hf.cd.congr_of_eventuallyEq he.symm, fun _ => (jnorm_congr he.symm).trans (hf.jets _)⟩

lemma of_zero_rel (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffAt ℝ ∞ f x) (he : ∀ᶠ y in 𝓝[s] x, f y = 0) : FlatAt f x :=
  ⟨hf, fun _ => (jnorm_congr_rel hs hx (hf.of_le (cast_le_infty _))
    contDiffAt_const he).trans jnorm_zero_fun⟩

lemma add (hf : FlatAt f x) (hg : FlatAt g x) :
    FlatAt (fun y => f y + g y) x := by
  refine ⟨hf.cd.add hg.cd, fun k => (jnorm_nonneg ..).antisymm' ?_⟩
  exact (jnorm_add (hf.finite k) (hg.finite k)).trans (by rw [hf.jets, hg.jets, add_zero])

lemma sub (hf : FlatAt f x) (hg : FlatAt g x) :
    FlatAt (fun y => f y - g y) x := by
  refine ⟨hf.cd.sub hg.cd, fun k => (jnorm_nonneg ..).antisymm' ?_⟩
  exact (jnorm_sub (hf.finite k) (hg.finite k)).trans (by rw [hf.jets, hg.jets, add_zero])

lemma prodMk {g : E → G} (hf : FlatAt f x) (hg : FlatAt g x) :
    FlatAt (fun y => (f y, g y)) x := by
  refine ⟨hf.cd.prodMk hg.cd, fun k => ?_⟩
  rw [jnorm_prodMk (hf.finite k) (hg.finite k), hf.jets, hg.jets, max_self]

protected lemma fderiv (hf : FlatAt f x) : FlatAt (fderiv ℝ f) x :=
  ⟨hf.cd.fderiv_right (by simp), fun k =>
    (jnorm_nonneg ..).antisymm' (jnorm_fderiv_le.trans (hf.jets _).le)⟩

lemma comp {g : F → G} (hg : FlatAt g (f x)) (hf : ContDiffAt ℝ ∞ f x) :
    FlatAt (fun y => g (f y)) x := by
  refine ⟨hg.cd.comp x hf, fun k => (jnorm_nonneg ..).antisymm' ?_⟩
  exact (jnorm_comp (hg.finite k) (hf.of_le (cast_le_infty _))).trans
    (by rw [hg.jets, mul_zero, zero_mul])

lemma pi {ι : Type} [Fintype ι] {f : E → ι → F}
    (hf : ∀ i, FlatAt (fun y => f y i) x) : FlatAt f x := by
  have h : ContDiffAt ℝ ∞ f x := contDiffAt_pi.mpr fun i => (hf i).cd
  exact ⟨h, fun k => (jnorm_nonneg ..).antisymm'
    ((jnorm_pi_le_iff (h.of_le (cast_le_infty _)) le_rfl).mpr fun i => ((hf i).jets k).le)⟩

end FlatAt

/-- Agreement of all jets. -/
structure Agree (f g : E → F) (x : E) : Prop where
  left : ContDiffAt ℝ ∞ f x
  right : ContDiffAt ℝ ∞ g x
  flat : FlatAt (fun y => f y - g y) x

namespace Agree

lemma val (h : Agree f g x) : f x = g x :=
  sub_eq_zero.mp h.flat.val

lemma iter (h : Agree f g x) (k : ℕ) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  apply sub_eq_zero.mp
  rw [← iteratedFDeriv_sub_apply (h.left.of_le (cast_le_infty _))
    (h.right.of_le (cast_le_infty _))]
  exact h.flat.iter k

lemma series (h : Agree f g x) : ftaylorSeries ℝ f x = ftaylorSeries ℝ g x :=
  funext h.iter

lemma of_iter (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (he : ∀ k, iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x) : Agree f g x :=
  ⟨hf, hg, .of_iter (hf.sub hg) fun k =>
    (iteratedFDeriv_sub_apply (hf.of_le (cast_le_infty k))
      (hg.of_le (cast_le_infty k))).trans (sub_eq_zero.mpr (he k))⟩

lemma refl (hf : ContDiffAt ℝ ∞ f x) : Agree f f x :=
  .of_iter hf hf fun _ => rfl

lemma symm (h : Agree f g x) : Agree g f x :=
  .of_iter h.right h.left fun _ => (h.iter _).symm

lemma trans {i : E → F} (h : Agree f g x) (h' : Agree g i x) : Agree f i x :=
  .of_iter h.left h'.right fun _ => (h.iter _).trans (h'.iter _)

lemma of_flat (hf : ContDiffAt ℝ ∞ f x)
    (he : FlatAt (fun y => f y - g y) x) : Agree f g x :=
  ⟨hf, by simpa only [sub_sub_cancel] using hf.sub he.cd, he⟩

lemma of_eq (hf : ContDiffAt ℝ ∞ f x) (he : f =ᶠ[𝓝 x] g) : Agree f g x :=
  .of_flat hf (.congr .zero (he.mono fun _ h => (sub_eq_zero.mpr h).symm))

lemma of_eq_rel (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (he : f =ᶠ[𝓝[s] x] g) : Agree f g x :=
  .of_flat hf (.of_zero_rel hs hx (hf.sub hg) (he.mono fun _ h => sub_eq_zero.mpr h))

lemma const (a : F) : Agree (fun _ => a) (fun _ => a) x := .refl contDiffAt_const

lemma id : Agree (fun y => y) (fun y => y) x := .refl contDiffAt_id

lemma prodMk {f' g' : E → G} (h : Agree f g x) (h' : Agree f' g' x) :
    Agree (fun y => (f y, f' y)) (fun y => (g y, g' y)) x :=
  .of_flat (h.left.prodMk h'.left) (h.flat.prodMk h'.flat)

lemma pi {ι : Type} [Fintype ι] {f g : E → ι → F}
    (h : ∀ i, Agree (fun y => f y i) (fun y => g y i) x) : Agree f g x :=
  .of_flat (contDiffAt_pi.mpr fun i => (h i).left) (.pi fun i => (h i).flat)

lemma comp {f' g' : F → G} (h' : Agree f' g' (f x)) (h : Agree f g x) :
    Agree (fun y => f' (f y)) (fun y => g' (g y)) x := by
  change Agree (f' ∘ f) (g' ∘ g) x
  have hg : ContDiffAt ℝ ∞ g' (g x) := h.val ▸ h'.right
  refine .of_iter (h'.left.comp x h.left) (hg.comp x h.right) fun k => ?_
  rw [iteratedFDeriv_comp h'.left h.left (cast_le_infty k),
    iteratedFDeriv_comp hg h.right (cast_le_infty k), h'.series, h.series, h.val]

lemma post {i : F → G} (h : Agree f g x) (hi : ContDiffAt ℝ ∞ i (f x)) :
    Agree (fun y => i (f y)) (fun y => i (g y)) x :=
  .comp (.refl hi) h

protected lemma fderiv (h : Agree f g x) : Agree (fderiv ℝ f) (fderiv ℝ g) x := by
  refine .of_flat (h.left.fderiv_right (by simp)) (h.flat.fderiv.congr ?_)
  have hm := cast_le_infty 1
  filter_upwards [(h.left.of_le hm).eventually (by simp),
    (h.right.of_le hm).eventually (by simp)] with _ hf hg
  exact fderiv_sub (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))

protected lemma pd {ι : Type} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → F} {x : ι → ℝ} (h : Agree f g x) (i : ι) :
    Agree (pd i f) (pd i g) x :=
  h.fderiv.post (i := fun a => a (Pi.single i 1))
    (contDiffAt_id.clm_apply contDiffAt_const)

lemma zero (h : Agree f (fun _ => 0) x) : FlatAt f x := by
  simpa only [sub_zero] using h.flat

end Agree

lemma FlatAt.agree (h : FlatAt f x) : Agree f (fun _ => 0) x :=
  .of_flat h.cd (by simpa only [sub_zero])

lemma Agree.flat_left (h : Agree f g x) (hg : FlatAt g x) : FlatAt f x :=
  (h.trans hg.agree).zero

end germ

/-! ## From a halo to a fixed neighborhood

The `stencil` filter can help combine assertions. For example, if
you know finitely many bounds in a halo, pass to stencil for each.
Now just use `filter_upwards`, then unpack to get a single standard
neighborhood on which all the bounds hold. -/

section stencil

variable {α β : Type*} {l : Filter α} {r : Filter β}

/-- A filter on hyperpoints generated by the enlargements of members
of the standard filter. -/
def stencil (l : Filter α) : Filter (Hy α) :=
  l.lift' fun s => {x | Ev (x ∈ s)}

lemma stencil_iff {P : Hy α → Prop} :
    (∀ᶠ (x : Hy α) in stencil l, P @x) ↔ ∃ s ∈ l, ∀ x : Hy α, Ev (x ∈ s) → P @x :=
  eventually_lift'_iff (h := fun s => {x : Hy α | Ev (x ∈ s)}) <| by
    intro u v h x hx
    exact Ev.mono hx (fun hu => h hu)

lemma stencil_here {P : Hy α → Prop} {x : Hy α}
    (h : ∀ᶠ (x : Hy α) in stencil l, P @x) (hx : Near l x) : P @x := by
  obtain ⟨_, hs, hp⟩ := stencil_iff.mp h
  exact hp x (hx.tendsto hs)

lemma stencil_std {P : α → Prop} (h : ∀ᶠ x in l, P x) :
    ∀ᶠ (x : Hy α) in stencil l, Ev (P x) :=
  stencil_iff.mpr ⟨_, h, fun _ hx => hx⟩

lemma stencil_map {f : α → β} (h : Tendsto f l r) {P : Hy β → Prop}
    (hp : ∀ᶠ (y : Hy β) in stencil r, P @y) :
    ∀ᶠ (x : Hy α) in stencil l, P (f x) := by
  obtain ⟨s, hs, hp⟩ := stencil_iff.mp hp
  exact stencil_iff.mpr ⟨_, h hs, fun x hx => hp (f x) hx⟩

lemma stencil_mono {l' : Filter α} (h : l ≤ l') :
    stencil l ≤ stencil l' :=
  fun _ hp => stencil_map (tendsto_id.mono_right h) hp

/-- Useful with hypotheses on the bottom only, when working in spacetime.
`comap f r` is countably generated if `r` is; its halo is the pullback. -/
lemma stencil_comap (f : α → β) {P : Hy α → Prop}
    (hp : ∀ᶠ (x : Hy α) in stencil (comap f r), P @x) :
    ∀ᶠ (y : Hy β) in stencil r, ∀ x : Hy α, Ev (f x = y) → P @x := by
  obtain ⟨s, ⟨t, ht, hs⟩, hp⟩ := stencil_iff.mp hp
  refine stencil_iff.mpr ⟨t, ht, fun y hy x he => hp x ?_⟩
  filter_upwards [hy, he] with _ hy he using hs (show f x ∈ t from he.symm ▸ hy)

lemma near_comap (f : α → β) (x : Hy α) :
    Near (comap f r) x ↔ Near r (f x) :=
  tendsto_comap_iff

lemma stencil_on (s : Set α) {P : Hy α → Prop}
    (hp : ∀ᶠ (x : Hy α) in stencil (l ⊓ 𝓟 s), P @x) :
    ∀ᶠ (x : Hy α) in stencil l, Ev (x ∈ s) → P @x := by
  obtain ⟨u, h, hp⟩ := stencil_iff.mp hp
  have : ∀ᶠ x in l, x ∈ s → x ∈ u := mem_inf_principal.mp h
  filter_upwards [stencil_std this] with x hx using fun hs => hp x (hs.mp hx)

lemma stencil_unbox (P : Hy (α → Prop)) :
    (∀ᶠ (x : Hy α) in stencil l, Ev (P x)) ↔ ∃ s ∈ l, Ev (∀ x ∈ s, P x) := by
  rw [stencil_iff]
  simp only [ev_forall, ev_imp]

variable [l.IsCountablyGenerated]

lemma stencil_ev (P : Hy (α → Prop))
    (h : ∀ x : Hy α, Near l x → Ev (P x)) :
    ∀ᶠ (x : Hy α) in stencil l, Ev (P x) :=
  (stencil_unbox _).mpr (exists_set_of_near _ h)

lemma stencil_const (f g : Hy (α → ℝ))
    (h : ∀ x : Hy α, Near l x → f x ≲ g x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ (x : Hy α) in stencil l, Ev (|f x| ≤ C * |g x|) := by
  obtain ⟨n, hn⟩ := uniformize_near (l := l) (fun n x => |f x| ≤ (n+1 : ℝ) * |g x|)
    (.of_forall fun _ _ _ hnm hle => hle.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hnm) (abs_nonneg _))) <| by
      intro x hx
      obtain ⟨C, _, hC⟩ := h x hx
      obtain ⟨n, hn⟩ := exists_nat_gt C
      exact ⟨n, hC.mono fun hle => hle.trans (mul_le_mul_of_nonneg_right
        (hn.le.trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _))⟩
  exact ⟨n+1, by positivity, (stencil_unbox _).mpr hn⟩

lemma stencil_bound (f g : Hy (α → ℝ))
    (h : ∀ x : Hy α, Near l x → f x ≲ g x) :
    ∀ᶠ (x : Hy α) in stencil l, f x ≲ g x := by
  obtain ⟨C, hC, he⟩ := stencil_const f g h
  exact he.mono fun _ hx => ⟨C, hC, hx⟩

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma stencil_jet {k : Hy ℕ} {A : Hy ℝ} {f : Hy (E → F)} (y : Hy (α → E))
    (h : ∀ x : Hy α, Near l x → JetAt .base k A f (y x)) :
    ∀ᶠ (x : Hy α) in stencil l, JetAt .base k A f (y x) := by
  have hc := stencil_ev (fun x => ContDiffAt ℝ k f (y x))
    (fun x hx => (h x hx).cd)
  have hb := stencil_bound (fun x => jnorm k f (y x)) (fun _ => A)
    (fun x hx => Budget.bound_base.mp (h x hx).bound)
  filter_upwards [hc, hb] with _ hc hb using ⟨hc, Budget.bound_base.mpr hb⟩

variable [TopologicalSpace β] [LocallyCompactSpace β]
    [SecondCountableTopology β]

/-- Mapping the halo to near-standard points of an open set gives a compact
target on a standard neighborhood. -/
lemma stencil_open {u : Set β} (hu : IsOpen u) (f : Hy (α → β))
    (h : ∀ x : Hy α, Near l x → ∃ y ∈ u, Near (𝓝 y) (f x)) :
    ∃ K : Set β, IsCompact K ∧ K ⊆ u ∧
      ∀ᶠ (x : Hy α) in stencil l, Ev (f x ∈ K) := by
  let := hu.locallyCompactSpace
  let k := CompactExhaustion.choice u
  let V (n : ℕ) := Subtype.val '' k n
  have hm : Monotone V := fun _ _ hab => image_mono (k.subset hab)
  have hv : ∀ x : Hy α, Near l x → ∃ n, Ev (f x ∈ V n) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := h x hx
    obtain ⟨n, hn⟩ := k.exists_mem_nhds ⟨y, hy⟩
    exact ⟨n, hxy.tendsto (hu.isOpenMap_subtype_val.image_mem_nhds hn)⟩
  obtain ⟨n, hn⟩ := uniformize_near (fun n x => f x ∈ V n)
    (.of_forall fun _ _ _ hab h => hm hab h) hv
  exact ⟨V n, (k.isCompact n).image continuous_subtype_val,
    by rintro _ ⟨y, -, rfl⟩; exact y.2, (stencil_unbox _).mpr hn⟩

end stencil

lemma stencil_robust {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (ht : IsOpen {m : Mat 4 4 | Thread m 0}) (f : Hy (α → Mat 4 4))
    (h : ∀ x : Hy α, Near l x → Robust (f x)) :
    ∀ᶠ (x : Hy α) in stencil l, Robust (f x) := by
  obtain ⟨K, hK, hs, he⟩ := stencil_open ht f h
  filter_upwards [he] with x hx
  obtain ⟨m, hm, hm'⟩ := hK.ultrafilter_le_nhds' (ultra.map (fun i => @f i (@x i))) hx
  exact ⟨m, hs hm, hm'⟩

section near

variable {α : Type*} [TopologicalSpace α]

/-- A frequent local use of uniformization: if an internal predicate holds
throughout the relative halo of one point, it holds internally around any
member of that halo (even relative to a different set if one formulates
it as an implication). -/
lemma near_germ [FirstCountableTopology α] {x : Hy α} {a : α} {s : Set α}
    (hx : Near (𝓝 a) x) (P : Hy (α → Prop))
    (h : ∀ y : Hy α, Near (𝓝[s] a) y → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝[s] x, P y) := by
  obtain ⟨u, hu, he⟩ := exists_set_of_near P h
  have ha : ∀ᶠ z in 𝓝 a, ∀ᶠ y in 𝓝[s] z, y ∈ u := by
    simp only [eventually_nhdsWithin_iff]
    exact eventually_eventually_nhds.mpr (mem_inf_principal.mp hu)
  filter_upwards [hx.ev ha, he] with _ ha he using ha.mono he

lemma near_set_iff {K : Set α} (hK : IsCompact K) (x : Hy α) :
    Near (𝓝ˢ K) x ↔ ∃ a ∈ K, Near (𝓝 a) x := by
  constructor
  · intro hx
    by_contra! h
    have : Disjoint (ultra.map @x : Filter α) (𝓝ˢ K) :=
      hK.disjoint_nhdsSet_right.mpr fun a ha => Ultrafilter.disjoint_iff_not_le.mpr (h a ha)
    exact Ultrafilter.disjoint_iff_not_le.mp this hx
  · rintro ⟨_, ha, hx⟩
    exact hx.tendsto.mono_right (nhds_le_nhdsSet ha)

end near

lemma cg_nhdsSet {α : Type*} [PseudoEMetricSpace α] {K : Set α} (hK : IsCompact K) :
    (𝓝ˢ K).IsCountablyGenerated := by
  have : (𝓝ˢ K).HasBasis (fun q : ℚ => (0 : ℝ) < q) (fun q => Metric.cthickening q K) := by
    refine (Metric.hasBasis_nhdsSet_cthickening hK).to_hasBasis ?_ (fun _ h => ⟨_, h, .rfl⟩)
    intro r hr
    obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
    exact ⟨q, hq, Metric.cthickening_mono hqr.le _⟩
  exact this.isCountablyGenerated

/-! ## Drum halos -/

namespace Drum

/-- Relative neighborhoods of K in the tube. -/
def hood (d : Drum) (K : Set (V 4)) : Filter (V 4) :=
  𝓝ˢ K ⊓ 𝓟 d.tube

variable {d : Drum} {K : Set (V 4)} {p : Hy (V 4)} {q : V 4}

lemma mem_hood {s : Set (V 4)} :
    s ∈ d.hood K ↔ ∀ a ∈ K, s ∈ 𝓝[d.tube] a := by
  simp only [hood, nhdsWithin, mem_inf_principal, mem_nhdsSet_iff_forall]

lemma tube_mem_hood : d.tube ∈ d.hood K :=
  mem_hood.mpr fun _ _ => self_mem_nhdsWithin

lemma cg_hood (d : Drum) (hK : IsCompact K) :
    (d.hood K).IsCountablyGenerated := by
  have := cg_nhdsSet hK
  unfold hood
  infer_instance

lemma shrink_hood (hK : IsCompact K) {U : Set (V 4)} (hu : U ∈ d.hood K) :
    ∃ L ∈ d.hood K, IsCompact L ∧ L ⊆ d.tube ∧ U ∈ d.hood L := by
  let V := {x : V 4 | U ∈ 𝓝[d.tube] x}
  have hv : V ∈ 𝓝ˢ K := by
    refine mem_nhdsSet_iff_forall.mpr fun a ha => ?_
    change ∀ᶠ x in 𝓝 a, U ∈ 𝓝[d.tube] x
    simp only [nhdsWithin, mem_inf_principal]
    exact eventually_eventually_nhds.mpr (mem_inf_principal.mp (mem_hood.mp hu a ha))
  obtain ⟨L, ⟨hl, hc⟩, hs⟩ := hK.nhdsSet_basis_isCompact.mem_iff.mp hv
  exact ⟨L ∩ d.tube, inter_mem_inf hl (mem_principal_self _),
    hc.inter_right d.isClosed_tube, inter_subset_right, mem_hood.mpr fun _ h => hs h.1⟩

lemma Halo.within (h : d.Halo K p) :
    ∃ a ∈ K, Near (𝓝[d.tube] a) p := by
  obtain ⟨a, ha, hn⟩ := h.near
  exact ⟨a, ha, tendsto_nhdsWithin_iff.mpr ⟨hn, h.mem⟩⟩

lemma Halo.of_within (hq : q ∈ K) (h : Near (𝓝[d.tube] q) p) :
    d.Halo K p :=
  ⟨(tendsto_nhdsWithin_iff.mp h).2, q, hq, (tendsto_nhdsWithin_iff.mp h).1⟩

lemma Halo.ev {P : V 4 → Prop} (h : d.Halo K p)
    (hP : ∀ a ∈ K, ∀ᶠ x in 𝓝[d.tube] a, P x) : Ev (P p) := by
  obtain ⟨a, ha, hx⟩ := h.within
  exact hx.ev (hP a ha)

lemma Halo.near_hood (h : d.Halo K p) : Near (d.hood K) p :=
  fun _ hs => h.ev (mem_hood.mp hs)

lemma halo_iff (hK : IsCompact K) : d.Halo K p ↔ Near (d.hood K) p :=
  ⟨Halo.near_hood, fun hn =>
    ⟨hn.tendsto tube_mem_hood, (near_set_iff hK p).mp (hn.tendsto.mono_right inf_le_left)⟩⟩

lemma Halo.std (hq : q ∈ K) (ht : q ∈ d.tube) : d.Halo K q :=
  ⟨ev_const.mpr ht, q, hq, tendsto_const_nhds⟩

lemma Halo.of_mem (hK : IsCompact K) (hs : K ⊆ d.tube) (h : Ev (p ∈ K)) :
    d.Halo K p :=
  ⟨h.mono (fun hp => hs hp), hK.ultrafilter_le_nhds' (ultra.map @p) h⟩

lemma Halo.mono {L : Set (V 4)} (h : d.Halo K p) (hs : K ⊆ L) :
    d.Halo L p := by
  obtain ⟨a, ha, hx⟩ := h.near
  exact ⟨h.mem, a, hs ha, hx⟩

lemma Halo.congr {p' : Hy (V 4)} (h : d.Halo K p) (he : Ev (p = p')) :
    d.Halo K p' := by
  obtain ⟨a, ha, hx⟩ := h.within
  exact .of_within ha (hx.tendsto.congr' he)

/-- The closed part of a halo. -/
lemma Halo.cut {s : Set (V 4)} (h : d.Halo K p)
    (hs : IsClosed s) (hp : Ev (p ∈ s)) : d.Halo (K ∩ s) p := by
  obtain ⟨a, ha, hx⟩ := h.near
  exact ⟨h.mem, a, ⟨ha, hs.mem_of_tendsto hx hp⟩, hx⟩

lemma Halo.germ (h : d.Halo K p) (P : Hy (V 4 → Prop))
    (hp : ∀ x : Hy (V 4), d.Halo K x → Ev (P x)) :
    Ev (∀ᶠ y in 𝓝[d.tube] p, P y) := by
  obtain ⟨_, ha, hx⟩ := h.near
  exact near_germ hx P fun y hy => hp y (.of_within ha hy)

lemma Halo.of_slice {x : Hy (V 3)} {t : ℝ} {a : V 3}
    (ha : tx t a ∈ K) (h : Near (𝓝[d.base] a) x) : d.Halo K (tx t x) :=
  .of_within ha (h.map (d.tendsto_tx t a))

lemma Halo.slice {x : Hy (V 3)} {t : ℝ} (h : d.Halo K (tx t x)) :
    ∃ a : V 3, tx t a ∈ K ∧ Near (𝓝[d.base] a) x := by
  obtain ⟨q, hq, hp⟩ := h.within
  have hx : Near (𝓝[d.base] (sp q)) x := by
    simpa only [sp_tx] using hp.map (d.tendsto_sp q)
  have h' := hx.map (d.tendsto_tx t (sp q))
  have : tx t (sp q) = q :=
    tendsto_nhds_unique (tendsto_nhdsWithin_iff.mp h').1 (tendsto_nhdsWithin_iff.mp hp).1
  exact ⟨sp q, this.symm ▸ hq, hx⟩

lemma Halo.slice_germ {x : Hy (V 3)} {t : ℝ} (h : d.Halo K (tx t x))
    (P : Hy (V 3 → Prop)) (hp : ∀ y : Hy (V 3), d.Halo K (tx t y) → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝[d.base] x, P y) := by
  obtain ⟨_, ha, hx⟩ := h.slice
  exact near_germ (tendsto_nhdsWithin_iff.mp hx).1 P fun y hy => hp y (.of_slice ha hy)

lemma halo_box (hK : IsCompact K) (P : Hy (V 4 → Prop))
    (hp : ∀ x : Hy (V 4), d.Halo K x → Ev (P x)) :
    ∃ s ∈ d.hood K, Ev (∀ x ∈ s, P x) := by
  have := d.cg_hood hK
  exact exists_set_of_near P fun x hx => hp x ((halo_iff hK).mpr hx)

/-- Enlarge K and keep an external property. -/
lemma halo_enlarge (hK : IsCompact K) {P : Hy (V 4) → Prop}
    (hp : ∀ᶠ (x : Hy (V 4)) in stencil (d.hood K), P @x) :
    ∃ L ∈ d.hood K, IsCompact L ∧ L ⊆ d.tube ∧
      ∀ x : Hy (V 4), d.Halo L x → P @x := by
  obtain ⟨_, hs, hp⟩ := stencil_iff.mp hp
  obtain ⟨L, hl, hc, hsub, hs⟩ := shrink_hood hK hs
  exact ⟨L, hl, hc, hsub, fun x hx => hp x (hx.near_hood.tendsto hs)⟩

end Drum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
