module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.SliceBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsManMore
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Stability of fronts and their slicing

Stability lemmas independent of the evolution equation:

* `Front.Tends.regular`, `.label`, `.height`;
* `Slice.Tends.edge`, `.address`, `.good`.

Two uses of implicit function stability: first to invert the angle projection,
then to take the front's intersection with a handoff slice. In each case
the local implicit functions from `TendsCAt.exists_implicit` agree with
our choices by global uniqueness in the relevant region.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## A few convergence helpers
-/

section

variable {ι : Type*} {l : Filter ι}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {x : X} {y : Y} {K : Set Y}

lemma regroup :
    Tendsto (fun z => (z.1.1, z.1.2, z.2)) ((l ×ˢ 𝓝 x) ×ˢ 𝓝 y) (l ×ˢ 𝓝 (x,y)) :=
  tendsto_fst.fst.prodMk (tendsto_fst.snd.prodMk_nhds tendsto_snd)

/-- Convenience version of `IsCompact.eventually_all` with reassociation of indices. -/
lemma uniform {P : ι × X → Y → Prop} (hK : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ z in l ×ˢ 𝓝 (x,y), P (z.1,z.2.1) z.2.2) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ∀ y ∈ K, P z y :=
  hK.eventually_all fun y hy => regroup.eventually (h y hy)

lemma around {P : ι → Y → Prop} (hK : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ z in l ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ i in l, ∀ᶠ y in 𝓝ˢ K, P i y := by
  have hj : ∀ᶠ z in l ×ˢ 𝓝ˢ K, P z.1 z.2 := hK.mem_prod_nhdsSet_of_forall h
  exact hj.curry

lemma scalar_invertible {f : ℝ → ℝ} {x} (h : deriv f x ≠ 0) :
    (fderiv ℝ f x).IsInvertible := by
  refine ⟨.unitsEquivAut ℝ (Units.mk0 _ h), ?_⟩
  ext
  simp

lemma tends_deriv₂ {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k m : ℕ∞ω} {f : ι → E × ℝ → F} {f₀ : E × ℝ → F} {p : E × ℝ}
    (h : TendsCAt k l f f₀ p) (hm : m + 1 ≤ k) :
    TendsCAt m l (fun i q => deriv (fun y => f i (q.1, y)) q.2)
      (fun q => deriv (fun y => f₀ (q.1, y)) q.2) p :=
  (h.fderiv2 hm).clm_apply tendsCAt_fixed

end

/-!
## Stability of parametrized fronts

Regular projection (no caustics) is stable, by the inverse function theorem
and compactness of the sphere. The inverse label and the height are stable
including in derivatives.

Even if the fronts are only *known* to be sphere-valued at certain parameters,
the joint smooth convergence conclusions are ambient (all parameters). The
normalization in `angle` helps here: this map always preserves radii, so a
sphere perturbation argument applies unconditionally.
-/

lemma compact_unit : IsCompact {y : V 3 | rad y = 1} := isCompact_rad_eq _

lemma hat_smul {r : ℝ} (hr : 0 < r) (y : V 3) : hat (r • y) = hat y := by
  simp [hat, smul_eq_zero, hr.ne', dir_smul hr]

namespace Front

lemma angle_smul (f : Front) {r : ℝ} (hr : 0 ≤ r) (y : V 3) :
    f.angle (r • y) = r • f.angle y := by
  rcases hr.eq_or_lt with e | e
  · simp [angle, ← e]
  have h : f (r • y) = f y := by rw [← f.radial (r • y), hat_smul e, radial]
  rw [angle, h, rad_smul, abs_of_pos e, angle, smul_smul]

private lemma angle_bij {f : Front}
    (hi : InjOn f.angle {y | rad y = 1})
    (hs : ∀ y, rad y = 1 → y ∈ range f.angle) :
    Function.Bijective f.angle := by
  constructor
  · intro x y h
    have he : rad x = rad y := by simpa using congrArg rad h
    suffices rad x • hat x = rad y • hat y by simpa [rad_smul_hat] using this
    rw [← he]
    by_cases hx : rad x = 0
    · rw [hx, zero_smul, zero_smul]
    congr 1
    refine hi (rad_hat x) (rad_hat y) (smul_right_injective _ hx ?_)
    dsimp only
    rw [← angle_smul _ (rad_nonneg x), rad_smul_hat,
        he, ← angle_smul _ (rad_nonneg y), rad_smul_hat, h]
  · intro y
    obtain ⟨x, hx⟩ := hs _ (rad_hat y)
    exact ⟨rad y • x, by rw [angle_smul _ (rad_nonneg y), hx, rad_smul_hat]⟩

variable {ι : Type*} {l : Filter ι}

private lemma stable {F : ι → Front} {f : Front} (hf : f.Regular)
    (h : ∀ y, rad y = 1 → TendsCAt 2 l (fun i => (F i).run) f.run y) :
    ∀ᶠ i in l, Function.Bijective (F i).angle ∧ ((F i).OnSphere → (F i).Regular) := by
  have hk : (1:ℕ∞ω) ≤ 2 := by decide
  have ha (y) (hy : rad y = 1) : TendsCAt 2 l (fun i => (F i).angle) f.angle y :=
    (contDiffAt_rad (nz hy)).tendsCAt.smul ((h y hy).fst.post (smooth_hat (nz (hf.sphere y))))
  -- Injectivity on the sphere persists.
  obtain ⟨_, hn, hi⟩ := eventually_injOn_of_locally (f := fun i => (F i).angle)
    (l := l) compact_unit hf.bij.1.injOn
    (fun y hy => (ha y hy).tendsto)
    (fun y hy => (ha y hy).eventually_injOn hk (hf.invert y hy))
  -- The images still cover it.
  have hs : ∀ᶠ i in l, ∀ n, rad n = 1 → n ∈ range (F i).angle := by
    refine compact_unit.eventually_all ?_
    intro n hn
    obtain ⟨y, rfl⟩ := hf.bij.2 n
    have hy : rad y = 1 := by rw [← rad_angle f]; exact hn
    rw [← (ha y hy).map_eq hk (hf.invert y hy), eventually_map]
    exact Eventually.of_forall fun z => mem_range_self _
  have hr : ∀ᶠ i in l, ∀ y, rad y = 1 →
      ContDiffAt ℝ 2 (F i).run y ∧ (fderiv ℝ (F i).angle y).IsInvertible :=
    compact_unit.eventually_all fun y hy =>
      ((h y hy).eventually_contDiffAt le_rfl (by decide)).and
        ((ha y hy).eventually_invertible hk (hf.invert y hy))
  filter_upwards [hi, hs, hr] with i hi hs hr
  have hb := angle_bij (hi.mono (subset_of_mem_nhdsSet hn)) hs
  exact ⟨hb, fun hsphere =>
    ⟨hsphere, fun y hy => (hr y hy).1, hb, fun y hy => (hr y hy).2⟩⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ∞ω}
    {F : ι → P → Front} {F₀ : P → Front} {p : P}

namespace Tends
variable (h : Tends k l F F₀ p) (hk : 2 ≤ k) (h₀ : (F₀ p).Regular)
include h hk h₀

private lemma ev : ∀ᶠ z in l ×ˢ 𝓝 p, Function.Bijective (F z.1 z.2).angle ∧
    ((F z.1 z.2).OnSphere → (F z.1 z.2).Regular) := by
  refine stable h₀ (fun y hy => ?_)
  exact ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen
    (((h y hy).of_le hk).reindex tendsto_fst)

lemma regular : ∀ᶠ z in l ×ˢ 𝓝 p, (F z.1 z.2).OnSphere → (F z.1 z.2).Regular :=
  (h.ev hk h₀).mono fun _ hz => hz.2

variable [CompleteSpace P]

lemma label {n} (hn : rad n = 1) :
    TendsCAt k l (fun i z => (F i z.1).label z.2) (fun z => (F₀ z.1).label z.2) (p,n) := by
  have hk' : 1 ≤ k := le_trans (by decide) hk
  let y := (F₀ p).label n
  have hy := h₀.rad_label n
  let R (G : P → Front) (z : (P × V 3) × V 3) := (G z.1.1).angle z.2 - hat z.1.2
  have hR : TendsCAt k l (fun i => R (F i)) (R F₀) ((p,n),y) := by
    refine TendsCAt.sub ?_ (tendsCAt_fst.snd.post (smooth_hat (nz hn)))
    exact (tendsCAt_snd.post (contDiffAt_rad (nz hy))).smul
      (((tendsCAt_fst.fst.prodMk tendsCAt_snd).andThen
        (x := ((p,n),y)) (h y hy)).fst.post
        (smooth_hat (nz (h₀.sphere y))))
  have he : R F₀ ((p,n),y) = 0 :=
    sub_eq_zero.mpr (Function.rightInverse_invFun h₀.bij.2 _)
  have hd : (fderiv ℝ (fun v => R F₀ ((p,n),v)) y).IsInvertible := by
    rw [show (fun v => R F₀ ((p,n),v)) = fun v => (F₀ p).angle v - hat n from rfl,
        fderiv_sub_const]
    exact h₀.invert _ hy
  obtain ⟨g, g₀, hg, -, hg', hg₀, -⟩ := hR.exists_implicit hk' he hd
  have uniq (G : P → Front) {q : P × V 3} {v} (hv : R G (q,v) = 0)
      (hb : Function.Bijective (G q.1).angle) :
      v = (G q.1).label q.2 :=
    hb.1 ((sub_eq_zero.mp hv).trans (Function.rightInverse_invFun hb.2 _).symm)
  have hp : Tendsto Prod.fst (𝓝 (p,n)) (𝓝 p) := continuousAt_fst
  refine hg.congr ?_ ?_
  · filter_upwards [hg', (tendsto_id.prodMap hp).eventually (h.ev hk h₀)]
      with z hz hb using uniq _ hz hb.1
  · have ht : Tendsto (fun z => ((), z.1)) (𝓝 (p,n)) (pure () ×ˢ 𝓝 p) :=
      tendsto_const_pure.prodMk hp
    filter_upwards [hg₀, ht.eventually (h.smooth.tends.ev hk h₀)]
      with z hz hb using uniq _ hz hb.1

lemma height {n} (hn : rad n = 1) :
    TendsCAt k l (fun i z => (F i z.1).height z.2) (fun z => (F₀ z.1).height z.2) (p,n) :=
  ((tendsCAt_fst.prodMk (h.label hk h₀ hn)).andThen (h _ (h₀.rad_label n))).snd.fst

end Tends
end Front

/-!
## Stability of slicing through the edge

* The edge shape and address converge (also in derivatives) under joint
  smooth convergence of slicings to a good slicing.
* Good slicing persists, assuming the sphere constraints still hold.

The first assertion does not need sphere constraints away from the
central slicing. To see uniqueness of intersections there, we use
`Across`, those conditions of good slicing which are stable
unconditionally.
-/

namespace Slice

lemma smooth_time {k : ℕ∞ω} {x} : ContDiffAt ℝ k time x :=
  contDiffAt_const.sub contDiffAt_id

lemma Good.ne {s : Slice} {δ} (h : s.Good δ) {v} (hv : v ∈ post) (y) :
    (s.track v y).2.1 ≠ 0 :=
  (inv_pos.mp (lt_trans (by norm_num) (h.depth _ hv y).1.1)).ne'

namespace Tends

variable {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {l : Filter ι}
variable {k : ℕ∞ω} {S : ι → P → Slice} {S₀ : P → Slice} {p : P} {δ : ℝ}
variable (h : Tends k l S S₀ p) (hk : 2 ≤ k) (h₀ : (S₀ p).Good δ)

include h
lemma center {ι' : Type*} {l' : Filter ι'} : Tends k l' (fun _ => S₀) S₀ p :=
  ⟨fun v hv => (h.track v hv).smooth.tends,
   fun x hx n hn => (h.turn x hx n hn).contDiffAt.tendsCAt⟩

include h₀
private lemma depth :
    ∀ᶠ z in l ×ˢ 𝓝 p, ∀ v ∈ post, ∀ y,
      ((S z.1 z.2).track v y).2.1⁻¹ ∈ Ioo 0.4 0.6 ∧
      |((S z.1 z.2).track v y).2.1⁻¹ - 0.5| < δ := by
  refine uniform isCompact_Icc (fun v hv => ?_)
  let D := Ioo (0.4:ℝ) 0.6 ∩ {x | |x - 0.5| < δ}
  have hD : IsOpen D := isOpen_Ioo.inter
    (isOpen_lt (continuous_id'.sub continuous_const).abs continuous_const)
  suffices ∀ᶠ z in l ×ˢ 𝓝 (p,v), ∀ y, rad y = 1 →
      ((S z.1 z.2.1).track z.2.2 y).2.1⁻¹ ∈ D by
    filter_upwards [this] with z hz y
    rw [← Front.radial _ y]
    exact hz _ (rad_hat y)
  refine uniform compact_unit (fun y hy => ?_)
  exact ((h.track v hv y hy).snd.fst.inv (h₀.ne hv y)).tendsto
    (hD.mem_nhds (h₀.depth _ hv y))

variable [CompleteSpace P]
include hk

private lemma gap {x} (hx : x ∈ band) {n} (hn : rad n = 1) :
    TendsCAt k l (fun i z => (S i z.1.1).gap z.2 z.1.2)
      (fun z => (S₀ z.1.1).gap z.2 z.1.2) ((p,n),x) := by
  have hv := time_mem hx
  have hd := ((h.track _ hv).height hk (h₀.regular _ hv)
    (h₀.turn _ hx _ hn)).inv (h₀.ne hv _)
  have ht := (tendsCAt_fst.fst.prodMk (tendsCAt_snd.prodMk tendsCAt_fst.snd)).andThen
    (x := ((p,n),x)) (h.turn x hx n hn)
  exact tendsCAt_snd.sub <|
    ((tendsCAt_fst.fst.prodMk (tendsCAt_snd.post smooth_time)).prodMk ht).andThen hd

lemma across : ∀ᶠ z in l ×ˢ 𝓝 p, (S z.1 z.2).Across δ := by
  have ht : ∀ᶠ z in l ×ˢ 𝓝 p, ∀ n, rad n = 1 → ∀ x ∈ band,
      0 < deriv (fun u => (S z.1 z.2).gap u n) x := by
    refine uniform compact_unit fun n hn => uniform isCompact_Icc fun x hx => ?_
    have hm : 0 + 1 ≤ k := le_trans (by decide) hk
    exact (tends_deriv₂ (h.gap hk h₀ hx hn) hm).tendsto
      (Ioi_mem_nhds (h₀.transverse x hx n hn))
  filter_upwards [h.depth h₀, ht] with z hd ht
  exact ⟨fun hv _ => hd _ hv _, fun x hx n hn => ht n hn x hx⟩

lemma edge {n} (hn : n ≠ 0) :
    TendsCAt k l (fun i z => (S i z.1).edge z.2) (fun z => (S₀ z.1).edge z.2) (p,n) := by
  let x := (S₀ p).edge n
  have hx := h₀.across.edge_mem n
  have hnh : band ∈ 𝓝 x :=
    mem_of_superset (isOpen_Ioo.mem_nhds (h₀.across.bounds n).1) Ioo_subset_Icc_self
  let R (F : P → Slice) (z : (P × V 3) × ℝ) := (F z.1.1).gap z.2 (hat z.1.2)
  have hr : TendsCAt k l (fun i => R (S i)) (R S₀) ((p,n),x) :=
    ((tendsCAt_fst.fst.prodMk (tendsCAt_fst.snd.post (smooth_hat hn))).prodMk
      tendsCAt_snd).andThen (x := ((p,n),x)) (h.gap hk h₀ hx (rad_hat n))
  obtain ⟨g, g₀, hg, hx₀, he, he₀, -⟩ := hr.exists_implicit (le_trans (by decide) hk)
    (h₀.across.spec n).2 (scalar_invertible (h₀.transverse _ hx _ (rad_hat n)).ne')
  rw [← hx₀] at hnh
  have uniq (s : Slice) (ha : s.Across δ) {u} (hu : u ∈ band) {y}
      (he : s.gap u (hat y) = 0) : u = s.edge y :=
    ((ha.eq_edge hu (rad_hat y)).mpr he).trans (edge_hat ..)
  refine hg.congr ?_ ?_
  · have hp : Tendsto Prod.fst (𝓝 (p,n)) (𝓝 p) := continuousAt_fst
    filter_upwards [he, (tendsto_id.prodMap hp).eventually (h.across hk h₀), hg.tendsto hnh]
      with z he ha hu using uniq _ ha hu he
  · have hp : Tendsto (fun z => ((), z.1)) (𝓝 (p,n)) (pure () ×ˢ 𝓝 p) :=
      tendsto_const_pure.prodMk continuousAt_fst
    filter_upwards [he₀, hp.eventually (h.center.across hk h₀),
        hg.contDiffAt.continuousAt.tendsto hnh]
      with z he ha hu using uniq _ ha hu he

lemma address {n} (hn : n ≠ 0) :
    TendsCAt k l (fun i z => (S i z.1).address z.2) (fun z => (S₀ z.1).address z.2) (p,n) := by
  have hx := h₀.across.edge_mem n
  have hv := time_mem hx
  have he := h.edge hk h₀ hn
  have ht := (tendsCAt_fst.prodMk (he.prodMk (tendsCAt_snd.post (smooth_hat hn)))).andThen
    (h.turn _ hx _ (rad_hat n))
  exact ((tendsCAt_fst.prodMk (he.post smooth_time)).prodMk ht).andThen
    ((h.track _ hv).label hk (h₀.regular _ hv) (h₀.turn _ hx _ (rad_hat n)))

lemma good :
    ∀ᶠ z in l ×ˢ 𝓝 p, let s := S z.1 z.2
      s.OnSphere → (∀ v ∈ post, (s.track v).OnSphere) → s.Good δ := by
  have hr : ∀ᶠ z in l ×ˢ 𝓝 p, ∀ v ∈ post, ((S z.1 z.2).track v).OnSphere →
      ((S z.1 z.2).track v).Regular :=
    uniform isCompact_Icc fun v hv => (h.track v hv).regular hk (h₀.regular v hv)
  have had : Front.Tends k l (fun i q => (S i q).addresses) (fun q => (S₀ q).addresses) p := by
    intro n hn
    simp only [addresses, Front.of_run, address_hat]
    exact (h.address hk h₀ (nz hn)).prodMk tendsCAt_fixed
  filter_upwards [hr, h.depth h₀, h.across hk h₀, had.regular hk h₀.address]
    with z hr hd ha had
  intro s hturn ht
  have hr' (v) (hv : v ∈ post) : (s.track v).Regular := hr v hv (ht v hv)
  exact ⟨hr', hd, hturn, ha.transverse,
    had fun n => (hr' _ (time_mem (ha.edge_mem (hat n)))).rad_label _⟩

end Tends

/-! ### Transfer under exact agreement, and the round case -/

lemma Good.transfer {s t : Slice} {δ} (h : s.Good δ)
    (ht : EqOn s.track t.track post) (hr : s.turn = t.turn) :
    t.Good δ ∧ s.edge = t.edge ∧ s.address = t.address := by
  have he : s.edge = t.edge := by
    funext n
    unfold edge
    refine congrArg _ <| funext fun x => propext <| and_congr_right fun hx => ?_
    rw [gap, gap, ht (time_mem hx), hr]
  have ha : s.address = t.address := by
    funext n
    rw [Slice.address, Slice.address, hr, ← he, ht (time_mem (h.across.edge_mem n))]
  refine ⟨⟨fun v hv => ?_, fun v hv => ?_, ?_, ?_, ?_⟩, he, ha⟩
  · rw [← ht hv]; exact h.regular v hv
  · rw [← ht hv]; exact h.depth v hv
  · rw [OnSphere, ← hr]; exact h.turn
  · intro x hx n hn
    have he' : (fun u => s.gap u n) =ᶠ[𝓝 x] (fun u => t.gap u n) := by
      have hb : post ∈ 𝓝 (time x) := Icc_mem_nhds (time_inside hx).1 (time_inside hx).2
      filter_upwards [(smooth_time (k := 0)).continuousAt.tendsto hb] with u hu
      rw [gap, gap, ht hu, hr]
    rw [← he'.deriv_eq]
    exact h.transverse x hx n hn
  · rw [addresses, ← ha]
    exact h.address

lemma baseline {s : Slice} (ht : ∀ v ∈ post, s.track v = .round 2) (hr : s.turn = Prod.snd)
    {δ} (hδ : 0 < δ) : s.Good δ ∧ ∀ n, s.edge n = 1/2 := by
  let t : Slice := ⟨fun _ => .round 2, Prod.snd⟩
  have had : t.addresses = Front.round 0 := Front.ext fun _ _ => by simp [t, addresses, address]
  have hg : t.Good δ := by
    refine ⟨fun _ _ => Front.regular_round _, ?_, fun _ _ _ hn => hn, ?_,
      had ▸ Front.regular_round _⟩
    · intro v _ y
      change (2:ℝ)⁻¹ ∈ Ioo 0.4 0.6 ∧ |(2:ℝ)⁻¹ - 0.5| < δ
      norm_num
      exact hδ
    · intro x _ n _
      change 0 < deriv (fun u => u - (2:ℝ)⁻¹) x
      simp
  obtain ⟨hg', he, -⟩ := hg.transfer (fun v hv => (ht v hv).symm) hr.symm
  refine ⟨hg', fun n => ?_⟩
  rw [← he, one_div]
  exact sub_eq_zero.mp (hg.across.spec n).2

lemma Good.round {s : Slice} {δ} (h : s.Good δ)
    (ht : ∀ v ∈ post, ∃ r, s.track v = .round r) (hr : s.turn = Prod.snd) (n n' : V 3) :
    s.address n = hat n ∧ s.edge n = s.edge n' := by
  obtain ⟨hb, hg⟩ := h.across.spec n
  obtain ⟨r, he⟩ := ht _ (time_mem hb)
  constructor
  · rw [Slice.address, he, hr, Front.label_round]
    exact hat_hat n
  · rw [← edge_hat s n', h.across.eq_edge hb (rad_hat n')]
    rw [gap, he] at hg ⊢
    exact hg

end Slice

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
