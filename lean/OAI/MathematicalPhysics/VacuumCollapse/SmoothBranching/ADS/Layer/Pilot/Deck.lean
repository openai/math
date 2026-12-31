module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pilot.Helm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.JPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair

/-!
# Ray family estimates

For a metric satisfying `Lens` the radial navigation from `Helm`
works and satisfies precision estimates. Two-input comparisons
via a pencil ranging through both inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pilot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions Ultra.Extensions Ultra.NearJet.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction
open _root_.Set _root_.Filter Ultra Canvas
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

abbrev Pencil := ℝ → Rep

section
variable [EmptyAPI]

/-- Pencil converging jointly. For joint control through radius inversion. -/
structure Wash (g : Hy Pencil) : Prop where
  law : Ev (∀ a, |a| < 3 → Law (g a))
  clean {a q} (ha : |a| < 3) (hq : q ∈ sea) :
    TendsCAt ∞ uf (fun _ => Function.uncurry g) (emptyMetric ∘ Prod.snd) (a, q)

namespace Wash
variable {g : Hy Pencil} (h : Wash g) {a : ℝ} {z : Phase}
  (ha : |a| < 3)
include h ha

lemma vel (hz : z.1 ∈ sea) :
    TendsCAt ∞ uf (fun _ p => velocity (g p.1) p.2)
      (velocity emptyMetric ∘ Prod.snd) (a, z) := by
  have t := (((tendsCAt_fst (p := (a, z))).prodMk tendsCAt_snd.fst).andThen
    (h.clean ha hz)).prodMk tendsCAt_snd.snd
  have c : ContDiffAt ℝ ∞ (fun p => p.1⁻¹ *ᵥ p.2) (emptyMetric z.1, z.2) :=
    (contDiffAt_fst.matrix_inv (by exact empty_law.det hz)).matrix_mulVec contDiffAt_snd
  have e := t.post c
  exact e

lemma field_lim {s : ℝ} (hz : (s, z) ∈ fleet emptyMetric) :
    TendsCAt ∞ uf (fun _ p => field (g p.1) p.2)
      (field emptyMetric ∘ Prod.snd) (a, z) := by
  have v := h.vel ha (z := z) hz.1
  have e : TendsCAt ∞ uf (fun _ p => energy (g p.1) p.2)
      (energy emptyMetric ∘ Prod.snd) (a, z) := by
    have t := (tendsCAt_snd.snd.prodMk v).post (g := fun p => p.1 ⬝ᵥ p.2 / 2)
      ((contDiffAt_fst.dotProduct contDiffAt_snd).div_const 2)
    exact t
  have f : TendsCAt ∞ uf (fun _ p => force (g p.1) p.2)
      (force emptyMetric ∘ Prod.snd) (a, z) :=
    .pi fun _ => (e.fderiv2 le_rfl).clm_apply tendsCAt_fixed
  have b := (v.apply 0).inv hz.2
  exact (b.smul v).prodMk ((b.smul f).neg.add
    ((b.mul (f.apply 0)).neg.smul tendsCAt_snd.snd))

lemma border {s : ℝ} (hz : (s, z) ∈ fleet emptyMetric) :
    ∀ᶠ p in uf ×ˢ 𝓝 (a, s, z), p.2.2 ∈ fleet (@g p.1 p.2.1) := by
  have v := (((tendsCAt_fst (p := (a, s, z))).prodMk tendsCAt_snd.snd).andThen
    (h.vel ha hz.1)).apply 0
  exact (tendsto_snd.snd_nhds.snd_nhds.fst_nhds.eventually
    (open_sea.mem_nhds hz.1)).and (v.tendsto.eventually (eventually_ne_nhds hz.2))

variable {y : V 3} {s : ℝ} (hy : y ≠ 0) (hs : |s| < 3)
include hy hs

lemma excited :
    TendsCAt ∞ uf (fun _ p => state (g p.1) p.2)
      (state emptyMetric ∘ Prod.snd) (a, s, y) ∧
    ∀ᶠ p in uf ×ˢ 𝓝 (a, s, y), Afloat (@g p.1 p.2.1) p.2.2.2 p.2.2.1 := by
  have alive := (empty_trace hy hs).1
  have path := fun t (ht : t ∈ uIcc 0 s) => empty_law.mem (empty_law.afloat alive ht)
  have w : ∀ᶠ p in uf ×ˢ 𝓝 a, (engine (@g p.1 p.2)).Good := by
    filter_upwards [tendsto_fst.eventually h.law, tendsto_snd.abs.eventually (gt_mem_nhds ha)]
      with p hm hn using (hm _ hn).good
  have result := tendsCAt_flowMap_param (a := a) (D := fun _ => fleet emptyMetric)
    (v := fun _ p => field emptyMetric p.2)
    (D' := fun i a => fleet (@g i a)) (w := fun i a p => field (@g i a) p.2)
    (k := ∞) (s := 0) (x := initial y) (t := s) alive (.of_forall fun _ => empty_law.good) w
    (by decide) (by decide)
    (fun _ ht => continuousAt_snd (empty_law.open_fleet.mem_nhds (path _ ht)))
    (fun _ ht => h.border ha (path _ ht))
    (fun _ ht => (tendsCAt_fst.prodMk tendsCAt_snd.snd).andThen
      (h.field_lim ha (path _ ht)))

  have input : ContDiffAt ℝ ∞ (fun p => (p.1, (0:ℝ), initial p.2.2, p.2.1)) (a, s, y) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk
      ((then_cd contDiffAt_snd.snd (cd_initial hy)).prodMk contDiffAt_snd.fst))
  exact ⟨input.tendsCAt.andThen result.1,
    (tendsto_fst.prodMk (input.continuousAt.tendsto.comp tendsto_snd)).eventually result.2.1⟩

lemma breeze_lim :
    TendsCAt ∞ uf (fun _ p => breeze (g p.1) p.2.1 p.2.2)
      (fun p => breeze emptyMetric p.2.1 p.2.2) (a, s, y) :=
  ((tendsCAt_fst.prodMk (h.excited ha hy hs).1).andThen
    (h.field_lim ha (empty_law.mem (empty_trace hy hs).1))).fst

omit h ha in
lemma empty_average : radius (average emptyMetric s y) = 1 := by
  have e (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      breeze emptyMetric (u*s) y = out (dir y) := by
    have small := (abs_bound (segment s hu)).trans_lt hs
    rw [breeze, (empty_trace hy small).2,
      empty_law.field_trace (empty_straight small) (rad_dir hy)]
  rw [average, intervalIntegral.integral_congr e]
  simp [radius, out, rad_dir hy]

lemma average_lim :
    TendsCAt ∞ uf (fun _ p => average (g p.1) p.2.1 p.2.2)
      (fun p => average emptyMetric p.2.1 p.2.2) (a, s, y) := by
  have z := TendsCAt.integral (n := ∞) (l := uf) (x := (a, s, y))
    (r := fun i p => breeze (@g i p.1.1) (p.2*p.1.2.1) p.1.2.2)
    (r₀ := fun p => breeze emptyMetric (p.2*p.1.2.1) p.1.2.2)
    (tendsCAt_fixed (c := 0)) (tendsCAt_fixed (c := 1))
    (fun u hu =>
      let r := ((tendsCAt_fst (p := ((a, s, y), u))).fst.prodMk
        ((tendsCAt_snd.mul tendsCAt_fst.snd.fst).prodMk tendsCAt_fst.snd.snd)).andThen
          (h.breeze_lim ha hy ((abs_bound (segment s hu)).trans_lt hs))
      r)
    (by decide)

  exact z

lemma length_lim :
    TendsCAt ∞ uf (fun _ p => length (g p.1) p.2.1 p.2.2)
      (fun p => p.2.1) (a, s, y) := by
  have e := tendsCAt_snd.fst.mul ((h.average_lim ha hy hs).post (g := radius)
    (cd_radius (by rw [empty_average hy hs]; exact zero_lt_one)))
  refine e.congr (.of_forall fun _ => rfl) ?_
  filter_upwards [continuousAt_snd.fst.abs.eventually (gt_mem_nhds hs),
    continuousAt_snd.snd.eventually (eventually_ne_nhds hy)] with p s y
  rw [empty_average y s, mul_one]

variable {a' s' : Hy ℝ} {y' : Hy (V 3)}

lemma steady (u : Near (𝓝 a) a') (t : Near (𝓝 s) s') (v : Near (𝓝 y) y') :
    Ev (Steady (g a') s' y') := by
  have st := t.prodMk v
  have near := u.prodMk st
  have alive := (tendsto_id.prodMk near.tendsto).eventually (h.excited ha hy hs).2
  have r := (((h.average_lim ha hy hs).of_le (show (↑(1:ℕ):ℕ∞ω) ≤ ∞ by decide)).nearJet near).near
  have ok := r.ev ((continuous_radius.tendsto _).eventually (lt_mem_nhds
    (by rw [empty_average hy hs]; exact zero_lt_one)))
  have l := ((h.length_lim ha hy hs).of_le (show (↑(1:ℕ):ℕ∞ω) ≤ ∞ by decide)).nearJet near
  have q := ((NearJet.const u st).prodMk (.id st)).andThen l
  have F := q.prodMk (NearJet.id st).snd
  have J := F.near_fderiv le_rfl
  have line := ((NearJet.id t).prodMk (.const v t)).andThen q

  have d := (line.fderiv_right (m := 0) le_rfl).clm_apply (.fixed (c := (1:ℝ)) t)

  have inv : (fderiv ℝ id (s, y)).IsInvertible := by
    rw [fderiv_id]
    exact ⟨.refl .., rfl⟩
  filter_upwards [alive, ok, d.near.ev (lt_mem_nhds (show 0 < _ by simp)),
    J.ev (ContinuousLinearEquiv.isOpen.mem_nhds inv),
    (l.near.sub t).tendsto.abs.eventually (gt_mem_nhds (by change |s-s| < 0.1; norm_num))]
    with i af pos dr inv cl
  exact ⟨af, pos, dr, inv, cl⟩

omit hy hs ha in
lemma ready : Ev (∀ a, |a| < 2 → Ready (g a)) := by
  refine ev_forall.mpr fun a => ev_imp.mpr fun ha => ?_
  obtain ⟨a₀, h₀, u⟩ := isCompact_Icc.exists_near (ha.mono fun h => abs_le.mp h.le)
  have hi : |a₀| < 3 := (abs_le.mpr h₀).trans_lt (by norm_num)
  have st : Ev (∀ s y, s ∈ Icc (-2) 2 → sector y → Steady (g a) s y) := by
    refine ev_forall.mpr fun s => ev_forall.mpr fun y =>
      ev_imp.mpr fun hs => ev_imp.mpr fun hy => ?_
    obtain ⟨s₀, h₀, t⟩ := isCompact_Icc.exists_near hs
    obtain ⟨y₀, _, v⟩ := (isCompact_rad_le 2).exists_near (hy.mono fun h => h.2.le)
    have p : 1/2 ≤ rad y₀ := v.closed (isClosed_le continuous_const continuous_rad)
      (hy.mono fun h => h.1.le)
    exact h.steady hi (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) p))
      ((abs_le.mpr h₀).trans_lt (by norm_num)) u t v

  filter_upwards [st, h.law, ha] with i s l hi
    using ⟨l _ (hi.trans (by norm_num)), fun {x y} => s x y⟩

omit hy hs ha in
lemma arc_lim (ha : |a| < 2) (hx : |s| < 2) (hy : sector y) :
    TendsCAt ∞ uf (fun _ p => arc (g p.1) p.2.1 p.2.2)
      (fun p => p.2.1 • out (dir p.2.2)) (a, s, y) := by
  have a3 := ha.trans (by norm_num : (2:ℝ)<3)
  have s3 := hx.trans (by norm_num : (2:ℝ)<3)
  have F := tendsCAt_fst.prodMk
    ((h.length_lim a3 hy.ne s3).prodMk tendsCAt_snd.snd)
  have inv : (fderiv ℝ id (a, s, y)).IsInvertible := by
    rw [fderiv_id]; exact ⟨.refl .., rfl⟩
  have L := F.inverse (g := fun i p => (p.1, etaTime (@g i p.1) p.2.1 p.2.2, p.2.2))
    (g₀ := id) (by decide) inv ?_ (.of_forall fun _ => rfl)
  · exact ((L.andThen (h.excited a3 hy.ne s3).1).fst.congr (.of_forall fun _ => rfl) (by
      filter_upwards [continuousAt_snd.fst.abs.eventually (gt_mem_nhds s3),
        continuousAt_snd.snd.eventually hy.near] with p hs hy
      exact congrArg Prod.fst (empty_trace hy.ne hs).2))

  filter_upwards [tendsto_fst.eventually h.ready,
    tendsto_snd.fst_nhds.abs.eventually (gt_mem_nhds ha),
    tendsto_snd.snd_nhds.fst_nhds.abs.eventually (gt_mem_nhds hx),
    tendsto_snd.snd_nhds.snd_nhds.eventually hy.near] with p r hp hs hy
  exact Prod.ext rfl (Prod.ext ((r _ hp).eta_left (abs_le.mp hs.le) hy) rfl)

end Wash
end

/-! ## Compare rays via a pencil -/

structure Fine (g : Rep) : Prop where
  cd : ContDiff ℝ ∞ g
  symm (x) (_ : x ∈ sea) : (g x).IsSymm
  center : g 0 = eta 4

variable [Request] [Design] [Scene]

def Small (b : Budget) (A : Hy ℝ) (g : Hy Rep) : Prop :=
  ∀ x : Hy (V 4), ∀ {z}, Near (𝓝 z) x → AllJetAt b A g x

abbrev grain [Moment] := M ^ (0.01 : ℝ)
abbrev wave [Moment] := M ^ (0.005 : ℝ)

/-- Small smooth perturbation with criterion for early straight rays. -/
structure Lens (g : Hy Rep) : Prop where
  fine : Ev (Fine g)
  straight : Ev (∀ s, -r0 < s → s < 3.3*r0 → Straight g s)
  small : Small RP grain (g - emptyMetric)

attribute [local price_def] r0

section
variable [EmptyAPI]

variable [Sparse] {g g' : Hy Rep}

lemma Lens.jet {k : ℕ} (l : Lens g) {x : Hy (V 4)} {z}
    (hx : Near (𝓝 z) x) : NearJet k g emptyMetric x z :=
  near_of_diff ((EmptyAPI.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.nearJet hx)
    (l.small x hx k) (by price [tiny_M])

lemma Lens.empty : Lens emptyMetric where
  fine := .of_forall ⟨EmptyAPI.smooth, fun _ => empty_law.symm,  emptyMetric_zero⟩
  straight := by
    filter_upwards [near_r0.ev (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i r s lo hi
    exact (empty_straight (abs_lt.mpr ⟨by linarith, by linarith⟩)).self_of_nhds
  small x _ _ k := by
    rw [show (fun _ => emptyMetric - emptyMetric) = (fun _ : UIdx => (0:Rep)) by simp]
    exact .zero

def pencil (g g' : Rep) (δ : ℝ) : Pencil :=
  fun a x => g x + a • δ⁻¹ • (g' x - g x)

omit [Request] [Design] [Scene] [Sparse] [EmptyAPI] in
lemma Fine.pencil_fine {g g' : Rep} (h:Fine g) (h':Fine g') (δ a : ℝ) :
    Fine (pencil g g' δ a) where
  cd := h.cd.add ((contDiff_const (c := a)).smul ((contDiff_const (c := δ⁻¹)).smul (h'.cd.sub h.cd)))
  symm _ hx := (h.symm _ hx).add ((((h'.symm _ hx).sub (h.symm _ hx)).smul _).smul _)
  center := by rw [pencil, h.center, h'.center, sub_self, smul_zero, smul_zero, add_zero]

/-- Perturbation can be enlarged by 1/δ and still converge to zero. -/
structure Stretch (g g' : Hy Rep) (δ : Hy ℝ) : Prop where
  pos : Ev (0 < δ)
  near : Near (𝓝 0) δ
  thin (x : Hy (V 4)) (z) : Near (𝓝 z) x → ∀ k : ℕ,
    NearJet k (fun p => δ⁻¹ • (g' p - g p)) (fun _ => 0) x z

variable {δ : Hy ℝ}
omit [Request] [Design] [Scene] [Sparse] [EmptyAPI] in
lemma stretch {A : Hy ℝ} {b : Budget}
    (p : Ev (0 < δ)) (near : Near (𝓝 0) δ)
    (small : Small b A (g'-g)) (tiny : δ⁻¹ * A ≺[b] 1) :
    Stretch g g' δ :=
  ⟨p, near, fun x _ hx k => near_of_jet
    ((JetAt.const (by price [p])).smul (small x hx k) (.const _)) tiny hx⟩

variable (l:Lens g) (l':Lens g') (h : Stretch g g' δ)
include l l' h

lemma wash : Wash (pencil g g' δ) := by
  have jet (p : ℝ × V 4) {x} (hx : Near (𝓝 p) x) (k : ℕ) :
      NearJet k (Function.uncurry (pencil g g' δ)) (emptyMetric ∘ Prod.snd) x p := by
    have i := NearJet.id (n := k) hx
    have t := (i.snd.andThen (l.jet hx.snd)).add
      (i.fst.smul (i.snd.andThen (h.thin _ _ hx.snd k)))
    exact t.congr (.of_forall .rfl) (.of_forall fun _ => by simp)
  refine ⟨?_, fun _ _ => TendsCAt.infty fun k => .of_nearJet (fun _ hx => jet _ hx k)⟩
  have d : Ev (∀ a q, |a| < 3 → q ∈ sea → (pencil g g' δ a q).det ≠ 0) := by

    refine ev_forall.mpr fun a => ev_forall.mpr fun q => ev_imp.mpr fun ha => ev_imp.mpr fun hq => ?_
    obtain ⟨a₀, _, u⟩ := isCompact_Icc.exists_near (ha.mono fun h => abs_le.mp h.le)
    obtain ⟨z, _, v⟩ := ((isCompact_Icc.prod (isCompact_rad_le 3)).image
      (continuous_fst.tx continuous_snd)).exists_near
        (x := q) (hq.mono fun h => ⟨(q 0, sp q), ⟨abs_le.mp h.1.le, h.2.le⟩, tx_sp _⟩)
    have hz : radius z ≤ 3 := v.closed (isClosed_le continuous_radius continuous_const)
      (hq.mono fun h => h.2.le)
    exact (jet _ (u.prodMk v) 0).near.ev ((ContDiffAt.matrix_det (k := 0) contDiffAt_id).continuousAt.eventually_ne
      (EmptyAPI.sliced (hz.trans_lt Real.pi_gt_three)).det_ne)
  filter_upwards [l.fine, l'.fine, d] with i f f' d a ha
  have r := f.pencil_fine f' δ a
  exact ⟨fun _ => r.cd.contDiffAt, fun h => r.symm _ h, fun h => d _ _ ha h, r.center⟩

omit l l' h [Request] [Design] [Scene] [Sparse] [EmptyAPI] in
lemma near_segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : Hy E} {p : E} (hx : Near (𝓝 p) x) (hy : Near (𝓝 p) y)
    (hz : Ev (z ∈ _root_.segment ℝ x y)) :
    Near (𝓝 p) z := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hx.ev (Metric.ball_mem_nhds _ hε), hy.ev (Metric.ball_mem_nhds _ hε), hz]
    with _ a b c using (convex_ball p ε).segment_subset a b c

lemma arc_pair {p : Hy (ℝ × V 3)} {x : ℝ} {y : V 3}
    (hx : |x| < 2) (hy : sector y) (hp : Near (𝓝 (x, y)) p)
    (k : ℕ) :
    JetAt RP k δ (fun z => arc g' z.1 z.2 - arc g z.1 z.2) p := by
  let f [UIdx] (q : ℝ × ℝ × V 3) := arc (pencil g g' δ q.1) q.2.1 q.2.2
  have pair : PairAt RP k δ f f (δ, p) (0, p) := by
    refine PairAt.of_segment ?_ ?_
    · intro z hz
      exact jet_of_near ((((wash l l' h).arc_lim (by norm_num) hx hy).of_le
        (WithTop.coe_le_coe.mpr le_top)).nearJet
          (near_segment (h.near.prodMk hp) ((Near.const 0).prodMk hp) hz))

    · simp [Prod.norm_def]; price [h.pos]
  have input : PairAt RP k δ (fun z => (δ, z)) (fun z => ((0:ℝ), z)) p p :=
    (PairAt.const (by price [bounded_of_near h.near]) (by price []) (by simp; price [h.pos])).prodMk
      (.refl (jet_of_near (.id hp)))
  refine (input.comp_left pair).sub_jet.congr ?_
  filter_upwards [h.pos] with _ pos
  have e : pencil g g' δ δ = g' := by
    funext x
    rw [pencil, smul_smul, mul_inv_cancel₀ pos.ne', one_smul, add_sub_cancel]
  have f0 : pencil g g' δ 0 = g := by funext x; rw [pencil, zero_smul, add_zero]
  simp only [f, e, f0]; exact .rfl

end

variable [Sparse]

/-- Controlled radius and inverse. -/
structure Band (y : Hy (V 3)) : Prop where
  pos : Ev (y ≠ 0)
  upper : rad y ≲[RP] 1
  lower : (rad y)⁻¹ ≲[RP] 1

variable {y : Hy (V 3)} {k : ℕ}

lemma Band.of_mem {c : ℝ} (h : Ev (rad y ∈ Icc r0 c)) : Band y where
  pos := h.mono fun h => rad_pos_iff.mp (r0_pos.trans_le h.1)
  upper := by price [h.mono (fun h => h.2), (.of_forall (rad_nonneg y):Ev _)]
  lower := by price [h.mono (fun h => h.1), same_r0]

namespace Band
variable (b : Band y)
include b
omit [Sparse]

lemma direction : ∃ θ, rad θ = 1 ∧ Near (𝓝 θ) (dir y) :=
  ((isCompact_rad_le 1).of_isClosed_subset (isClosed_eq continuous_rad continuous_const)
    (fun _ (h : rad _ = 1) => h.le)).exists_near (b.pos.mono (fun h => rad_dir h))

lemma size : ‖y‖ ≲[RP] 1 := by price [b.upper, (.of_forall (norm_le_rad y) : Ev _)]

lemma polar : JetAt RP k 1 (fun z => (rad z, dir z)) y := by
  obtain ⟨θ, hθ, n⟩ := b.direction
  have p := rad_pos_iff.mp (hθ.symm ▸ zero_lt_one)
  have scale : JetAt RP k 1 (fun z => (rad y)⁻¹ • z) y :=
    ((JetAt.id b.size).const_smul b.lower).mono (by price [])
  have r := scale.comp_left (jet_of_near ((contDiffAt_rad p).nearJet n)) (.const _)
  have d := scale.comp_left (jet_of_near ((contDiffAt_dir p).nearJet n)) (.const _)
  refine (((r.const_smul b.upper).mono (by price [])).prodMk d).congr ?_
  filter_upwards [b.pos] with _ hy
  refine .of_forall fun z => ?_
  have hp := rad_pos_iff.mpr hy
  simp only [rad_smul, abs_of_pos (inv_pos.mpr hp), dir_smul (inv_pos.mpr hp),
    smul_eq_mul, mul_inv_cancel_left₀ hp.ne']

end Band

variable [EmptyAPI] {g g' : Hy Rep} {δ : Hy ℝ} (l : Lens g)
include l

lemma bow_pair (l':Lens g') (h : Stretch g g' δ)
    (hy : Ev (rad y ∈ Icc r0 1.8)) :
    AllJetAt RP δ (fun z => bow g' z - bow g z) y := by
  have b := Band.of_mem hy
  obtain ⟨x, hx, n⟩ := isCompact_Icc.exists_near
    (hy.mono fun h => (show rad y ∈ Icc 0 1.8 from ⟨rad_nonneg _, h.2⟩))
  obtain ⟨θ, hθ, d⟩ := b.direction
  intro k
  exact b.polar.comp_left (arc_pair l l' h
    (by rw [abs_of_nonneg hx.1]; exact hx.2.trans_lt (by norm_num))
    (by rw [sector, hθ]; constructor <;> norm_num)
    (n.prodMk d) k) (.const _)

omit [EmptyAPI] in
lemma Lens.stretch : Stretch emptyMetric g wave :=
  Pilot.stretch (.of_forall (Real.rpow_pos_of_pos M_pos _))
    (near_zero_iff.mpr (by price [tiny_M]))
    l.small (by price [tiny_M])

lemma Lens.ready : Ev (Ready g) := by
  filter_upwards [(wash Lens.empty l l.stretch).ready, l.stretch.pos,
    l.stretch.near.ev (gt_mem_nhds (by norm_num : (0:ℝ)<2))] with i r p h
  have e := r wave ((abs_of_pos p).trans_lt h)
  rwa [show pencil emptyMetric g wave wave = g from funext fun q => by
    rw [pencil, smul_smul, mul_inv_cancel₀ p.ne', one_smul, add_sub_cancel]] at e

lemma bow_bound (hy : Ev (rad y ∈ Icc r0 1.8)) :
    AllJetAt .base (M ^ (0.001:ℝ)) (fun z => bow g z - tx (rad z) z) y := by
  intro k
  have p := bow_pair Lens.empty l l.stretch hy k
  have p' : JetAt RP k wave (fun z => bow g z - tx (rad z) z) y := by
    refine p.congr ?_
    filter_upwards [hy, Lens.empty.ready] with i hy r
    filter_upwards [continuous_rad.continuousAt.eventually (Ioo_mem_nhds (r0_pos.trans_le hy.1)
      (hy.2.trans_lt (by norm_num : (1.8:ℝ)<2)))] with z hz
    rw [r.straight_bow (rad_pos_iff.mp hz.1)
      ⟨le_trans (by norm_num) hz.1.le, hz.2.le⟩]
    intro t ht
    exact empty_straight ((abs_bound ht).trans_lt (by
      rw [abs_of_pos hz.1]; exact hz.2.trans (by norm_num)))
  exact ⟨p'.cd, by price [p'.bound, tiny_M]⟩

omit l

/-! ## Spatial inverse; navigation -/

/-- Spatial part, extended at center. -/
def forward (g : Rep) (z : V 3) := if z = 0 then 0 else sp (bow g z)

def disc : Set (V 3) := {y | rad y < 1.75}

def back (g : Rep) := Function.invFunOn (forward g) disc

def nav (g : Rep) : Nav := ⟨bow g, back g⟩

include l

lemma early :
    Ev (∀ y : V 3, 0 < rad y → rad y < 3.3*r0 → bow g y = tx (rad y) y) := by
  filter_upwards [l.ready, l.straight, near_r0.ev (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i r e h
  intro y p q
  apply r.straight_bow (rad_pos_iff.mp p) ⟨by linarith, by linarith⟩

  rw [uIcc_of_le p.le]
  intro t ht
  filter_upwards [Ioo_mem_nhds ((neg_lt_zero.mpr r0_pos).trans_le ht.1)
    (ht.2.trans_lt q)] with u hu using e _ hu.1 hu.2

lemma current {x : V 3} (small : rad x < 1.8) :
    TendsCAt ∞ uf (fun _ => forward g) id x := by
  refine .infty fun k => .of_nearJet (fun z hz => ?_)
  rcases ev_or.mp (.of_forall (lt_or_ge (rad z) r0)) with p|p
  · refine (NearJet.id hz).congr ?_ .rfl
    filter_upwards [early l, p] with i e p
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds p)] with y q
    by_cases n : y = 0
    · simp [n, forward]
    rw [forward, ite_eq_right n, e _ (rad_pos_iff.mpr n) (by linarith [r0_pos]), sp_tx]
  have m : Ev (rad z ∈ Icc r0 1.8) :=
    (p.and (hz.ev (continuous_rad.continuousAt.eventually (gt_mem_nhds small)))).mono
      (fun h => ⟨h.1, h.2.le⟩)
  have n := near_of_jet (bow_bound l m k) (by price [tiny_M]) hz
  refine (((n.post (g := sp) (by exact contDiff_sp.contDiffAt)).add (NearJet.id hz))).congr ?_ ?_

  · filter_upwards [(Band.of_mem m).pos] with i h
    filter_upwards [eventually_ne_nhds h] with y h
    rw [sp_sub, sp_tx, sub_add_cancel, forward, ite_eq_right h]
  · exact .of_forall fun y => by simp

omit l [Request] [Design] [Scene] [Sparse] [EmptyAPI] in
lemma invert {x : V 3} : (fderiv ℝ id x).IsInvertible := by
  rw [fderiv_id]; exact ⟨.refl .., rfl⟩

lemma station (hy : Ev (y ∈ disc)) :
    ∃ x, Near (𝓝 x) y ∧ TendsCAt ∞ uf (fun _ => forward g) id x := by
  obtain ⟨x, hx, n⟩ := (isCompact_rad_le _).exists_near (hy.mono fun h =>
    (show rad y < 1.75 from h).le)
  exact ⟨_, n, current l ((show rad x ≤ _ from hx).trans_lt (by norm_num))⟩

lemma inj : Ev (disc.InjOn (forward g)) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_forall.mpr fun v => ev_imp.mpr fun hv =>
    ev_imp.mpr fun e => ?_
  obtain ⟨x, a, h⟩ := station l hu
  obtain ⟨y, b, k⟩ := station l hv
  have eq : x=y := tendsto_nhds_unique_of_eventuallyEq
    (h.tendsto_apply a.tendsto) (k.tendsto_apply b.tendsto) e
  subst y
  obtain ⟨s, hs, hs'⟩ := h.eventually_injOn (by decide) invert
  filter_upwards [a.ev hs, b.ev hs, hs', e] with _ i j h e using h i j e

lemma regular : Ev (∀ z ∈ disc, (fderiv ℝ (forward g) z).IsInvertible) := by
  refine ev_forall.mpr fun _ => ev_imp.mpr fun hy => ?_

  obtain ⟨_, a, h⟩ := station l hy
  exact (tendsto_id.prodMk a.tendsto).eventually
    (h.eventually_invertible (by decide) invert)

lemma reaches : Ev (∀ z, rad z < 1.7 → z ∈ (forward g) '' disc) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun p => ?_
  obtain ⟨x, hx, n⟩ := (isCompact_rad_le _).exists_near (p.mono fun h => h.le)
  have small : rad x < 1.75 := (show rad x ≤ _ from hx).trans_lt (by norm_num)
  have h := current l (small.trans (by norm_num))
  have q : ∀ᶠ p in uf ×ˢ 𝓝 (id x), p.2 ∈ (forward (@g p.1)) '' disc := by
    rw [← h.map_eq (by decide) invert, eventually_map]
    filter_upwards [tendsto_snd.eventually
      ((continuous_rad.tendsto x).eventually (gt_mem_nhds small))] with p hp
    exact ⟨_, hp, rfl⟩
  exact (tendsto_id.prodMk n.tendsto).eventually q

omit l

section
omit [Request] [Design] [Scene] [Sparse] [EmptyAPI]
variable {G : Rep} {x : V 3}
  (r : Ready G)

include r
lemma radius_forward (hx : x ∈ disc) : rad (forward G x) = rad x := by
  by_cases p : x = 0
  · simp [p, forward]
  rw [forward, ite_eq_right p]
  exact r.radius_bow p (by rw [abs_of_nonneg (rad_nonneg _)];
                            exact (show rad x < 1.75 from hx).trans (by norm_num))

lemma cd (hx : x ∈ disc) (ne : x ≠ 0) : ContDiffAt ℝ ∞ (bow G) x :=
  r.cd_bow ne (by
    rw [abs_of_nonneg (rad_nonneg _)]
    exact (show rad x < 1.75 from hx).trans (by norm_num))

variable (hi : disc.InjOn (forward G))
  (reg : ∀ z ∈ disc, (fderiv ℝ (forward G) z).IsInvertible)
include hi reg

lemma target (hx : x ∈ forward G '' disc) (p : 0 < rad x) :
    ContDiffAt ℝ ∞ (back G) x ∧ rad (back G x) = rad x ∧
      sp (bow G (back G x)) = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [back, hi.leftInvOn_invFunOn hz]
  have e := radius_forward r hz
  have n := rad_pos_iff.mp (p.trans_eq e)
  refine ⟨?_, e.symm, (ite_eq_right n).symm⟩
  have c : ContDiffAt ℝ ∞ (forward G) z :=
    (then_cd (cd r hz n) contDiff_sp.contDiffAt).congr_of_eventuallyEq
      ((eventually_ne_nhds n).mono fun _ h => ite_eq_right h)
  have left : ∀ᶠ x in 𝓝 z, back G (forward G x) = x :=
    ((continuous_rad.tendsto z).eventually (gt_mem_nhds hz)).mono fun _ h =>
      hi.leftInvOn_invFunOn h
  exact ((c.tendsCAt (l := pure ())).inverse (g := fun _ => back G)
    (by decide) (reg _ hz) (tendsto_snd.eventually left) left).contDiffAt

end

include l

lemma Lens.tame : Tame (nav g) := by
  have small : π / 2 < 1.7 := by linarith [Real.pi_lt_d2]
  constructor
  · filter_upwards [l.ready, inj l, regular l, reaches l, early l] with i r hi reg cover early
    have inside {x : V 3} (h : x ∈ box) : ∀ᶠ y in 𝓝 x, rad y ∈ Ioo 0 1.7 :=
      (continuous_rad.tendsto x) (Ioo_mem_nhds
        ((mul_pos (by norm_num) r0_pos).trans_le h.1) (h.2.trans_lt small))
    refine ⟨fun x h => ?_, fun x h => ?_, fun x h s => ?_⟩
    · filter_upwards [inside h] with z hz
      have n := rad_pos_iff.mp hz.1
      have d : z ∈ disc := hz.2.trans (by norm_num)
      have e : forward g z = sp ((nav g).shoot z) := ite_eq_right n
      rw [radius, ←e]
      exact ⟨cd r d n, radius_forward r d, hi.leftInvOn_invFunOn d⟩
    · filter_upwards [inside h] with z hz
        using target r hi reg (cover _ hz.2) hz.1
    · filter_upwards [inside h, (continuous_rad.tendsto x).eventually
        (gt_mem_nhds (show rad x < 3.3*r0 by linarith [r0_pos]))] with z hz t
      exact early z hz.1 t
  · intro y hy
    exact bow_bound l (hy.mono fun h =>
      ⟨(show r0 ≤ 1.96*r0 by linarith [r0_pos]).trans h.1,
       h.2.trans (le_trans small.le (by norm_num))⟩)

lemma Lens.related (l' : Lens g') (h : Small MP m (g-g')) :
    Related (nav g) (nav g') := by
  intro y hy r pos lo k
  obtain ⟨s, p, q⟩ := exists_between lo
  have e : Stretch g' g (m ^ s) :=
    Pilot.stretch (.of_forall (Real.rpow_pos_of_pos m_pos _))
      (near_zero_iff.mpr (by price [tiny_m, pos, p, q])) h (by price [tiny_m, pos, p, q])
  have t := bow_pair l' l e (y := y) ((hy.and
    (near_r0.ev (gt_mem_nhds (show 0 < π/2 by positivity)))).mono fun h => by
      rw [h.1]; exact ⟨h.2.le, by linarith [Real.pi_lt_d2]⟩) k
  change JetAt _ _ _ (fun z => bow g z - bow g' z) y
  exact ⟨t.cd, by price [t.bound, le_M, tiny_m, pos, p, q]⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pilot
