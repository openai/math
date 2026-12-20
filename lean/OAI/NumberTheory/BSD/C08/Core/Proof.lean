module

public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Core.GermAPI
import OAI.NumberTheory.BSD.C08.Core.Measure
import OAI.NumberTheory.BSD.C08.Core.GermTensor
import OAI.NumberTheory.BSD.C08.Core.UPTensorCheap
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.C09.Relax.Construct
import OAI.NumberTheory.BSD.C07.Cross.EvalLoss
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C03.Trim.Visible
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

public theorem upRelaxPf : UPRelax where
  spec B := B.upLim.relax_spec (B.closed_D.tails_const _)

open MeasureTheory in
public theorem germPf : GermAPI where
  budget {A} _ {pr} V B b X Y n hx hy := by
    let t (p : pr) := b * primeMass p
    have h (p) (e) : V.lossObs B b X Y ⟨n,p,e⟩ =
        (V.place p).evalLoss e (t p) B.id (X n) (Y n) / primeMass p := by
      simp only [PlaceEnv.lossObs, PlaceEnv.Sample.gap, PlaceEnv.Sample.delta,
        PlaceEnv.Sample.red, AC.Place.evalLoss_id, sub_div, t]
      rw [show max (b * primeMass p) 0 = max b 0 * primeMass p by
        rw [max_mul_of_nonneg _ _ (primeMass_pos _).le, zero_mul]]
      rw [mul_right_comm _ (primeMass p), mul_div_cancel_right₀ _ (primeMass_pos _).ne']
    have hs : V.share (V.lossObs B b X Y) n = fun p =>
        ∫ e, (V.place p).evalLoss e (t p) B.id (X n) (Y n) ∂(V.place p).prob := by
      ext p
      simp only [PlaceEnv.share, h, integral_div]
      rw [mul_div_cancel₀ _ (primeMass_pos _).ne']
    refine ⟨⟨fun p => ?_, hs.symm ▸ V.summable_evalLoss t B.id hx hy⟩, ?_⟩
    · simp_rw [h]
      exact ((V.place p).integrable_evalLoss ..).div_const _
    · simp only [PlaceEnv.total, hs]
      refine (V.tsum_evalLoss_le t B.id hx hy).trans_eq ?_
      rw [B.id_fiber, ShaFiniteness.Stage.Obj.Hom.id_map, ShaFiniteness.Stage.Obj.Hom.id_comap,
        sup_comm (Y n) (X n)]
      abel

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G}
  {B D : A.Bundle}

namespace Rot.CoreFamily
variable {f f' : Z G → B.Cut}

private def bottom (B : A.Bundle) (f : Z G → B.Cut) (u : Z G) : B.UP :=
  B.up fun n => f (u * τ n)

private def err (B : A.Bundle) (f : Z G → B.Cut)
    (g : R.Germ) (z : Z G) (b : ℝ) :=
  dist (g.red b (B.fix (f z))) (g.red b (bottom B f (z * g.θ⁻¹)))

private theorem small_err (h : R.CoreFamily B f) :
    ∀ ε > 0, ∃ d > 0, ∀ (g : R.Germ) (z : Z G), ∀ b > 0, b ≤ d * z.freq →
      err B f g z b ≤ b * ε :=
  matches_iff.mp h.aligns

section
variable [R.EqDist]

private theorem selected (h : R.CoreFamily B f) (z u : Z G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : R.Germ) (b : ℝ), 0 < b ∧
      dist (g.red b (B.fix (f z))) (g.red b (bottom B f u)) ≤ b * ε := by
  obtain ⟨g, hg⟩ := R.exists_germ (u⁻¹ * z)
  obtain ⟨d, hd, herr⟩ := h.small_err _ hε
  refine ⟨g, d * z.freq, mul_pos hd z.freq_pos, ?_⟩
  simpa only [err, hg, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    using herr g z _ (mul_pos hd z.freq_pos) le_rfl

private theorem len_selected (h : R.CoreFamily B f) (z u) :
    len (f z) = len (bottom B f u) := by
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g, b, hb, h'⟩ := h.selected z u hε
  rw [dist_eq_d1] at h'
  have hab := (abs_sub_le_d1 ..).trans h'
  rw [Germ.len_red, Germ.len_red, B.len_fix, max_eq_left hb.le, ← mul_sub,
    abs_mul, abs_of_pos hb] at hab
  rw [zero_add]
  exact le_of_mul_le_mul_left hab hb

variable [GermAPI]

private theorem gap_le_selected (h : R.CoreFamily B f) {Y} (hy : B.Visible Y) (z u) :
    gap Y (f z) ≤ gap (B.fix Y) (bottom B f u) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g, b, hb, h'⟩ := h.selected z u hε
  rw [dist_comm, dist_eq_d1] at h'
  have hgap := (gap_triangle ..).trans
    (add_le_add (g.gap_red_le b (B.fix Y) _) ((gap_le_d1 ..).trans h'))
  rw [(g.exact_visible b hy (h.visible z)).gap_red, B.gap_fix,
    max_eq_left hb.le, ← mul_add] at hgap
  exact le_of_mul_le_mul_left hgap hb

private theorem tends_gap (h : R.CoreFamily B f) {Y} (hy : B.Visible Y) (u) :
    Tendsto (fun n => gap Y (f (u * τ n))) Rot.up (𝓝 (⨆ z, gap Y (f z))) := by
  have ht : Tendsto (fun n => gap Y (f (u * τ n))) Rot.up
      (𝓝 (gap (B.fix Y) (bottom B f u))) :=
    B.up_gap (fun _ => Y) _
  have hb : BddAbove (Set.range fun z => gap Y (f z)) :=
    ⟨_, Set.forall_mem_range.mpr fun z => h.gap_le_selected hy z u⟩
  rwa [le_antisymm (ciSup_le (fun z => h.gap_le_selected hy z u))
    (le_of_tendsto ht (.of_forall fun n => le_ciSup hb _))]

end

private theorem approx (h : ∀ ε > 0, ∃ f', R.CoreFamily B f' ∧ ∀ z, dist (f z) (f' z) ≤ ε) :
    R.CoreFamily B f where
  neutral := (h 1 one_pos).choose_spec.1.neutral
  visible z := by
    refine (B.closed_visible.closure_subset) (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    obtain ⟨f', hf, hd⟩ := h _ (half_pos hε)
    exact ⟨_, hf.visible z, (hd z).trans_lt (half_lt_self hε)⟩
  continuous := by
    refine continuous_of_uniform_approx_of_continuous (fun u hu => ?_)
    obtain ⟨ε, hε, he⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨f', hf, hd⟩ := h _ (half_pos hε)
    exact ⟨_, hf.continuous, fun z => he ((hd z).trans_lt (half_lt_self hε))⟩
  cheap u := by
    refine AC.Bundle.Cheap.of_approx fun ε hε => ?_
    obtain ⟨f', hf, hd⟩ := h ε hε
    exact ⟨_, hf.cheap u, .of_forall fun _ => hd _⟩
  aligns := by
    refine matches_iff.mpr fun ε hε => ?_
    have hε' : 0 < ε/3 := by positivity
    obtain ⟨f', hf, hd⟩ := h _ hε'
    obtain ⟨d, hd₀, herr⟩ := hf.small_err _ hε'
    refine ⟨d, hd₀, fun g z b hb h' => ?_⟩
    have close (x y : B.UP) (hxy : dist x y ≤ ε/3) :
        dist (g.red b x) (g.red b y) ≤ b * (ε/3) := by
      apply (g.dist_red_le ..).trans
      rw [max_eq_left hb.le]
      exact mul_le_mul_of_nonneg_left hxy hb.le
    rw [show b * ε = b * (ε/3) + b * (ε/3) + b * (ε/3) by ring]
    refine (dist_triangle4 ..).trans (add_le_add (add_le_add (close _ _ ?_)
      (herr g z b hb h')) (close _ _ ?_))
    · rw [B.isometry_fix.dist_eq]; exact hd _
    · rw [dist_comm]
      exact le_of_tendsto (B.up_dist ..) (.of_forall fun _ => hd _)

private theorem aligns₂ {m : Z G → B.Cut}
    (hf : R.CoreFamily B f) (hf' : R.CoreFamily B f')
    (h : ∀ (g : R.Germ) z b, err B m g z b ≤ err B f g z b + err B f' g z b) :
    R.Matches B m := by
  refine matches_iff.mpr fun ε hε => ?_
  obtain ⟨d, hd, hd1⟩ := hf.small_err _ (half_pos hε)
  obtain ⟨e, he, he1⟩ := hf'.small_err _ (half_pos hε)
  refine ⟨min d e, lt_min hd he, fun g z b hb hb' => (h ..).trans ?_⟩
  have le (x) (hx : min d e ≤ x) : b ≤ x * z.freq :=
    hb'.trans (mul_le_mul_of_nonneg_right hx z.freq_pos.le)
  exact (add_le_add (hd1 g z b hb (le d (min_le_left ..)))
    (he1 g z b hb (le e (min_le_right ..)))).trans_eq (by ring)

section

variable [UPRelax]

private theorem cheap_bottom (h : R.CoreFamily B f) (u) : (bottom B f u).Cheap :=
  (B.cheap_up h.neutral).mpr (h.cheap u)

private theorem clear {X : B.Cut} : R.CoreFamily B (fun _ => X) ↔ B.Clear X := by
  constructor
  · intro h
    refine ⟨h.neutral, ?_⟩
    rw [← B.deg_fix]
    exact h.cheap_bottom 1
  · intro h
    refine ⟨h.neutral, fun _ => h.good.visible, continuous_const, fun _ => ?_, ?_⟩
    · apply (B.cheap_up h.neutral).mp
      change (B.fix X).deg = 0
      rw [B.deg_fix, h.deg_zero]
    · refine matches_iff.mpr fun ε hε => ⟨1, one_pos, fun g z b hb _ => ?_⟩
      change dist _ (g.red b (B.fix X)) ≤ _
      rw [dist_self]
      exact (mul_pos hb hε).le

variable [GermAPI]

private theorem inf' (h : R.CoreFamily B f) (h' : R.CoreFamily B f') :
    R.CoreFamily B (fun z => f z ⊓ f' z) where
  neutral := h.neutral
  visible z := (h.visible z).inf (h'.visible z)
  continuous := h.continuous.inf h'.continuous
  cheap u := by
    rw [← B.cheap_up h.neutral, B.up_inf]
    exact (h.cheap_bottom u).inf (h'.cheap_bottom u) h.neutral
  aligns := by
    refine aligns₂ h h' fun g z b => ?_
    have he := g.exact_cheap b h.neutral
      (h.cheap_bottom (z * g.θ⁻¹)) (h'.cheap_bottom (z * g.θ⁻¹))
    unfold bottom at he
    unfold err bottom
    rw [B.fix_inf, B.up_inf, (g.exact_visible b (h.visible z) (h'.visible z)).red_inf,
      he.red_inf]
    exact dist_inf_le ..

private theorem sup' (h : R.CoreFamily B f) (h' : R.CoreFamily B f') :
    R.CoreFamily B (fun z => f z ⊔ f' z) where
  neutral := h.neutral
  visible z := (h.visible z).sup (h'.visible z)
  continuous := h.continuous.sup h'.continuous
  cheap u := by
    rw [← B.cheap_up h.neutral, B.up_sup]
    exact (h.cheap_bottom u).sup (h'.cheap_bottom u) h.neutral
  aligns := by
    refine aligns₂ h h' fun g z b => ?_
    have he := g.exact_cheap b h.neutral
      (h.cheap_bottom (z * g.θ⁻¹)) (h'.cheap_bottom (z * g.θ⁻¹))
    unfold bottom at he
    unfold err bottom
    rw [B.fix_sup, B.up_sup, (g.exact_visible b (h.visible z) (h'.visible z)).red_sup,
      he.red_sup]
    exact dist_sup_le ..

end

open ShaFiniteness Stage Obj

/-! PP closure -/

private theorem map_large (a : B ⟶ᵦ D) (h : R.CoreFamily B f) (hD : D.Neutral)
    (hk : ∀ z, a.fiber.ker ≤ f z) :
    R.CoreFamily D (fun z => a.fiber.map (f z)) where
  neutral := hD
  visible z := (h.visible z).map a
  continuous := a.fiber.continuous_map.comp h.continuous
  cheap u := by
    refine (h.cheap u).map _ zero_le_one (fun _ _ => ?_) (fun x hx => ⟨hx.map a, ?_⟩)
    · rw [one_mul]
      exact a.fiber.dist_map_le ..
    · rw [one_mul]
      exact (a.price_le x hx).trans (add_le_of_nonpos_left (h.neutral.price_nonpos _))
  aligns := by
    intro ε hε
    obtain ⟨d, hd, hm⟩ := h.aligns ε hε
    have ha := a.isStrict_semistable h.neutral hD
    refine ⟨d, hd, fun g z b hb hb' => (hm g z b hb hb').mono fun s hs => le_trans ?_ hs⟩
    unfold PlaceEnv.Sample.d1 PlaceEnv.Sample.red
    rw [AC.Place.spec_map_of_ker_le _ _ a ha (hk _), AC.Place.spec_map_of_ker_le _ _ a ha (hk _)]
    exact div_le_div_of_nonneg_right (s.e.slice.d1_map_le (s.ok_R B b) ..) s.delta_pos.le

private theorem comap_small {f : Z G → D.Cut}
    (a : B ⟶ᵦ D) (h : R.CoreFamily D f) (hB : B.Neutral)
    (hr : ∀ z, f z ≤ a.fiber.range) :
    R.CoreFamily B (fun z => a.fiber.comap (f z)) where
  neutral := hB
  visible z := (h.visible z).comap a
  continuous := a.fiber.continuous_comap.comp h.continuous
  cheap u := by
    refine (h.cheap u).map _ zero_le_one (fun _ _ => ?_) (fun x hx => ⟨hx.comap a, ?_⟩)
    · rw [one_mul]
      exact a.fiber.dist_comap_le ..
    · rw [one_mul, a.price_comap_of_strict (a.isStrict_semistable hB h.neutral) hx,
        (a.clear_ker hB h.neutral).price_zero, zero_add]
      have hle := D.D.supermod a.good_range hx
      rw [AC.Bundle.d_D, (a.clear_range hB h.neutral).price_zero, zero_add] at hle
      exact hle.trans (add_le_of_nonpos_right (h.neutral.price_nonpos _))
  aligns := by
    intro ε hε
    obtain ⟨d, hd, hm⟩ := h.aligns ε hε
    have ha := a.isStrict_semistable hB h.neutral
    refine ⟨d, hd, fun g z b hb hb' => (hm g z b hb hb').mono fun s hs => le_trans ?_ hs⟩
    unfold PlaceEnv.Sample.d1 PlaceEnv.Sample.red
    rw [AC.Place.spec_comap_of_le_range _ _ a ha (hr _),
      AC.Place.spec_comap_of_le_range _ _ a ha (hr _)]
    exact div_le_div_of_nonneg_right
      (s.e.slice.d1_comap_le (s.ok_R B b) (s.ok_R D b) ..) s.delta_pos.le

variable [GermAPI] [UPRelax]

private theorem map' (a : B ⟶ᵦ D) (h : R.CoreFamily B f) (hD : D.Neutral) :
    R.CoreFamily D (fun z => a.fiber.map (f z)) := by
  have hk := (clear (R := R)).mpr (a.clear_ker h.neutral hD)
  simpa only [← Hom.comap_map, a.fiber.gc.l_u_l_eq_l] using
    map_large a (hk.sup' h) hD (fun _ => le_sup_left)

private theorem comap' {f : Z G → D.Cut}
    (a : B ⟶ᵦ D) (h : R.CoreFamily D f) (hB : B.Neutral) :
    R.CoreFamily B (fun z => a.fiber.comap (f z)) := by
  have hr := (clear (R := R)).mpr (a.clear_range hB h.neutral)
  simpa only [← Hom.map_comap, a.fiber.gc.u_l_u_eq_u] using
    comap_small a (hr.inf' h) hB (fun _ => inf_le_left)

omit [GermAPI] [UPRelax] in
private theorem bill {r s b ε : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hb : 0 < b) (he : 0 < ε) :
    s * (b * (ε / (r + s + 1))) + r * (b * (ε / (r + s + 1))) ≤ b * ε := by
  rw [add_comm, ← add_mul, mul_left_comm _ b]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ ε]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le

omit [GermAPI] in
private theorem tens' [AC.BarePlace.EvalGap] [A.Conv] {k : Z G → D.Cut}
    (hf : R.CoreFamily B f) (hk : R.CoreFamily D k) :
    R.CoreFamily (B ⊗ᵦ D) (fun z => f z ⊗ₛ k z) where
  neutral := hf.neutral.tens hk.neutral
  visible z := (hf.visible z).tens (hk.visible z)
  continuous := (B.fiber.rect D.fiber).continuous_box_comp hf.continuous hk.continuous
  cheap u := by
    rw [← AC.Bundle.cheap_up _ (hf.neutral.tens hk.neutral), B.up_tens]
    exact (hf.cheap_bottom u).box (hk.cheap_bottom u) hf.neutral hk.neutral
  aligns := by
    refine matches_iff.mpr fun ε hε => ?_
    have hB := B.rank_nonneg
    have hD := D.rank_nonneg
    have he : 0 < ε / (B.rank + D.rank + 1) := by positivity
    obtain ⟨d, hd, hd'⟩ := hf.small_err _ he
    obtain ⟨e, hep, he'⟩ := hk.small_err _ he
    refine ⟨min d e, lt_min hd hep, fun g z b hb hb' => ?_⟩
    rw [B.fix_tens, B.up_tens, g.red_box, g.red_box]
    apply (dist_inf_le ..).trans
    rw [g.dist_cyl, g.dist_cyl']
    have le (x) (hx : min d e ≤ x) : b ≤ x * z.freq :=
      hb'.trans (mul_le_mul_of_nonneg_right hx z.freq_pos.le)
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (hd' g z b hb (le d (min_le_left ..))) hD)
      (mul_le_mul_of_nonneg_left (he' g z b hb (le e (min_le_right ..))) hB)).trans
      (bill hB hD hb hε)

end Rot.CoreFamily

open Rot.CoreFamily in
public theorem corePf [GermAPI] [UPRelax] [AC.BarePlace.EvalGap] : CoreAPI where
  laws _ := {
    len := fun h z => (h.len_selected z 1).trans (h.len_selected 1 1).symm
    inf := inf'
    sup := sup'
    map := map'
    comap := comap'
    tens := tens'
    good_tens := fun hx hy => hx.tens hy
    clear := clear
    of_approx := approx
    tends_gap := fun h hy => h.tends_gap hy
  }

end OAI.NumberTheory.BSD
