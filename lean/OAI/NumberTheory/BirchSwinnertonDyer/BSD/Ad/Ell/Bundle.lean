module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Disk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Smooth

/-!
# Gauge regularization for bit blocks

For the theta gate trial. `Layer.trial` uses this regularization to meet the
local Lipschitz hypothesis of cusp surgery.

A continuous-at-one action on a stable locus (`Bundle`) can be
regularized for gauge locality. Smooth the two input points p, o
slightly by CAT smoothing to ensure locally Lipschitz orbits. Use as
domain the W stable hull of those points and a compact packet of moves.
This supplies uniform gauge Lipschitz control locally on patches; and
a compact packet suffices to attain o (smoothed) across the whole
specified core by period reduction. Lemma `Bundle.ready` checks
all surgery inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Filter Filter Topology
open RS RS.Modular CAT
open scoped UpperHalfPlane Matrix.Norms.Elementwise

abbrev Blocks (ι : Type) := ι → MatU (Fin 2)

/-- Bundle of bit shifts and gauge family compatible with W disks
on a stable locus. -/
structure Bundle (ι : Type) [Fintype ι]
    (Y : Type*) [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y] where
  act : Blocks ι → Y → Y
  one (x) : act 1 x = x
  mul (g h x) : act (g*h) x = act g (act h x)
  iso (g) : Isometry (act g)
  preserves (g) : W.Preserves (act g)
  locus : Set Y
  stable : W.Stable locus
  maps (g) : MapsTo (act g) locus locus
  cont (x) : x ∈ locus → ContinuousAt (fun g => act g x) 1
  M : ℍ → Blocks ι
  lip : LocallyLipschitz M
  period : FinPeriod group (fun z => act (M z))
  sends (f : ℍ → Y) (hf : ∀ z, f z ∈ locus) (z) :
    W.At f z → W.At (fun w => act (M w) (f w)) z

namespace Bundle

variable {ι : Type} [Fintype ι]

private abbrev Alg (ι : Type) := ι → Matrix (Fin 2) (Fin 2) ℂ

omit [Fintype ι] in
private def entries (g : Blocks ι) : Alg ι := fun i => (g i).mat

omit [Fintype ι] in
private lemma entries_one : entries (1 : Blocks ι) = 1 := funext fun _ => MatU.mat_one

omit [Fintype ι] in
private lemma entries_mul (g h : Blocks ι) : entries (g*h) = entries g * entries h :=
  funext fun _ => MatU.mat_mul _ _

private lemma entries_iso : Isometry (entries (ι := ι)) := by
  refine Isometry.of_dist_eq fun g h => ?_
  rw [dist_pi_def, dist_pi_def g h]
  simp only [entries, MatU.isometry_mat.nndist_eq]

private lemma mul_bound (a b : Alg ι) : ‖a*b‖ ≤ 2*‖a‖*‖b‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Matrix.norm_le_iff (by positivity)]
  intro x y
  rw [Pi.mul_apply, Matrix.mul_apply]
  convert norm_sum_le_of_le Finset.univ (n := fun _ => ‖a‖ * ‖b‖)
    (f := fun j => a i x j * b i j y) ?_ using 1
  · simp [mul_assoc]
  intro j _
  rw [norm_mul]
  exact mul_le_mul ((Matrix.norm_entry_le_entrywise_sup_norm _).trans (norm_le_pi_norm a i))
    ((Matrix.norm_entry_le_entrywise_sup_norm _).trans (norm_le_pi_norm b i))
    (norm_nonneg _) (norm_nonneg _)

private lemma entries_dist (g h : Blocks ι) : ‖entries g - entries h‖ = dist g h :=
  (dist_eq_norm _ _).symm.trans (entries_iso.dist_eq _ _)

private lemma dist_right (g h k : Blocks ι) :
    dist (g*k) (h*k) ≤ 2*‖entries k‖*dist g h := by
  rw [← entries_dist, ← entries_dist g h, entries_mul, entries_mul, ← sub_mul, mul_right_comm]
  exact mul_bound _ _

variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable (B : Bundle ι Y)

lemma rotate (g h : Blocks ι) (x y : Y) :
    dist (B.act g x) (B.act h y) = dist (B.act (h⁻¹*g) x) y := by
  rw [← (B.iso h⁻¹).dist_eq (B.act g x), ← B.mul, ← B.mul, inv_mul_cancel, B.one]

/-- Approximate by a point with locally Lipschitz orbit, staying in the gauge locus. -/
lemma smooth {x : Y} (hx : x ∈ B.locus) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ B.locus, dist y x ≤ ε ∧ LocallyLipschitz (fun g => B.act g y) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((B.cont x hx) (Metric.closedBall_mem_nhds _ hε))
  have hsmall (g : Blocks ι) (hg : ‖entries g - 1‖ ≤ δ) : dist (B.act g x) x ≤ ε := by
    rw [← entries_one, entries_dist] at hg
    simpa [B.one] using hd (show g ∈ Metric.closedBall 1 δ from hg)
  obtain ⟨y,hy,hyx,r,hr,K,hK,h⟩ :=
    (AffineControl.matrices entries entries_one entries_mul).smooth B.rotate hδ hsmall
  refine ⟨y, mixHull_min B.stable.closed B.stable.mix ?_ hy, hyx, ?_⟩
  · rintro _ ⟨g,-,rfl⟩; exact B.maps _ hx
  intro g₀
  obtain ⟨D,hD⟩ := exists_gt ‖entries g₀⁻¹‖
  have hD0 := (norm_nonneg _).trans_lt hD
  refine ⟨NNReal.mk (K*(2*D)) (by positivity),
    Metric.ball g₀ (r/(2*D)/2) ∩ {g | ‖entries g⁻¹‖ < D},
    inter_mem (Metric.ball_mem_nhds _ (by positivity))
      ((entries_iso.continuous.comp continuous_inv).norm.continuousAt (x := g₀) |>.eventually
        (gt_mem_nhds hD)),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro g ⟨hg,-⟩ a ⟨ha,haD⟩
  have hga : ‖entries (a⁻¹*g) - 1‖ ≤ 2*D*dist g a := by
    rw [← entries_one, ← inv_mul_cancel a, entries_mul, entries_mul, ← mul_sub,
      ← entries_dist]
    exact (mul_bound ..).trans (by gcongr; exact le_of_lt haD)
  rw [B.rotate, dist_comm]
  refine (h _ (hga.trans ((le_div_iff₀' (by positivity)).mp ?_))).trans ?_
  · rw [Metric.mem_ball] at hg ha
    linarith [dist_triangle_right g a g₀]
  · rw [NNReal.coe_mk,mul_assoc]
    exact mul_le_mul_of_nonneg_left hga hK

private lemma stable_displacement (g h : Blocks ι) (r : ℝ) :
    W.Stable {x | dist (B.act g x) (B.act h x) ≤ r} := by
  refine ⟨isClosed_le ((B.iso g).continuous.dist (B.iso h).continuous) continuous_const,
    ⟨?_⟩, ?_⟩
  · intro t ht x y hx hy
    rw [_root_.Set.mem_ofPred] at *
    rw [(B.iso g).catMix, (B.iso h).catMix]
    apply (dist_mix_mix_le ht ..).trans
    calc
      _ ≤ (1-t)*r + t*r := by
        gcongr
        · exact sub_nonneg.mpr ht.2
        · exact ht.1
      _ = r := by ring
  · intro b hb hm
    rw [_root_.Set.mem_ofPred, (B.preserves g).map_center hb, (B.preserves h).map_center hb]
    exact W.center_dist_le ((B.iso g).continuous.comp_continuousOn hb)
      ((B.iso h).continuous.comp_continuousOn hb) (fun _ hz => hm hz)

open scoped Pointwise in
private lemma lip_orbits {x : Y} (hx : LocallyLipschitz (fun g => B.act g x))
    {K : Set (Blocks ι)} (hK : IsCompact K)
    {u : Set ℍ} (hu : IsCompact u) :
    ∃ L, ∀ k ∈ K, LipschitzOnWith L (fun z => B.act (B.M z) (B.act k x)) u := by
  obtain ⟨L,hL⟩ := hx.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((hu.image B.lip.continuous).mul hK)
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn entries_iso.continuous.continuousOn
  obtain ⟨P,hP⟩ := B.lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hu
  refine ⟨NNReal.mk (L*(2*|D| * P)) (by positivity), fun k hk =>
    LipschitzOnWith.of_dist_le_mul (fun z hz w hw => ?_)⟩
  rw [← B.mul, ← B.mul, NNReal.coe_mk, mul_assoc, mul_assoc (2*|D|)]
  refine (hL.dist_le_mul _ (mul_mem_mul (mem_image_of_mem _ hz) hk)
    _ (mul_mem_mul (mem_image_of_mem _ hw) hk)).trans ?_
  gcongr
  apply (dist_right ..).trans
  gcongr
  · exact (hD k hk).trans (le_abs_self D)
  · exact hP.dist_le_mul _ hz _ hw

/-- Gauging on a stable subspace generated by good orbits. -/
private lemma gauge {p o : Y} (hp : p ∈ B.locus) (ho : o ∈ B.locus)
    (hp' : LocallyLipschitz (fun g => B.act g p))
    (ho' : LocallyLipschitz (fun g => B.act g o))
    {K : Set (Blocks ι)} (hK : IsCompact K) (hK1 : 1 ∈ K) :
    ∃ (S : Set Y) (_ : W.Stable S) (_ : CAT0 S) (_ : CompleteSpace S),
      p ∈ S ∧ o ∈ S ∧ (∀ k ∈ K, B.act k o ∈ S) ∧
      ∀ τ, ∃ u ∈ 𝓝 τ, W.GaugeOn (X := S) (fun z => B.act (B.M z) ∘ (Subtype.val : S → Y)) u := by
  let base := insert p ((fun k => B.act k o) '' K)
  let S := ⋂ (s : Set Y), ⋂ (_ : W.Stable s), ⋂ (_ : base ⊆ s), s
  have sub {s : Set Y} (hs : W.Stable s) (hb : base ⊆ s) : S ⊆ s :=
    iInter_subset_of_subset s (iInter_subset_of_subset hs (iInter_subset _ hb))
  have sb : base ⊆ S := subset_iInter fun _ => subset_iInter fun _ => subset_iInter fun h => h
  have sl : S ⊆ B.locus := sub B.stable (by
    rintro _ (rfl | ⟨k,-,rfl⟩)
    · exact hp
    · exact B.maps k ho)
  have hS : W.Stable S := .iInter fun _ => .iInter fun h => .iInter fun _ => h
  have := hS.mix
  have := hS.closed.completeSpace_coe
  refine ⟨S, hS, inferInstance, inferInstance, sb (.inl rfl),
    sb (.inr ⟨1,hK1,B.one o⟩), fun k hk => sb (.inr ⟨k,hk,rfl⟩), fun τ => ?_⟩
  obtain ⟨u,hu,huτ⟩ := exists_compact_mem_nhds τ
  refine ⟨u, huτ, fun z _ => (B.iso _).comp isometry_subtype_coe,
    fun z _ => (B.preserves _).comp W.preserves_subtype, ?_, fun z _ f hf =>
      B.sends (Subtype.val ∘ f) (fun t => sl (f t).2) z (W.preserves_subtype.map_at hf)⟩
  obtain ⟨L,hL⟩ := B.lip_orbits hp' hK hu
  obtain ⟨R,hR⟩ := B.lip_orbits ho' hK hu
  refine ⟨max L R, fun x => LipschitzOnWith.of_dist_le_mul (fun z hz w hw =>
    sub (B.stable_displacement ..) ?_ x.property)⟩
  rintro _ (rfl | ⟨k,hk,rfl⟩)
  · simpa [B.one] using ((hL 1 hK1).weaken (le_max_left _ R)).dist_le_mul _ hz _ hw
  · exact ((hR k hk).weaken (le_max_right _ _)).dist_le_mul _ hz _ hw

private lemma compact_reps {H : ℝ} (hH : arena.bottom < H) :
    ∃ K : Set (Blocks ι), IsCompact K ∧ 1 ∈ K ∧
      ∀ z ∉ arena.tail H, ∃ k ∈ K, ∀ x, B.act (B.M z) (B.act k x) = x := by
  obtain ⟨s,hs,hcov⟩ := arena.core hH
  obtain ⟨N,hN,hf,hper⟩ := B.period
  let f (i : group ⧸ N) (w : ℍ) := (B.M (i.out⁻¹ • w))⁻¹
  have hfc (i) : Continuous (f i) := (B.lip.continuous.comp (continuous_iff_continuousAt.mpr
    (fun _ => (arena.hol _ _).continuousAt))).inv
  refine ⟨insert 1 (⋃ i, f i '' s), (isCompact_iUnion (fun i => hs.image (hfc i))).insert _,
    .inl rfl, fun z hz => ?_⟩
  obtain ⟨g,hz'|⟨i,w,hw,e⟩⟩ := hcov z
  · let i : group ⧸ N := g
    refine ⟨_, .inr (mem_iUnion.mpr ⟨i,g • z,hz',rfl⟩), fun x => ?_⟩
    have eq := hper (i.out⁻¹*g) (QuotientGroup.eq.mp i.out_eq) z
    dsimp at eq
    rw [mul_smul] at eq
    rw [← eq, ← B.mul]
    simp [f,B.one]
  · exact False.elim (hz ⟨i,w,hw,g⁻¹,by rw [← e,inv_smul_smul]⟩)

/-- Inputs relaxed to pre-regularization. Collar witnesses can be anywhere. -/
structure Bounds (p o : Y) (δ L : ℝ) : Prop where
  hp : p ∈ B.locus
  ho : o ∈ B.locus
  pos : 0 < δ
  small : δ ≤ 1/10
  one_le : 1 ≤ L
  base : ∀ i (γ : group) (z : ℂ), z.im = 2 → dist (B.act (B.M (γ • arena.tube i z)) o) o ≤ δ
  cusp : ∀ i (γ : group), ∃ q,
    dist p q ≤ δ*L ∧ dist o q ≤ δ*L ∧ dist p q ^ 2 ≤ dist o q ^ 2 + δ*L ∧
    ∀ z : ℂ, z.im ∈ Icc (L+2) (L+3) → dist (B.act (B.M (γ • arena.tube i z)) q) o ≤ δ

private lemma perturbed {a b a' b' δ L : ℝ} (hδ : 0 < δ) (hs : δ ≤ 1/10) (hL : 1 ≤ L)
    (ha : a ≤ δ*L) (hb : b ≤ δ*L) (hsq : a^2 ≤ b^2 + δ*L)
    (ha' : |a'-a| ≤ 3*δ) (hb' : |b'-b| ≤ 3*δ)
    (hna : 0 ≤ a) (hnb : 0 ≤ b) (hna' : 0 ≤ a') (hnb' : 0 ≤ b') :
    a' ≤ 10*δ*L ∧ b' ≤ 10*δ*L ∧ a'^2 ≤ b'^2 + 10*δ*L := by
  rw [abs_le] at ha' hb'
  have hd : δ ≤ δ*L := le_mul_of_one_le_right hδ.le hL
  refine ⟨by linarith, by linarith, ?_⟩
  have pa : (a'-a)*(a'+a) ≤ (3/10)*(5*(δ*L)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have pb : (b-b')*(b'+b) ≤ (3/10)*(5*(δ*L)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  linarith

/-- Produce the full surgery input after gauge regularization. -/
theorem ready {p o : Y} {δ L : ℝ} (h : B.Bounds p o δ L) :
    ∃ (S : Set Y) (_ : W.Stable S) (_ : CAT0 S) (_ : CompleteSpace S) (p' o' : S),
      dist p'.val p ≤ δ ∧
      Surgery.Ready (fun τ x => B.act (B.M τ) x.val) p' o' o'.val (10*δ) L := by
  have hδ := h.pos
  have hL := h.one_le
  obtain ⟨a,ha,hap,ha'⟩ := B.smooth h.hp hδ
  obtain ⟨b,hb,hbo,hb'⟩ := B.smooth h.ho hδ
  have hH : arena.bottom < L+6 := by rw [law.bottom]; linarith
  obtain ⟨K,hK,hK1,hKv⟩ := B.compact_reps hH
  obtain ⟨S,hs,hcat,hcomp,hSa,hSb,hSk,hg⟩ := B.gauge ha hb ha' hb' hK hK1
  have surj (τ) (hτ : τ ∉ arena.tail (L+6)) : ∃ x : S, B.act (B.M τ) x.val = b := by
    obtain ⟨k,hk,e⟩ := hKv τ hτ
    exact ⟨⟨_,hSk k hk⟩,e _⟩
  have cp (g : Blocks ι) (u v : Y) (hu : dist (B.act g u) o ≤ δ)
      (hv : dist v u ≤ 2*δ) : dist (B.act g v) b ≤ 10*δ := by
    apply (dist_triangle4 _ (B.act g u) o _).trans
    rw [(B.iso g).dist_eq, dist_comm o b]
    linarith only [hu,hv,hbo,hδ]
  refine ⟨S,hs,hcat,hcomp,⟨a,hSa⟩,⟨b,hSb⟩,hap,
    by positivity, by linarith only [h.small], hL, hg, ?_, surj, ?_, ?_⟩
  · obtain ⟨N,hN,hf,hn⟩ := B.period
    exact ⟨N,hN,hf,fun g hg z => funext (fun x => congrFun (hn g hg z) _)⟩
  · exact fun i γ z hz => cp _ o b (h.base i γ z hz) (by linarith only [hbo,hδ])
  intro i γ
  obtain ⟨q,hqp,hqo,hsq,hc⟩ := h.cusp i γ
  let w : ℂ := ⟨0,L+2⟩
  have wi : w.im = L+2 := rfl
  obtain ⟨x,hx⟩ := surj (γ • arena.tube i w) (by
    rw [arena.smul_mem_tail, arena.tube_mem_tail_iff hH.le i
      (by rw [wi, law.bottom]; linarith only [hL]), wi]
    linarith only)
  have hxq : dist x.val q ≤ 2*δ := by
    rw [← (B.iso (B.M (γ • arena.tube i w))).dist_eq, hx, dist_comm]
    refine (dist_triangle_right _ _ o).trans ?_
    rw [two_mul]
    exact add_le_add (hc w (by rw [wi]; exact ⟨le_rfl, by linarith only⟩)) hbo
  have cha {u v : Y} (hu : dist u v ≤ δ) :
      |dist u x.val - dist v q| ≤ 3*δ := by
    rw [abs_le]
    have hu' := dist_triangle4 u v q x.val
    have hv' := dist_triangle4 v u x.val q
    rw [dist_comm q x.val] at hu'
    rw [dist_comm v u] at hv'
    constructor <;> linarith only [hu,hxq,hu',hv']
  obtain ⟨h₁,h₂,h₃⟩ := perturbed hδ h.small hL hqp hqo hsq (cha hap) (cha hbo)
    dist_nonneg dist_nonneg dist_nonneg dist_nonneg
  exact ⟨x,h₁,h₂,h₃,fun z hz => cp _ q x.val (hc z hz) hxq⟩

end Bundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
