import OAI.Geometry.Manifold.CircleReparametrization
import OAI.Geometry.Manifold.PlanarMulticurve.CurveClasses
import OAI.Geometry.Skein.FramedFamily.DiffeomorphismStability
import OAI.Topology.GermGluing

/-!
A compactly supported isotopy straightens a smooth curve near a transverse slice.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

variable {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}

section Rolls

open Skein Skein.TangleCategory

lemma crown_roll [T2Space A.X] [SecondCountableTopology A.X]
    {K U : Set A.X} (c : IsCompact K) (o : IsOpen U) (ku : K ⊆ U)
    {f : ℝ × A.X → A.X} {a : ℝ}
    (hsmooth : ∀ x ∈ K, SmoothAt (R.prod A) A f (a, x))
    (base : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f (a, y) = y) :
    ∃ r : CompactIsotopy A, r.Within U ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝 (a, x), r.f (z.1-a) z.2 = f z := by
  obtain ⟨J, cJ, jU, g, start, fixed, sm, eq⟩ := diffeoNearId_extend c o ku (mem_univ a)
    (fun x hx => (hsmooth x hx).smoothGermWithin) base
  let G : ℝ × A.X → A.X := fun z => g z.1 z.2
  have near : ∀ᶠ q in 𝓝 a, ∀ x ∈ J, SmoothAt (R.prod A) A G (q, x) :=
    cJ.eventually_forall_of_forall_eventually (fun x _ => ((sm x).smoothAt univ_mem).near)
  obtain ⟨δ, hδ, good⟩ := (Metric.eventually_nhds_iff (x := a)).mp near
  obtain ⟨D, dsub, -, b, sb, ib, off, one⟩ := exists_smooth_cutoff (Metric.ball_mem_nhds (0 : ℝ) hδ)
  let p t := a + b t * t
  have ps (t) : SmoothAt R R p t := (smoothAt_const _).add ((sb _).mul smoothAt_id)
  have pg (t) : dist (p t) a < δ := by
    rw [Real.dist_eq]
    unfold p
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (ib t).1]
    by_cases m : t ∈ D
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (ib t).2)
        (by simpa using Metric.mem_ball.mp (dsub m))
    rwa [off t m, zero_mul]
  have sm' (t x) : SmoothAt (R.prod A) A G (p t, x) := by
    by_cases m : x ∈ J
    · exact good (pg t) x m
    apply smoothAt_snd.congr
    filter_upwards [continuous_snd.continuousAt.eventually
      (cJ.isClosed.isOpen_compl.mem_nhds m)] with z hz
    exact (fixed _ _ hz).symm
  obtain ⟨r, w, img⟩ := make_compactIsotopy (M := A) (fun t => g (p t))
    (fun z => ((smoothAt_fst.postSmoothAt (ps _)).pair smoothAt_snd).postSmoothAt (sm' z.1 z.2))
    (fun t x => localDiffeoAt_diffeo _ _) (fun t => (g _).bijective)
    (fun x => by simpa only [p, mul_zero, add_zero] using (start x))
    cJ (fun t x hx => fixed _ _ hx)
  refine ⟨r, w.mono jU, fun x hx => ?_⟩
  have tn : Tendsto (fun z => z.1-a) (𝓝 (a, x)) (𝓝 0) := by
    simpa using! (continuous_fst.sub (continuous_const (y := a))).tendsto (a, x)
  have e : ∀ᶠ z in 𝓝 (a,x), g z.1 z.2 = f z := by simpa [fiberNhds] using! eq x hx
  filter_upwards [tn.eventually one, e] with z bz ez
  rw [img]; simpa [p, bz] using ez

lemma isotopic_at_time {r : CompactIsotopy A} {u} (w : r.Within u) (t : ℝ) (s) :
    IsotopicWithin A u s (r.f t '' s) := by
  obtain ⟨J, sub, c, fixed⟩ := w
  obtain ⟨r', w', e⟩ := make_compactIsotopy (M := A) (fun q => r.f (q*t))
    (fun z => ((smoothAt_fst.mul (smoothAt_const _)).pair smoothAt_snd).postSmoothAt (r.smoothAt _))
    (fun _ _ => localDiffeoAt_diffeo _ _) (fun _ => (r.f _).bijective)
    (fun x => by rw [zero_mul]; exact congrFun r.start x) c (fun _ => fixed _)
  exact ⟨r', w'.mono sub, image_congr (fun _ _ => by rw [e, one_mul])⟩

lemma local_isotopy [T2Space A.X] [SecondCountableTopology A.X]
    {K U : Set A.X} (c : IsCompact K) (o : IsOpen U) (ku : K ⊆ U)
    {f : ℝ × A.X → A.X} {a : ℝ}
    (hsmooth : ∀ x ∈ K, SmoothAt (R.prod A) A f (a, x))
    (base : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f (a, y) = y) :
    ∀ᶠ q in 𝓝 a, IsotopicWithin A U K ((fun x => f (q, x)) '' K) := by
  obtain ⟨r, w, e⟩ := crown_roll c o ku hsmooth base
  exact (c.eventually_forall_of_forall_eventually e).mono fun q k =>
    (image_congr k) ▸ isotopic_at_time w (q-a) K

private lemma move_one {x : A.X} {a : ℝ} {p : ℝ → A.X} (s : SmoothAt R A p a) (at0 : p a = x) :
    ∃ f : ℝ × A.X → A.X, SmoothAt (R.prod A) A f (a, x) ∧
      (∀ᶠ y in 𝓝 x, f (a, y) = y) ∧ (∀ᶠ q in 𝓝 a, f (q, x) = p q) := by
  obtain ⟨c, h⟩ : ∃ c : PartialDiffeo A (TangleCategory.Euclidean m), x ∈ c.source :=
    A.atlas.exists_euclidean_chart x
  refine ⟨fun z => c.symm (c (p z.1) + (c z.2 - c x)), ?_, ?_, ?_⟩
  · have ps :=
      (smoothAt_snd (A := R) (z := (a, x))).postSmoothAt (localDiffeoAt_partialDiffeo c h).smoothAt
    refine ((smoothAt_fst.postSmoothAt (s.postSmoothAt
        (localDiffeoAt_partialDiffeo c (at0.symm ▸ h)).smoothAt)).add
        (ps.sub (smoothAt_const _))).postSmoothAt ?_
    exact (localDiffeoAt_partialDiffeo c.symm (by simpa [at0] using c.map_source h)).smoothAt
  · filter_upwards [c.open_source.mem_nhds h] with y hy
    rw [at0, add_sub_cancel]
    exact c.left_inv hy
  · filter_upwards [s.continuous.eventually (c.open_source.mem_nhds (at0.symm ▸ h))] with y hy
    rw [sub_self, add_zero]
    exact c.left_inv hy

/-- Lift a local motion of a finite set. -/
lemma roll_finite [T2Space A.X] [SecondCountableTopology A.X]
    {K U : Set A.X} (fi : K.Finite) (o : IsOpen U) (ku : K ⊆ U)
    {p : K → ℝ → A.X} {a : ℝ}
    (hsmooth : ∀ x, SmoothAt R A (p x) a)
    (base : ∀ x, p x a = x) :
    ∃ r : CompactIsotopy A, r.Within U ∧ ∀ x : K, ∀ᶠ q in 𝓝 a, r.f (q-a) x = p x q := by
  have := locallyCompact A
  have : Finite K := fi
  choose f hf b m using fun x => move_one (hsmooth x) (base x)
  have glue : ∃ g, ∀ x : K, g =ᶠ[𝓝 (a, x.val)] f x := by
    obtain ⟨g, hg⟩ := Topology.GermGluing.finite (finite_univ (α := K))
      (fun x _ => isClosed_singleton (X := ℝ × A.X) (x := (a, x.val))) f
      (fun i _ j _ => by
        apply eventually_nhdsSet_iff_forall.mpr
        rintro _ ⟨rfl, e⟩
        obtain rfl : i = j := Subtype.ext (congrArg Prod.snd e)
        exact EventuallyEq.refl ..)
      Prod.snd
    exact ⟨g, fun x => by simpa using hg x trivial⟩
  obtain ⟨g, e⟩ := glue
  obtain ⟨r, w, img⟩ := crown_roll fi.isCompact o ku
    (fun x hx => (hf _).congr (e ⟨x, hx⟩).symm)
    (fun x hx => ((e ⟨x, hx⟩).comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)).trans (b _))
  exact ⟨r, w, fun x =>
    ((EventuallyEq.trans (img _ x.property) (e x)).comp_tendsto
      (tendsto_id.prodMk_nhds tendsto_const_nhds)).trans (m x)⟩

end Rolls

lemma pull_mid {f : A.X → B.X} {x} {s}
    (h : Skein.FramedFamily.LocalDiffeoAt A B f x) (k : InteriorPoint B s (f x)) :
    InteriorPoint A (f ⁻¹' s) x := by
  obtain ⟨p, t, e, i, w⟩ := k
  refine ⟨h.inv ∘ p,t,by rw [comp_apply,e,h.at_inv],
    (e.symm ▸ h.localDiffeoAt_inv.immersionAt).comp i, ?_⟩
  have move : map f (𝓝[f ⁻¹' s] x) = 𝓝[s] f x := by
    rw [nhdsWithin, map_inf_principal_preimage, h.map]; rfl
  rw [← map_map, w, ← move, map_map,
      map_congr (h.left.filter_mono nhdsWithin_le_nhds), map_id]

/-- Graph transversality to slices. -/
def crosses (A : OpenManifold m) (s : Set (ℝ × A.X)) (z : ℝ × A.X) : Prop :=
  ∃ g, SmoothAt R A g z.1 ∧ ∀ᶠ y in 𝓝 z, (y ∈ s ↔ g y.1 = y.2)

private lemma crosses_graph {p : ℝ → ℝ × A.X} {t : ℝ} {s}
    (i : ImmersionAt R (R.prod A) p t)
    (w : map p (𝓝 t) = 𝓝[s] p t)
    (h : Skein.FramedFamily.LocalDiffeoAt R R (Prod.fst ∘ p) t) :
    crosses A s (p t) := by
  refine ⟨Prod.snd ∘ p ∘ h.inv, ?_, ?_⟩
  · exact h.localDiffeoAt_inv.smoothAt.postSmoothAt (by rw [h.at_inv]; exact i.smoothAt.snd)
  · have e : ∀ᶠ y in 𝓝[s] p t, p (h.inv y.1) = y := by
      rw [← w, eventually_map]
      exact h.left.fun_comp p
    have m : ∀ᶠ u in 𝓝 t, p u ∈ s := by
      rw [← eventually_map, w]; exact self_mem_nhdsWithin
    have b := continuous_fst.tendsto (p t)
    filter_upwards [eventually_nhdsWithin_iff.mp e, b.eventually (h.tendsto_inv.eventually m),
      b.eventually h.right] with y a c d
    exact ⟨fun hy => congrArg Prod.snd (a hy),
      fun hy => (show p (h.inv y.1) = y from Prod.ext d hy) ▸ c⟩

theorem usual_crosses [SecondCountableTopology A.X] {s : Set (ℝ × A.X)}
    (mid : ∀ z ∈ s, InteriorPoint (R.prod A) s z) :
    ∀ᶠ a in haarAE ℝ, ∀ x, (a, x) ∈ s → crosses A s (a, x) := by
  have : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  refine haarAE_patch ?_
  intro a x bad
  have hx : (a, x) ∈ s := Classical.not_imp.mp bad |>.1
  obtain ⟨p, t, e, i, w⟩ := mid _ hx
  have m : ∀ᶠ u in 𝓝 t, p u ∈ s := by
    rw [← eventually_map, w]; exact self_mem_nhdsWithin
  have localize : ∀ᶠ y in 𝓝[s] (a, x), ∃ u, p u = y ∧ ImmersionAt R (R.prod A) p u ∧
      (∀ᶠ v in 𝓝 u, p v ∈ s) := by
    rw [← w, eventually_map]
    exact (i.near.and m.eventually_nhds).mono fun u ⟨b, c⟩ => ⟨u, rfl, b, c⟩
  refine ⟨_, eventually_nhdsWithin_iff.mp localize,
    (haarAE_regular R.atlas.dim R (Prod.fst ∘ p)).mono ?_⟩
  intro q hq y hy my
  obtain ⟨u, eq, r, ny⟩ := hy my
  rw [← eq]
  apply crosses_graph r
  · exact LocallyEmbedded.full (.inl (mid _ (eq.symm ▸ my))) r
      (le_inf r.continuous (le_principal_iff.mpr ny))
  · apply r.smoothAt.fst.localDiffeoAt
    have sur := hq _ (congrArg Prod.fst eq) r.smoothAt.fst
    exact ⟨LinearMap.injective_iff_surjective.mpr sur, sur⟩

variable [T2Space A.X] [SecondCountableTopology A.X] [T2Space B.X]

theorem square_up {f : ℝ × A.X → B.X} {s U : Set B.X} {a : ℝ}
    (loc : ∀ z, Skein.FramedFamily.LocalDiffeoAt (R.prod A) B f z)
    (inj : Injective f)
    (cl : IsClosed s) {K : Set A.X} (c : IsCompact K)
    (bounded : ∀ᶠ q in 𝓝 a, ∀ x, f (q, x) ∈ s → x ∈ K)
    (cross : ∀ x, f (a, x) ∈ s → crosses A (f ⁻¹' s) (a, x))
    (o : IsOpen U) (su : s ⊆ U) :
    {x | f (a,x) ∈ s}.Finite ∧ ∃ t, IsotopicWithin B U s t ∧
      ∀ᶠ q in 𝓝 a, ∀ x, f (q, x) ∈ t ↔ f (a, x) ∈ s := by
  let F := {x | f (a,x) ∈ s}
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun z => (loc z).continuous
  have cp : IsCompact F := c.of_isClosed_subset
    (cl.preimage (cf.comp (continuous_const.prodMk continuous_id)))
    (fun _ hx => bounded.self_of_nhds _ hx)
  choose p ps pe using fun x : F => cross _ x.property
  have at0 (x) : p x a = x := (pe x).self_of_nhds.mp x.property
  have fi : F.Finite := by
    refine cp.finite (isDiscrete_iff_nhdsWithin.mpr ?_)
    intro x hx
    refine le_antisymm ?_ (pure_le_nhdsWithin hx)
    rw [← principal_singleton, le_principal_iff]
    refine eventually_nhdsWithin_iff.mpr ?_
    have ty : Tendsto (Prod.mk a) (𝓝 x) (𝓝 (a, x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (ty.eventually (pe ⟨x, hx⟩)).mono fun y k hy =>
      (k.mp hy).symm.trans (at0 _)
  refine ⟨fi, ?_⟩
  let V := {x | f (a,x) ∈ U}
  obtain ⟨r, w, e⟩ := roll_finite fi
    (show IsOpen V from o.preimage (cf.comp (continuous_const.prodMk continuous_id)))
    (fun _ hx => su hx) ps at0
  obtain ⟨J, jv, cj, fix⟩ := w
  have hit : ∀ᶠ q in 𝓝 a, ∀ y ∈ K, f (q, y) ∈ s →
      ∃ x : F, r.f (q-a) x = y := by
    apply c.eventually_forall_of_forall_eventually
    intro y _
    by_cases m : y ∈ F
    · let x : F := ⟨y, m⟩
      filter_upwards [pe x, (continuous_fst.tendsto (a, y)).eventually (e x)] with z pz ez
      exact fun h => ⟨x, ez.trans (pz.mp h)⟩
    · filter_upwards [(cl.preimage cf).isOpen_compl.mem_nhds m] with z hz
      exact fun h => (hz h).elim
  have : Finite F := fi
  have stay : ∀ᶠ q in 𝓝 a, ∀ x : F, f (q, r.f (q-a) x) ∈ s := by
    refine eventually_all.mpr fun x => ?_
    have tp : Tendsto (fun q => (q, p x q)) (𝓝 a) (𝓝 (a, x.val)) :=
      tendsto_id.prodMk_nhds (at0 x ▸ (ps x).continuous.tendsto)
    filter_upwards [tp.eventually (pe x), e x] with q k eq
    rw [eq]; exact k.mpr rfl
  obtain ⟨D, d, cd, b, sb, -, off, one⟩ := exists_smooth_cutoff
    (show ∀ᶠ q in 𝓝 a, ∀ y ∈ J, f (q, y) ∈ U from
      cj.eventually_forall_of_forall_eventually (fun _ m => (o.preimage cf).mem_nhds (jv m)))
  obtain ⟨P, WP, Pe⟩ := liftFamily (A := R) (B := A) (fun t (q : ℝ) => r.f (t * b q * (q-a)))
    (fun z => (((smoothAt_fst.mul (smoothAt_snd.fst.postSmoothAt (sb _))).mul
      (smoothAt_snd.fst.sub (smoothAt_const _))).pair smoothAt_snd.snd).postSmoothAt (r.smoothAt _))
    (fun _ _ _ => localDiffeoAt_diffeo _ _) (fun _ _ => (r.f _).bijective)
    (fun q x => by rw [zero_mul, zero_mul]; exact congrFun r.start x)
    (cd.prod cj) (fun t q x out => by
      by_cases m : q ∈ D
      · exact fix _ (fun j => out ⟨m, j⟩)
      rw [off q m, mul_zero, zero_mul]; exact congrFun r.start x)
  let g := (P.embed loc inj).f 1
  refine ⟨g ⁻¹' s, IsotopicWithin.symm ⟨P.embed loc inj, ?_, image_preimage_eq s g.surjective⟩, ?_⟩
  · refine (WP.embed loc inj).mono ?_
    rintro _ ⟨⟨q, y⟩, ⟨m, j⟩, rfl⟩
    exact d m y j
  · filter_upwards [one, bounded, hit, stay] with q bq bound uq vq
    intro x
    unfold g
    rw [mem_preimage, CompactIsotopy.embed_inside, Pe, bq, one_mul, one_mul]
    refine ⟨fun h => ?_, fun h => vq ⟨x, h⟩⟩
    obtain ⟨y, eq⟩ := uq _ (bound _ h) h
    exact ((r.f _).injective eq) ▸ y.property

omit [T2Space A.X] [SecondCountableTopology A.X] [T2Space B.X] in
lemma here_swap (z) : Skein.FramedFamily.LocalDiffeoAt (A.prod B) (B.prod A) Prod.swap z :=
  (ImmersionAt.of_comp (C := A.prod B) (g := Prod.swap)
    (show ImmersionAt (A.prod B) (A.prod B) id z from localDiffeoAt_id.immersionAt)
    (smoothAt_snd.pair smoothAt_fst) (smoothAt_snd.pair smoothAt_fst)).localDiffeoAt (Nat.add_comm ..)

variable (b : AnnularChart n) {s : Set ℂ}

def DiagramEmbeddingBelt (s : Set ℂ) (a : ℝ) : Prop :=
  ∀ x, b (x, a) ∈ s → crosses Manifold.Surface.smoothCircle ((b ∘ Prod.swap) ⁻¹' s) (a, x)

private lemma beltHere (z) :
    Skein.FramedFamily.LocalDiffeoAt (R.prod Manifold.Surface.smoothCircle) ComplexPlane
      (b ∘ Prod.swap) z :=
  LocalDiffeoAt.comp (b.oriented.regular _) (here_swap _)

local instance : SecondCountableTopology Manifold.Surface.smoothCircle.X := inferInstanceAs (SecondCountableTopology Circle)
local instance : T2Space Manifold.Surface.smoothCircle.X := inferInstanceAs (T2Space Circle)

lemma belt_crosses (c : Multicurve n s) (a₀ : ℝ) : ∃ᶠ a in 𝓝 a₀, DiagramEmbeddingBelt b s a :=
  haarAE_frequently (usual_crosses (fun z h => pull_mid (beltHere b z) (c.mid _ h))) a₀

theorem belt_square (c : Multicurve n s) {a : ℝ} (k : DiagramEmbeddingBelt b s a) :
    {x | b (x,a) ∈ s}.Finite ∧ ∃ t, IsotopicWithin ComplexPlane (puncturedPlane n) s t ∧
      ∃ D ∈ 𝓝 a, b.Straight t D {x | b (x,a) ∈ s} := by
  obtain ⟨f, t, d, e⟩ := square_up (beltHere b) (b.inj.comp Prod.swap_injective)
    c.compact.isClosed (show IsCompact (univ : Set Circle) from isCompact_univ)
    (Eventually.of_forall fun _ _ _ => trivial) k (open_puncturedPlane n) c.sub
  exact ⟨f, t, d, _, e, fun _ h => h⟩

end PageCuts

end

end OAI.Geometry.ExoticSphere
