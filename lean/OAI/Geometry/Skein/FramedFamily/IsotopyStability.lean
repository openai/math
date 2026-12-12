import OAI.Geometry.DifferentialTopology.PositiveDeterminant
import OAI.Geometry.Skein.FramedFamily.CompactIsotopies

/-!
Fiberwise embeddings on compact sets persist for nearby parameters, giving local isotopies.
-/

/-! ## Compact isotopies -/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff

lemma tube_fiberNhds {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {K : Set Y} {p : X} {J : X → Y → Prop}
    (c : IsCompact K) (h : ∀ y ∈ K, ∀ᶠ z in fiberNhds s (p, y), J z.1 z.2) :
    ∀ᶠ q in 𝓝[s] p, ∀ y ∈ K, J q y :=
  eventually_nhdsWithin_iff.mpr
    ((c.eventually_forall_of_forall_eventually (P := fun q y => q ∈ s → J q y)
      (fun y hy => eventually_nhdsWithin_iff.mp (h y hy))).mono
      (fun _ k h y hy => k y hy h))

variable {m n : ℕ} {P : OpenManifold m} {A : OpenManifold n}

/-- Fiberwise embeddings on a compact set at a parameter persist for nearby parameters. -/
lemma fiber_injOn [T2Space A.X]
    {l : ℕ} {B : OpenManifold l} {K : Set B.X} {s : Set P.X}
    {f : P.X × B.X → A.X} {p : P.X}
    (c : IsCompact K) (h : ∀ x ∈ K, FiberwiseDiffeoAt P B A f s (p, x))
    (hi : InjOn (fun x => f (p, x)) K) :
    ∀ᶠ q in 𝓝[s] p, InjOn (fun x => f (q, x)) K := by
  refine (tube_fiberNhds (J := fun q z => f (q, z.1) = f (q, z.2) → z.1 = z.2)
    (c.prod c) ?_).mono (fun _ k x hx y hy => k (x, y) ⟨hx, hy⟩)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  dsimp only at hx hy
  have tx : Tendsto (fun z => (z.1, z.2.1)) (fiberNhds s (p, (x, y))) (fiberNhds s (p, x)) :=
    (continuousWithinAt_fst.prodMk continuousWithinAt_snd.fst).tendsto_nhdsWithin
      (fun _ => id)
  have ty : Tendsto (fun z => (z.1, z.2.2)) (fiberNhds s (p, (x, y))) (fiberNhds s (p, y)) :=
    (continuousWithinAt_fst.prodMk continuousWithinAt_snd.snd).tendsto_nhdsWithin
      (fun _ => id)
  by_cases e : f (p, x) = f (p, y)
  · obtain rfl := hi hx hy e
    obtain ⟨u, near, inj⟩ := (h x hx).inj
    filter_upwards [tx near, ty near] with z a b eq
    exact congrArg Prod.snd (inj a b (Prod.ext rfl eq))
  have hp := (h x hx).mem
  have ct := (((h x hx).smoothGermWithin.continuous hp).tendsto.comp tx).prodMk_nhds
      (((h y hy).smoothGermWithin.continuous hp).tendsto.comp ty)
  filter_upwards [ct ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds e)]
    with z k eq
  exact (k eq).elim

theorem stable_id [T2Space A.X]
    {K : Set A.X} {s : Set P.X} {p : P.X}
    {f : P.X × A.X → A.X}
    (hp : p ∈ s) (c : IsCompact K)
    (h : ∀ x ∈ K, SmoothGermWithin (P.prod A) A f (Prod.fst ⁻¹' s) (p, x))
    (e : (fun x => f (p, x)) = id)
    (off : ∀ᶠ q in 𝓝[s] p, EqOn (fun x => f (q, x)) id Kᶜ) :
    ∀ᶠ q in 𝓝[s] p, ∃ g : Diffeo A A, ⇑g = fun x => f (q, x) := by
  have F (x) (hx : x ∈ K) : FiberwiseDiffeoAt P A A f s (p, x) :=
    ⟨hp, h x hx, show LocalDiffeoAt A A (fun y => f (p, y)) x from e.symm ▸ localDiffeoAt_id⟩
  have op (x) : FramedFamily.over f (p, x) = (p, x) := Prod.ext rfl (congrFun e x)
  have ok : ∀ᶠ q in 𝓝[s] p, ∀ y ∈ K,
      LocalDiffeoAt A A (fun x => f (q, x)) y ∧
      y ∈ range (fun x => f (q, x)) ∧
      (f (q, f (q, y)) = f (q, y) → f (q, y) = y) := by
    apply tube_fiberNhds c
    intro x hx
    obtain ⟨u, near, inj⟩ := (F x hx).inj
    have j := (F x hx).tendsto_fiberNhds
    rw [op] at j
    have r := (F x hx).lift (p := fun z => z.2 ∈ range (fun y => f (z.1, y)))
      (.of_forall fun z => ⟨z.2, rfl⟩)
    rw [op] at r
    filter_upwards [(F x hx).near, r, j near, near] with z k g a b
    exact ⟨k.localDiffeoAt, g, fun e => congrArg Prod.snd (inj a b (Prod.ext rfl e))⟩
  filter_upwards [ok, off, fiber_injOn c F (by rw [e]; exact injOn_id _)] with q H h i
  have inside : MapsTo (fun x => f (q, x)) K K := by
    intro x hx
    by_contra g
    change f (q, x) ∉ K at g
    exact g (by rw [(H x hx).2.2 (h g)]; exact hx)
  have here (x) : LocalDiffeoAt A A (fun y => f (q, y)) x := by
    by_cases hx : x ∈ K
    · exact (H x hx).1
    · exact localDiffeoAt_id.congr
        ((c.isClosed.isOpen_compl.eventually_mem hx).mono fun _ k => (h k).symm)
  have bij : Bijective (fun x => f (q, x)) := by
    constructor
    · have iffK (x) : f (q, x) ∈ K ↔ x ∈ K := by
        by_cases g : x ∈ K
        · exact iff_of_true (inside g) g
        · rw [show f (q, x) = x from h g]
      intro x y e
      dsimp only at e
      have u : x ∈ K ↔ y ∈ K := by rw [← iffK, ← iffK y, e]
      by_cases hx : x ∈ K
      · exact i hx (u.mp hx) e
      · exact (h hx).symm.trans (e.trans (h (u.not.mp hx)))
    · intro x
      by_cases hx : x ∈ K
      · exact (H x hx).2.1
      · exact ⟨x, h hx⟩
  exact ⟨(LocalDiffeoAt.global here).diffeomorphOfBijective bij, rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem stable_compactIsotopy [T2Space A.X]
    {K : Set A.X} {p : E} {f : E × A.X → A.X}
    (c : IsCompact K) (h : ((vec E).prod A).atlas.SmoothMap A.atlas f)
    (e : (fun x => f (p, x)) = id)
    (off : ∀ᶠ q in 𝓝 p, EqOn (fun x => f (q, x)) id Kᶜ) :
    ∀ᶠ q in 𝓝 p, ∃ r : CompactIsotopy A, r.Within K ∧ ⇑(r.f 1) = fun x => f (q, x) := by
  have s := stable_id (P := vec E) (A := A) (mem_univ p) c
    (fun _ _ => (smoothAt_of_global h _).smoothGermWithin) e (by simpa)
  rw [nhdsWithin_univ] at s
  obtain ⟨d, dp, sub⟩ := Metric.mem_nhds_iff.mp (off.and s)
  filter_upwards [Metric.ball_mem_nhds p dp] with q hq
  let l (t : ℝ) := AffineMap.lineMap p q (Real.smoothTransition t)
  have b (t) := sub ((convex_ball p d).lineMap_mem (Metric.mem_ball_self dp) hq
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩)
  choose g hg using fun t => (b t).2
  change ∀ t, ⇑(g t) = fun x => f (l t, x) at hg
  have eq (t) : EqOn (g t) id Kᶜ := by rw [hg]; exact (b t).1
  have sm : ContDiff ℝ ∞ l := by
    simp only [l, AffineMap.lineMap_apply_module]
    exact ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
      (Real.smoothTransition.contDiff.smul contDiff_const)
  let r : CompactIsotopy A :=
    { f := g
      start := by simpa [l,e] using hg 0
      smooth := by
        erw [show (fun z : ℝ × A.X => g z.1 z.2) = f ∘ (fun z => (l z.1, z.2))
          from funext fun z => congrFun (hg z.1) z.2]
        exact h.comp ((sm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      support := ⟨_, c, eq⟩ }
  exact ⟨r, ⟨_, Subset.rfl, c, eq⟩, by simpa [l] using hg 1⟩

namespace AffineGerms

/-- Local affine chart germ relation. -/
def Isotopic (U : Set E) (p q : E × (E →L[ℝ] E)) : Prop :=
  ∃ r : CompactIsotopy (vec E), r.Within U ∧
    ∀ᶠ x in 𝓝 (0 : E), r.f 1 (p.1 + p.2 x) = q.1 + q.2 x

variable {U : Set E} {p q z : E × (E →L[ℝ] E)}

lemma Isotopic.trans (a : Isotopic U p q) (b : Isotopic U q z) : Isotopic U p z :=
  let ⟨r, h, e⟩ := a
  let ⟨s, k, g⟩ := b
  ⟨r.trans s, h.trans k, (e.and g).mono (fun _ d => (congrArg (s.f 1) d.1).trans d.2)⟩

lemma Isotopic.symm (a : Isotopic U p q) : Isotopic U q p :=
  let ⟨r, h, e⟩ := a
  ⟨r.symm, h.symm, e.mono (fun _ d => (congrArg (r.f 1).symm d.symm).trans
    ((r.f 1).symm_apply_apply _))⟩

lemma local_isotopic (h : U ∈ 𝓝 p.1) (d : 0 < p.2.det) :
    ∀ᶠ q in 𝓝 p, Isotopic U p q := by
  let e : E ≃L[ℝ] E :=
    (LinearMap.equivOfIsUnitDet (f := p.2.toLinearMap) d.ne'.isUnit).toContinuousLinearEquiv
  have e_apply (x) : e x = p.2 x :=
    LinearMap.equivOfIsUnitDet_apply (f := p.2.toLinearMap) d.ne'.isUnit _
  obtain ⟨d, dp, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump p.1 := ⟨d/2, d, by positivity, by linarith⟩
  let f (z : (E × (E →L[ℝ] E)) × E) :=
    z.2 + b z.2 • (z.1.1 + z.1.2 (e.symm (z.2-p.1)) - z.2)
  have c : ContDiff ℝ ∞ f := by
    have k : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
    unfold f; fun_prop
  let : T2Space (vec E).X := inferInstanceAs (T2Space E)
  have sm : ContMDiff ((𝓘(ℝ, E × (E →L[ℝ] E))).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ f :=
    c.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have ev := stable_compactIsotopy (A := vec E) (p := p) (f := f) (isCompact_closedBall p.1 d)
    sm
    (by
      funext x
      change E at x
      change x + b x • (p.1 + p.2 (e.symm (x-p.1)) - x) = _
      rw [← e_apply, e.apply_symm_apply, add_sub_cancel, sub_self, smul_zero, add_zero]
      rfl)
    (.of_forall fun q x hx => by
      have : b x = 0 := b.zero_of_le_dist (le_of_not_ge hx)
      simp [f, this])
  filter_upwards [ev] with q hq
  obtain ⟨r, k, g⟩ := hq
  refine ⟨r, k.mono sub, ?_⟩
  have t : Tendsto (fun x => p.1 + p.2 x) (𝓝 (0 : E)) (𝓝 p.1) := by
    have j : Continuous (fun x => p.1 + p.2 x) := by fun_prop
    simpa using (j.continuousAt (x := 0)).tendsto
  filter_upwards [t.eventually b.eventuallyEq_one] with x hx
  rw [g]
  dsimp only [f]
  rw [show b (p.1+p.2 x) = 1 from hx, one_smul, add_sub_cancel,
    add_sub_cancel_left, ← e_apply, e.symm_apply_apply]

lemma isotopic (o : IsOpen U) (c : IsPreconnected U)
    (up : p.1 ∈ U) (uq : q.1 ∈ U) (dp : 0 < p.2.det) (dq : 0 < q.2.det) :
    Isotopic U p q :=
  (c.prod (DifferentialTopology.PositiveDeterminant.isPreconnected_posDet E)).induction₂
    (Isotopic U)
    (fun _ h =>
      (local_isotopic (o.mem_nhds h.1) h.2).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Isotopic.trans) (fun _ _ _ _ => Isotopic.symm)
    ⟨up, dp⟩ ⟨uq, dq⟩

variable (dim : 1 < Module.finrank ℝ E)
include dim

omit [FiniteDimensional ℝ E] in
lemma puncture (o : IsOpen U) (c : IsPreconnected U) {K : Set E} (k : K.Finite) :
    IsPreconnected (U \ K) := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact lt_trans zero_lt_one dim)
  rcases (U \ K).eq_empty_or_nonempty with e | ⟨a,ha⟩
  · rw [e]
    exact isPreconnected_empty
  have near (z : E) (hz : z ∈ U) : ∃ V, V ∈ 𝓝 z ∧ V ⊆ U ∧ IsPathConnected (V \ K) := by
    let x : U := ⟨z, hz⟩
    obtain ⟨r, rp, sub⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds x.prop)
    refine ⟨_, Metric.ball_mem_nhds _ rp, sub, ?_⟩
    let e : E ≃ₜ Metric.ball x.val r :=
      Homeomorph.unitBall.trans
        (OpenPartialHomeomorph.unitBallBall x.val r rp).toHomeomorphSourceTarget
    let f := Subtype.val ∘ ⇑e
    have i : Injective f := Subtype.val_injective.comp e.injective
    have kk := (k.preimage i.injOn).countable
    have eq : f '' (f ⁻¹' K)ᶜ = Metric.ball x.val r \ K := by
      ext y
      constructor
      · rintro ⟨z, h, rfl⟩
        exact ⟨(e z).prop, h⟩
      · rintro ⟨b, h⟩
        obtain ⟨z, hz⟩ := e.surjective ⟨y, b⟩
        have ey : f z = y := congrArg Subtype.val hz
        subst y
        exact ⟨z, h, rfl⟩
    rw [← eq]
    exact (kk.isPathConnected_compl_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank dim)).image
        (continuous_subtype_val.comp e.continuous)
  choose! V n sub h using near
  have join (x) (hx : x ∈ U) (y : E) (hy : y ∈ U) :
      ∀ z ∈ V x \ K, ∀ w ∈ V y \ K, JoinedIn (U \ K) z w := by
    refine c.induction₂ (fun x y => ∀ z ∈ V x \ K, ∀ w ∈ V y \ K,
      JoinedIn (U \ K) z w) ?_ ?_ ?_ hx hy
    · intro x hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr (n x hx)),
        self_mem_nhdsWithin] with y vy hy
      obtain ⟨z, hz, hzx, hzy⟩ := (k.countable.dense_compl ℝ).inter_nhds_nonempty
        (inter_mem vy (n y hy))
      exact fun p hp q hq =>
        (((h x hx).joinedIn _ hp z ⟨hzx, hz⟩).mono (sdiff_subset_sdiff_left (sub x hx))).trans
          (((h y hy).joinedIn z ⟨hzy, hz⟩ _ hq).mono (sdiff_subset_sdiff_left (sub y hy)))
    · intro x y z _ hy _ p q a ha b hb
      obtain ⟨m, hm⟩ := (h y hy).nonempty
      exact (p _ ha _ hm).trans (q _ hm _ hb)
    · exact fun _ _ _ _ p a ha b hb => (p b hb a ha).symm
  have g : IsPathConnected (U \ K) :=
    ⟨a, ha, fun b hb =>
      join _ ha.1 _ hb.1 _ ⟨mem_of_mem_nhds (n a ha.1), ha.2⟩
        _ ⟨mem_of_mem_nhds (n b hb.1), hb.2⟩⟩
  exact g.isConnected.2

/-- Finite-system version of `Isotopic`. -/
lemma many_isotopic {ι : Type*} (s : Set ι) (fs : s.Finite)
    (o : IsOpen U) (c : IsPreconnected U)
    (p q : ι → E × (E →L[ℝ] E))
    (up : ∀ i ∈ s, (p i).1 ∈ U) (uq : ∀ i ∈ s, (q i).1 ∈ U)
    (ip : InjOn (Prod.fst ∘ p) s) (iq : InjOn (Prod.fst ∘ q) s)
    (dp : ∀ i ∈ s, 0 < (p i).2.det) (dq : ∀ i ∈ s, 0 < (q i).2.det) :
    ∃ r : CompactIsotopy (vec E), r.Within U ∧
      ∀ i ∈ s, ∀ᶠ x in 𝓝 (0 : E), r.f 1 ((p i).1 + (p i).2 x) = (q i).1 + (q i).2 x := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_trans zero_lt_one dim)
  let : T2Space (vec E).X := inferInstanceAs (T2Space E)
  have still {r : CompactIsotopy (vec E)} {V : Set E} (w : r.Within V)
      (a : E × (E →L[ℝ] E)) (h : a.1 ∉ V) :
      ∀ᶠ x in 𝓝 (0 : E), r.f 1 (a.1 + a.2 x) = a.1 + a.2 x := by
    have t : Tendsto (fun x => a.1 + a.2 x) (𝓝 (0 : E)) (𝓝 a.1) := by
      have ct : Continuous (fun x => a.1 + a.2 x) := by fun_prop
      simpa using (ct.continuousAt (x := 0)).tendsto
    exact (t.eventually (w.near.filter_mono
      (nhds_le_nhdsSet (show a.1 ∈ Vᶜ from h)))).mono (fun _ e => e 1)
  induction s, fs using Set.Finite.induction_on generalizing U with
  | empty => exact ⟨_,CompactIsotopy.within_refl,fun _ hi => hi.elim⟩
  | @insert i s hi fs ih =>
    let Sp := (Prod.fst ∘ p) '' s
    let Sq := (Prod.fst ∘ q) '' s
    have hp : Sp.Finite := fs.image _
    have hq : Sq.Finite := fs.image _
    have j : i ∈ insert i s := mem_insert _ _
    have nip : (p i).1 ∉ Sp := by
      rintro ⟨k, hk, e⟩; exact hi ((ip (.inr hk) j e) ▸ hk)
    have niq : (q i).1 ∉ Sq := by
      rintro ⟨k, hk, e⟩; exact hi ((iq (.inr hk) j e) ▸ hk)
    obtain ⟨z, hz, u⟩ := ((hp.union hq).countable.dense_compl ℝ).inter_nhds_nonempty
      (o.mem_nhds (up i j))
    let mid := (z, (p i).2)
    obtain ⟨l, L, hl⟩ := isotopic (p := p i) (q := mid)
      (o.sdiff hp.isClosed) (puncture dim o c hp)
      ⟨up i j, nip⟩ ⟨u, fun g => hz (.inl g)⟩ (dp i j) (dp i j)
    obtain ⟨r, S, hr⟩ := isotopic (p := mid) (q := q i)
      (o.sdiff hq.isClosed) (puncture dim o c hq)
      ⟨u, fun g => hz (.inr g)⟩ ⟨uq i j, niq⟩ (dp i j) (dq i j)
    obtain ⟨m, M, hm⟩ := ih (o.sdiff isClosed_singleton)
      (puncture dim o c (finite_singleton z))
      (fun k hk => ⟨up k (.inr hk), fun e => hz (.inl ⟨k, hk, e⟩)⟩)
      (fun k hk => ⟨uq k (.inr hk), fun e => hz (.inr ⟨k, hk, e⟩)⟩)
      (ip.mono (subset_insert ..)) (iq.mono (subset_insert ..))
      (fun k hk => dp k (.inr hk)) (fun k hk => dq k (.inr hk))
    refine ⟨_, (L.mono sdiff_subset).trans ((M.mono sdiff_subset).trans (S.mono sdiff_subset)),
      fun k hk => ?_⟩
    rcases hk with h | h
    · obtain rfl : k = i := h
      filter_upwards [hl, hr, still M mid (fun h => h.2 rfl)] with x a b d
      exact (congrArg (r.f 1) ((congrArg (m.f 1) a).trans d)).trans b
    · filter_upwards [
        still L (p k) (fun g => g.2 ⟨k, h, rfl⟩),
        hm k h,
        still S (q k) (fun g => g.2 ⟨k, h, rfl⟩)] with x a b d
      exact (congrArg (r.f 1) ((congrArg (m.f 1) a).trans b)).trans d

/-- Jet transitivity of compact isotopies in dimension ≥ 2. -/
theorem move {ι : Type*} [Finite ι]
    (o : IsOpen U) (c : IsPreconnected U)
    (p q : ι → E)
    (ip : Injective p) (iq : Injective q)
    (up : ∀ i, p i ∈ U) (uq : ∀ i, q i ∈ U)
    (D : ι → E →L[ℝ] E) (d : ∀ i, 0 < (D i).det) :
    ∃ r : CompactIsotopy (vec E), r.Within U ∧
      ∀ i, r.f 1 (p i) = q i ∧ derivAt (vec E) (vec E) (r.f 1) (p i) = D i ∧
        ∀ᶠ x in 𝓝 (p i), r.f 1 x = q i + D i ((show E from x) - p i) := by
  have e : 0 < (ContinuousLinearMap.id ℝ E).det := by
    change 0 < LinearMap.det (LinearMap.id (R := ℝ) (M := E))
    simp
  obtain ⟨r, w, h⟩ := many_isotopic dim univ finite_univ o c
    (fun i => (p i, .id ℝ E)) (fun i => (q i, D i))
    (fun i _ => up i) (fun i _ => uq i)
    ip.injOn iq.injOn (fun _ _ => e) (fun i _ => d i)
  refine ⟨r, w, fun i => ?_⟩
  have k : (show E → E from ⇑(r.f 1)) =ᶠ[𝓝 (p i)] fun x : E => q i + D i (x - p i) := by
    have t : Tendsto (fun x => x - p i) (𝓝 (p i)) (𝓝 0) := by
      have ct : Continuous (fun x => x - p i) := by fun_prop
      simpa using (ct.continuousAt (x := p i)).tendsto
    filter_upwards [t.eventually (h i trivial)] with x hx
    change r.f 1 (p i + (x - p i)) = _ at hx
    rwa [add_sub_cancel] at hx
  refine ⟨by simpa using k.eq_of_nhds, ?_, k⟩
  have j := ((D i).hasFDerivAt.comp (p i)
    ((hasFDerivAt_id (p i)).sub_const (p i))).const_add (q i)
  erw [d_self]
  exact k.fderiv_eq.trans j.fderiv

end AffineGerms

end

end OAI.Geometry.Skein.FramedFamily
