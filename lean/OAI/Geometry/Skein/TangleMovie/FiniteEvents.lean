import OAI.Geometry.Skein.TangleMovie.ReidemeisterEvents

/-!
Compact subsets of a generic movie surface contain only finitely many stationary points, tangencies
and triple points.
-/

/-! ## Finitely many `ReidemeisterII` and `ReidemeisterIII` events -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

variable {p q r : SpaceTime}

lemma Coincide.symm (d : Coincide p q) : Coincide q p := ⟨d.1.symm, d.2.symm⟩

lemma eventually_not_coincide (d : projectedEvent p ≠ projectedEvent q) :
    ∀ᶠ z in 𝓝 (p, q), ¬ Coincide z.1 z.2 :=
  ((((projectedEvent.continuous.comp continuous_fst).continuousAt.prodMk
    (projectedEvent.continuous.comp continuous_snd).continuousAt (x := (p, q))).eventually
    ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.eventually_mem d))).mono fun _ h g => h g.2

variable {W : FramedSurface}

lemma Tangent.symm (d : Tangent W p q) : Tangent W q p := by
  dsimp only [Tangent] at d ⊢;rw [det_antisymm, d, neg_zero]

lemma eventually_not_tangent (a : RegularPoint W p) (b : RegularPoint W q) (h : ¬ Tangent W p q) :
    ∀ᶠ z in 𝓝 (p, q), z.1 ∈ W.support → z.2 ∈ W.support → ¬ Tangent W z.1 z.2 := by
  obtain ⟨c, e, r⟩ := a.exists_smooth_tangent
  obtain ⟨d, f, s⟩ := b.exists_smooth_tangent
  unfold Tangent at h ⊢
  rw [r.self_of_nhds a.mem, s.self_of_nhds b.mem] at h
  have i : ContinuousAt (fun z : SpaceTime × SpaceTime => det (c z.1) (d z.2)) (p, q) := by
    have u : ContinuousAt (c ∘ Prod.fst) (p, q) := e.self_of_nhds.continuousAt.comp continuousAt_fst
    have v : ContinuousAt (d ∘ Prod.snd) (p, q) := f.self_of_nhds.continuousAt.comp continuousAt_snd
    exact (u.fst.mul v.snd).sub (u.snd.mul v.fst)
  filter_upwards [i.eventually (eventually_ne_nhds h), continuousAt_fst.eventually r,
     continuousAt_snd.eventually s] with z d e k x y
  simpa only [e x, k y] using d

lemma contDiffAt_tangencySystem {f g : TransversePlane→TransversePlane} {t u v r : ℝ}
    (e : ContDiffAt ℝ ∞ f (t, u)) (d : ContDiffAt ℝ ∞ g (t, v)) :
    ContDiffAt ℝ ∞ (tangencySystem f g) (t, u, v, r) := by
  have h := (contDiffAt_fst.prodMk contDiffAt_snd.fst (x := (t, u, v, r)) (𝕜 := ℝ) (n:=∞))
  have i := (contDiffAt_fst.prodMk contDiffAt_snd.snd.fst (x := (t, u, v, r)) (𝕜 := ℝ) (n:=∞))
  exact ((e.comp _ (f := fun x : SpaceTime => (x.1, x.2.1)) h).sub
      (d.comp _ (f := fun x : SpaceTime => (x.1, x.2.2.1)) i)).prodMk
    (((smoothAt_dAlong_single e).comp _ (f := fun x : SpaceTime => (x.1, x.2.1)) h).sub (contDiffAt_snd.snd.snd.smul ((smoothAt_dAlong_single d).comp _ (f := fun x : SpaceTime => (x.1, x.2.2.1)) i)))

lemma SurfaceChart.eventually_of_charts (c d : GenericProjection.SurfaceChart W)
    (P : _root_.OAI.Geometry.Skein.Projection.SpaceTime ×
      _root_.OAI.Geometry.Skein.Projection.SpaceTime → Prop) {u v}
    (e : u ∈ c.domain) (f : v ∈ d.domain)
    (h : ∀ᶠ z in 𝓝 (u, v), z.1 ∈ c.domain→z.2 ∈ d.domain→P (c.parametrization z.1,
          d.parametrization z.2)) :
    ∀ᶠ z in 𝓝 (c.parametrization u, d.parametrization v),
      z.1 ∈ W.support → z.2 ∈ W.support → P z := by
  have i :
      ContinuousAt (fun z => (c.coord z.1, d.coord z.2)) (c.parametrization u,
          d.parametrization v) :=
    (((c.smooth_coord _ e).continuousAt.comp continuousAt_fst (f := Prod.fst)
      (x := (c.parametrization u, d.parametrization v))).prodMk ((d.smooth_coord _ f).continuousAt.comp continuousAt_snd (x := (c.parametrization u, d.parametrization v))))
  filter_upwards [continuousAt_fst.eventually (c.eventually_inverse e),
    continuousAt_snd.eventually (d.eventually_inverse f),
    (i.tendsto.mono_right (le_of_eq (congrArg nhds (Prod.ext (c.left_inv _ e) (d.left_inv _ f))))).eventually h] with z e f h p q
  exact (congrArg P (Prod.ext (e.2 p) (f.2 q) : (_, _) = z)) ▸ h e.1 f.1

lemma SurfaceChart.tangent_iff {c a : GenericProjection.SurfaceChart W} {x y : TransversePlane}
    (i : c.Timed) (j : a.Timed) (k : x ∈ c.domain) (l : y ∈ a.domain) :
    Tangent W (c.parametrization x) (a.parametrization y) ↔ det (d₂ c.projection x)
      (d₂ a.projection y) = 0 := by
  obtain ⟨u, d, e⟩ := i.projectedTangent_eq_smul k
  obtain ⟨v, h, g⟩ := j.projectedTangent_eq_smul l
  unfold Tangent
  rw [e, g, det_smul_left, det_smul_right]
  simp [d, h]

lemma ReidemeisterII.isolated (h : ReidemeisterII W p q) (d : projectedEvent p = projectedEvent q)
    (e : projectedTangent (W.conormal q) ≠ 0) :
    ∀ᶠ z in 𝓝 (p, q), z.1 ∈ W.support→z.2 ∈ W.support→Coincide z.1 z.2→ Tangent W z.1 z.2→z =
      (p, q) := by
  obtain ⟨c, a, t, u, v, r, m, n, i, j, rfl, rfl, k, l⟩ := h
  apply c.eventually_of_charts a _ i j
  have D : d₂ a.projection (t, v) ≠ 0 := by
    obtain ⟨_, _, x⟩ := n.projectedTangent_eq_smul j
    exact fun f => e (by rw [x, f, smul_zero])
  obtain ⟨L, F⟩ : ∃L : TransversePlane→L[ℝ]ℝ, L (d₂ a.projection (t, v)) ≠ 0 := by
    by_contra! i
    exact D (Prod.ext (i (.fst ℝ ℝ ℝ)) (i (.snd ℝ ℝ ℝ)))
  let Z := ((t, u), (t, v))
  let R :=
    fun z : TransversePlane × TransversePlane => L (d₂ c.projection z.1) / L (d₂ a.projection z.2)
  have f : ContinuousAt (fun z => L (d₂ c.projection z)) (t, u) :=
    L.continuous.continuousAt.comp (smoothAt_dAlong_single (c.smooth_projection i)).continuousAt
  have g : ContinuousAt (fun z => L (d₂ a.projection z)) (t, v) :=
    L.continuous.continuousAt.comp (smoothAt_dAlong_single (a.smooth_projection j)).continuousAt
  have U : ContinuousAt R Z :=
    (f.comp continuousAt_fst (x := Z) (f := Prod.fst)).div
      (g.comp continuousAt_snd (x := Z) (f := Prod.snd)) F
  have b:R Z=r:=by simp [R,Z,k,map_smul, mul_div_cancel_right₀ r F]
  have G : Tendsto (fun z : TransversePlane×TransversePlane => (z.1.1, z.1.2, z.2.2, R z))
      (𝓝 Z) (𝓝 (t, u, v, r)) := b ▸
    (continuousAt_fst.fst.prodMk
      (continuousAt_fst.snd.prodMk (continuousAt_snd.snd.prodMk U))).tendsto
  filter_upwards [continuousAt_snd.eventually (g.eventually (eventually_ne_nhds F)),
    G.eventually (isolated_fiber (contDiffAt_tangencySystem (c.smooth_projection i) (a.smooth_projection j)) l)]
  rintro ⟨⟨p, x⟩, s, y⟩ h w i' j' t' r'
  have : p = s := (m _ i').symm.trans ((congrArg Prod.fst t'.2).trans (n _ j'))
  subst s
  obtain ⟨z, e⟩ := smul_of_det_zero ((SurfaceChart.tangent_iff m n i' j').mp r')
     (fun u => h ((congrArg L u).trans (map_zero _)))
  change d₂ c.projection (p, x) = z • d₂ a.projection (p, y) at e
  have k' : c.projection (p, x) = a.projection (p, y) := congrArg Prod.snd t'.2
  have k'' : c.projection (t, u) = a.projection (t, v) := congrArg Prod.snd d
  specialize w (by simp [tangencySystem, k, k', k'', R, e, mul_div_cancel_right₀ z h])
  exact congrArg (fun (p : SpaceTime) => (c.parametrization (p.1, p.2.1),
        a.parametrization (p.1, p.2.2.1))) w

lemma contDiffAt_tripleSystem {f g h : TransversePlane→TransversePlane} {t u v w : ℝ}
    (e : ContDiffAt ℝ ∞ f (t, u)) (d : ContDiffAt ℝ ∞ g (t, v)) (b : ContDiffAt ℝ ∞ h (t, w)) :
    ContDiffAt ℝ ∞ (tripleSystem f g h) (t, u, v, w) := by
  have h := (e.comp _ (f := fun x : SpaceTime => (x.1, x.2.1))
     (contDiffAt_fst.prodMk contDiffAt_snd.fst (x := (t, u, v, w))))
  have i := (contDiffAt_fst.prodMk contDiffAt_snd.snd.fst (x := (t, u, v, w)) (𝕜 := ℝ) (n:=∞))
  have j := (contDiffAt_fst.prodMk contDiffAt_snd.snd.snd (x := (t, u, v, w)) (𝕜 := ℝ) (n:=∞))
  exact (h.sub (d.comp _ (f := fun x : SpaceTime => (x.1, x.2.2.1)) i)).prodMk
    (h.sub (b.comp _ (f := fun x : SpaceTime => (x.1, x.2.2.2)) j))

lemma ReidemeisterIII.isolated (h : ReidemeisterIII W p q r) (d : projectedEvent p =
      projectedEvent q) (k : projectedEvent p = projectedEvent r) :
    ∀ᶠ z in 𝓝 (p, q, r), z.1 ∈ W.support → z.2.1 ∈ W.support → z.2.2 ∈ W.support →
      Coincide z.1 z.2.1 → Coincide z.1 z.2.2 → z = (p, q, r) := by
  obtain ⟨c, a, b, t, u, v, w, m, n, j, U, V, H, rfl, rfl, rfl, i⟩ := h
  let X := (c.parametrization (t, u), a.parametrization (t, v), b.parametrization (t, w))
  let Y : SpaceTime×SpaceTime×SpaceTime→SpaceTime :=
    fun z => ((c.coord z.1).1, (c.coord z.1).2, (a.coord z.2.1).2, (b.coord z.2.2).2)
  have l: Y X=(t,u,v,w) := by simp [Y,X,c.left_inv _ U,a.left_inv _ V,b.left_inv _ H]
  have e : Tendsto Y (𝓝 X) (𝓝 (t, u, v, w)) := by
    refine ContinuousAt.tendsto ?_ |>.mono_right (le_of_eq (congrArg nhds l))
    have u := (c.smooth_coord _ U).continuousAt.comp (x := X) continuousAt_fst
    exact u.fst.prodMk (u.snd.prodMk (((a.smooth_coord _ V).continuousAt.comp (x := X)
      continuousAt_snd.fst).snd.prodMk (((b.smooth_coord _ H).continuousAt.comp (x := X)
      continuousAt_snd.snd).snd)))
  filter_upwards [e.eventually
    (isolated_fiber (contDiffAt_tripleSystem (c.smooth_projection U) (a.smooth_projection V) (b.smooth_projection H)) i),
    continuousAt_fst.eventually (c.eventually_inverse U), continuousAt_snd.fst.eventually (a.eventually_inverse V),
    continuousAt_snd.snd.eventually (b.eventually_inverse H)] with z l F G B x y r g h
  have p := g.2; have q := h.2
  rw [←F.2 x, ←G.2 y] at p
  rw [←F.2 x, ←B.2 r] at q
  rw [c.projectedEvent_eq, a.projectedEvent_eq, m _ F.1, n _ G.1] at p
  rw [c.projectedEvent_eq, b.projectedEvent_eq, m _ F.1, j _ B.1] at q
  simp only [Prod.mk.injEq] at p q
  have R : ∀ y : TransversePlane, (c.coord z.1).1 = y.1 → ((c.coord z.1).1, y.2) = y :=
    fun _ h => Prod.ext h rfl
  specialize l (by
    rw [c.projectedEvent_eq, a.projectedEvent_eq, Prod.mk.injEq] at d
    rw [c.projectedEvent_eq, b.projectedEvent_eq, Prod.mk.injEq] at k
    dsimp only [tripleSystem, Y]
    apply Prod.ext <;> dsimp only
    · rw [R _ p.1, d.2, p.2, sub_self, sub_self]
    rw [R _ q.1, k.2, q.2, sub_self, sub_self])
  have ℓ :=
    congrArg (fun z : SpaceTime => (c.parametrization (z.1, z.2.1), a.parametrization
          (z.1, z.2.2.1),
    b.parametrization (z.1, z.2.2.2))) l
  dsimp only [Y] at ℓ
  rw [R _ p.1, R _ q.1, F.2 x, G.2 y, B.2 r] at ℓ
  exact ℓ

namespace GenericEvents
variable {K : Set SpaceTime} (c : GenericEvents W K) (a : ∀p ∈ K, RegularPoint W p)
  (h : IsCompact K)

def tangencies (W:FramedSurface) (K:Set SpaceTime) := {z:SpaceTime×SpaceTime | z ∈ K×ˢ K ∧ Coincide z.1 z.2 ∧ Tangent W z.1 z.2}

def triplePoints (K:Set SpaceTime) := {z:SpaceTime×SpaceTime×SpaceTime | z ∈ K ×ˢ K ×ˢ K ∧ Coincide z.1 z.2.1 ∧ Coincide z.1 z.2.2 ∧ z.2.1≠z.2.2}

include c a h

omit a h in
lemma cases (i : p ∈ K) :
    Transverse (W.conormal p) planeProjection ∨ projectedTangent (W.conormal p) ≠ 0 ∨
      ReidemeisterI W p := by
  by_cases d : TimeCritical (W.conormal p)
  · exact Or.inl (c.morse _ i d).1
  by_cases g : projectedTangent (W.conormal p) ≠ 0
  · exact Or.inr (.inl g)
  exact Or.inr (.inr (c.cusp _ i (not_ne_iff.mp g) d))

lemma finite_tangencies : (tangencies W K).Finite := by
  refine (finite_of_isolated (B := tangencies W K) (h.prod h) ?_).subset
    fun _ m => ⟨m, m.1⟩
  rintro ⟨p, q⟩ ⟨x, y⟩
  change p ∈ K at x;change q ∈ K at y
  by_cases i : p = q
  · subst q
    suffices f : ∀ᶠ z in 𝓝 (p, p), z ∉ tangencies W K from f.mono fun _ k u => (k u).elim
    rcases (or_assoc ..).mpr (c.cases x) with w|w
    · exact ((a _ x).locally_injective w).mono fun _ k u => k ((a _ u.1.1).mem)
        ((a _ u.1.2).mem) u.2.1
    exact w.not_tangent.mono fun _ k u =>
      k (a _ u.1.1).mem (a _ u.1.2).mem (c.immersed_at_crossing _ u.1.1 _ u.1.2 u.2.1) u.2.1 u.2.2
  by_cases g : projectedEvent p = projectedEvent q
  · by_cases t : Tangent W p q
    · exact ((c.tangency p x q y ⟨i, g⟩ t).isolated g
        (c.immersed_at_crossing q y p x ⟨Ne.symm i, g.symm⟩)).mono fun _ k u =>
         k (a _ u.1.1).mem (a _ u.1.2).mem u.2.1 u.2.2
    exact (eventually_not_tangent (a _ x) (a _ y) t).mono fun _ k u =>
      (k (a _ u.1.1).mem (a _ u.1.2).mem u.2.2).elim
  exact (eventually_not_coincide g).mono fun _ k u => (k u.2.1).elim

lemma finite_triplePoints : (triplePoints K).Finite := by
  refine (finite_of_isolated (B := triplePoints K) (h.prod (h.prod h)) ?_).subset
    fun _ m => ⟨m, m.1⟩
  rintro ⟨p, q, r⟩ ⟨x, y, z⟩
  change p ∈ K at x;change q ∈ K at y;change r ∈ K at z
  by_cases d : projectedEvent p = projectedEvent q
  case neg =>
    exact ((continuousAt_fst.prodMk continuousAt_snd.fst (x := (p, q, r))).eventually
      (eventually_not_coincide d)).mono fun _ k t => (k t.2.1).elim
  by_cases e : projectedEvent p = projectedEvent r
  case neg =>
    exact ((continuousAt_fst.prodMk continuousAt_snd.snd (x := (p, q, r))).eventually
      (eventually_not_coincide e)).mono fun _ k t => (k t.2.2.1).elim

  by_cases i : p = q
  · subst q
    by_cases j : p = r
    · subst r
      rcases (or_assoc ..).mpr (c.cases x) with w|w
      · exact ((continuousAt_fst.prodMk continuousAt_snd.fst (x := (p, p, p))).eventually
          ((a _ x).locally_injective w)).mono
          fun _ k u => (k (a _ u.1.1).mem (a _ u.1.2.1).mem u.2.1).elim
      exact w.not_triple.mono fun _ k u => (u.2.2.2 (k
        (a _ u.1.1).mem (a _ u.1.2.1).mem (a _ u.1.2.2).mem u.2.1 u.2.2.1)).elim
    exact ((continuousAt_fst.prodMk continuousAt_snd.fst (x := (p, p, r))).eventually
          ((a _ x).locally_injective (.inr (c.immersed_at_crossing _ x _ z ⟨j, e⟩)))).mono
          fun _ k u => (k (a _ u.1.1).mem (a _ u.1.2.1).mem u.2.1).elim
  by_cases j : p = r
  · subst r
    exact ((continuousAt_fst.prodMk continuousAt_snd.snd (x := (p, q, p))).eventually
        ((a _ x).locally_injective (.inr (c.immersed_at_crossing _ x _ y ⟨i, d⟩)))).mono
        fun _ k u => (k (a _ u.1.1).mem (a _ u.1.2.2).mem u.2.2.1).elim
  by_cases o : q = r
  · subst r
    exact (continuousAt_snd.eventually
        ((a _ y).locally_injective (.inr (c.immersed_at_crossing _ y _ x ⟨Ne.symm i, d.symm⟩)))).mono
        fun _ k u => (k (a _ u.1.2.1).mem (a _ u.1.2.2).mem
          ⟨u.2.2.2, u.2.1.2.symm.trans u.2.2.1.2⟩).elim
  exact ((c.triple _ x _ y _ z ⟨i, d⟩ ⟨j, e⟩ o).2.isolated d e).mono fun _ k u =>
    k (a _ u.1.1).mem (a _ u.1.2.1).mem (a _ u.1.2.2).mem u.2.1 u.2.2.1

lemma events_finite : (events W K).Finite := by
  apply Set.Finite.image
  refine (((c.finite_zero_tangents a h).union ((c.finite_tangencies a h).image Prod.fst)).union
    ((c.finite_triplePoints a h).image Prod.fst)).subset ?_
  rintro p ⟨m,d|⟨q,e,k⟩|⟨q,e,r,f,k⟩⟩
  · exact .inl (.inl ⟨m, d⟩)
  · exact .inl (.inr ⟨(p, q), ⟨⟨m, e⟩, k⟩, rfl⟩)
  exact .inr ⟨(p, q, r), ⟨⟨m, e, f⟩, k⟩, rfl⟩

end GenericEvents

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection
