import OAI.Geometry.Skein.ColoredLinks
import OAI.Geometry.Skein.FramedCurve.OrientedLoops

/-!
A transverse field admits compatible normal frames along the curve and through isotopies.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Skein TangleCategory

variable {M : OpenManifold 3}

structure DualPair (M : OpenManifold 3) (s : Set M.X) (x : M.X)
    (v w : ModelSpace M) (L : ModelSpace M →L[ℝ] Skein.Euclidean 2) : Prop where
  kill (u) : u ∈ tangent M s x → L u = 0
  firstAxis : L v = firstUnit
  secondAxis : L w = secondAxis

open Classical in
def frameOfNormalPair (M : OpenManifold 3) (s : Set M.X) (v w : M.X → ModelSpace M) :
    Frame M := fun x =>
  if h : x ∈ s ∧ ∃ L, DualPair M s x (v x) (w x) L then
    h.2.choose else 0

variable {s : Set M.X} {x : M.X} {v w : ModelSpace M} {L L' : ModelSpace M →L[ℝ] Skein.Euclidean 2}

lemma DualPair.surj (h : DualPair M s x v w L) : Surjective L :=
  fun y => ⟨y 0 • v +
      y 1 • w, by rw [map_add, map_smul, map_smul, h.firstAxis, h.secondAxis, firstAxis_secondAxis]⟩

lemma DualPair.ne (h : DualPair M s x v w L) : L ≠ 0 := by
  rintro rfl
  exact zero_ne_one (congrArg (fun y : Skein.Euclidean 2 => y 0) h.firstAxis)

lemma InteriorPoint.tangent_dim (m : InteriorPoint M s x) :
    Module.finrank ℝ (tangent M s x) = 1 := by
  obtain ⟨_, _, rfl, i, j⟩ := m
  rw [tangent_imm i j, LinearMap.finrank_range_of_inj i.inj, R.atlas.dim]

lemma InteriorPoint.tangent_ker (m : InteriorPoint M s x)
    (sur : Surjective L) (kill : ∀ u, u ∈ tangent M s x → L u = 0) :
    tangent M s x = LinearMap.ker L.toLinearMap := by
  apply Submodule.eq_of_le_of_finrank_eq kill
  rw [m.tangent_dim]
  have d := L.toLinearMap.finrank_range_add_finrank_ker
  have t : Module.finrank ℝ (Skein.Euclidean 2) = 2 := (TangleCategory.Euclidean 2).atlas.dim
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, t, M.atlas.dim] at d
  omega

lemma DualPair.unique (h : DualPair M s x v w L)
    (k : DualPair M s x v w L') (m : InteriorPoint M s x) :
    L = L' := by
  apply ContinuousLinearMap.ext; intro t
  have a := firstAxis_secondAxis (L t)
  have n : t - ((L t) 0 • v + (L t) 1 • w) ∈ tangent M s x := by
    rw [m.tangent_ker h.surj h.kill]
    show L _ = 0
    rw [map_sub, map_add, map_smul, map_smul, h.firstAxis, h.secondAxis, a, sub_self]
  have j := k.kill _ n
  rw [map_sub, map_add, map_smul, map_smul, k.firstAxis, k.secondAxis, a, sub_eq_zero] at j
  exact j.symm

section
variable {v w : M.X → ModelSpace M}

lemma supp_frameOfNormalPair : TangleCategory.support (frameOfNormalPair M s v w) ⊆ s := by
  intro y h
  by_contra g
  exact h (dite_eq_right fun p => g p.1)

lemma frameOfNormalPair_dual (n : x ∈ s) (h : ∃ L, DualPair M s x (v x) (w x) L) :
    DualPair M s x (v x) (w x) (frameOfNormalPair M s v w x) := by
  rw [frameOfNormalPair, dite_eq_left ⟨n, h⟩]
  exact h.choose_spec

end

variable {k : ℕ} {P : OpenManifold k} {T : Set P.X} {U : P.X → Set M.X}
    {z : P.X × M.X}

variable {v w : P.X × M.X → ModelSpace M}

lemma smooth_normalDeriv {g} {S} (m : z ∈ S)
    (a : VelocityAlong (P.prod M) M Prod.snd v S z)
    (i : SmoothAt (P.prod M) (TangleCategory.Euclidean 2) g z) :
    SmoothGermWithin (P.prod M) (TangleCategory.Euclidean 2) (fun y => normalDeriv M g y (v y)) S
      z := by
  have b := (VelocityAlong.zero smoothAt_fst.smoothGermWithin).pair a
  refine ((b.post m i).vec).congr ?_
  filter_upwards [i.near.filter_mono nhdsWithin_le_nhds]
    with ⟨p, x⟩ h using (h.d_slice _).symm

private lemma dual_prepare (d : LocalFamilyParametrization P M T U z) (m : z ∈ total T U)
    (a : VelocityAlong (P.prod M) M Prod.snd v (total T U) z)
    (b : VelocityAlong (P.prod M) M Prod.snd w (total T U) z)
    (h : ∃ L, DualPair M (U z.1) z.2 (v z) (w z) L) :
    ∃ g, SmoothAt (P.prod M) (TangleCategory.Euclidean 2) g z ∧
      g =ᶠ[𝓝[total T U] z] 0 ∧
      ∀ᶠ y in 𝓝[total T U] z,
        DualPair M (U y.1) y.2 (v y) (w y) (normalDeriv M g y) := by
  obtain ⟨L, h⟩ := h
  obtain ⟨f, s, t, j⟩ := d.flatten m.1 h.kill

  let Q y := planeEnd (normalDeriv M f y (v y)) (normalDeriv M f y (w y))
  have q : Q z = .id ℝ _ := by
    rw [show Q z = planeEnd firstUnit secondAxis by unfold Q; erw [j, h.firstAxis, h.secondAxis]]
    exact planeEnd_eq (.id ℝ _)
  have qb : Bijective (Q z) := q.symm ▸ bijective_id
  have sq := smooth_planeEnd (smooth_normalDeriv m a s) (smooth_normalDeriv m b s)
  obtain ⟨N, u, e⟩ := smooth_inverse sq m qb
  change _ → PlaneEnd at N
  refine ⟨_, smoothAt_action u s, ?_, ?_⟩
  · filter_upwards [t] with y h
    exact (congrArg (N y) h).trans (map_zero _)
  · filter_upwards [self_mem_nhdsWithin,
      s.near.filter_mono nhdsWithin_le_nhds, u.near.filter_mono nhdsWithin_le_nhds,
      eventually_eventually_nhdsWithin.mpr t, e, (sq.continuous m).eventually (bij_near qb)]
      with ⟨p, x⟩ m s u t e r
    change N (p, x) = (Q (p, x)).inverse at e
    have c : f (p, x) = 0 := EventuallyEq.eq_of_nhdsWithin t m
    erw [normalDeriv, d_action u.slice s.slice c, e]
    constructor
    · intro l g
      exact (congrArg _ (normalDeriv_kill m.1 s t l g)).trans (map_zero (Q (p, x)).inverse)
    · exact (congrArg _ (planeEnd_firstAxis ..).symm).trans ((inverse_planeEnd r).1 firstUnit)
    · exact (congrArg _ (planeEnd_secondAxis ..).symm).trans ((inverse_planeEnd r).1 secondAxis)

lemma dual_near (d : LocalFamilyParametrization P M T U z) (m : z ∈ total T U)
    (a : VelocityAlong (P.prod M) M Prod.snd v (total T U) z)
    (b : VelocityAlong (P.prod M) M Prod.snd w (total T U) z)
    (h : ∃ L, DualPair M (U z.1) z.2 (v z) (w z) L) :
    ∀ᶠ y in 𝓝[total T U] z,
      ∃ L, DualPair M (U y.1) y.2 (v y) (w y) L :=
  let ⟨_, _, _, j⟩ := dual_prepare d m a b h
  j.mono fun _ k => ⟨_, k⟩

lemma frameOfNormalPair_frameRegularity (d : ∀ z ∈ total T U, LocalFamilyParametrization P M T U z)
    (m : z ∈ total T U)
    (a : VelocityAlong (P.prod M) M Prod.snd v (total T U) z)
    (b : VelocityAlong (P.prod M) M Prod.snd w (total T U) z)
    (h : ∃ L, DualPair M (U z.1) z.2 (v z) (w z) L) :
    RegularFamilyAt P M T (fun t => frameOfNormalPair M (U t) (curry v t) (curry w t)) z := by
  obtain ⟨g, s, t, k⟩ := dual_prepare (d z m) m a b h
  have u := (d z m).seed m.1 s t ((k.self_of_nhdsWithin m).surj)
  refine ⟨g, s, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp k,
    eventually_nhdsWithin_iff.mp u] with y j e my
  -- On y in support, uniqueness of dual pair.
  have f (n : y.2 ∈ U y.1) :=
    frameOfNormalPair_dual (v := curry v y.1) (w := curry w y.1) n ⟨_, j ⟨my, n⟩⟩
  refine ⟨(e my).trans ⟨fun n => (f n).ne, fun l => supp_frameOfNormalPair l⟩, fun l => ?_⟩
  have n := supp_frameOfNormalPair l
  exact ⟨(f n).surj, (j ⟨my, n⟩).unique (f n) ((d y ⟨my, n⟩).interiorPoint my)⟩

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.Surface Manifold.Cutting Skein TangleCategory

variable {M : OpenManifold 3} {a : Ribbon M}

lemma along_loops [T2Space M.X] {s : Set M.X} (c : ClosedCurve M s)
    (P : M.X → ModelSpace M → Prop)
    (solve : ∀ f : Circle → M.X, EmbeddedArc M .loop f → (∀ x, f x ∈ s) →
      ∃ v, ∀ t, VelocityAlong smoothCircle M f v univ t ∧ P (f t) (v t)) :
    ∃ w, ∀ x ∈ s, VelocityAlong M M id w s x ∧ P x (w x) := by
  obtain ⟨ι, _, f, q, e⟩ := loops c.compact c.interiorPoint
  have m i t : f i t ∈ s := e ▸ mem_iUnion.mpr ⟨i, t, trivial, rfl⟩
  choose v d using fun i => solve (f i) (q.embeddedArc i) (m i)
  let g (x : ι × Circle) := f x.1 x.2
  have inj : InjOn g univ := by
    rintro ⟨i, t⟩ _ ⟨j, u⟩ _ e
    change f i t = f j u at e
    have h : i = j := q.unique (x := f i t) ⟨_, trivial, rfl⟩ ⟨_, trivial, e.symm⟩
    subst j
    exact Prod.ext rfl ((q.embeddedArc i).inj trivial trivial e)
  let w := through univ g (uncurry v)
  have b i t : w (f i t) = v i t :=
    through_eq inj (uncurry v) (mem_univ (i, t))

  refine ⟨w, fun x mx => ?_⟩
  obtain ⟨i, t, _, rfl⟩ := mem_iUnion.mp (e.symm.subset mx)
  have j := (q.embeddedArc i).reg t trivial
  refine ⟨along_desc (s := univ) j ?_ mx ?_, by rw [b]; exact (d i t).2⟩
  · rw [nhdsWithin_univ,
      (c.curveSet.curve _ mx).axis j (Eventually.of_forall (m i))]
  · rw [show w ∘ f i = v i from funext (b i)]
    exact (d i t).1

lemma along_spread [T2Space M.X] [SecondCountableTopology M.X]
    {s : Set M.X} (c : IsCompact s)
    {w} (h : ∀ x ∈ s, VelocityAlong M M id w s x) :
    ∃ v, (∀ x ∈ s, VelocityAlong M M id v univ x) ∧ EqOn v w s := by
  obtain ⟨r, i, _⟩ := smoothThickening_prescribe c (fun _ _ => smoothAt_id) h
    (g := Prod.fst) isClosed_empty (empty_subset _)
    (fun _ m => m.elim) (fun _ m => m.elim)
  exact ⟨_, fun x m => (i x m).1.velocityAlong, fun x m => (i x m).2⟩

section
variable {A : OpenManifold 1} {f : A.X → M.X} {g : A.X × Skein.Euclidean 2 → M.X}
  {u : Orientation.Field (A.prod (TangleCategory.Euclidean 2))} {o : Orientation.Field M} {x : A.X}

lemma dual_tube {s} (h : Tube u o f g x)
    (e : map f (𝓝 x) = 𝓝[s] (f x)) :
    ∃ L, DualPair M s (f x) (normalVelocity M g x)
      (derivAt (A.prod (TangleCategory.Euclidean 2)) M g (x, 0) (0, secondAxis)) L := by
  let r := (LinearEquiv.ofBijective _ h.localDiffeoAt.bij).symm.toContinuousLinearEquiv
  have l : LeftInverse r (derivAt (A.prod (TangleCategory.Euclidean 2)) M g (x, 0)) :=
    LinearEquiv.symm_apply_apply _
  refine ⟨(ContinuousLinearMap.snd ℝ (ModelSpace A) (Skein.Euclidean 2)).comp
      r.toContinuousLinearMap,
    ?_, ?_, congrArg Prod.snd (l _)⟩
  · intro v m
    rw [tangent_imm h.immersionAt e] at m
    obtain ⟨t, rfl⟩ := m
    show (r (derivAt A M f x t)).2 = 0
    erw [← d_congr h.center, h.smoothAt.d_slice_left, l]
  · rw [h.smoothAt.normalVelocity_eq]
    exact congrArg Prod.snd (l _)

lemma along_tube (h : Tube u o f g x) (b : Skein.Euclidean 2) :
    VelocityAlong A M f
      (fun y => derivAt (A.prod (TangleCategory.Euclidean 2)) M g (y, 0) (0, b)) univ x := by
  have l : VelocityAlong A (A.prod (TangleCategory.Euclidean 2)) (fun y => (y, 0))
      (fun _ => (0, b)) univ x :=
    (VelocityAlong.zero smoothAt_id.smoothGermWithin).pair
      (velocityAlong_vec (smoothAt_const _).smoothGermWithin (smoothAt_const _).smoothGermWithin)
  exact (l.post trivial h.smoothAt).congr
    (h.center.filter_mono nhdsWithin_le_nhds) .rfl

end

theorem Ribbon.companion [T2Space M.X] [SecondCountableTopology M.X]
    (o : Orientation.Field M) (a : Ribbon M) :
    ∃ w, ∀ x ∈ a.s, VelocityAlong M M id w univ x ∧
      ∃ L, DualPair M a.s x (a.v x) (w x) L := by
  suffices ∃ w, ∀ x ∈ a.s, VelocityAlong M M id w a.s x ∧
      ∃ L, DualPair M a.s x (a.v x) (w x) L by
    obtain ⟨v, j⟩ := this
    obtain ⟨w, b, c⟩ := along_spread a.compact (fun x m => (j x m).1)
    exact ⟨w, fun x m => ⟨b x m, by rw [c m]; exact (j x m).2⟩⟩
  refine along_loops a.closedCurve (fun x w => ∃ L, DualPair M a.s x (a.v x) w L)
    (fun f h m => ?_)

  have : T2Space smoothCircle.X := inferInstanceAs (T2Space Circle)
  have : SecondCountableTopology smoothCircle.X :=
    inferInstanceAs (SecondCountableTopology Circle)
  have i (t) : ImmersionAt smoothCircle M f t := h.reg _ trivial
  have e t := (a.curveSet.curve _ (m t)).axis (i t) (Eventually.of_forall m)
  have out t : a.v (f t) ∉ range (derivAt smoothCircle M f t) := by
    have g := a.out _ (m t)
    rw [tangent_imm (i t) (e t)] at g
    exact g
  obtain ⟨g, j⟩ := tube (tubular Manifold.Orientation.circleOrientation) o
    (show IsCompact (univ : Set Circle) from isCompact_univ)
    (fun _ _ => i _)
    (fun t _ => (a.along _ (m t)).pre (i t).smoothAt.smoothGermWithin trivial (Eventually.of_forall m))
    (fun t _ => out t)
  refine ⟨_, fun t => ⟨along_tube (j t trivial).1 secondAxis, ?_⟩⟩
  have k := dual_tube (j t trivial).1 (e t)
  rw [(j t trivial).2] at k; exact k

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open TangleCategory Manifold.Cutting

variable {M : OpenManifold 3}

structure Ribbon.NormalizedFrame (a : Ribbon M) (w : Frame M) : Prop where
  supp : TangleCategory.support w = a.s
  firstAxis (x) : x ∈ a.s → w x (a.v x) = firstUnit

lemma Ribbon.NormalizedFrame.compatibleFrame {a : Ribbon M} {w} (h : a.NormalizedFrame w) :
    a.CompatibleFrame w :=
  ⟨h.supp, fun x m => by rw [h.firstAxis _ m]; exact zero_lt_one⟩

section
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X} {a : P.X → Ribbon M}

lemma Ribbon.SmoothFamily.depict [T2Space P.X] [T2Space M.X]
    [SecondCountableTopology M.X]
    (o : Orientation.Field M) (h : Ribbon.SmoothFamily P s a) {p} (_ : p ∈ s) :
    ∃ w, ∀ᶠ q in 𝓝[s] p,
      (a q).NormalizedFrame (w q) ∧ ∀ x, RegularFamilyAt P M s w (q, x) := by
  obtain ⟨b, e⟩ := (a p).companion o
  let v := fun z : P.X × M.X => (a z.1).v z.2
  let u := fun z : P.X × M.X => b z.2
  let U := fun t => (a t).s
  let w := fun t => frameOfNormalPair M (U t) (curry v t) (curry u t)
  let K := total s U
  let G := fun y : P.X × M.X =>
    (∃ L, DualPair M (U y.1) y.2 (v y) (u y) L) ∧
    RegularFamilyAt P M s w y
  have loc (x) : ∀ᶠ y in 𝓝 (p, x), y ∈ K → G y := by
    by_cases n : (p, x) ∈ K
    · have k : VelocityAlong (P.prod M) M Prod.snd u K (p, x) :=
        (e x n.2).1.pre (A := M) (B := M) (C := P.prod M) (v := b)
          (s := univ) (f := id) (z := (p, x)) (g := Prod.snd) smoothAt_snd.smoothGermWithin n (Eventually.of_forall fun _ => trivial)
      have d := dual_near (h.localFamilyParametrization _ n) n (h.along _ n) k (e x n.2).2
      have j :=
        frameOfNormalPair_frameRegularity h.localFamilyParametrization n (h.along _ n) k (e x n.2).2

      filter_upwards [eventually_nhdsWithin_iff.mp d, j.near] with y k q n using ⟨k n, q⟩
    · filter_upwards [h.compact.isClosed.isOpen_compl.eventually_mem n]
        with y e m using (e m).elim
  have next : ∀ᶠ q in 𝓝 p, ∀ x ∈ Prod.snd '' K,
      (q, x) ∈ K → G (q, x) :=
    (h.compact.image continuous_snd).eventually_forall_of_forall_eventually
      fun x _ => loc x
  refine ⟨w, eventually_nhdsWithin_iff.mpr (next.mono fun q j mq => ?_)⟩
  have g x (n : x ∈ (a q).s) : G (q, x) :=
    j x ⟨(q, x), ⟨mq, n⟩, rfl⟩ ⟨mq, n⟩
  have d x (n : x ∈ (a q).s) :=
    frameOfNormalPair_dual (v := curry v q) (w := curry u q) n (g x n).1
  refine ⟨⟨supp_frameOfNormalPair.antisymm (fun _ n => (d _ n).ne),
    fun _ n => (d _ n).firstAxis⟩, fun x => ?_⟩
  by_cases n : x ∈ (a q).s
  · exact (g x n).2
  have m : (q, x) ∉ K := fun h => n h.2
  apply regularFamilyAt_zero.congr
  filter_upwards [self_mem_nhdsWithin, (h.compact.isClosed.isOpen_compl.eventually_mem
        m).filter_mono
    nhdsWithin_le_nhds] with y my e
  exact (zero_of_off (w := w y.1) (fun h => e ⟨my, supp_frameOfNormalPair h⟩)).symm

end

local instance : T2Space R.X := inferInstanceAs (T2Space ℝ)

lemma Ribbon.orient [T2Space M.X] [SecondCountableTopology M.X]
    (o : Orientation.Field M) (a : Ribbon M) :
    ∃ w, CompactFraming M w ∧ a.NormalizedFrame w := by
  obtain ⟨w, h⟩ := (Ribbon.smoothFamily_const (P := R) compact_seg a).depict o seg_zero
  obtain ⟨t, n⟩ := h.self_of_nhdsWithin seg_zero
  exact ⟨_, ⟨fun x => (n x).slice seg_zero, by rw [t.supp]; exact a.compact⟩, t⟩

/-- `Ribbon` motion generated by frame motions with exactly-matched primary vector. -/
def Ribbon.FramedIsotopy (a b : Ribbon M) : Prop :=
  ∃ w, CompactFamily R M seg w ∧ a.NormalizedFrame (w 0) ∧ b.NormalizedFrame (w (1 : ℝ))

lemma Ribbon.Isotopic.framedIsotopy_chain [T2Space M.X] [SecondCountableTopology M.X]
    (o : Orientation.Field M) {a b : Ribbon M} (h : Ribbon.Isotopic a b) :
    Relation.ReflTransGen Ribbon.FramedIsotopy a b := by
  obtain ⟨p, rfl, rfl, r⟩ := h
  let S := fun x y => Relation.ReflTransGen Ribbon.FramedIsotopy (p x) (p y)
  refine (isPreconnected_Icc.induction₂ (fun x y : ℝ => S x y ∧ S y x) ?_
    (fun _ _ _ _ _ _ f g => ⟨f.1.trans g.1, g.2.trans f.2⟩)
    (fun _ _ _ _ => And.symm) seg_zero seg_one).1
  intro t m
  obtain ⟨w, e⟩ := r.depict o m
  obtain ⟨ε, pos, k⟩ := (Metric.mem_nhdsWithin_iff (α := ℝ)).mp e
  let u := Metric.ball t ε ∩ seg
  have mu : t ∈ u := ⟨Metric.mem_ball_self pos, m⟩
  have c : Convex ℝ u := (convex_ball _ _).inter (convex_Icc _ _)
  have step (x y) (mx : x ∈ u) (my : y ∈ u) : S x y := by
    let l := AffineMap.lineMap (k := ℝ) x y
    have i : MapsTo l seg u :=
      fun _ m => c.mapsTo_lineMap mx my m

    refine .single ⟨w ∘ l, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨t, z⟩ n
      have d : SmoothAt R R l t := smoothAt_affine l t
      exact RegularFamilyAt.reparam ((k (i n)).2 z) n d.smoothGermWithin
        (eventually_of_mem self_mem_nhdsWithin (fun _ m => (i m).2))
    · refine ⟨_, r.compact.image continuous_snd, fun t n => ?_⟩
      rw [comp_apply, (k (i n)).1.supp]
      exact fun z h => ⟨(l t, z), ⟨(i n).2, h⟩, rfl⟩
    · rw [comp_apply, show l 0 = x from AffineMap.lineMap_apply_zero ..]
      exact (k mx).1
    · rw [comp_apply, show l 1 = y from AffineMap.lineMap_apply_one ..]
      exact (k my).1
  exact eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t pos))
    (fun _ my => ⟨step _ _ mu ⟨my.2, my.1⟩, step _ _ ⟨my.2, my.1⟩ mu⟩)

end

end OAI.Geometry.Skein.FramedCurve
