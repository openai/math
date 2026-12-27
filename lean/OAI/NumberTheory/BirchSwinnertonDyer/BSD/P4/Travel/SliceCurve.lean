module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FieldImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey.Through
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpAnalytic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Travel

The logarithmic increment of the image of a path, in the Lie algebra.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section

open BSD.Common TruncPath
open scoped Analytic unitInterval

namespace BSD.P4.Travel

variable {G : GS ℂ} [G.IsSmooth] [G.GeomConnected]
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {a b c : S}
variable (f : C(S, G.pt (.id ℂ)))

lemma cover : IsCoveringMap G.exp := by
  have h := G.isOpenMap_exp.isQuotientMap G.continuous_exp G.surjective_exp_complex
  exact (h.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (isDiscrete_iff_discreteTopology.mpr
      (inferInstanceAs (DiscreteTopology G.lattice)))).isCoveringMap

private def log (x : G.pt (.id ℂ)) : G.exp ⁻¹' {x} :=
  ⟨_,(G.surjective_exp_complex x).choose_spec⟩

def turn (p : Arc a b) : G.Lie :=
  let z := log (f a) (G := G)
  (cover.monodromy (p.map f) z).1 - z.1

lemma exp_turn (p : Arc a b) : G.exp (turn f p) = f b - f a := by
  unfold turn
  exact (map_sub ..).trans (congrArg₂ _ ((cover.monodromy (p.map f) (log (f a))).prop :
    G.exp _ = f b)
    ((log (f a)).prop : G.exp _ = f a))

private lemma lift (p : Path a b) :
    ∃ u : C(I,G.Lie), ∀ t, G.exp (u t) = f (p t) := by
  let z := log (f a)
  obtain ⟨u,h,_⟩ := cover.exists_path_lifts (f.comp p.toContinuousMap) z.1
    ((congrArg f p.source).trans (show G.exp z.1 = f a from z.2).symm)
  exact ⟨_,fun t => congrFun h t⟩

private lemma mono_lift (p : Path a b) (z : G.exp ⁻¹' {f a})
    {u : I → G.Lie} (uc : Continuous u) (h : ∀ t, G.exp (u t) = f (p t)) :
    (cover.monodromy ((.mk p : Arc a b).map f) z).1 - z.1 = u 1 - u 0 := by
  let q := f.comp p.toContinuousMap
  have hz : G.exp z.1 = f a := z.2
  have qs : q 0 = G.exp z.1 := (congrArg f p.source).trans hz.symm
  have eq : (fun t => u t - u 0 + z.1) = cover.liftPath q z.1 qs :=
    (cover.eq_liftPath_iff qs).mpr ⟨by fun_prop, funext fun t => by
      change G.exp _ = f (p t)
      rw [map_add,map_sub,h,h,hz,p.source,sub_add_cancel],by simp⟩
  exact sub_eq_iff_eq_add.mpr (congrFun eq.symm 1)

lemma turn_lift (p : Path a b) {u : I → G.Lie} (uc : Continuous u)
    (h : ∀ t, G.exp (u t) = f (p t)) :
    turn f (.mk p) = u 1 - u 0 :=
  mono_lift f p _ uc h

private lemma via (p : Arc a b) (z : G.exp ⁻¹' {f a}) :
    turn f p = (cover.monodromy (p.map f) z).1 - z.1 := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  obtain ⟨_,h⟩ := lift f p
  rw [turn_lift _ _ (by fun_prop) h, mono_lift _ _ _ (by fun_prop) h]

lemma turn_trans (p : Arc a b) (q : Arc b c) :
    turn f (p.trans q) = turn f p + turn f q := by
  let z := log (f a)
  rw [via f _ z, via f _ z, via f q (cover.monodromy (p.map f) z), map_trans,
    cover.monodromy_trans_apply]
  abel

lemma turn_refl : turn f (.refl a) = 0 := by
  have := turn_trans f (.refl a) (.refl a)
  simpa using this

lemma turn_symm (p : Arc a b) : turn f p.symm = - turn f p := by
  rw [eq_neg_iff_add_eq_zero, ← turn_trans]; simp [turn_refl]

lemma turn_send (j : C(T,S)) {x y : T} (ha : j x = a) (hb : j y = b)
    (p : Arc x y) (g : C(T,G.pt (.id ℂ))) (eq : ∀ t, f (j t) = g t) :
    turn f (send j ha hb p) = turn g p := by
  subst_vars
  obtain rfl : f.comp j = g := ContinuousMap.ext eq
  rw [send_rfl]
  unfold turn
  rw [Path.Homotopic.Quotient.map_comp]

  rfl

lemma turn_nsmul (g : C(S,G.pt (.id ℂ))) (n : ℕ) (h : ∀ s, f s = n • g s)
    (p : Arc a b) : turn f p = n • turn g p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  obtain ⟨u,hu⟩ := lift g p
  rw [turn_lift g p u.continuous hu, smul_sub]
  apply turn_lift (u := fun t => n • u t) (uc := by fun_prop)
  intro; rw [map_nsmul,hu,h]

/-- All periods occur. -/
@[expose] def Full (a : S) : Prop :=
  ∀ x : G.Lie, G.exp x = 0 → ∃ p : Arc a a, turn f p = x

variable {f}

lemma Full.attains [PathConnectedSpace S] (h : Full f a) (x : G.Lie)
    (hx : G.exp x = f b - f a) : ∃ p : Arc a b, turn f p = x := by
  let q : Arc a b := .mk (PathConnectedSpace.somePath ..)
  obtain ⟨p,hp⟩ := h (x - turn f q) (by rw [map_sub, hx, exp_turn, sub_self])
  exact ⟨p.trans q, by rw [turn_trans,hp,sub_add_cancel]⟩

lemma samples (y : G.pt (.id ℂ)) :
    ∃ (α : Type) (_ : Finite α) (_ : Nonempty α) (x : α → G.Lie),
      (∀ i, G.exp (x i) = y) ∧
      ∀ {S : Type} [TopologicalSpace S] (f : C(S,G.pt (.id ℂ))) {a b : S}
        (p : α → Arc a b), (∀ i, turn f (p i) = x i) → Full f a := by
  have fg : G.lattice.toAddSubgroup.FG :=
    G.lattice.fg_iff_addSubgroup_fg.mp (Module.Finite.iff_fg.mp inferInstance)
  obtain ⟨W,hW⟩ := fg
  obtain ⟨z,hz⟩ := G.surjective_exp_complex y
  refine ⟨Option W, inferInstance, inferInstance, fun i => Option.elim i z (fun w => w.val + z), ?_, ?_⟩
  · rintro (_|w)
    · exact hz
    · have h : w.val ∈ G.lattice.toAddSubgroup :=
        hW ▸ AddSubgroup.subset_closure w.2
      change G.exp (w.val + z) = _
      change G.exp w.val = 0 at h
      rw [map_add,h,hz,zero_add]
  · intro T _ f a b p hp
    let H : AddSubgroup G.Lie := {
      carrier := {x | ∃ p : Arc a a, turn f p = x}
      zero_mem' := ⟨_,turn_refl f⟩
      add_mem' := by rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_,turn_trans ..⟩
      neg_mem' := by rintro _ ⟨_,rfl⟩; exact ⟨_,turn_symm ..⟩ }
    change G.lattice.toAddSubgroup ≤ H
    rw [← hW,AddSubgroup.closure_le]
    intro w h
    refine ⟨(p (some ⟨w,h⟩)).trans (p none).symm, ?_⟩
    rw [turn_trans,turn_symm,hp,hp]
    exact add_neg_cancel_right w z

end BSD.P4.Travel

namespace BSD.P4.Travel

open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] {X : Sch K} {G : GS K}
variable (f : X ⟶ G.space)

/-- Analytic realization to the complex group after fixed base change. -/
@[expose] def view (e : K →+* ℂ) : C(X.pt e, (G.bc e).pt (.id ℂ)) :=
  ⟨_, f.continuous_app e⟩

lemma view_geometric (e : K →+* ℂ) (x : X.pts K) :
    view f e (X.geometric e x) = G.map e rfl (f.onPts K x) :=
  f.naturality e rfl x

variable [CharZero K] [G.IsSmooth] [G.FiniteType] (n : ℕ+)

@[expose] def div : Cover X where
  Y := Sch.fiberProd f ((n:ℕ) • 𝟙 G).space
  f := Sch.fiberFst _ _
  etale := MorphismProperty.of_isPullback (Sch.fiberSquare _ _).scheme.flip
    (G.nsmul_etale n (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.2.ne')))
  fin := MorphismProperty.of_isPullback (Sch.fiberSquare _ _).scheme.flip
    (G.nsmul_finite (Nat.cast_ne_zero.mpr n.2.ne'))

variable {a b : X.pts K} (ha : f.onPts _ a = (0:G.pts K))

@[expose] def origin (ha : f.onPts _ a = (0:G.pts K)) : (div f n).fiber a :=
  ⟨⟨(a,(0:G.pts K)), ha.trans (show (n:ℕ) • (0 : G.pts K) = _ from smul_zero _).symm⟩,rfl⟩

variable [IsAlgClosed K] [X.IsAffineCurve] {e : K →+* ℂ}

/-- Follow the division cover. Slightly flexible for changing the base embedding. -/
lemma division (p : SectArc X a b e)
    {H : GS ℂ} [H.IsSmooth] [H.GeomConnected]
    (j : G.pt e →+ H.pt (.id ℂ)) (jc : Continuous j)
    (F : C(X.pt e,H.pt (.id ℂ))) (hF : ∀ x, F x = j (f.app _ x)) :
    j (G.map e rfl ((div f n).walk p (origin f n ha)).1.1.2) =
      H.exp ((n:ℂ)⁻¹ • turn F p) := by
  generalize hz : (div f n).walk _ _ = z
  obtain ⟨q,rfl⟩ := ((div f n).walk_iff ..).mp hz
  let snd : (div f n).Y ⟶ G.space := Sch.fiberSnd ..
  let T : C(_,H.pt (.id ℂ)) := ⟨_,jc.comp (snd.continuous_app e)⟩
  rw [turn_send _ _ _ _ _ (F.comp _) (fun _ => rfl),
    turn_nsmul _ T n, ← Nat.cast_smul_eq_nsmul ℂ _ (turn T q),
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr n.2.ne'), exp_turn]
  · change j (G.map e rfl z.1.1.2) =
      j (G.map e rfl z.1.1.2) - j (G.map e rfl (0:G.pts K))
    rw [map_zero,map_zero,sub_zero]
  · rintro ⟨⟨x,y⟩,hq : f.app _ _ = (n:ℕ) • (_ : G.pt e)⟩
    change F x = _ • j y
    rw [hF,hq,map_nsmul]; rfl

variable [G.GeomConnected]

private lemma hits (h : Full (view f e) (X.geometric e a))
    (z : (div f n).fiber b) :
    ∃ p : SectArc X a b e, (div f n).walk p (origin f n ha) = z := by
  have := curve_pathConnected_impl X e
  rcases z with ⟨⟨⟨x,y⟩,hy⟩,rfl⟩
  change G.pts K at y
  change f.onPts K x = (n:ℕ) • (y : G.pts K) at hy
  obtain ⟨v,hv⟩ := (G.bc e).surjective_exp_complex (G.map e rfl y)
  obtain ⟨p,hp⟩ := h.attains (b:=X.geometric e x) ((n:ℕ) • v) (by
    rw [map_nsmul,hv,view_geometric,view_geometric,ha,hy,map_zero,sub_zero,map_nsmul])
  refine ⟨p,Subtype.ext (Subtype.ext (Prod.ext ((div f n).walk p _).2
    (G.map_injective e rfl ?_)))⟩
  apply (division f n ha p (AddMonoidHom.id _) continuous_id (view f e)
    (fun _ => rfl)).trans
  rw [hp, ← Nat.cast_smul_eq_nsmul ℂ _ v,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr n.2.ne')]
  exact hv

include ha in
/-- Full periods imply all division pullbacks connected. -/
lemma connected (h : Full (view f e) (X.geometric e a)) :
    ConnectedSpace (div f n).Y.scheme.left := by
  let D := div f n
  let o := origin f n ha
  have sub : Set.range (D.Y.support (f:=.id K)) ⊆
      connectedComponent (D.Y.support o.1) := by
    rintro _ ⟨y,rfl⟩
    let z : D.fiber _ := ⟨y,rfl⟩
    obtain ⟨p,hp⟩ := hits f n ha h z
    obtain ⟨q,-⟩ := (D.walk_iff _ _ _).mp hp
    let t := (Quotient.out q).map (D.Y.continuous_support e)
    rw [← Sch.support_map e rfl o.1, ← Sch.support_map e rfl y]
    exact (isPreconnected_range t.continuous).subset_connectedComponent
      ⟨0,t.source⟩ ⟨1,t.target⟩
  have hs := closure_minimal sub isClosed_connectedComponent
  rw [Sch.dense_support.closure_eq] at hs
  rw [connectedSpace_iff_univ, hs.antisymm (Set.subset_univ _)]
  exact isConnected_connectedComponent

end BSD.P4.Travel

end

/-!
## Curve slice

Slice through two points, hitting prescribed tangent and all periods.
Used both in moving tests and in division interpolation.
-/

open BSD.Common TruncPath AlgebraicGeometry CategoryTheory
open Topology Filter
open scoped Analytic unitInterval

namespace BSD.P4.Travel

variable {K : Type} [Field K] {e : K →+* ℂ}

public lemma puncture_witness {X : Sch K} [QuasiSeparated X.scheme.hom]
    {x : ℂ → X.pt e} {z : ℂ} (h : X.AnalyticPtAt x z)
    {U : X.scheme.left.Opens} (hU : IsCompact U.1)
    (hz : ∃ᶠ w in 𝓝 z, X.support (x w) ∈ U) :
    (∃ (p : X.pt (Sch.analyticBase e z)) (g : Sch.analyticRing ℂ z),
      X.analyticFamily e z p =ᶠ[𝓝 z] x ∧ (∀ᶠ w in 𝓝[≠] z, g.1 w ≠ 0) ∧
      (PrimeSpectrum.basicOpen g).1 ⊆ (X.probe p ⁻¹ᵁ U).1)
    ∧ ∀ᶠ w in 𝓝[≠] z, X.support (x w) ∈ U := by
  obtain ⟨p,hp⟩ := h
  have : QuasiCompact (X.probe p ≫ X.scheme.hom) := by
    rw [X.probe_over]
    infer_instance
  have := QuasiCompact.of_comp (X.probe p) X.scheme.hom
  let V := X.probe p ⁻¹ᵁ U
  have hv : IsCompact V.1 := (X.probe p).isCompact_preimage hU
  let s (w : ℂ) := spMap (Sch.analyticEval (K:=ℂ) z w) (IsLocalRing.closedPoint ℂ)
  have eq : ∀ᶠ w in 𝓝 z, s w ∈ V ↔ X.support (x w) ∈ U := by
    filter_upwards [hp] with w hw
    rw [← hw]
    unfold Sch.support Sch.analyticFamily
    rw [Sch.probe_map]
    exact Iff.rfl
  obtain ⟨c,hc,csub⟩ := hv.exists_mapClusterPt_of_frequently
    ((hz.and_eventually eq).mono (fun w ⟨h,r⟩ => r.mpr h))
  obtain ⟨_,⟨g,rfl⟩,hg,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    (V.isOpen.mem_nhds hc)

  change Sch.analyticRing ℂ z at g
  have test (w) : s w ∈ PrimeSpectrum.basicOpen g ↔ g.1 w ≠ 0 := by
    refine (PrimeSpectrum.mem_basicOpen _ _).trans ?_
    change ¬¬ IsUnit (g.1 w) ↔ _
    rw [not_not,isUnit_iff_ne_zero]
  have ne := csub.frequently (PrimeSpectrum.basicOpen g |>.isOpen |>.mem_nhds hg)
  have ha : AnalyticAt ℂ g.1 z := g.2
  have he := ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun t =>
    ne (t.mono fun w hw h => (test w).mp h hw)
  refine ⟨⟨p,g,hp,he,sub⟩, ?_⟩
  filter_upwards [eq.filter_mono nhdsWithin_le_nhds,he] with w hw nw
  exact hw.mp (sub ((test w).mpr nw))

private lemma near {X : Sch K} [QuasiSeparated X.scheme.hom]
    {x : ℂ → X.pt e} {z : ℂ} (h : X.AnalyticPtAt x z)
    {U : X.scheme.left.Opens} (hU : IsCompact U.1)
    (hz : ∃ᶠ w in 𝓝 z, X.support (x w) ∈ U) :
    ∀ᶠ w in 𝓝[≠] z, X.support (x w) ∈ U := by
  exact (puncture_witness h hU hz).2

private lemma line {S : Set ℂ} (h : ∀ z ∈ closure S, S ∈ 𝓝[≠] z) (hne : S.Nonempty) :
    IsPathConnected S := by
  have cl : IsClopen (closure S) := by
    refine ⟨isClosed_closure,isOpen_iff_mem_nhds.mpr fun z hz => ?_⟩
    obtain ⟨t,ht,g⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h z hz)
    refine mem_of_superset ht (fun w hw => ?_)
    rcases eq_or_ne w z with rfl | hne
    · exact hz
    · exact subset_closure (g ⟨hw,hne⟩)
  rw [cl.eq_univ hne.closure] at h
  have ct : Sᶜ.Countable := by
    refine (isLindelof_iff_lindelofSpace.mpr inferInstance).countable_of_isDiscrete ?_
    exact isDiscrete_iff_nhdsNE.mpr (fun z _ => by
      simpa [← disjoint_iff, disjoint_principal_right] using h z trivial)
  simpa using ct.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)

variable {G : GS K} [G.IsSmooth] [G.GeomConnected]

private lemma open_attains (P : G.space.OpenSub) [IsAffine P.obj.scheme.left]
    (a b : P.obj.pt e) (ha : a.1 = (0 : G.pt e))
    (x : (G.bc e).Lie) (hx : (G.bc e).exp x = b.1) :
    ∃ p : Arc a b, turn (view P.ι e) p = x := by
  let y (z : ℂ) : G.pt e := (G.bc e).exp (z • x)
  have start : y 0 = a.1 := by unfold y; rw [ha,zero_smul,map_zero]
  have last : y 1 = b.1 := by unfold y; rw [one_smul,hx]
  have h (z) : G.space.AnalyticPtAt y z :=
    ((G.bc e).analyticPtAt_exp _).comp (analyticAt_id.smul analyticAt_const)
  let S := {z | G.space.support (y z) ∈ P.opens}
  have h0 : 0 ∈ S := (P.contains_local _).mp (start.symm ▸ a.2)
  have h1 : 1 ∈ S := (P.contains_local _).mp (last.symm ▸ b.2)
  have := G.separated_field
  have : QuasiSeparated G.space.scheme.hom :=
    inferInstanceAs (QuasiSeparated G.scheme.hom)
  have hc : IsCompact P.opens.1 := by
    change IsCompact (P.opens : Set G.space.scheme.left)
    rw [← P.range_ι]
    exact isCompact_range P.ι.scheme.left.continuous
  have path := line (S:=S)
    (fun z hz => near (h z) hc (mem_closure_iff_frequently.mp hz)) ⟨_,h0⟩
  obtain ⟨q,hq⟩ := path.joinedIn 0 h0 1 h1

  let p : Path a b := {
    toFun t := ⟨_,(P.contains_local (y (q t))).mpr (hq t)⟩
    continuous_toFun := (P.ι.isOpenEmbedding_app e).isInducing.continuous_iff.mpr
      ((continuous_iff_continuousAt.mpr (fun z => (h z).continuousAt)).comp q.continuous)
    source' := Subtype.ext ((congrArg y q.source).trans start)
    target' := Subtype.ext ((congrArg y q.target).trans last) }
  refine ⟨.mk p, (turn_lift _ p (q.continuous.smul (continuous_const (y:=x)))
    (fun _ => rfl)).trans ?_⟩
  simp

/-- Single slice simultaneously realizing jet, point and full periods. -/
public theorem slice (e : K →+* ℂ) [G.FiniteType]
    (y : G.pts K) (v : G.Lie) :
    ∃ X : Sch K, X.IsAffineCurve ∧
      ∃ (f : X ⟶ G.space) (a b : X.pts K) (p : X.pts (DualNumber K)),
      a ≠ b ∧ f.onPts K a = (0 : G.pts K) ∧ f.onPts K b = y ∧
      X.map (DualNum.proj K) rfl p = a ∧ f.onPts _ p = v.val ∧
      Full (view f e) (X.geometric e a) := by
  obtain ⟨P,⟨_⟩,sub⟩ := G.affineNbhd
    {G.space.support (0:G.pts K), G.space.support y}
    (Set.toFinite _)
  let a : P.obj.pts K := ⟨_,(P.contains_local _).mpr (sub (.inl rfl))⟩
  let b : P.obj.pts K := ⟨_,(P.contains_local _).mpr (sub (.inr rfl))⟩

  have : Smooth G.space.scheme.hom := inferInstanceAs (Smooth G.scheme.hom)
  have : Smooth P.obj.scheme.hom := by rw [← Over.w P.ι.scheme]; infer_instance
  have : IsLocalRing (DualNumber K) := {
    isUnit_or_isUnit_of_add_one h := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
      exact IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg TrivSqZeroExt.fst h) }
  have : IsLocalHom (DualNum.proj K) :=
    ⟨fun _ => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr⟩
  have pv := (P.contains_map_local_iff v.val (DualNum.proj K) rfl).mp
    ((congrArg P.contains v.reduce_eq_zero).mpr a.2)
  obtain ⟨_,_,_,_,ex,test⟩ := samples (G:=G.bc e) (P.obj.geometric e b).1
  choose q hq using fun i => open_attains P
    (P.obj.geometric e a) (P.obj.geometric e b)
    (map_zero (G.map e rfl)) _ (ex i)
  obtain ⟨X,hX,c,d,p,j,hp,hc,hd,hc',hd',r,p0,ne,hr⟩ :=
    Journey.throughPaths P.obj e a b ⟨_,pv⟩ (Subtype.ext v.reduce_eq_zero) q
  refine ⟨X,hX,j ≫ P.ι,c,d,p,ne,
    congrArg Subtype.val hc, congrArg Subtype.val hd, p0, congrArg Subtype.val hp,
    test _ r (fun i => ?_)⟩
  rw [← hq, ← hr]
  exact (turn_send _ _ _ _ _ _ (fun _ => rfl)).symm
end BSD.P4.Travel

end OAI.NumberTheory.BirchSwinnertonDyer
