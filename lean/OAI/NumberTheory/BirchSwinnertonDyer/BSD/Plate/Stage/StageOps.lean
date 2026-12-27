module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Products and local-homeomorphism pullback of smooth structures. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}

section Prod

variable (M N) in
/-- Product of smooth manifolds. Tangent spaces are products. -/
@[instance_reducible] def prod : Stage (X × Y) where
  t2 := by
    have := M.t2
    have := N.t2
    infer_instance
  secondCountable := by
    have := M.secondCountable
    have := N.secondCountable
    infer_instance
  Tx p := M.Tx p.1 × N.Tx p.2
  Model p := M.Model p.1 × N.Model p.2
  finrank_bound := by
    obtain ⟨m, hm⟩ := M.finrank_bound
    obtain ⟨n, hn⟩ := N.finrank_bound
    exact ⟨m+n, fun _ => Module.finrank_prod.trans_le (Nat.add_le_add (hm _) (hn _))⟩
  coord p := Prod.map (M.coord p.1) (N.coord p.2)
  param p := Prod.map (M.param p.1) (N.param p.2)
  dcoord p := (M.dcoord p.1).prodCongr (N.dcoord p.2)
  homeo p := (M.homeo p.1).prod (N.homeo p.2)
  transition p := by
    filter_upwards [continuousAt_fst.eventually (M.transition p.1),
      continuousAt_snd.eventually (N.transition p.2)] with q h1 h2
    exact ⟨h1.1.prodMap h2.1, h1.2.prodMap h2.2⟩

theorem prod_room : (Room E).prod (Room F) = Room (E × F) := rfl

variable (M N) in
@[simp] theorem dim_prod (p : X × Y) :
    (M.prod N).dim p = M.dim p.1 + N.dim p.2 :=
  Module.finrank_prod

variable {f : X → Y} {g : X → Z}

theorem SmoothAt.prodMk (hf : M.SmoothAt N f x) (hg : M.SmoothAt P g x) :
    M.SmoothAt (N.prod P) (fun x => (f x, g x)) x := by
  refine ⟨?_⟩
  filter_upwards [hf.local', hg.local'] with _ h1 h2
  exact ⟨h1.1.prodMk_nhds h2.1, h1.2.prodMk h2.2⟩

theorem SmoothAt.fst {a : X → Y × Z} (h : M.SmoothAt (N.prod P) a x) :
    M.SmoothAt N (fun x => (a x).1) x :=
  ⟨h.local'.mono fun _ hz => ⟨hz.1.fst, hz.2.fst⟩⟩

theorem SmoothAt.snd {a : X → Y × Z} (h : M.SmoothAt (N.prod P) a x) :
    M.SmoothAt P (fun x => (a x).2) x :=
  ⟨h.local'.mono fun _ hz => ⟨hz.1.snd, hz.2.snd⟩⟩

theorem Smooth.prodMk (hf : M.Smooth N f) (hg : M.Smooth P g) :
    M.Smooth (N.prod P) (fun x => (f x, g x)) :=
  fun x => (hf x).prodMk (hg x)

theorem Smooth.fst {a : X → Y × Z} (h : M.Smooth (N.prod P) a) :
    M.Smooth N (fun x => (a x).1) :=
  fun x => (h x).fst

theorem Smooth.snd {a : X → Y × Z} (h : M.Smooth (N.prod P) a) :
    M.Smooth P (fun x => (a x).2) :=
  fun x => (h x).snd

theorem SmoothAt.D_prodMk (hf : M.SmoothAt N f x) (hg : M.SmoothAt P g x) :
    M.D (N.prod P) (fun x => (f x, g x)) x = (M.D N f x).prod (M.D P g x) := by
  have h1 := (hf.in_coord.differentiableAt (by simp)).hasFDerivAt
  have h2 := (hg.in_coord.differentiableAt (by simp)).hasFDerivAt
  ext v
  exact congrArg (fun d : M.Model x →L[ℝ] N.Model (f x) × P.Model (g x) =>
    ((N.prod P).dcoord (f x, g x)).symm (d (M.dcoord x v))) (h1.prodMk h2).fderiv

theorem SmoothAt.DTo_prodMk (hf : M.SmoothAt N f x) (hg : M.SmoothAt P g x)
    (h1 : f x = y) (h2 : g x = z) :
    M.DTo (N.prod P) (fun x => (f x, g x)) x (y, z) =
      (M.DTo N f x y).prod (M.DTo P g x z) := by
  subst y z
  exact hf.D_prodMk hg

variable (M N)

theorem smooth_fst : (M.prod N).Smooth M Prod.fst :=
  (M.prod N).smooth_id.fst

theorem smooth_snd : (M.prod N).Smooth N Prod.snd :=
  (M.prod N).smooth_id.snd

theorem smoothAt_fst {p : X × Y} : (M.prod N).SmoothAt M Prod.fst p :=
  M.smooth_fst N p

theorem smoothAt_snd {p : X × Y} : (M.prod N).SmoothAt N Prod.snd p :=
  M.smooth_snd N p

private theorem D_both (p : X × Y) :
    ((M.prod N).D M Prod.fst p).prod ((M.prod N).D N Prod.snd p) = LinearMap.id :=
  ((M.smooth_fst N p).D_prodMk (M.smooth_snd N p)).symm.trans ((M.prod N).D_id p)

@[simp] theorem D_fst (p : X × Y) :
    (M.prod N).D M Prod.fst p = LinearMap.fst ℝ (M.Tx p.1) (N.Tx p.2) := by
  ext v
  exact congrArg Prod.fst (LinearMap.congr_fun (M.D_both N p) v)

@[simp] theorem D_snd (p : X × Y) :
    (M.prod N).D N Prod.snd p = LinearMap.snd ℝ (M.Tx p.1) (N.Tx p.2) := by
  ext v
  exact congrArg Prod.snd (LinearMap.congr_fun (M.D_both N p) v)

variable {M N} {a : Z → W}

theorem SmoothAt.prodMap (hf : M.SmoothAt N f x) (ha : P.SmoothAt Q a z) :
    (M.prod P).SmoothAt (N.prod Q) (fun p => (f p.1, a p.2)) (x, z) :=
  ((M.smooth_fst P (x, z)).trans hf).prodMk ((M.smooth_snd P (x, z)).trans ha)

theorem Smooth.prodMap (hf : M.Smooth N f) (ha : P.Smooth Q a) :
    (M.prod P).Smooth (N.prod Q) (fun p => (f p.1, a p.2)) :=
  fun p => (hf p.1).prodMap (ha p.2)

theorem LocalIso.prod {g : Y → X} {b : W → Z}
    (hf : M.LocalIso N f g x) (ha : P.LocalIso Q a b z) :
    (M.prod P).LocalIso (N.prod Q) (fun p => (f p.1, a p.2)) (fun p => (g p.1, b p.2)) (x, z) :=
  ⟨(hf.homeo.prod ha.homeo).toNearInv,
   hf.smooth.prodMap ha.smooth, hf.smooth_inv.prodMap ha.smooth_inv⟩

theorem Map.prod {e : OpenPartialHomeomorph X Y} {e' : OpenPartialHomeomorph Z W}
    (h : M.Map N e) (h' : P.Map Q e') :
    (M.prod P).Map (N.prod Q) (e.prod e') :=
  ⟨fun _ hp => (h.smooth hp.1).prodMap (h'.smooth hp.2),
   fun _ hp => (h.smooth_inv hp.1).prodMap (h'.smooth_inv hp.2)⟩

theorem SmoothAt.D_prodMap (hf : M.SmoothAt N f x) (ha : P.SmoothAt Q a z) :
    (M.prod P).D (N.prod Q) (fun p => (f p.1, a p.2)) (x, z) =
      (M.D N f x).prodMap (P.D Q a z) := by
  have h1 := M.smooth_fst P (x, z)
  have h2 := M.smooth_snd P (x, z)
  rw [(h1.trans hf).D_prodMk (h2.trans ha), h1.D_trans hf, h2.D_trans ha, D_fst, D_snd]
  rfl

theorem SmoothAt.DTo_prodMap (hf : M.SmoothAt N f x) (ha : P.SmoothAt Q a z) {w : W}
    (h1 : f x = y) (h2 : a z = w) :
    (M.prod P).DTo (N.prod Q) (Prod.map f a) (x, z) (y, w) =
      (M.DTo N f x y).prodMap (P.DTo Q a z w) := by
  subst y w
  exact hf.D_prodMap ha

end Prod

section lift

variable [T2Space X] [SecondCountableTopology X]
variable {f : X → Y} (N : Stage Y) (hf : IsLocalHomeomorph f)

/-- Pull back along a local homeomorphism. -/
@[instance_reducible] def lift : Stage X where
  t2 := inferInstance
  secondCountable := inferInstance
  Tx x := N.Tx (f x)
  Model x := N.Model (f x)
  finrank_bound := by
    obtain ⟨n, hn⟩ := N.finrank_bound
    exact ⟨n, fun _ => hn _⟩
  coord x := N.coord (f x) ∘ f
  param x := hf.localInverseAt x ∘ N.param (f x)
  dcoord x := N.dcoord (f x)
  homeo x := (LocalHomeo.of_isLocalHomeomorph hf x).trans (N.homeo (f x))
  transition x := by
    filter_upwards [hf.continuous.continuousAt.eventually (N.transition (f x)),
      (LocalHomeo.of_isLocalHomeomorph hf x).eventually,
      hf.continuous.continuousAt.eventually (N.homeo (f x)).eventually]
      with a h1 h2 h3
    constructor
    · apply h1.1.congr_of_eventuallyEq
      exact ((N.homeo (f a)).symm_tendsto.eventually
        (LocalHomeo.of_isLocalHomeomorph hf a).right).mono fun _ => congrArg (N.coord (f x))
    · apply h1.2.congr_of_eventuallyEq
      exact (h3.symm_tendsto.eventually h2.right).mono fun _ => congrArg (N.coord (f a))

@[simp] theorem dim_lift (x : X) : (N.lift hf).dim x = N.dim (f x) := rfl

private theorem lift_germ (x : X) :
    N.coord (f x) ∘ f ∘ (N.lift hf).param x =ᶠ[𝓝 ((N.lift hf).coord x x)] id := by
  exact ((N.homeo (f x)).symm_tendsto.eventually
    (LocalHomeo.of_isLocalHomeomorph hf x).right).mp <|
      (N.homeo (f x)).right.mono fun _ h h' =>
        (congrArg (N.coord (f x)) h').trans h

theorem smooth_lift : (N.lift hf).Smooth N f :=
  fun _ => ⟨.of_forall fun x =>
    ⟨hf.continuous.continuousAt,
     contDiffAt_id.congr_of_eventuallyEq (N.lift_germ hf x)⟩⟩

theorem D_lift (x : X) : (N.lift hf).D N f x = LinearMap.id := by
  rw [D, DTo, (N.lift_germ hf x).fderiv_eq, fderiv_id]
  ext v
  exact (N.dcoord (f x)).symm_apply_apply v

theorem localIso_lift_of {g : Y → X} (h : LocalHomeo f g x) :
    (N.lift hf).LocalIso N f g x := by
  refine ⟨h.toNearInv, N.smooth_lift hf x, ⟨?_⟩⟩
  have hh : N.SmoothAt N (fun y => f (g y)) (f x) :=
    N.smoothAt_id.congr h.right.symm
  filter_upwards [h.cont_inv, hh.local'] with y h1 h2 using ⟨h1, h2.2⟩

theorem localIso_lift (x : X) :
    (N.lift hf).LocalIso N f (hf.localInverseAt x) x :=
  N.localIso_lift_of hf (.of_isLocalHomeomorph hf x)

variable (P)

theorem smoothAt_toLift_iff {g : Z → X} :
    P.SmoothAt (N.lift hf) g z ↔ ContinuousAt g z ∧
      P.SmoothAt N (fun z => f (g z)) z :=
  ⟨fun h => ⟨h.continuousAt, h.trans (N.smooth_lift hf _)⟩,
   fun h => ((N.localIso_lift hf (g z)).smoothAt_iff_post h.1).mpr h.2⟩

theorem DTo_toLift (g : Z → X) (z : Z) (x : X) :
    P.DTo (N.lift hf) g z x = P.DTo N (fun z => f (g z)) z (f x) := rfl

theorem D_toLift (g : Z → X) (z : Z) :
    P.D (N.lift hf) g z = P.D N (fun z => f (g z)) z := rfl

variable (P : Stage Z)

theorem smoothAt_fromLift_iff {g : Y → Z} :
    (N.lift hf).SmoothAt P (fun x => g (f x)) x ↔ N.SmoothAt P g (f x) :=
  (N.localIso_lift hf x).smoothAt_iff.symm

theorem DTo_fromLift (g : Y → Z) (x : X) (z : Z) :
    (N.lift hf).DTo P (fun x => g (f x)) x z = N.DTo P g (f x) z := by
  have he : P.coord z ∘ (fun x => g (f x)) ∘ (N.lift hf).param x
      =ᶠ[𝓝 ((N.lift hf).coord x x)] P.coord z ∘ g ∘ N.param (f x) :=
    ((N.homeo (f x)).symm_tendsto.eventually
      (LocalHomeo.of_isLocalHomeomorph hf x).right).mono fun _ =>
        congrArg (P.coord z ∘ g)
  rw [DTo, DTo, he.fderiv_eq]
  rfl

theorem D_fromLift (g : Y → Z) (x : X) :
    (N.lift hf).D P (fun x => g (f x)) x = N.D P g (f x) :=
  N.DTo_fromLift hf P g x _

end lift

section cut

variable (M) (U : Opens X)

theorem cut_homeo : IsLocalHomeomorph (Subtype.val : U → X) :=
  U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph

/-- Restriction of a smooth manifold to an open subset. -/
@[instance_reducible] def cut : Stage ↥U :=
  letI := M.t2
  letI := M.secondCountable
  M.lift (cut_homeo U)

@[simp] theorem dim_cut (x : U) : (M.cut U).dim x = M.dim x := rfl

theorem localIso_cut_of {g : X → U} {x : U} (h : LocalHomeo Subtype.val g x) :
    (M.cut U).LocalIso M Subtype.val g x := by
  have := M.t2
  have := M.secondCountable
  exact M.localIso_lift_of (cut_homeo U) h

theorem localIso_cut (x : U) :
    ∃ g, (M.cut U).LocalIso M Subtype.val g x :=
  ⟨_, M.localIso_cut_of U (.of_isLocalHomeomorph (cut_homeo U) x)⟩

theorem smooth_cut : (M.cut U).Smooth M Subtype.val := by
  intro x
  obtain ⟨_, h⟩ := M.localIso_cut U x
  exact h.smooth

@[simp] theorem D_cut (x : U) : (M.cut U).D M Subtype.val x = LinearMap.id := by
  have := M.t2
  have := M.secondCountable
  exact M.D_lift (cut_homeo U) x

variable (N) (V : Opens Y)

theorem smoothAt_toCut_iff {f : X → V} :
    M.SmoothAt (N.cut V) f x ↔ M.SmoothAt N (fun x => (f x : Y)) x := by
  have := N.t2
  have := N.secondCountable
  change M.SmoothAt (N.lift (cut_homeo V)) f x ↔ _
  rw [M.smoothAt_toLift_iff]
  exact and_iff_right_of_imp fun h =>
    Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr h.continuousAt

theorem smooth_toCut_iff {f : X → V} :
    M.Smooth (N.cut V) f ↔ M.Smooth N (fun x => (f x : Y)) :=
  forall_congr' fun _ => M.smoothAt_toCut_iff N V

theorem DTo_toCut (f : X → V) (x : X) (y : V) :
    M.DTo (N.cut V) f x y = M.DTo N (fun x => (f x : Y)) x y := rfl

theorem D_toCut (f : X → V) (x : X) :
    M.D (N.cut V) f x = M.D N (fun x => (f x : Y)) x := rfl

variable (N : Stage Y)

theorem smoothAt_fromCut_iff {f : X → Y} {x : U} :
    (M.cut U).SmoothAt N (fun x => f x) x ↔ M.SmoothAt N f x := by
  obtain ⟨_, h⟩ := M.localIso_cut U x
  exact h.smoothAt_iff.symm

theorem smooth_fromCut_iff {f : X → Y} :
    (M.cut U).Smooth N (fun x => f x) ↔ ∀ x ∈ U, M.SmoothAt N f x :=
  (forall_congr' fun _ => M.smoothAt_fromCut_iff U N).trans Subtype.forall

theorem DTo_fromCut (f : X → Y) (x : U) (y : Y) :
    (M.cut U).DTo N (fun x => f x) x y = M.DTo N f x y := by
  have := M.t2
  have := M.secondCountable
  exact M.DTo_fromLift (cut_homeo U) N f x y

theorem D_fromCut (f : X → Y) (x : U) :
    (M.cut U).D N (fun x => f x) x = M.D N f x :=
  M.DTo_fromCut U N f x _

end cut

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
