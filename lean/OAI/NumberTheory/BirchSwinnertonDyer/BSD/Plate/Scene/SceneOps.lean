module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageOps

/-! Products and local-homeomorphism pullback of complex structures. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

variable {H K L : Type}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L]

namespace Scene

variable {M : Scene X} {N : Scene Y} {P : Scene Z} {Q : Scene W}
variable {x : X} {y : Y} {z : Z}

section Prod

variable (M N)

/-- Product complex structure. -/
@[instance_reducible] def prod : Scene (X × Y) where
  toStage := Stage.prod M.toStage N.toStage
  J p := (M.J p.1).prod (N.J p.2)
  flat p := by
    obtain ⟨E, _, _, _, I, f, g, hf, hr⟩ := M.flat p.1
    obtain ⟨F, _, _, _, J', a, b, ha, hs⟩ := N.flat p.2
    refine ⟨E × F, inferInstance, inferInstance, inferInstance, I.prod J', _, _,
      hf.prod ha, ?_⟩
    filter_upwards [continuousAt_fst.eventually (hf.eventually.and hr),
      continuousAt_snd.eventually (ha.eventually.and hs)]
      with ⟨x, y⟩ ⟨hf, hr⟩ ⟨ha, hs⟩
    erw [hf.smooth.D_prodMap ha.smooth]
    exact fun v => Prod.ext (hr _) (hs _)

theorem prod_stage : (M.prod N).toStage = Stage.prod M.toStage N.toStage := rfl

theorem prod_J (p : X × Y) : (M.prod N).J p = (M.J p.1).prod (N.J p.2) := rfl

theorem prod_salon : (Salon H).prod (Salon K) = Salon (H × K) := rfl

theorem prod_opp : M.opp.prod N.opp = (M.prod N).opp := rfl

@[simp] theorem cdim_prod (p : X × Y) :
    (M.prod N).cdim p = M.cdim p.1 + N.cdim p.2 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Nat.left_distrib, two_cdim, two_cdim, two_cdim, prod_stage, Stage.dim_prod]

theorem hol_fst : (M.prod N).Hol M Prod.fst := by
  refine hol_iff.mpr ⟨M.smooth_fst N.toStage, fun p => ?_⟩
  change ((M.J p.1).prod (N.J p.2)).Respects _ ((M.toStage.prod N.toStage).D _ _ p)
  rw [Stage.D_fst]
  exact Turn.respects_fst _ _

theorem hol_snd : (M.prod N).Hol N Prod.snd := by
  refine hol_iff.mpr ⟨M.smooth_snd N.toStage, fun p => ?_⟩
  change ((M.J p.1).prod (N.J p.2)).Respects _ ((M.toStage.prod N.toStage).D _ _ p)
  rw [Stage.D_snd]
  exact Turn.respects_snd _ _

theorem holAt_fst {p : X × Y} : (M.prod N).HolAt M Prod.fst p :=
  M.hol_fst N p

theorem holAt_snd {p : X × Y} : (M.prod N).HolAt N Prod.snd p :=
  M.hol_snd N p

variable {M N} {f : X → Y} {g : X → Z}

theorem HolAt.prodMk (hf : M.HolAt N f x) (hg : M.HolAt P g x) :
    M.HolAt (N.prod P) (fun x => (f x, g x)) x := by
  refine ⟨hf.smooth.prodMk hg.smooth, ?_⟩
  filter_upwards [hf.eventually, hg.eventually] with z hf hg
  erw [hf.smooth.D_prodMk hg.smooth]
  exact hf.respects.prod hg.respects

theorem HolAt.fst {a : X → Y × Z} (h : M.HolAt (N.prod P) a x) :
    M.HolAt N (fun x => (a x).1) x :=
  h.trans (N.holAt_fst P)

theorem HolAt.snd {a : X → Y × Z} (h : M.HolAt (N.prod P) a x) :
    M.HolAt P (fun x => (a x).2) x :=
  h.trans (N.holAt_snd P)

theorem Hol.prodMk (hf : M.Hol N f) (hg : M.Hol P g) :
    M.Hol (N.prod P) (fun x => (f x, g x)) :=
  fun x => (hf x).prodMk (hg x)

theorem Hol.fst {a : X → Y × Z} (h : M.Hol (N.prod P) a) :
    M.Hol N (fun x => (a x).1) :=
  fun x => (h x).fst

theorem Hol.snd {a : X → Y × Z} (h : M.Hol (N.prod P) a) :
    M.Hol P (fun x => (a x).2) :=
  fun x => (h x).snd

variable {a : Z → W}
theorem HolAt.prodMap (hf : M.HolAt N f x) (ha : P.HolAt Q a z) :
    (M.prod P).HolAt (N.prod Q) (fun p => (f p.1, a p.2)) (x, z) :=
  ((M.hol_fst P (x, z)).trans hf).prodMk ((M.hol_snd P (x, z)).trans ha)

theorem Hol.prodMap (hf : M.Hol N f) (ha : P.Hol Q a) :
    (M.prod P).Hol (N.prod Q) (fun p => (f p.1, a p.2)) :=
  fun p => (hf p.1).prodMap (ha p.2)

theorem LocalIso.prod {g : Y → X} {b : W → Z}
    (hf : M.LocalIso N f g x) (ha : P.LocalIso Q a b z) :
    (M.prod P).LocalIso (N.prod Q) (fun p => (f p.1, a p.2)) (fun p => (g p.1, b p.2)) (x, z) :=
  ⟨hf.toLocalIso.prod ha.toLocalIso, hf.hol.prodMap ha.hol⟩

theorem Map.prod {e : OpenPartialHomeomorph X Y} {e' : OpenPartialHomeomorph Z W}
    (h : M.Map N e) (h' : P.Map Q e') :
    (M.prod P).Map (N.prod Q) (e.prod e') :=
  ⟨fun _ hp => (h.hol hp.1).prodMap (h'.hol hp.2),
   fun _ hp => (h.hol_inv hp.1).prodMap (h'.hol_inv hp.2)⟩

end Prod

section lift

variable [T2Space X] [SecondCountableTopology X]
variable {f : X → Y} (N : Scene Y) (hf : IsLocalHomeomorph f)

/-- Pull back along a local homeomorphism. -/
@[instance_reducible] def lift : Scene X where
  toStage := N.toStage.lift hf
  J x := N.J (f x)
  flat x := by
    obtain ⟨E, _, _, _, I, g, a, hg, hr⟩ := N.flat (f x)
    refine ⟨E, inferInstance, inferInstance, inferInstance, I, _, _,
      (N.localIso_lift hf x).trans hg, ?_⟩
    filter_upwards [hf.continuous.continuousAt.eventually hr] with z hr
    rwa [N.D_fromLift hf (Room E) g z]

theorem lift_stage : (N.lift hf).toStage = N.toStage.lift hf := rfl

theorem lift_J (x : X) : (N.lift hf).J x = N.J (f x) := rfl

theorem lift_opp : N.opp.lift hf = (N.lift hf).opp := rfl

@[simp] theorem cdim_lift (x : X) : (N.lift hf).cdim x = N.cdim (f x) := rfl

theorem hol_lift : (N.lift hf).Hol N f := by
  refine hol_iff.mpr ⟨N.smooth_lift hf, fun x => ?_⟩
  erw [N.D_lift hf x]
  exact (N.J (f x)).respects_id

theorem localIso_lift_of {g : Y → X} (h : LocalHomeo f g x) :
    (N.lift hf).LocalIso N f g x :=
  ⟨N.toStage.localIso_lift_of hf h, N.hol_lift hf x⟩

theorem localIso_lift (x : X) :
    (N.lift hf).LocalIso N f (hf.localInverseAt x) x :=
  N.localIso_lift_of hf (.of_isLocalHomeomorph hf x)

variable (P)

theorem holAt_toLift_iff {g : Z → X} :
    P.HolAt (N.lift hf) g z ↔ ContinuousAt g z ∧
      P.HolAt N (fun z => f (g z)) z :=
  ⟨fun h => ⟨h.continuousAt, h.trans (N.hol_lift hf _)⟩,
   fun h => ((N.localIso_lift hf (g z)).holAt_iff_post h.1).mpr h.2⟩

variable (P : Scene Z)

theorem holAt_fromLift_iff {g : Y → Z} :
    (N.lift hf).HolAt P (fun x => g (f x)) x ↔ N.HolAt P g (f x) :=
  (N.localIso_lift hf x).holAt_iff.symm

end lift

section cut

variable (M) (U : Opens X)

/-- Restriction of a complex manifold to an open subset. -/
@[instance_reducible] def cut : Scene ↥U :=
  letI := M.t2
  letI := M.secondCountable
  M.lift (Stage.cut_homeo U)

@[simp] theorem cdim_cut (x : U) : (M.cut U).cdim x = M.cdim x := rfl

theorem cut_stage : (M.cut U).toStage = M.toStage.cut U := rfl

theorem cut_J (x : U) : (M.cut U).J x = M.J x := rfl

theorem cut_opp : M.opp.cut U = (M.cut U).opp := rfl

theorem localIso_cut_of {g : X → U} {x : U} (h : LocalHomeo Subtype.val g x) :
    (M.cut U).LocalIso M Subtype.val g x := by
  have := M.t2
  have := M.secondCountable
  exact M.localIso_lift_of (Stage.cut_homeo U) h

theorem localIso_cut (x : U) :
    ∃ g, (M.cut U).LocalIso M Subtype.val g x :=
  ⟨_, M.localIso_cut_of U (.of_isLocalHomeomorph (Stage.cut_homeo U) x)⟩

theorem hol_cut : (M.cut U).Hol M Subtype.val := by
  intro x
  obtain ⟨_, h⟩ := M.localIso_cut U x
  exact h.hol

variable (N) (V : Opens Y)

theorem holAt_toCut_iff {f : X → V} :
    M.HolAt (N.cut V) f x ↔ M.HolAt N (fun x => (f x : Y)) x := by
  have := N.t2
  have := N.secondCountable
  change M.HolAt (N.lift (Stage.cut_homeo V)) f x ↔ _
  rw [M.holAt_toLift_iff]
  exact and_iff_right_of_imp fun h =>
    Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr h.continuousAt

theorem hol_toCut_iff {f : X → V} :
    M.Hol (N.cut V) f ↔ M.Hol N (fun x => (f x : Y)) :=
  forall_congr' fun _ => M.holAt_toCut_iff N V

variable (N : Scene Y)

theorem holAt_fromCut_iff {f : X → Y} {x : U} :
    (M.cut U).HolAt N (fun x => f x) x ↔ M.HolAt N f x := by
  obtain ⟨_, h⟩ := M.localIso_cut U x
  exact h.holAt_iff.symm

theorem hol_fromCut_iff {f : X → Y} :
    (M.cut U).Hol N (fun x => f x) ↔ ∀ x ∈ U, M.HolAt N f x :=
  (forall_congr' fun _ => M.holAt_fromCut_iff U N).trans Subtype.forall

end cut

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
