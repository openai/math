module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmoothTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Glob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IntegralBox

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Sing

/-!
Integration of smooth complex forms on smooth cubes.

* `integrateRaw` cochain map into `SmRaw`.
* `integrate` cochain map into `SmCo`.
* Theories: `SmRawTh.integrate`, `SS.integrate`.
-/

open Shape Filter Topology
open scoped ComplexConjugate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Stage X} {B : Stage Y} {f : X → Y}
variable {n : ℕ} {u : (Fin n → ℝ) → X}

private theorem vanishes (hu : (boxRoom n).Smooth A u)
    (a : A.dR) (h : A.dR.part n a = 0) :
    boxIntegral (((boxRoom n).dRPull A hu a).val) = 0 := by
  rw [← boxIntegral_part, ← Stage.dR_part_val, DG.Hom.part_apply₀, h]
  simp

private theorem exists_raw (a : A.dR) :
    ∃ b : SmRaw A ℂ, ∀ k g hg, b (sCube hg) =
      boxIntegral (((boxRoom k).dRPull A (f := g) hg a).val) := by
  refine exists_smRaw _ (fun _ _ _ _ _ h => boxIntegral_pull_congr _ _ h) ?_ ?_
  · intro k g hg i
    refine boxIntegral_pull_update _ _ i (fun x _ => ((delRoom i).trans hg) x) ?_
    intro x _
    apply congrArg g
    funext j
    exact Function.update_of_ne (i.succAbove_ne j) _ _
  · exact ⟨A.dR.supp a, fun k g hg h => vanishes hg a (by simpa using h)⟩

private theorem exists_integration (A : Stage X) :
    ∃ v : A.dR.Hom (SmRaw A ℂ), ∀ a k g hg, v a (sCube hg) =
      boxIntegral (((boxRoom k).dRPull A (f := g) hg a).val) := by
  choose f hf using exists_raw (A := A)
  have h0 : f 0 = 0 :=
    smRaw_ext (by intros; simp only [hf,map_zero,Stage.dR_zero_val,boxIntegral_zero,
      DG.dualOver.zero_apply])
  have ha : ∀ a b, f (a+b) = f a + f b := by
    intro a b
    refine smRaw_ext fun k g hg => ?_
    rw [hf,DG.dualOver.add_apply,hf,hf,map_add]
    exact boxIntegral_add (fun x _ => Stage.dR_good ..) (fun x _ => Stage.dR_good ..)
  refine ⟨DG.Hom.mkZero ⟨⟨f,h0⟩,ha⟩ ?_ ?_,hf⟩
  · change DG.Graded _ _ f
    intro i a h
    refine smRaw_ext fun k g hg => ?_
    rw [DG.dualOver.part_apply,(deg_sCube hg).part]
    split
    · rfl
    · rw [map_zero,hf,vanishes hg _ (h.eq_zero (by omega))]
  · intro a
    change (SmRaw A ℂ).d (f a) = f _
    refine smRaw_ext fun k g hg => ?_
    rw [DG.dualOver.d_apply,hf]
    cases k with
    | zero =>
      rw [d_sCube_zero,map_zero,vanishes]
      rw [DG.part_d,(A.dR_ge (show (↑(0 : ℕ) : ℤ) - 1 < 0 from by decide)).part,map_zero]
    | succ k =>
      rw [d_sCube,map_sum,Stage.dRPull_val,Stage.dR_d_val,
        boxIntegral_pull_d _ (fun x _ => hg x) (fun x _ => Stage.dR_good ..)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_tw,map_sub,hf,hf]
      have sign (n : ℕ) (x : ℂ) : tw n x = (-1)^n * x := by
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ,add_comm,tw_add_apply,tw_one,ih,pow_succ]; ring
      exact sign _ _

/-- Integrate a form on smooth cubical chains. -/
@[no_expose]
def integrateRaw (A : Stage X) : A.dR.Hom (SmRaw A ℂ) :=
  (exists_integration A).choose

theorem integrateRaw_sCube (a : A.dR) (hu : (boxRoom n).Smooth A u) :
    integrateRaw A a (sCube hu) =
      boxIntegral ((boxRoom n).pull A u a.val) :=
  (exists_integration A).choose_spec a _ u hu

private theorem raw_sCube (a : A.dR) (hu : (boxRoom n).Smooth A u) :
    integrateRaw A a (sCube hu) =
      boxIntegral (((boxRoom n).dRPull A hu a).val) :=
  integrateRaw_sCube a hu

theorem integrateRaw_linear (A : Stage X) : (integrateRaw A).Linear ℂ := by
  intro c a
  refine smRaw_ext (fun n u hu => ?_)
  rw [DG.dualOver.smul_apply, raw_sCube, raw_sCube,
    ((boxRoom n).dRPull_linear A hu).map_smul, Stage.dR_smul_val, boxIntegral_smul]
  rfl

theorem integrateRaw_pull (hf : A.Smooth B f) (a : B.dR) :
    integrateRaw A (A.dRPull B hf a) = smRawPull hf ℂ (integrateRaw B a) := by
  refine smRaw_ext (fun n u hu => ?_)
  rw [smRawPull_apply, smPush_sCube, raw_sCube, raw_sCube, Stage.dRPull_dRPull]

theorem integrateRaw_bar (a : A.dR) :
    integrateRaw A (A.dRBar a) =
      (smShape A).rCoeff (starRingEnd ℂ).toAddMonoidHom (integrateRaw A a) := by
  refine smRaw_ext (fun n u hu => ?_)
  rw [rCoeff_apply, raw_sCube, raw_sCube, Stage.dRPull_bar, Stage.dRBar_val, boxIntegral_bar]
  rfl

theorem integrateRaw_zeroOn {a : A.dR} {v : Set X} (h : ∀ x ∈ v, a.val x = 0) :
    rZeroOn v (integrateRaw A a) := by
  refine rZeroOn_sm_iff.mpr fun n u hu hv => ?_
  rw [integrateRaw_sCube, ← boxIntegral_zero n]
  exact boxIntegral_congr fun x hx => by
    rw [Stage.pull_apply, h _ (hv hx), map_zero]
    rfl

theorem integrateRaw_zeroNear {a : A.dR} {x : X} (h : ∀ᶠ y in 𝓝 x, a.val y = 0) :
    rZeroNear x (integrateRaw A a) :=
  ⟨_, h, integrateRaw_zeroOn fun _ h' => h'⟩

theorem integrateRaw_pt {u : (Fin 0 → ℝ) → X} (a : A.dR) (hu : (boxRoom 0).Smooth A u) :
    integrateRaw A a (sCube hu) = Blade.scalar (a.val (u 0)) := by
  rw [integrateRaw_sCube]
  exact boxIntegral_pull_dim_zero ..

theorem integrateRaw_one (A : Stage X) :
    integrateRaw A 1 = (smShape A).rCnst ℂ 1 := by
  refine smRaw_ext (fun n u hu => ?_)
  rw [rCnst_sCube]
  split
  · subst n
    simp [integrateRaw_pt]
  · rw [raw_sCube]
    exact vanishes hu _ (A.dR_deg_one.eq_zero (by omega))

theorem integrateRaw_const (A : Stage X) (c : ℂ) :
    integrateRaw A (c • 1) = (smShape A).rCnst ℂ c := by
  rw [(integrateRaw_linear A).map_smul, integrateRaw_one]
  simpa using ((smShape A).rCnst_smul c (1 : ℂ)).symm

/-! Paths -/

variable {γ : ℝ → X}

/-- A smooth edge. -/
def sEdge (h : (Room ℝ).Smooth A γ) : SmCh A :=
  sCube (((boxRoom 1).smooth_id.apply 0).trans h)

theorem deg_sEdge (h : (Room ℝ).Smooth A γ) : (SmCh A).Deg (-1) (sEdge h) :=
  deg_sCube (n := 1) _

theorem forgetCh_sEdge (h : (Room ℝ).Smooth A γ) :
    forgetCh A (sEdge h) = edge (h.continuous.comp continuous_subtype_val) := by
  rw [sEdge,forgetCh_sCube]
  rfl

theorem forgetCh_injective (A : Stage X) : Function.Injective (forgetCh A) :=
  mapCh_injective _ Function.injective_id

theorem cycle_sEdge (h : (Room ℝ).Smooth A γ) (e : γ 0 = γ 1) :
    (SmCh A).Cycle (sEdge h) := by
  apply forgetCh_injective A
  rw [← DG.Hom.d_apply₀, forgetCh_sEdge, d_edge, map_zero]
  exact sub_eq_zero.mpr (congrArg point e.symm)

theorem integrateRaw_sEdge (a : A.dR) (h : (Room ℝ).Smooth A γ) :
    integrateRaw A a (sEdge h) =
      ∫ t in (0:ℝ)..1, Blade.eval [(1:ℝ)] ((Room ℝ).pull A γ a.val t) := by
  rw [sEdge,integrateRaw_sCube]
  exact boxIntegral_path A _ (fun x _ => h x)

/-- Integrate and pass to local classes. -/
def integrate (A : Stage X) : A.dR.Hom (SmCo A ℂ) :=
  (smQ A ℂ).comp (integrateRaw A)

theorem smQ_integrateRaw (a : A.dR) :
    smQ A ℂ (integrateRaw A a) = integrate A a := rfl

theorem integrate_linear (A : Stage X) : (integrate A).Linear ℂ :=
  (cq_linear _ _ _).comp (integrateRaw_linear A)

theorem integrate_pull (hf : A.Smooth B f) (a : B.dR) :
    integrate A (A.dRPull B hf a) = smPull hf ℂ (integrate B a) := by
  rw [← smQ_integrateRaw, ← smQ_integrateRaw, smPull_smQ, integrateRaw_pull]

theorem integrate_bar (a : A.dR) :
    integrate A (A.dRBar a) =
      (smShape A).cCoeff (starRingEnd ℂ).toAddMonoidHom (integrate A a) := by
  rw [← smQ_integrateRaw, ← smQ_integrateRaw, cCoeff_cq, integrateRaw_bar]

theorem integrate_one (A : Stage X) :
    integrate A 1 = (smShape A).cCnst ℂ 1 := by
  rw [← smQ_integrateRaw, integrateRaw_one, cq_rCnst]

theorem integrate_const (A : Stage X) (c : ℂ) :
    integrate A (c • 1) = (smShape A).cCnst ℂ c := by
  rw [← smQ_integrateRaw, integrateRaw_const, cq_rCnst]

theorem integrate_zeroNear {a : A.dR} {x : X} (h : ∀ᶠ y in 𝓝 x, a.val y = 0) :
    cZeroNear x (integrate A a) :=
  cZeroNear_cq.mpr (integrateRaw_zeroNear h)

end BSD.Plate.Sing

namespace BSD.Plate

namespace SmRawTh

/-- Integration as map of theories. -/
@[instance_reducible]
def integrate : Glob.Hom (SmRawTh ℂ) where
  app X := Sing.integrateRaw X.stage
  natural f a := Sing.integrateRaw_pull f.smooth a

theorem integrate_app (X : StageCat) :
    integrate.app X = Sing.integrateRaw X.stage := rfl

theorem integrate_linear : integrate.Linear ℂ :=
  fun X => Sing.integrateRaw_linear X.stage

theorem integrate_bar :
    integrate.comp Glob.bar =
      (coeff (starRingEnd ℂ).toAddMonoidHom).comp integrate :=
  Theory.Hom.ext fun _ => Sing.integrateRaw_bar

end SmRawTh

namespace SS

/-- Integration as map of theories. -/
@[instance_reducible]
def integrate : Glob.Hom (SS ℂ) where
  app X := Sing.integrate X.stage
  natural f a := Sing.integrate_pull f.smooth a

theorem integrate_app (X : StageCat) :
    integrate.app X = Sing.integrate X.stage := rfl

theorem integrate_linear : integrate.Linear ℂ :=
  fun X => Sing.integrate_linear X.stage

theorem integrate_bar :
    integrate.comp Glob.bar =
      (coeff (starRingEnd ℂ).toAddMonoidHom).comp integrate :=
  Theory.Hom.ext fun _ => Sing.integrate_bar

theorem quotient_integrate :
    (quotient ℂ).comp SmRawTh.integrate = integrate := rfl

end SS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
