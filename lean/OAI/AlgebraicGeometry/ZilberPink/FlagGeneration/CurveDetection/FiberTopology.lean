module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberMaps
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Topology of families of punctured lines
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open _root_.Topology

lemma continuous_ev {S : Hall} (p : Polynomial S.A) :
    Continuous (fun v : S.Pt × ℂ => ev v.1 v.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,ev_C,ev_X]
    exact ((Sol.continuous_apply _).comp continuous_fst).mul (continuous_snd.pow _)

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

namespace OAI.AlgebraicGeometry.ZilberPink.Plain.Strip

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open _root_.Topology
open FlagGeneration.CurveDetection

variable {E : IntermediateField ℚ ℂ} {ι : Type} [FiniteDimensional ℚ E] [Finite ι]
  {P : Plain E ι} (B : P.Strip)

lemma isOpen_good : IsOpen {v : P.H.Pt × ℂ | B.Good v.1 v.2} :=
  isOpen_ne_fun (continuous_ev (S := P.H) B.poly) continuous_const

lemma continuous_make {X : Type*} [TopologicalSpace X] {s : X → P.H.Pt} {z : X → ℂ}
    (hs : Continuous s) (hz : Continuous z) {h : ∀ x, B.Good (s x) (z x)} :
    Continuous fun x => B.make (s x) (z x) (h x) := by
  apply B.total.continuous_of_coord
  simp only [B.make_coord]
  apply continuous_pi
  rintro (_|i)
  · exact hz
  · exact continuous_pi_iff.mp (P.continuous_coord.comp hs) i

def goodHomeo : B.total.H.Pt ≃ₜ {v : P.H.Pt × ℂ | B.Good v.1 v.2} where
  toFun t := ⟨(B.base.pt t,t B.z),B.good_coord t⟩
  invFun v := B.make _ _ v.prop
  left_inv t := B.make_unique t
  right_inv _ := Subtype.ext (Prod.ext (B.make_base ..) (B.make_z ..))
  continuous_toFun := (B.base.pt.continuous.prodMk (Sol.continuous_apply _)).subtype_mk _
  continuous_invFun := B.continuous_make continuous_subtype_val.fst continuous_subtype_val.snd

lemma isOpenEmbedding_pair :
    IsOpenEmbedding (fun t => (B.base.pt t,t B.z)) :=
  B.isOpen_good.isOpenEmbedding_subtypeVal.comp B.goodHomeo.isOpenEmbedding

lemma finite_bad {p} (h : B.eval p ≠ 0) : {z | ¬B.Good p z}.Finite := by
  classical
  refine (B.eval p).roots.toFinset.finite_toSet.subset (fun z hz => ?_)
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr (not_not.mp hz))

lemma isPathConnected_good {p} (h : B.eval p ≠ 0) :
    IsPathConnected {z | B.Good p z} := by
  rw [← compl_compl {z | _}]
  exact (B.finite_bad h).countable.isPathConnected_compl_of_one_lt_rank (by simp)

lemma eval_ne (t) : B.eval (B.base.pt t) ≠ 0 :=
  fun e => B.good_coord t (by rw [e, Polynomial.eval_zero])

lemma fiber_joined {t u} (h : B.base.pt t = B.base.pt u) :
    JoinedIn {v | B.base.pt v = B.base.pt t} t u := by
  obtain ⟨p,g⟩ := (B.isPathConnected_good (B.eval_ne t)).joinedIn (t B.z) (B.good_coord _)
    (u B.z) (show B.Good _ _ from h.symm ▸ B.good_coord u)
  let q : Path t u :=
    { toFun := fun i => B.make _ _ (g i)
      continuous_toFun := B.continuous_make continuous_const p.continuous
      source' := B.ext_pt (B.make_base ..) ((B.make_z ..).trans p.source)
      target' := B.ext_pt ((B.make_base ..).trans h) ((B.make_z ..).trans p.target) }
  exact ⟨q,fun i => B.make_base _ _ (g i)⟩
