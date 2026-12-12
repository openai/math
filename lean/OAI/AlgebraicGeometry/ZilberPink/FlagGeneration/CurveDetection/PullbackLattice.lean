module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoordinateMap
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Existence
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange

/-!
# Extending a lattice by pullback
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Polynomial Plain

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι κ : Type} [Fintype ι] [Fintype κ] {P : Plain E ι} {R : Plain E κ}

open Coefficients LogLattice

variable {n : Type} [DecidableEq n] [Fintype n]
  {f : Hom R.H P.H} {i : ι → κ} (a : CoordinateMap f i)

namespace CoordinateMap
variable (K : SplitBundle P.A ι n)

def rack (_ : CoordinateMap f i) (K : SplitBundle P.A ι n) : SplitBundle R.A κ n :=
  { K.map f.ψ with num := Function.extend (Option.map i) (K.map f.ψ).num 0 }

lemma rack_S : (a.rack K).S = (K.map f.ψ).S := rfl
lemma rack_Q : (a.rack K).Q = (K.map f.ψ).Q := rfl
lemma rack_δ : (a.rack K).δ = (K.map f.ψ).δ := rfl

lemma num_on (d) :
    (a.rack K).num (Option.map i d) = (K.map f.ψ).num d :=
  (Option.map_injective a.inj).extend_apply ..

lemma num_off {d} (h : d ∉ Set.range (Option.map i)) :
    (a.rack K).num d = 0 := by
  change Function.extend _ _ _ d = _
  change ¬∃ j, Option.map i j = d at h
  rw [Function.extend,dite_eq_right h]
  rfl

lemma num_none : (a.rack K).num none = (K.map f.ψ).num none :=
  a.num_on K none

lemma top (g r) : (a.rack K).topNum g r = (K.map f.ψ).topNum g r := by
  rw [SplitBundle.topNum,SplitBundle.topNum,a.num_none]; rfl

variable {K} {g h : P.A[X]}

lemma adapted {j} (k : K.Adapted j) : (a.rack K).Adapted j :=
  k.map f.ψ

lemma qdeg {c} (k : K.QDeg c) : (a.rack K).QDeg c :=
  ⟨(k.map f.ψ).deg,(k.map f.ψ).inv⟩

lemma numdeg {d r} (k : K.NumDeg g d r) :
    (a.rack K).NumDeg (g.map f.ψ) d (f.ψ r) where
  top x y := by rw [a.top]; exact (k.map f.ψ).top x y
  base b x y := by
    by_cases e : some b ∈ Set.range (Option.map i)
    · obtain ⟨j,hj⟩ := e
      rw [← hj,a.num_on]
      cases j
      · cases hj
      · exact (k.map f.ψ).base _ _ _
    · rw [a.num_off K e]
      exact Deg.zero

lemma log {M} (k : K.Log g (fun j => P.lineD j g) M) :
    (a.rack K).Log (g.map f.ψ) (fun j => R.lineD j (g.map f.ψ)) (M.map (mapRingHom f.ψ)) := by
  intro d x y
  dsimp only
  by_cases e : d ∈ Set.range (Option.map i)
  · obtain ⟨j,rfl⟩ := e
    rw [a.num_on,a.lineD_on]
    exact k.map f.ψ j x y
  · rw [a.num_off K e,a.lineD_off' e,zero_smul,sub_self,Matrix.zero_apply]
    exact dvd_zero _

lemma regular {j} (mg : g.Monic) (mh : h.Monic)
    (k : K.Regular g h (fun d => P.lineD d g) j) :
    (a.rack K).Regular (g.map f.ψ) (h.map f.ψ) (fun d => R.lineD d (g.map f.ψ)) j where
  adapted := a.adapted k.adapted
  num_deg := by rw [mg.natDegree_map,← map_zero f.ψ]; exact a.numdeg k.num_deg
  q_deg := by rw [mh.natDegree_map]; exact a.qdeg k.q_deg
  log := by
    obtain ⟨M,l,s⟩ := k.log
    refine ⟨_,a.log l,?_⟩
    exact ⟨fun p pg ph => s.clean (p.comp (mapRingHom f.ψ)) pg ph,
      fun p pg ph => s.other (p.comp (mapRingHom f.ψ)) pg ph⟩
