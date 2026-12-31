module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPath

/-!
# Temporal regularity and Taylor projection

Auxiliary results for an Rf system on a slab (API).

* If a path solves the equation and satisfies the active spatial
  bounds, it extends off the slab (not necessarily as a solution)
  with smoothness estimates through any fixed order. The physical
  field after an operator of order m has spacetime jets of size
  N^m in coordinates rescaled by 1/N; this works down to order −1,
  needed for the lower slots.
* If trajectories already have full spatial Sobolev regularity and
  the system is standard, the extension can simultaneously be taken
  honestly smooth (`extend_full`, `PathSmooth`). Smooth operator
  families acting on such paths preserve honest smoothness.
* When projecting from a high Galerkin cutoff to the working cap,
  one can also Taylor expand through cubic terms, with small error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

open Micro Ultra
open scoped ContDiff

/-- A compact-time family of arrays with smooth physical synthesis. -/
structure PathSmooth {I : Type} [Fintype I] (u : ℝ → FSeq 3 I) : Prop where
  rapid (t) : VRapid (u t)
  cd : ContDiff ℝ ∞ (fun z : ℝ × V 3 => vsynth (u z.1) z.2)
  vanish : ∃ R : ℝ, ∀ t, R < |t| → u t = 0

section

variable [Freq] {I : Type} [Fintype I] {X : Indices}

/-- A solution extended regularly off the slab. -/
structure RegularSolution (s : Hy (Sys I X)) (u : Hy (ℝ → FSeq 3 I)) : Prop
    extends Solution s u where
  jet {J : Type} [Fintype J] {m : ℝ} {A : Hy (ℝ → FOp 3 I J)}
    {a : Paint} [a.Law] (hm : -1 ≤ m) (hA : ∀ k, OpSmooth m k A a) (z : Hy (ℝ × V 3)) :
    AllJetAt subpow (Freq.N ^ m)
      (fun h : ℝ × V 3 => let y := z + Freq.N⁻¹ • h; vsynth (A y.1 (u y.1)) y.2) 0
  profile_all (t : Hy ℝ) : Profile (u t)
  real_all : Ev (∀ t, vflipConj (u t) = u t)

end

/-- Regularity and Taylor estimates. -/
class RegularityAPI : Prop where
  extend [Freq] [Later] {I : Type} [Fintype I] {X : Indices} {s : Hy (Sys I X)}
    {a : Paint} [a.Law] {u : Hy (ℝ → FSeq 3 I)} (hs : Coat a s) (hu : Solution s u) :
    ∃ v : Hy (ℝ → FSeq 3 I), Ev (Set.EqOn v u (Set.Icc 0 1)) ∧ RegularSolution s v
  extend_full [Freq] [Later] {I : Type} [Fintype I] {X : Indices} {s : Sys I X} {a : Paint} [a.Law]
    {u : Hy (ℝ → FSeq 3 I)} (hs : Coat a s) (hu : Solution s u)
    (hr : Ev (∀ j : ℕ, FitsOn (Set.Icc 0 1) (vsob j) u)) :
    ∃ v : Hy (ℝ → FSeq 3 I),
      Ev (Set.EqOn v u (Set.Icc 0 1)) ∧ RegularSolution s v ∧ Ev (PathSmooth v)
  op {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {a : Paint} [a.Law]
    {u : ℝ → FSeq 3 I} {A : ℝ → FOp 3 I J}
    (hu : PathSmooth u) (hA : ∀ k, OpSmooth m k A a) :
    PathSmooth (fun t => A t (u t))
  taylor [Freq] [Later] {I : Type} [Fintype I] {X : Indices} {a : Paint} [a.Law]
    {s : Hy (Sys I X)}
    {u : Hy (FSeq 3 I)} (hs : Coat a s) (hu : Profile u) (hr : Ev (vflipConj u = u))
    {K : Hy ℝ} (hK : Ev (Freq.N ^ 3 ≤ K)) (t : Hy ℝ) :
    RBall subpow.Little (vsob 0.9)
      (let n := Freq.N
       let J := lpLow (n ^ 2)
       let v := J u
       J (s.gal K t u) - (s.src n t + s.lin n t v + s.q n t v v + s.c n t v v v)) Freq.N⁻¹

namespace PathSmooth

export RegularityAPI (op)

end PathSmooth

/-! ## Extension without changing properties on the slab -/

open Set

variable {I : Type} {X : Indices} {s : Hy (Sys I X)} {u v : Hy (ℝ → FSeq 3 I)}

theorem Solution.congrOn [Freq] (hu : Solution s u) (he : Ev (EqOn v u (Icc 0 1))) :
    Solution s v where
  real := (hu.real.and he).mono fun ⟨h, e⟩ t ht => by rw [e ht]; exact h t ht
  profile t ht :=
    let e := (he.and ht).mono fun ⟨e, ht⟩ => (e ht).symm
    let h := hu.profile t ht
    ⟨fun j => (h.active j).congr e, fun p hp => (h.peak p hp).congr (e.mono fun e => by rw [e])⟩
  deriv := (hu.deriv.and he).mono fun ⟨h, e⟩ =>
    h.congr e.symm (fun _ ht => congrArg (s.F _) (e ht).symm)

namespace Short

local notation "Z" => V 4

theorem avg_congrOn {f f' : Z → ℝ} {z v : Z} (h : legal z v) (e : EqOn f f' domain) :
    avg f z v = avg f' z v := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ ht => e (h _ ht)

theorem avg_pair_congrOn {f f' g g' : Z → ℝ} {z v d : Z}
    (h : legal z v) (h' : legal (z + d) v) (ef : EqOn f f' domain) (eg : EqOn g g' domain) :
    avg (fun x => f x * g (x + d)) z v = avg (fun x => f' x * g' (x + d)) z v := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hx : z + t • v + d ∈ domain := add_right_comm z d (t • v) ▸ h' _ ht
  exact congrArg₂ _ (ef (h _ ht)) (eg hx)

variable [Freq] {σ : Hy ℝ} {f f' g g' : Hy (Z → ℝ)}

theorem Signal.congrOn (h : Signal f) (e : Ev (EqOn f' f domain)) : Signal f' where
  cont := (h.cont.and e).mono fun ⟨hc, e⟩ => hc.congr e
  bound z hz :=
    Budget.Bound.trans (.of_ev_eq ((e.and hz).mono fun ⟨e, hz⟩ => e hz)) (h.bound z hz)

theorem Stable.congrOn (h : Stable σ f) (e : Ev (EqOn f' f domain)) : Stable σ f' := by
  intro z z' v test hc
  refine h test (hc.trans (.of_ev_eq ?_))
  exact ((test.there.and test.here).and e).mono fun ⟨⟨h', h⟩, e⟩ =>
    congrArg₂ _ (avg_congrOn h' e) (avg_congrOn h e)

theorem Pair.congrOn (h : Pair σ f g)
    (ef : Ev (EqOn f' f domain)) (eg : Ev (EqOn g' g domain)) : Pair σ f' g' := by
  intro z z' v d test hc
  refine h test (hc.trans (.of_ev_eq ?_))
  exact (((test.there.and test.there').and (test.here.and test.here')).and (ef.and eg)).mono
    fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ef, eg⟩ =>
      congrArg₂ _ (avg_pair_congrOn a b ef eg) (avg_pair_congrOn c d ef eg)

theorem Quality.congrOn {J : Type} {f f' : Hy (J → Z → ℝ)} (h : Quality σ f)
    (e : ∀ j, Ev (EqOn (f' j) (f j) domain)) : Quality σ f' where
  signal j := (h.signal j).congrOn (e j)
  single j := (h.single j).congrOn (e j)
  pair i j := (h.pair i j).congrOn (e i) (e j)

end Short

theorem Moments.congrOn [Freq] (hu : Moments s u) (he : Ev (EqOn v u (Icc 0 1))) :
    Moments s v := by
  obtain ⟨σ, a, b, h⟩ := hu
  refine ⟨σ, a, b, h.congrOn fun j => he.mono fun e x hx => ?_⟩
  have hx' : v (x 0) = u (x 0) := e hx
  cases j <;> simp only [Sys.readout, hx']

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
