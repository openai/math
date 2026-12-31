module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
public import OAI.NumberTheory.Langlands.RankLimit.Relaxes.Relax
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.RankLimit.RelaxExists

/-!
# Tilted transforms in arithmetic limits

Convergence with varying tilt, via relaxation.
-/

noncomputable section

/-!
## Conformance with the generic relaxation API
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}

theorem ALim.relaxes (l : ALim U R s) (u : UI U A) :
    (l.wideRankLimit u).Relaxes (fun i => (A i).d) (s.bundle (l.bundle u)).d where
  upper X := by
    let a i := (A i).d (X i)
    have t : Tendsto a U.f (𝓝 (Filter.limUnder U.f a)) := (U.ultra.map a).le_nhds_lim
    exact ⟨_, l.upper u X _ t, by simpa using t⟩
  attain Y _ := by
    obtain ⟨X,h,t⟩ := l.lower u Y
    exact ⟨X,h,by simpa using t⟩

theorem Bridge.relaxes {l : ALim U R (Map.id S)} (b : Bridge l.pass A B) :
    b.rankLimit.Relaxes (fun i => (A i).d) B.d where
  upper X := by
    let a i := (A i).d (X i)
    have t : Tendsto a U.f (𝓝 (Filter.limUnder U.f a)) := (U.ultra.map a).le_nhds_lim
    exact ⟨_,(b.Cut_cut X).upper t,by simpa using t⟩
  attain Y _ := by
    obtain ⟨_,h⟩ := b.exists_Cut Y
    obtain ⟨X,h,t⟩ := h.lower
    exact ⟨X,(b.cut_eq_iff ..).mpr h,by simpa using t⟩


/-!
## Tilted transforms converge
-/

open scoped NNReal

theorem ALim.tendsto_tiltSup (l : ALim U R s) (u : UI U A)
    {K : Type*} (J : List K) (X : K → ∀ i, (A i).Cut)
    {c : K → I → ℝ≥0} {d : K → ℝ≥0}
    (hc : ∀ k, Tendsto (fun i => (c k i : ℝ)) U.f (𝓝 (d k : ℝ)))
    {t : I → ℝ} {x : ℝ} (ht : Tendsto t U.f (𝓝 x)) :
    Tendsto (fun i => (A i).tiltSup (J.map fun k => (c k i, X k i)) (t i)) U.f
      (𝓝 ((s.bundle (l.bundle u)).tiltSup
        (J.map fun k => (d k, l.wideCut u (X k))) x)) := by
  let M := s.bundle (l.bundle u)
  have h (J : List K) (Y : ∀ i, (A i).Cut) :
      Tendsto (fun i => (A i).bonus (J.map fun k => (c k i, X k i)) (t i) (Y i)) U.f
        (𝓝 (M.bonus (J.map fun k => (d k, l.wideCut u (X k))) x (l.wideCut u Y))) := by
    induction J with
    | nil =>
      simp only [List.map_nil, Bundle.bonus_nil]
      exact (ht.mul (l.tendsto_rk_wide u Y)).neg
    | cons k J ih =>
      simp only [List.map_cons, Bundle.bonus_cons]
      have hr := l.tendsto_rk_wide u (X k ⊓ Y)
      have e : l.wideCut u (X k ⊓ Y) = _ := map_inf (l.wideRankLimit u) _ _
      rw [e] at hr
      exact ((hc k).mul hr).add ih
  have g := (l.relaxes u).bonus
    (fun i => (A i).bonus (J.map fun k => (c k i, X k i)) (t i))
    (M.bonus (J.map fun k => (d k, l.wideCut u (X k))) x)
    (fun Y => by simpa only [Pi.one_apply, one_mul, wideRankLimit_apply] using h J Y)
  simp_rw [Bundle.tiltSup_eq_bonus]
  simpa only [Pi.one_apply, EReal.coe_one, one_mul] using g.tendsto_iSup

theorem Bridge.tendsto_tiltSup (b : Bridge p A B)
    {K : Type*} (J : List K) {X : K → ∀ i, (A i).Cut} {Y : K → B.Cut}
    (h : ∀ k, b.Cut (X k) (Y k)) {c : K → I → ℝ≥0} {d : K → ℝ≥0}
    (hc : ∀ k, Tendsto (fun i => (c k i : ℝ)) U.f (𝓝 (d k : ℝ)))
    {t : I → ℝ} {x : ℝ} (ht : Tendsto t U.f (𝓝 x)) :
    Tendsto (fun i => (A i).tiltSup (J.map fun k => (c k i, X k i)) (t i)) U.f
      (𝓝 (B.tiltSup (J.map fun k => (d k, Y k)) x)) := by
  choose Z hz₁ hz₂ using h
  let D := J.map fun k => (d k, Z k)
  have e₁ : (p.s.bundle b.mid).tiltSup (J.map fun k => (d k, p.core.wideCut b.ui (X k))) x
      = b.mid.tiltSup D x := by
    simpa only [D, List.map_map, Function.comp_def, hz₁] using p.core.strong b.mid D x
  have e₂ : B.tiltSup (J.map fun k => (d k, Y k)) x = b.mid.tiltSup D x := by
    simp_rw [← hz₂]
    rw [← p.strong]
    simpa only [D, List.map_map, Function.comp_def] using!
      (p.outMap.bundle b.mid).tiltSup_iso B b.iso
        (D.map fun q => (q.1, p.outMap.g.sub q.2)) x
  rw [e₂, ← e₁]
  exact p.core.tendsto_tiltSup b.ui J X hc ht

theorem Bridge.tendsto_tiltSup_nil (b : Bridge p A B)
    {t : I → ℝ} {x : ℝ} (ht : Tendsto t U.f (𝓝 x)) :
    Tendsto (fun i => (A i).tiltSup [] (t i)) U.f (𝓝 (B.tiltSup [] x)) :=
  b.tendsto_tiltSup (K := Unit) [] (fun _ => b.Cut_bot)
    (c := fun _ _ => 0) (d := fun _ => 0) (fun _ => tendsto_const_nhds) ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
