module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Rays
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-! # Exact-profile tests survive relay changes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch
open Arith ProbabilityTheory BLine Filter
local notation "K(" p ")" => Tilt p (Cp p)

variable [HaveSun] {p : Nat.Primes} {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {a : ∀ i, Row (A i).R.B} {b : Row B.R.B}
  (r : Base.Relay U A B)
  {X : Type} {D : X → X → ℝ} {o : X}
  {x : ∀ i, X → ((A i).prime p).system (a i)} (hx : ∀ i, Plays D o (x i))
include hx

theorem place [∀ i, Full (A i).R] [Carry.Enamel] (q : RowBridge r.p a b) :
    ∃ y : X → (B.prime p).system b, Plays D o y ∧
      ∀ k, (r.prime p).Placed q (x := fun i => x i k) (y := y k) := by
  have hf (k : X) : Frost U (fun i => x i k) := by
    apply frost_of_fixedLaw (μ := gaussianReal 0 (D o k).toNNReal)
      (fun i => (hx i).good _)
    intro i e
    rw [← (hx i).eval o k e,(hx i).zero,LMS.Sections.rep_zero_exact]
  choose y g h using fun k => (r.prime p).place q (hf k)
  refine ⟨y,⟨?_,g,?_,?_⟩,h⟩
  · exact (h o).loc.agree ((r.prime p).loc_zero q) (.of_forall fun i => (hx i).zero)
  · intro k l
    exact tendsto_nhds_unique_of_eventuallyEq (((h k).loc.tendsto_dist (h l).loc).pow 2)
      tendsto_const_nhds (.of_forall fun i => (hx i).dist_sq k l)
  · intro k l e
    obtain ⟨s⟩ := SampleAPI.sample (r.prime p) e
    have hk := (h k).reaches s
    have hl := (h l).reaches s
    have d := tendsto_nhds_unique_of_eventuallyEq ((hk.tendsto_dist hl).pow 2)
      (tendsto_const_nhds (x := D k l)) (.of_forall fun j => by
        simp only [(hx _).dist_eval,(hx _).dist_sq])
    rw [← d]
    exact hk.gaussian hl (.of_forall fun j => by
      rw [(hx _).dist_eval,(hx _).dist_sq,(hx _).eval])

theorem played_place {q : RowBridge r.p a b} {y : X → (B.prime p).system b}
    (hy : Plays D o y) (h : ∀ k, (r.prime p).Placed q (fun i => x i k) (y k))
    (m : ∀ i, Marking (A i)) (hm : ∀ i, (m i).Sound)
    {S : Study K(p)} {V : Set (BLine K(p))} (d : S.Domain V) {u : K(p) → X}
    (hu : ∀ i, Played (m i) (x i) S V u) :
    Played (maxPlace r m) y S V u := by
  have δ (i k l) : dist (x i k) (x i l) = dist (y k) (y l) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [(hx _).dist_sq,hy.dist_sq])
  have N (i k) : dist (x i k) 0 = dist (y k) 0 := by rw [← (hx i).zero,δ,hy.zero]
  obtain ⟨i⟩ := U.f.nonempty_of_neBot
  obtain ⟨M,hM⟩ := (hu i).1.bounded
  have bd : ∃ M, ∀ z, pt z ∈ V → dist (y (u z)) 0 ≤ M := ⟨M,fun z hz => N i _ ▸ hM z hz⟩
  have still : Still V (y ∘ u) := by
    intro z hz
    exact ((hu i).2 z hz).mono fun _ eq => dist_eq_zero.mp
      ((δ i _ _).symm.trans (dist_eq_zero.mpr eq))
  apply hy.played_down d bd still
  intro W sub d' e s
  refine ⟨?_,?_,a,q,(fun j z => ((A j.1).prime p).sections.rep (x j.1 (u z)) j.2),
    ?_, (fun z _ => (h _).reaches s),?_⟩
  · have ht := hy.uniform d bd still
    constructor
    · intro b h'
      obtain ⟨c,hc,C,t⟩ := ht.tail b (sub h')
      exact ⟨c,hc,C,t.mono fun _ g => g e⟩
    · intro z hz c hc C hC
      exact (ht.small z (sub hz) c hc C hC).mono fun _ g => g e
  · simp_rw [hy.rank]
    exact harmOn_const 0
  · exact .of_forall fun j => (hm _ p).anti _ d d' sub _ ((hu j.1).1.mem j.2)
  · constructor
    · intro z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_snd.eventually (still z (sub hz))] with a ha
      have he : x a.1.1 (u z) = x a.1.1 (u a.2) := dist_eq_zero.mp
        ((δ _ _ _).trans (dist_eq_zero.mpr ha.symm))
      simp only [he,rdist_self]
    · intro b hb
      obtain ⟨C,hC⟩ := bd
      refine ⟨C,?_⟩
      have hb' : ∀ᶠ z in b.cn, pt z ∈ V :=
        tendsto_comap.eventually (d.isOpen.eventually_mem (sub hb))
      filter_upwards [tendsto_snd.eventually hb'] with a ha
      apply (BTMetric.rdist_le_dist _ _).trans
      rw [LMS.mass,Real.sqrt_one,one_mul,(hx _).norm_eval,N]
      exact hC _ ha

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch
