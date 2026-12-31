module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimAPI.LimAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Foot
import OAI.Combinatorics.Langlands.RankUltra
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone

/-! # Sealing by restriction from a constant ultralimit -/

universe u

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Combinatorics.Langlands

open Filter Topology

variable {U : UFrame ℕ} {L : Type u} {M : Type*}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {ι : Type} [Fintype ι] {c : Chart L ι}

private lemma constant_limit {d : Chart M ι}
    (q : RankLimit U (fun _ => L) (fun _ => 1) M) (h : LimAll q (fun _ => c) d) :
    ∃ c', Seal U.f c c' ∧ c'.Closed := by
  classical
  let f x := q (fun _ => x)
  have ht : f ⊤ = ⊤ := show q ⊤ = ⊤ by simp
  have gt : d.reg (f ⊤) := by rw [ht]; exact d.reg_top
  have e : Foot f := {
    rank x := tendsto_nhds_unique (q.tendsto_rk _) (by simp)
    inf x y := show q ((fun _ => x) ⊓ (fun _ => y)) = _ by simp [f] }
  have lift (a : ℕ → L) x : q a = f x ↔ Tendsto (fun i => rdist (a i) x) U.f (𝓝 0) := by
    rw [show f x = q (fun _ => x) from rfl, q.eq_iff]
    simp
  refine ⟨e.read d gt,⟨?_,?_,?_,?_⟩,e.closed d gt h.closed⟩
  · intro x hx
    change d.reg (f x)
    by_contra hn
    obtain ⟨t,le,g⟩ := (h.relax _ one_interior).upper (fun _ => x)
    change _ ≤ d.extD _ (f x) at le
    simp [Chart.extD,hn] at le
    simp [le,Chart.extD,hx] at g
  · apply LinearMap.ext; intro X
    change c.d X ⊤ = d.d X (q ⊤)
    exact tendsto_nhds_unique (by simp) (h.top.tendsto X)
  · intro X hx x g a ga lim b hb
    change d.reg (f x) at g
    change d.d X (f x) < b at hb
    rw [← (lift a x).mpr lim] at g hb
    simpa only [one_mul,ga,true_implies] using h.upper X hx a g b hb
  · intro x hx
    obtain ⟨a,ha,g⟩ := h.attain (f x) hx
    let b i := if c.reg (a i) then a i else ⊥
    have v : ∀ᶠ i in U.f, b i = a i := g.regular.mono fun i hi => ite_eq_left hi
    refine ⟨b,fun i => ?_,(lift b x).mp ((q.congr v).trans ha),fun X => ?_⟩
    · unfold b; split
      · assumption
      · exact c.reg_bot
    change Tendsto _ U.f (𝓝 (d.d X (f x)))
    rw [← ha]
    exact (g.tendsto X).congr' (v.mono (fun i hi => by simp [hi]))

public lemma AX.seal [LimAPI.{0,u,u}] (U : UFrame ℕ) [U.CI]
    {κ e} (h : AX c κ e) : ∃ c', Seal U.f c c' ∧ c'.Closed := by
  have : RankUltraBound U (fun _ => L) (fun _ => 1) :=
    .of_top (.of_forall fun _ => zero_le_one)
      ⟨_,.of_forall fun _ => le_rfl⟩
  obtain ⟨d,g⟩ := LimAPI.bdd (RankUltra.lim U (fun _ => L) (fun _ => 1))
    (fun _ => one_pos) (fun _ => h)
    (fun _ _ _ _ => ⟨_,.of_forall fun _ => le_rfl⟩)
    (fun _ _ => ⟨_,.of_forall fun _ => le_rfl⟩)
  exact constant_limit _ g

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
