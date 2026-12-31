module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Stream.Recovery
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

/-! # The limit chart -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {I : Type*} {U : UFrame I}
  {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [CompleteLattice M] [Ranked M]
  {s : I → ℝ} {q : RankLimit U L s M}
  {ι : Type} [Fintype ι] {X Y : Test ι}

omit [Ranked M] in
theorem Chart.supermod_ext (c : Chart M ι) (hx : X ∈ tests ι) :
    Supermodular (c.extD X) := by
  intro x y
  by_cases gx : c.reg x
  · by_cases gy : c.reg y
    · simp [extD,gx,gy,c.reg_sup gx gy,c.reg_inf gx gy,
        ← EReal.coe_add]
      exact c.supermod X hx gx gy
    simp [extD,gy]
  simp [extD,gx]

namespace Stream

variable (S : Stream q ι) [∀ i, CutOK (L i)] [U.CI]

theorem supermod (hx : X ∈ tests ι) : Supermodular (S.cap X) :=
  (q.relaxes_relax _).supermodular (S.cap_ne hx)
    (Eventually.of_forall (fun i => (S.c i).supermod_ext hx))

theorem lattice {x y} (gx : S.Regular x) (gy : S.Regular y) :
    S.Regular (x ⊔ y) ∧ S.Regular (x ⊓ y) := by
  obtain ⟨X,hx⟩ := (tests_cone ι).thick
  simp only [S.regular_iff hx] at *
  apply EReal.add_ne_bot_iff.mp
  have h := EReal.add_ne_bot_iff.mpr ⟨gx,gy⟩
  exact ((bot_lt_iff_ne_bot.mpr h).trans_le (S.supermod (interior_subset hx) x y)).ne'

variable [CutOK M]

def rest : Chart M ι where
  reg := S.Regular
  deg := S.rate
  reg_bot := ⟨_, by simp, S.bot_recovery⟩
  reg_top := ⟨_, by simp, S.top_recovery⟩
  reg_sup gx gy := (S.lattice gx gy).1
  reg_inf gx gy := (S.lattice gx gy).2
  deg_bot := by
    apply LinearMap.ext
    intro X
    have h := S.rate_lim S.bot_recovery X
    rw [show q ⊥ = ⊥ by simp] at h
    apply tendsto_nhds_unique h
    exact tendsto_const_nhds.congr (fun _ => by simp [atCut,Chart.d,Chart.deg_bot])
  deg_sym := by
    rintro _ ⟨a,rfl,ha⟩ X
    apply tendsto_nhds_unique (S.rate_lim ha (sym X))
    refine (S.rate_lim ha X).congr' ?_
    filter_upwards [S.recovery_reg ha] with i hi
    simp [atCut,Chart.d,(S.c i).deg_sym hi]
  bounded X hx := by
    obtain ⟨C,c⟩ := S.cap_upper hx
    exact ⟨C, fun x gx => EReal.coe_le_coe_iff.mp ((S.cap_rate gx hx).ge.trans (c x))⟩
  supermod X hx x y gx gy := by
    obtain ⟨gu,gv⟩ := S.lattice gx gy
    have h := S.supermod hx x y
    rw [S.cap_rate gx hx,S.cap_rate gy hx,S.cap_rate gu hx,S.cap_rate gv hx,
      ← EReal.coe_add, ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h

def capDegree (hx : X ∈ tests ι) : Degree M where
  toFun := S.cap X
  bot := S.cap_bot hx
  top_ne_bot := by rw [S.cap_top hx]; exact S.top_ok hx
  bounded := S.cap_upper hx
  supermod := S.supermod hx
  usc := by
    let := Ranked.metricSpace M
    exact q.usc_relax _

theorem closed : S.rest.Closed := by
  intro X hx
  refine ⟨S.capDegree (interior_subset hx), ?_, ?_⟩
  · exact fun g => S.cap_rate g (interior_subset hx)
  · exact fun g => of_not_not (fun e => g ((S.regular_iff hx _).mpr e))

theorem interior_relax : LimPD q S.c S.rest where
  relax X hx := by
    have : S.rest.extD X = S.cap X := by
      funext y
      rw [Chart.extD]
      split
      · rename_i g; exact (S.cap_rate g (interior_subset hx)).symm
      · rename_i g
        exact (of_not_not (fun e => g ((S.regular_iff hx _).mpr e))).symm
    rw [this]
    exact q.relaxes_relax _

theorem recovery_got {a} (h : S.Recovery a) : Got q S.c S.rest a :=
  ⟨S.recovery_reg h, ⟨a,rfl,h⟩, S.rate_lim h⟩

theorem recover {y} (hy : S.rest.reg y) : ∃ a, q a = y ∧ Got q S.c S.rest a :=
  let ⟨a,e,h⟩ := hy
  ⟨a,e,S.recovery_got h⟩

end Stream
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
