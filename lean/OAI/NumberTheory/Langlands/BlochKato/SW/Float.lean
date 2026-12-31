module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Stock
public import OAI.NumberTheory.Langlands.BlochKato.SW.Profile
import OAI.NumberTheory.Langlands.BlochKato.SW.Knobs.Input
import OAI.NumberTheory.Langlands.BlochKato.SW.Mount
import OAI.NumberTheory.Langlands.BlochKato.SW.GridStock

/-!
# Floating the tests

Sourcing stock. Reduces LowerLaw to the profile law (finite-width
kernel estimates for tapes), insolvency for any valid manifest,
and the numerical certificate theorem.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter
open scoped Classical Topology
open Test

/-- Insolvency for a manifest realizing a win. -/
def InsolvencyLaw : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1}
    {R A : Type} {d : Knobs B} {g : Layout d.input R A} {T : Type}
    {H : Hall B T} {M : Manifest g H}
    [NeZero n] [Fintype T], M.Valid → Win g → H.Insolvent

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} {g : Layout d.input R A}

private lemma seed {D : Deck} {gear : Gear B} {ρ : ℝ → ℝ}
    (tp : Taper g.s.Δ g.s.φ ρ) (v : (manifest g D ρ gear).Valid)
    {δ : ℝ} (pd : 0 < δ) (recovers : Recovers B δ) (dCost : δ⁻¹ ≤ d.input.C) :
    (mount g D ρ gear).Seeded := by
  have sc := v.layout.scale
  obtain ⟨r,e,saved⟩ := v.layout.seed
  let x := (g.band r).lo
  let b := x*g.s.X
  let ca := (g.band r).cap x
  let gross := ca * Real.exp b
  let s : Places g := .inl ⟨r,x,Grid.first v.layout r⟩
  let J := Set.Icc (-b - 3/4*g.s.Δ) (-b - 1/4*g.s.Δ)
  have low : (bin g ρ r x).low = true := by simp [bin,e,cell,bit]
  have p : 0 < ca := ((v.layout.band r).cap_ok _ (Grid.first v.layout r).1).1
  have w := sc.width.1
  have length : volume.real J = g.s.Δ / 2 := by
    unfold J
    rw [Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  refine ⟨δ,pd,recovers,s,rfl,low,
    J.indicator (fun _ => gross),
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne),
    Set.indicator_nonneg (fun _ _ => mul_nonneg p.le (Real.exp_pos _).le),?_,?_⟩
  · rw [v.t,integral_indicator measurableSet_Icc,setIntegral_const,length,
      smul_eq_mul,inv_eq_one_div,div_le_iff₀ sc.t_pos]
    have : δ⁻¹ ≤ g.s.Δ / 2 * (g.s.t * ca * Real.exp b) := dCost.trans saved.le
    rw [inv_eq_one_div, div_le_iff₀ pd] at this
    unfold gross
    linear_combination this
  · intro k z mask
    by_cases h : Patch.rel.y z ∈ J
    · rw [Set.indicator_of_mem h]
      change gross ≤ (bin g ρ r x).depth _ z
      obtain ⟨l,u⟩ := h
      have life : z ∈ (bin g ρ r x).life .rel := by
        refine ⟨rfl,?_,mask⟩
        change (g.band r).side.pitch (Patch.rel.y z) - b ∈ Set.Ico 0 g.s.Δ
        rw [e,Side.pitch]
        constructor <;> linarith
      have depth : (bin g ρ r x).τ (Patch.rel.y z) = ca := by
        change ca * ρ ((g.band r).side.pitch (Patch.rel.y z) - b) = ca
        rw [e,Side.pitch,tp.core,mul_one]
        constructor <;> nlinarith [sc.fraction.2]
      rw [Seat.depth_of life,Seat.h,ite_eq_left low,depth,mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) p.le
    · rw [Set.indicator_of_notMem h]
      exact (v.hall.seat s).nonneg _ _

lemma float (pl : ProfileLaw) (il : InsolvencyLaw)
    (cert : CertificateTheorem) : LowerLaw := by
  intro K _ _ _ n B _ h r radius rad
  have pick (Δ φ : ℝ) : ∃ tax ≥ 1, 0 < Δ → φ ∈ Set.Ioo 0 (1/4) →
      ∃ ρ, Taper Δ φ ρ ∧ Profiled B.C r ρ Δ tax := by
    by_cases c : 0 < Δ ∧ φ ∈ Set.Ioo 0 (1/4)
    · obtain ⟨tax,p,ok⟩ := pl B.C r Δ c.1 φ c.2
      exact ⟨tax,p,fun _ _ => ok⟩
    · exact ⟨1,le_rfl,fun p q => (c ⟨p,q⟩).elim⟩
  choose tax ge profile using pick
  let L := 2 / radius
  obtain ⟨δ,pd,recovery⟩ := h.recovers
  obtain ⟨C,cp,dCost,cost,cap⟩ :
      ∃ C ≥ 1, δ⁻¹ ≤ C ∧ 3 * outside B * L ≤ C ∧ L * bulk n / block n ≤ C := by
    refine ⟨max (max 1 δ⁻¹) (max _ _),
      le_max_of_le_left (le_max_left ..), le_max_of_le_left (le_max_right ..),
      le_max_of_le_right (le_max_left ..),le_max_of_le_right (le_max_right ..)⟩
  let d : Knobs B := ⟨C,tax⟩
  have ok := d.good h cp ge
  obtain ⟨R,A,_,_,g,win⟩ := cert d.input ok
  have sc := win.1.scale
  obtain ⟨ρ,t,f⟩ := profile _ _ sc.width.1 sc.fraction
  obtain ⟨k,v⟩ := Gear.acquire h
  obtain ⟨D,m⟩ := Mount.exists_deck win.1 v t h ok
  have := Mount.finite win.1
  let := Fintype.ofFinite (Places g)
  obtain ⟨drum,age,fits,align⟩ := grid_drum m.hall sc.width.1 f (Mount.grid win.1 k)
  exact ⟨Places g,inferInstance,mount g D ρ k,drum,age,L,{
    sound := m.hall
    fits := fits
    aligned := align
    seeded := seed t m pd recovery dCost
    positive := div_pos (by norm_num) rad
    thick := (mul_div_cancel₀ _ rad.ne').symm.le
    cost := cost.trans (by
      rw [m.t,inv_eq_one_div,le_div_iff₀ sc.t_pos]; exact win.1.small.le)
    cap := by
      rw [mul_comm (block n)]
      exact (div_le_iff₀ (block_pos n)).mp cap
  }, il m win⟩

end OAI.NumberTheory.Langlands.BlochKato.SW
