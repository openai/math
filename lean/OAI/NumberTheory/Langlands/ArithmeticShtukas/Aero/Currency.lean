module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Budget
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Purse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Locate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PayrollLimit
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Purse.Warrant
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.CreditLine
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding

/-!
# Velocity guarantee by payroll funded at invoiced prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Lab Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Depot L} {R : RGov g K L}
variable {Ξ : Galaxy g K}
variable (o : Payroll D R Ξ) (c : Multiplier) (s : ℕ)

def wallet : Purse mainU Ξ where
  due q v x z u M := ∀ i, R.PaidAt v s x i →
    (R.hub D x.shape i).Funds z M (o.pay v c x i q.d q.good u)

/-- Exchange law at paid pads. -/
structure Currency (R : RGov g K L) (D : Depot L) : Prop where
  paid {v : Vista g K} {s x} :
    v.OK → Purse.Pal v x s → ∃ i, R.PaidAt v s x i
  bench {v s x i} :
    R.PaidAt v s x i → (R.hub D x.shape i).P.Bench g.clock.totalDim
  exchange {v s x y i j} :
    R.PaidAt v s x i → R.PaidAt v s y j → x ≤ y →
    ∀ {col z w χ M}, Purse.Painted v y col → Invoice col z w →
      IsCharge (C := (R.hub D y.shape j).C.triCat) χ →
      ((R.hub D x.shape i).Funds z M ((R.absInc D v.plain x y i j).pull χ) ↔
        (R.hub D y.shape j).Funds w M χ)


variable [Price.InitialAPI]

lemma Currency.valid (cal : Currency R D)
    (fair : o.Fair) (lim : ∀ q : Pole g K, o.Limit q.d q.good) :
    (wallet o c s).Valid s where
  triangle {_ _ x z} _ _ hz :=
    have tz := (orth x.shape).tube_subset_ctube hz
    { mono := fun h b i hi => (h i hi).mono (cal.bench hi) tz b
      zero := fun _ _ => by rw [map_zero]; exact .zero _ _
      smul := fun h a i hi => by rw [map_smul]; exact (h i hi).smul a
      add := fun h k i hi => by rw [map_add]; exact (h i hi).add (k i hi) }
  entry {q v x y col z w} fresh hx hy le paint bill {u M} _ := by
    constructor
    · intro h j hj
      obtain ⟨i,hi⟩ := cal.paid fresh.vista hx
      have iso := cal.exchange hi hj le (M := M) paint bill (fair.charge hj c q.d q.good u)
      rw [← iso, fair.inc hi hj le]
      exact h i hi
    · intro h i hi
      obtain ⟨j,hj⟩ := cal.paid fresh.vista hy
      rw [← fair.inc hi hj le, cal.exchange hi hj le paint bill (fair.charge hj ..)]
      exact h j hj
  change t ht :=
    ⟨Real.exp _, Real.exp_pos _, by
      intro q v x z w _ _ hz hw fit u M pos h i hi
      rw [mul_comm]
      exact (h i hi).cost (cal.bench hi)
        (x.shape.cone.tube_subset_ctube hz)
        (x.shape.cone.tube_subset_ctube hw) ht.le fit pos.le⟩
  raw q {b} hb e := by
    subst s
    obtain ⟨M,h⟩ := lim q b hb
    refine ⟨max 1 M,one_pos.trans_le (le_max_left ..),fun k v site n hn i hi => ?_⟩
    have call : v.Call q.d k :=
      ⟨site.fresh, site.safe, site.nonneg, site.mono, q.fixes k⟩
    have np : 0 < (n:ℝ) := by positivity
    have paid := h v c k call (site.fits hb) i hi n np
    rw [q.z_eq]
    apply paid.mono (cal.bench hi)
    · exact (orth _).tube_subset_ctube (scale_in (orth _).base_mem np)
    · exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_right ..) (q.amp_pos k v).le)
        (by positivity)

theorem Currency.warrant (cal : Currency R D)
    (fair : o.Fair) (lim : ∀ q : Pole g K, o.Limit q.d q.good)
    {h : ℚ} (hh : 0 < h) :
    (budget o c h).Warrant s := by
  have w := (cal.valid o c s fair lim).warrant
    (fun A => fare A h 1) (fun A => fare_tube A hh one_pos)
  intro q b hb e u
  subst s
  obtain ⟨M,pos,run⟩ := w q hb rfl u
  refine ⟨M,pos,fun k v site n hn i hi => ?_⟩
  rw [← scale_fare]
  exact run k v site n hn i hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
