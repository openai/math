module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Hecke
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler.Expansion
import OAI.AlgebraicGeometry.ZilberPink.Boundary.Spread

/-!
# Fourier-Jacobi family fits the Mahler trick
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
open OAI.NumberTheory.Transcendence Analytic Groups
open Jacobi Pink PurePeriod AG
open Set Filter _root_.Topology Matrix
open scoped Matrix.Norms.Operator Plot PointedDomain

variable {s : System} {J S B : PointedDomain} {KJ : J.Level} {KS : S.Level} {KB : B.Level}
  (c : Table s J S B KJ KS KB)

variable [DomainLaws] [PureDomainLaws] [QForm (B.Base s KB)] (F : Forms c.venue)

open Mahler PowerSeries
variable [QForm (S.Base s KS)]

/-- Marked points defined over qbar. -/
structure Marks (_ : Table s J S B KJ KS KB) : Prop where
  small (y : S.Base s KS) : S.CM y → QPt y
  big (x : B.Base s KB) : B.CM x → QPt x

lemma tidy (m : c.Marks) {y v j n} (b : c.basisVec F (c.zero y) v)
    (pin : c.C F j n (c.zero y) = v) (p) :
    Tidy (fld (S.proj s KS y)) (T (c.bars F y v p)) := by
  let f := c.solo F (c.zero y) v j
  have one : coeff n (T f) = 1 := by
    apply smul_left_injective ℂ b.2
    simp only [one_smul]
    exact (b.C_eq j n).symm.trans pin
  have nz : ∀ᶠ q in 𝓝[≠] 0, f q ≠ 0 := by
    have h : AnalyticAt ℂ f 0 := c.solo_an ..
    refine h.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e => ?_
    rw [T,(taylorSeries_eq_zero_iff h).mpr e, map_zero] at one
    exact zero_ne_one one
  let x := S.proj s KS y
  let z q := slitLog false q
  let t q := c.venue.p (c.arc (c.zero y) (z q))
  have := fld_countable x
  suffices Nonempty (Samples (fld x) (c.bars F y v)) from
    this.some.one (j:=(c.W1,j)) (m:=n) (by rwa [c.bars_one]) p
  refine ⟨{
    hol := fun _ => c.solo_an ..
    wave := ?_
    F := fun q => (algebraicClosure (fld (x,t q)) ℂ).toSubfield
    c := f
    low := ?_
    scaled := ?_
  }⟩
  · rintro ⟨g,v,h⟩
    exact b.wave (fun i => v (c.W1,i)) g (fun i => by rw [← c.bars_one]; exact h _)
  · filter_upwards [(high_slit false).eventually (high_gt 0)] with q h a ha b hb
    refine c.arc_dep m.small m.big y h _ (fun i => mem_algebraicClosure_iff.mp ?_)
    fin_cases i
    · exact ha
    · exact hb
  · rintro ⟨r,i⟩ k -
    filter_upwards [(high_slit false).eventually (high_gt 0),
      self_mem_nhdsWithin,nz,b.ball_eq j] with q h ne nz eq
    obtain ⟨a,ha,e⟩ := c.bars_scaled F b (c.dom.tube_zero _ h)
      (j:=j) (by rwa [e_slit _ ne]) nz r i k
    rw [e_slit _ ne] at e
    refine ⟨a,mem_algebraicClosure_iff.mpr ?_,e⟩
    have le : fld (t q) ≤ fld (x,t q) := qmorph_snd.fld_le (x,t q)
    let := (IntermediateField.inclusion le).toAlgebra
    have : IsScalarTower (fld (t q)) (fld (x,t q)) ℂ := .of_algebraMap_eq' rfl
    change IsAlgebraic (fld (t q)) a at ha
    exact ha.tower_top _

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
