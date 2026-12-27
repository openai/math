module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.BasisRatio.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Tower.TowerArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.BasisRatio.Radial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Order
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Base archimedean sections, centers and coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2

open scoped BSD.Common.Analytic
open BasisRatio Propagation

variable {T : Tower} (U : DivTable T) {σ : Emb} {n : ℕ+}


abbrev Tower.refLow (T : Tower) := T.R.pull T.q

namespace DivTable

abbrev low := U.U.pull T.q

def here (σ : Emb) (a : U.I) : T.C.pt σ :=
  T.C.map σ rfl (U.center a)

lemma here_eq (σ : Emb) (a : U.I) :
    U.here σ a = T.j.app σ (T.O.map σ rfl (U.pt a)) :=
  (T.j.naturality _ _ _).symm

lemma here_inj (σ : Emb) : Function.Injective (U.here σ) :=
  (Sch.bcPoint_injective σ).comp U.inj

lemma here_order (σ : Emb) (a : U.I) :
    (U.low.bc σ).order (U.here σ a) = U.mult a :=
  (U.low.order_bc σ _).trans (U.order a)

lemma ref_here (σ : Emb) (a : U.I) : On T.refLow (U.here σ a) :=
  T.refLow.basicOpen.contains_map ((on_field _ _).mpr (U.nonzero a)) _ _

lemma off (σ : Emb) (a : U.I) : ¬ On U.low (U.here σ a) := by
  rw [on_field,not_not]
  exact (LineBundle.Section.one_le_order_iff (s:=U.low.bc σ)).mp
    ((U.here_order σ a).ge.trans' (by exact_mod_cast U.pos a))

lemma low_ne : U.low ≠ 0 := by
  intro h
  let a : U.I := Classical.ofNonempty
  have e := U.order a
  rw [show U.U.pull T.q = 0 from h, LineBundle.Section.order_eq_top _ _ |>.mpr rfl] at e
  exact (_root_.ENat.natCast_ne_top _ e.symm)

lemma on_low {x : T.C.pt σ} (h : ∀ a, x ≠ U.here σ a) : On U.low x := by
  rw [on_field]; intro hz
  obtain ⟨y,hy,e⟩ := LineBundle.Section.of_bc_zero U.low_ne σ hz
  obtain ⟨a,rfl⟩ := U.all y hy
  exact h a e.symm

lemma fiber_index (a : U.I) {x : (T.X n).pt σ}
    (h : (T.p n).app σ x = U.here σ a) :
    ∃ b : U.Index n, b.base = a ∧ x = (T.X n).map σ rfl b.pt := by
  have hx : ¬ On U.low ((T.p n).app σ x) := h.symm ▸ U.off σ a
  rw [on_field,not_not] at hx
  obtain ⟨y,_,e⟩ := LineBundle.Section.of_bc_zero (U.sec_ne n) σ (y:=x) hx
  have hy : (T.p n).onPts _ y = U.center a := by
    apply Sch.bcPoint_injective σ
    exact ((T.p n).naturality σ rfl y).symm.trans
      ((congrArg ((T.p n).app σ) e).trans h)
  exact ⟨⟨a,y,hy⟩,rfl,e.symm⟩


attribute [local instance] Sch.smooth_dim_curve

lemma coord (U : DivTable T) (σ : Emb) (a : U.I) :
    ∃ d : ℂ → T.C.pt σ, d 0 = U.here σ a ∧ map d (𝓝 0) = 𝓝 (d 0) ∧
      T.C.AnalyticPtAt d 0 ∧
      ∀ᶠ z in 𝓝 0, ratio T.refLow U.low (d z) = z^(U.mult a) := by
  obtain ⟨d,hd,hm,ha,he⟩ := radial (s:=T.refLow.bc σ) (U.ref_here σ a)
    (U.pos a) (U.here_order σ a)
  exact ⟨d,hd,hd.symm ▸ hm,ha,he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable
