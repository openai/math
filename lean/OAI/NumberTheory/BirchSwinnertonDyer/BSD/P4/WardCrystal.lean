module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardTraceBoth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnBasis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Crystal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.Rain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header.HeaderLaws

/-!
# Crystalline integrality on the leg

The slot and bead results are `WX.Chamber.crystal` and
`Bead.Result.crystal`. Trace the short-band integral representatives to see
that insertion and extraction preserve the charts in a crystal basis,
on any ward slot here (with rear) and on the corresponding beads.

Here also supplying the wrappers in StoreLaws.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Module
open scoped ObjLinear

variable {C : Context} {V : Primary} {p : Nat.Primes} {τ : ℕ}
  {e : Basis V.obj.ι ℚ_[p] (V.dR p)}

namespace WX.Chamber

variable {W : WX C} {ps : List (Cut W.T)} {x : W.I} {a b : ℝ}
variable (h : W.Chamber ps x a b τ) (bg : W.Rear)

private lemma paid {u v : W.Tray} {hu : u.Solid} {hv : v.Solid}
    {f g} (t : hu.TraceF hv (p := p) f g) :
    u.PaidFi v p f :=
  let ⟨_, r, _⟩ := t
  ⟨_, r⟩

local notation "S" => W.shelf ps bg.word
local notation "D" => W.shelf ps (bg.voice V x b)
local notation "N" => W.shelf ps (bg.negVoice V x b)

lemma crystal (he : V.CrystalBasis e) (ht : τ ≤ (p : ℕ))
    (l : b ≤ a + P3.Phase.period p) (i : V.obj.ι) :
    (S).PaidFi D p ((h.ward.jetRear bg V p).col (e i)) ∧
    (D).PaidFi S p ((h.ward.jetRear bg V p).row (e.coord i)) ∧
    (S).PaidFi N p ((h.ward.jetNegRear bg V p).col (e.coord i)) ∧
    (N).PaidFi S p ((h.ward.jetNegRear bg V p).row (Dual.eval ℚ_[p] _ (e i))) := by
  obtain ⟨c,r⟩ := Vapor.integral_basis V he ht le_rfl l
  have hc : Vapor.RepCol V a b τ b (e i) (fun j => Brume.ofMist p (c i j ()).choose) :=
    fun j => (c i j ()).choose_spec.symm
  have hr : Vapor.RepRow V a b τ b (e.coord i) (fun j => Brume.ofMist p (r i () j).choose) :=
    fun j => (r i () j).choose_spec.symm
  exact ⟨paid (h.trace_colRear bg V p _ _ hc), paid (h.trace_rowRear bg V p _ _ hr),
    paid (h.traceNeg_colRear V p _ bg _ hr), paid (h.traceNeg_rowRear V p _ bg _ hc)⟩

end WX.Chamber

namespace Bead.Result

lemma crystal (B : Bead C) (he : V.CrystalBasis e) (ht : τ ≤ (p : ℕ)) :
    (B.jetD V p τ).IntegralAt (C.R.fi p) e ∧
    (B.jetN V p τ).IntegralAt (C.R.fi p) e.dualBasis := by
  let H := B.header
  have le : B.hi ≤ B.lo + P3.Phase.period p :=
    B.short.trans (add_le_add le_rfl
      (Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)))
  have h := (H.chamber τ).crystal .solo he ht le
  rw [B.jetD_eq, B.jetN_eq]
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩⟩
  · exact H.record_integral p (H.S τ) (H.D V τ) (h i).1 B.x
  · exact H.record_integral p (H.D V τ) (H.S τ) (h i).2.1 B.x
  · rw [e.coe_dualBasis]
    exact H.record_integral p (H.S τ) (H.N V τ) (h i).2.2.1 B.x
  · have eq : e.dualBasis.coord i = Dual.eval ℚ_[p] _ (e i) :=
      LinearMap.ext fun x => e.dualBasis_repr x i
    rw [eq]
    exact H.record_integral p (H.N V τ) (H.S τ) (h i).2.2.2 B.x

end Bead.Result
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
