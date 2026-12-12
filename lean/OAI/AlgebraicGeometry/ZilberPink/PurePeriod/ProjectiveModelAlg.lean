module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelMer
public import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelChow
import OAI.AlgebraicGeometry.ZilberPink.AG.CPFraction

/-!
# Scalar GAGA
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Set Filter Topology

open AG _root_.AlgebraicGeometry.PSpace
lemma eventually_ne {X Y : Type} [Var X] [Var Y] {f : X → Y} {x c}
    (h : MorphAt f x) (hn : f x ≠ c) : ∀ᶠ y in znhds x, f y ≠ c :=
  h.tendsto.eventually (zc_singleton.compl.mem_znhds hn)

namespace ProjectiveModel

variable {X ι : Type} [Var X] [Fintype ι] (B : ProjectiveModel X ι)
variable {x : X} {i : ι} {s t f : X → ℂ} {d : ℕ}

lemma basis {P : X → Prop} (h : ∀ᶠ y in znhds x, P y) :
    ∃ d, 0 < d ∧ ∃ s ∈ B.H d, s x ≠ 0 ∧ ∀ y, s y ≠ 0 → P y := by
  obtain ⟨U,hU,op,hx⟩ := mem_znhds.mp h
  obtain ⟨p,d,hd,hp,hx,k⟩ := B.closedImm.imm.cpD_basis op hx
  have e y : B.j y ∈ cpD p ↔ p.eval (B.v y) ≠ 0 := by
    rw [mem_cpD hp (B.rep y), MvPolynomial.aeval_eq_eval]
  exact ⟨d,hd,_,B.twist_poly hp,(e x).mp hx,fun y hy => hU (k ((e y).mpr hy))⟩

lemma zopen_v (h : B.v x i ≠ 0) : ∀ᶠ y in znhds x, B.v y i ≠ 0 := by
  simp only [← B.chart] at *
  exact ((zo_inChart i).preimage B.closedImm.morph).mem_znhds h

variable [CManifold X]
include B

/-- A meromorphic function holomorphic on a Zariski open is regular there. -/
lemma gaga (mer : ∀ y, Mer f y) (hol : ∀ᶠ y in znhds x, HolAt f y) :
    MorphAt f x := by
  obtain ⟨d,hd,s,hs,h,off⟩ := B.basis hol
  obtain ⟨n,p,q,hp,hq,hx,k⟩ := B.mer_poly hs hd mer off h
  have nz : B.j x ∈ cpD q := by
    rwa [mem_cpD hq (B.rep x), MvPolynomial.aeval_eq_eval]
  apply ((morphAt_cpFrac hp hq nz).comp_morph B.closedImm.morph).congr
  filter_upwards [((zo_cpD q).preimage B.closedImm.morph).mem_znhds nz] with y hy
  replace hy := (mem_cpD hq (B.rep y)).mp hy
  rw [cpFrac_eq hp hq (B.rep y),div_eq_iff hy,MvPolynomial.aeval_eq_eval,← k,mul_comm]

lemma untwist (hs : s ∈ B.H d) (h : B.v x i ≠ 0) :
    MorphAt (fun y => s y / B.v y i ^ d) x := by
  apply B.gaga (B.mer_div hs (B.twist_v d i))
  exact (B.zopen_v h).mono fun y hy => hs y hy

lemma zopen (hs : s ∈ B.H d) (h : s x ≠ 0) : ∀ᶠ y in znhds x, s y ≠ 0 := by
  obtain ⟨i,hi⟩ := B.some x
  exact (eventually_ne (B.untwist hs hi) (div_ne_zero h (pow_ne_zero d hi))).mono
    fun _ hy e => hy (by simp [e])

lemma divide (hs : s ∈ B.H d) (ht : t ∈ B.H d) (h : t x ≠ 0) :
    MorphAt (fun y => s y / t y) x := by
  obtain ⟨i,hi⟩ := B.some x
  apply ((B.untwist hs hi).div (B.untwist ht hi) (div_ne_zero h (pow_ne_zero d hi))).congr
  exact (B.zopen_v hi).mono fun _ hy => div_div_div_cancel_right₀ (pow_ne_zero d hy) _ _

variable [PreconnectedSpace X]

lemma avoid {P : X → Prop} (h : ∀ᶠ y in znhds x, P y) (y) :
    ∃ a, Denom a y ∧ ∀ z, a z ≠ 0 → P z := by
  obtain ⟨d,_,s,hs,hx,k⟩ := B.basis h
  obtain ⟨a,ha,he⟩ := B.denom_of hs hx y
  exact ⟨a,ha,fun z hz => k z (he z hz)⟩

lemma frequent {P : X → Prop} (h : ∀ᶠ y in znhds x, P y) (y) :
    ∃ᶠ z in 𝓝 y, P z :=
  let ⟨_,ha,he⟩ := B.avoid h y
  ha.freq.mono he

lemma mer_of (h : MorphAt f x) (y) : Mer f y := by
  obtain ⟨p,q,d,_,hp,hq,hx,k⟩ := B.closedImm.imm.asFraction_iff.mpr h
  rw [mem_cpD hq (B.rep x), MvPolynomial.aeval_eq_eval] at hx
  obtain ⟨a,ha,e⟩ := B.denom_of (B.twist_poly hq) hx y
  apply (B.mer_div (B.twist_poly hp) (B.twist_poly hq) y).congr_off ha
  exact .of_forall fun z hz => (div_eq_iff (e z hz)).mpr
    (by simpa only [MvPolynomial.aeval_eq_eval] using k z _ (B.rep z))

end ProjectiveModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
