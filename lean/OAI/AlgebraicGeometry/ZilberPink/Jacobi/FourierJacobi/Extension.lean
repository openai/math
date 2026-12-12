module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Plucker
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Radius
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Analyticity
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DepthRemoval
import OAI.AlgebraicGeometry.ZilberPink.Pink.HolomorphicGroup

/-!
# Removing the puncture of the Fourier-Jacobi family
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

def loose (i) (x) (z) := c.A F (c.n z)⁻¹ *ᵥ F.f i (c.arc x z)

open scoped Classical in
def ball (i) (x) (q : ℂ) :=
  if q = 0 then limUnder (𝓝[≠] 0) (fun u => c.loose F i x (slitLog false u))
  else c.loose F i x (slitLog false q)

lemma loose_hol (i) {x z} (h : (x,z) ∈ c.tube) :
    HolAt (Function.uncurry (c.loose F i)) (x,z) := by
  have b : HolAt (fun p => (c.n p.2)⁻¹) (x,z) :=
    QGrp.regAt_inv ((Plot.regAt c.grp.n_reg _).comp regAt_snd)
  exact ((c.A_hol F _).comp b).lit_mulVec
    (((F.form i).hol _).comp (c.arc_hol h))

lemma form_act (i) {g} (hg : g ∈ J.Gamma KJ) (y) :
    F.f i (B.act (c.I g) y) = c.A F g *ᵥ F.f i y :=
  (F.form i).eqvt ⟨_,B.Gamma_moves KB (c.level.I_mem hg)⟩ (c.level.I_mem hg) y

lemma ball_e (i) {x z} (h : (x,z) ∈ c.tube) :
    c.ball F i x (e z) = c.loose F i x z := by
  rw [ball, ite_eq_right (e_ne _)]
  obtain ⟨k,hk⟩ := e_fiber (e_slit false (e_ne z))
  have m := c.n_int_mem k
  rw [hk,loose,(c.arc_add m h).2,c.form_act F i m,
    mulVec_mulVec,← map_mul,add_comm z,c.grp.n_add,_root_.mul_inv_rev,
    inv_mul_cancel_right]
  rfl

lemma hol_off (i) x : ∀ᶠ p in 𝓝 (x,(0:ℂ)), p.2 ≠ 0 →
    HolAt (Function.uncurry (c.ball F i)) p := by
  obtain ⟨t,h⟩ := c.dom.tube_high x
  filter_upwards [continuousAt_fst.eventually h, continuousAt_snd.eventually
    (eventually_nhdsWithin_iff.mp (eventually_all.mpr fun b =>
      (high_slit b).eventually (high_gt t)))] with ⟨y,q⟩ yt qt ne
  obtain ⟨b,hb⟩ : ∃ b, phase b * q ∈ Complex.slitPlane := by
    rcases Complex.mem_slitPlane_or_neg_mem_slitPlane ne with h|h
    · exact ⟨false,by simpa [phase]⟩
    · exact ⟨true,by simpa [phase]⟩
  let u (p : J.dom × ℂ) := (p.1,slitLog b p.2)
  have hu : HolAt u (y,q) :=
    regAt_fst.prodMk ((holAt_iff.mpr (analytic_slitLog b hb)).comp (f:=Prod.snd) (x:=(y,q)) regAt_snd)
  have ht : u (y,q) ∈ c.tube := yt _ (qt ne b)
  apply ((c.loose_hol F i ht).comp (f:=u) hu).congr
  filter_upwards [hu.continuousAt.eventually (c.dom.tube_open.mem_nhds ht),
    continuousAt_snd.eventually_ne ne] with p hp np
  have g := c.ball_e F i (x:=p.1) (z:=slitLog b p.2) hp
  rw [e_slit b np] at g
  exact g.symm

omit [DomainLaws] [PureDomainLaws] in
lemma _root_.OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Soft.polyn
    {α : Type} {l : Filter α} {d : α → ℝ} {f : α → ℂ} {g : ℂ → ℂ}
    (hf : Soft l d f) (hg : Regular g) : Soft l d (g ∘ f) := by
  let A : Subalgebra ℂ (ℂ → ℂ) := {
    carrier := {g | Soft l d (g ∘ f)}
    add_mem' := Soft.add
    mul_mem' := Soft.mul
    algebraMap_mem' := fun _ => Soft.const _ }
  have le : coords ℂ ≤ A :=
    Algebra.adjoin_le_iff.mpr (singleton_subset_iff.mpr hf)
  exact le (hg (show id ∈ coords ℂ from Algebra.subset_adjoin rfl))

lemma ball_analytic (i) (x) : AnalyticAt ℂ (c.ball F i x) 0 := by
  have hol : ∀ᶠ q in 𝓝[≠] 0, AnalyticAt ℂ (c.ball F i x) q := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually (c.hol_off F i x)]
      with q h ne
    exact holAt_iff.mp ((h ne).comp (regAt_const.prodMk regAt_id))
  have e : c.ball F i x =ᶠ[𝓝[≠] 0] fun q => c.loose F i x (slitLog false q) :=
    eventually_mem_nhdsWithin.mono fun _ h => ite_eq_right h
  have g : Regular (fun z => c.A F (c.n z)⁻¹) := (c.A_reg F).comp c.grp.n_reg.inv
  obtain ⟨f,hf,h⟩ := remove_log hol (Soft.congr
    ((Soft.matrix fun j k => (soft_slit false).polyn (g.matrix_apply j k)).mulVec
      ((F.form i).soft.pull tendsto_top (c.soft_arc x false))) e.symm)
  apply hf.congr
  have eq : c.ball F i x 0 = f 0 := by
    rw [ball,ite_eq_left rfl]
    exact ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (h.trans e)).limUnder_eq
  filter_upwards [eventually_nhdsWithin_iff.mp h] with q h
  rcases eq_or_ne q 0 with rfl|ne
  · exact eq.symm
  · exact h ne

lemma ball_hol (i) (x) : HolAt (Function.uncurry (c.ball F i)) (x,0) := by
  have := DomainLaws.manifold J
  refine joint _ (eventually_nhdsWithin_iff.mpr
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually (c.hol_off F i x))) ?_
  filter_upwards [c.hol_off F i x] with ⟨y,q⟩ h
  rcases eq_or_ne q 0 with rfl | ne
  · exact c.ball_analytic F i y
  · exact holAt_iff.mp ((h ne).comp (regAt_const.prodMk regAt_id))

lemma ball_carry (i) {x z} (h : (x,z) ∈ c.tube) :
    c.A F (c.n z) *ᵥ c.ball F i x (e z) = F.f i (c.arc x z) := by
  rw [c.ball_e F i h,loose,mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,one_mulVec]

lemma ball_mem (i) (x) :
    ∀ᶠ q in 𝓝[≠] 0, c.ball F i x q ∈ c.line F x := by
  rw [← map_high,eventually_map]
  filter_upwards [c.tube_high x] with z h
  apply (F.L.mem_move_iff (c.color x) (c.unit_rep (c.n z))).mp
  change c.A F (c.n z) *ᵥ _ ∈ _
  rw [c.arc_flag h,c.ball_carry F i h]
  exact (F.form i).mem _

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
