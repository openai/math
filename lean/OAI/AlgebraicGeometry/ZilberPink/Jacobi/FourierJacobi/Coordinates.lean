module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Model
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Arc.Center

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

variable [QForm (S.Base s KS)]
namespace FourierModel
variable {c F} (a : c.FourierModel F)

def H := J.proj s KJ ⁻¹' a.V

lemma hOpen : IsOpen a.H :=
  a.vopen.isOpen.preimage (DomainLaws.cover c.crispJ s).continuous

instance : CManifold a.H :=
  letI := DomainLaws.manifold J
  cManifold_subtype a.hOpen

def u (x : a.H) : a.V := ⟨_,x.property⟩

lemma surj : Function.Surjective a.u := by
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := DomainLaws.proj_surj _ _ _ y
  exact ⟨⟨x,hy⟩,rfl⟩

abbrev vec (x : a.H) := c.gauge F a.p x

lemma v_ok (x : a.H) : c.basisVec F x (a.vec x) :=
  a.basis (c.level.proj x ▸ a.sub x.property)

def roll (z : a.H × ℂ) (i : F.ι) : ℂ := c.solo F z.1 (a.vec z.1) i z.2

lemma in_tube (x : a.H) : ∀ᶠ z in 𝓝 (x,(0:ℂ)), z.2 ≠ 0 →
    (z.1.val,slitLog false z.2) ∈ c.tube := by
  obtain ⟨t,h⟩ := c.dom.tube_high x
  filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt.eventually h,
    continuousAt_snd.eventually (eventually_nhdsWithin_iff.mp
      ((high_slit false).eventually (high_gt t)))] with z h k n
  exact h _ (k n)

lemma roll_ball (i) (x : a.H) :
    ∀ᶠ z in 𝓝 (x,(0:ℂ)), c.ball F i z.1 z.2 = a.roll z i • a.vec z.1 := by
  filter_upwards [a.in_tube x] with ⟨y,q⟩ h
  apply (a.v_ok y).expand
  change c.ball F i y q ∈ _
  rcases eq_or_ne q 0 with rfl | ne
  · exact (c.line F y).closed_of_finiteDimensional.mem_of_tendsto
      ((c.ball_analytic F i y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (c.ball_mem F i y)
  apply (F.L.mem_move_iff (c.color y) (c.unit_rep (c.n (slitLog false q)))).mp
  have t := c.ball_carry F i (h ne)
  dsimp only at t
  rw [e_slit false ne] at t
  change c.A F (c.n (slitLog false q)) *ᵥ _ ∈ _
  rw [t,c.arc_flag (h ne)]
  exact (F.form i).mem _

lemma wax (i) : RegularSeries a.u (fun z => a.roll z i) where
  reg n := ⟨_,a.qm i n,fun d => ((a.read i n d d.property).trans
    (c.strand_coeff F a.p (a.v_ok d) i n)).symm⟩
  hol x := by
    let L := needle (a.vec x)
    have n : L (a.vec x) ≠ 0 := (needle_self (a.v_ok x).2).trans_ne one_ne_zero
    have v : HolAt (fun z => a.vec z.1) (x,(0:ℂ)) :=
      (c.gauge_hol ..).comp (regAt_subtype_val.comp regAt_fst)
    have b : HolAt (fun z => c.ball F i z.1 z.2) (x,(0:ℂ)) :=
      (c.ball_hol F i x).comp (x:=(x,(0:ℂ))) (f:=fun z => (z.1.val,z.2))
        ((regAt_subtype_val.comp regAt_fst).prodMk regAt_snd)
    apply ((b.lit_clm L).div (v.lit_clm L) n).congr
    filter_upwards [a.roll_ball i x,(v.lit_clm L).continuousAt.eventually_ne n] with z h m
    rw [h,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ m]

def point (z : a.H × ℂ) := c.venue.p (c.arc z.1 (slitLog false z.2))

open _root_.AlgebraicGeometry.PSpace
lemma rep (x : a.H) :
    ∀ᶠ z in tip x, Rep (F.φ (a.point z)) (a.roll z) := by
  filter_upwards [(a.in_tube x).filter_mono (tip_le x),tip_ne x,
    (eventually_all.mpr fun i => a.roll_ball i x).filter_mono (tip_le x)] with z h n e
  apply c.rep_arc F (h n) (a.vec z.1)
  rw [e_slit false n]
  exact e

end FourierModel
end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
