module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Automorphy
import OAI.AlgebraicGeometry.ZilberPink.Pink.HolomorphicGroup

/-!
# Gauge on the Jacobi domain

Use a fixed Fourier-Jacobi coefficient at the zero section to normalize.
The Plücker line thereby propagates up unipotent fibers.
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

structure GaugeLifts (a : J.P) (x : J.dom) : Prop where
  lev : c.lev a = 1
  align : Hodge.Align a (J.h (c.zero (c.r x))) (J.h x)

lemma ferries (x) : ∃ a, c.GaugeLifts a x := by
  obtain ⟨a,-,h⟩ := c.dom.mover x
  obtain ⟨l,e⟩ := h.self_of_nhds
  exact ⟨_,l,e⟩

def ferry (x) := (c.ferries x).choose

lemma ferry_ok (x) : c.GaugeLifts (c.ferry x) x := (c.ferries x).choose_spec

variable [DomainLaws] [PureDomainLaws] [QForm (B.Base s KB)] (F : Forms c.venue)
variable (p : F.ι × ℕ)

def gauge (x) :=
  c.A F (c.ferry x) *ᵥ c.C F p.1 p.2 (c.zero (c.r x))

lemma gauge_eq {x a} (h : c.GaugeLifts a x) :
    c.gauge F p x = c.A F a *ᵥ c.C F p.1 p.2 (c.zero (c.r x)) :=
  c.compare F (c.ferry_ok x).align h.align
    ((c.ferry_ok x).lev.trans h.lev.symm) (c.C_mem ..)

lemma gauge_basis {x} (h : c.C F p.1 p.2 (c.zero (c.r x)) ≠ 0) :
    c.basisVec F x (c.gauge F p x) :=
  c.move_basis F (c.ferry_ok x).align ⟨c.C_mem ..,h⟩

lemma gauge_hol (x) : HolAt (c.gauge F p) x := by
  obtain ⟨a,ha,h⟩ := c.dom.mover x
  apply (((c.A_hol F _).comp (QGrp.regAt_iff.mpr ha)).lit_mulVec
    ((c.C_hol F p.1 p.2 _).comp ((c.dom.zero_hol _).comp (c.dom.r_hol x)))).congr
  exact h.mono fun _ t => (c.gauge_eq F p ⟨t.1,t.2⟩).symm

lemma gauge_act {g} (hg : g ∈ J.moves) (hl : c.lev g ∈ J.Gamma KJ) (x) :
    c.gauge F p (J.act g x) = c.A F g *ᵥ c.gauge F p x := by
  have a := (c.ferry_ok (J.act g x)).align
  rw [c.dom.r_act hg,c.dom.zero_act hg] at a
  rw [gauge,gauge,c.dom.r_act hg,c.dom.zero_act hg,c.C_gamma F _ _ hl,
    mulVec_mulVec,mulVec_mulVec,← map_mul,← map_mul]
  apply c.compare F (a.mul (act_align (c.dom.lev_moves hg) _))
    ((act_align hg x).mul (c.ferry_ok x).align) _ (c.C_mem ..)
  rw [map_mul,map_mul,(c.ferry_ok _).lev,(c.ferry_ok _).lev,
    one_mul,mul_one,c.grp.lev_lev]

lemma gauge_zero (y) : c.gauge F p (c.zero y) = c.C F p.1 p.2 (c.zero y) := by
  have h : c.GaugeLifts 1 (c.zero y) :=
    ⟨map_one _,by rw [c.dom.r_zero,Hodge.align_one_iff]⟩
  rw [c.gauge_eq F p h,map_one,one_mulVec,c.dom.r_zero]

def strand (i : F.ι × ℕ) (x) := needle (c.gauge F p x) (c.C F i.1 i.2 x)

def gauge_ok (x) := c.basisVec F x (c.gauge F p x)

lemma C_eq_strand {x} (b : c.gauge_ok F p x) (i : F.ι × ℕ) :
    c.C F i.1 i.2 x = c.strand F p i x • c.gauge F p x :=
  basisVec.expand b (c.C_mem ..)

lemma strand_coeff {x} (b : c.gauge_ok F p x) (i n) :
    c.strand F p (i,n) x =
      PowerSeries.coeff n (taylorSeries 0 (c.solo F x (c.gauge F p x) i)) :=
  smul_left_injective ℂ b.2 ((c.C_eq_strand F p b (i,n)).symm.trans (basisVec.C_eq b _ _))

lemma gauge_ok_ne {x} (n : c.gauge F p x ≠ 0) : c.gauge_ok F p x :=
  ⟨c.mem_align F (c.ferry_ok x).align (c.C_mem ..),n⟩

lemma strand_hol (i) {x} (b : c.gauge_ok F p x) : HolAt (c.strand F p i) x := by
  let L := needle (c.gauge F p x)
  have n : L (c.gauge F p x) ≠ 0 := (needle_self b.2).trans_ne one_ne_zero
  have h := (c.gauge_hol F p x).lit_clm L
  apply (((c.C_hol F i.1 i.2 x).lit_clm L).div h n).congr
  filter_upwards [h.continuousAt.eventually_ne n] with y ne
  rw [c.C_eq_strand F p (c.gauge_ok_ne F p (ne_of_apply_ne L (ne.trans_eq (map_zero L).symm))) i,
    map_smul,smul_eq_mul,mul_div_cancel_right₀ _ ne]

lemma strand_transform (i : F.ι × ℕ) {x} (b : c.gauge_ok F p x)
    {g} (hg : g ∈ J.moves) (hl : c.lev g ∈ J.Gamma KJ) {w : ℂ}
    (h : c.C F i.1 i.2 (J.act g x) = w • (c.A F g *ᵥ c.C F i.1 i.2 x)) :
    c.strand F p i (J.act g x) = w * c.strand F p i x := by
  rw [strand,h,c.gauge_act F p hg hl,c.C_eq_strand F p b i,mulVec_smul,
    smul_smul,map_smul,needle_self (c.A_ne F _ b.2),smul_eq_mul,mul_one]

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
