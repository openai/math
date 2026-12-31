module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPTendsAngle

/-! # Scri calculus in families

`TendsCAt.scri_*` and (for the derivatives) `ContDiffAt.scri_*`
for fields on scri with parameters. They act on functions on
products `P × Sky` (or `P × ℝ` for the tilt coefficients,
`P × Pt` for AP pullback).

Typical usage: if `h : TendsCAt (k+1) l f f₀ (z,p)`, `h.scri_dz`
gives convergence of the angular derivative as a family of the
same kind, to order `k`. The inputs for `f` need not be syntactically
uncurried fields; try indicating the order, e.g.
`h.scri_dz (k := ∞)`, if not inferable.

Also registers `ap_reg` rules for some algebraic operations.
 -/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace BlackHoleFormation.Pulse.AP.Scri
open SmoothBranching SmoothBranching.Extensions
open scoped AP.Reg

open _root_.Set
open scoped ComplexConjugate _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open _root_.Filter
open scoped Topology

open Function (curry)

/-! ### Pointwise operations -/

ap_rules scri_aim [Shift, Fin 3 → ℝ] : aim where k z := contDiff_aim.contDiffAt

ap_rules scri_here [Sky] : here where k z := contDiff_here.contDiffAt

ap_rules bill_mass [Bill] : Bill.mass where k z := contDiffAt_fst

ap_rules bill_third [Bill] : Bill.third where k z := contDiffAt_snd.fst

ap_rules bill_fourth [Bill] : Bill.fourth where k z := contDiffAt_snd.snd

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

ap_rules scri_pent [F, F, F, F, F] : pent where k z := by
  unfold pent
  ap_reg

end

section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {z : P} {k : ℕ∞ω} {ι : Type*} {l : Filter ι}

/-! ### Generator derivative and filling -/

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ι → P × Sky → F} {f₀ : P × Sky → F} {p : Sky}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_fill {v : ℝ} {u : Q}
    (h : TendsCAt k l f f₀ (z,v,u)) (w : ℝ) :
    TendsCAt k l (fun i x => fill (curry (f i) x.1) x.2)
      (fun x => fill (curry f₀ x.1) x.2) (z,(v,w),u) :=
  ((tendsCAt_fst (p := (z,(v,w),u))).prodMk (tendsCAt_snd.fst.fst.prodMk tendsCAt_snd.snd)).andThen h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_dvS (h : TendsCAt (k+1) l f f₀ (z,p)) :
    TendsCAt k l (fun i x => dvS (curry (f i) x.1) x.2)
      (fun x => dvS (curry f₀ x.1) x.2) (z,p) := by
  have hg : TendsCAt (k+1) l (fun i x => f i (x.1.1,x.2,x.1.2.2))
      (fun x => f₀ (x.1.1,x.2,x.1.2.2)) ((z,p),p.1) :=
    ((tendsCAt_fst (p := ((z,p),p.1))).fst.prodMk (tendsCAt_snd.prodMk tendsCAt_fst.snd.snd)).andThen h
  have dh := (hg.fderiv2 le_rfl).clm_apply (tendsCAt_fixed (c := (1:ℝ)))
  exact ((tendsCAt_id (x := (z,p))).prodMk tendsCAt_snd.fst).andThen dh

lemma Extensions.ContDiffAt.scri_dvS (h : ContDiffAt ℝ (k+1) f₀ (z,p)) :
    ContDiffAt ℝ k (fun x => dvS (curry f₀ x.1) x.2) (z,p) :=
  (h.tendsCAt (l := pure ())).scri_dvS.contDiffAt

end

/-! ### Angular derivatives -/

variable {S : ι → P × Sky → ℂ} {S₀ : P × Sky → ℂ} {p : Sky}

private lemma liftAngle (h : TendsCAt k l S S₀ (z,p)) :
    TendsCAt k l (fun i x => S i (x.1.1,x.1.2.1,x.2))
      (fun x => S₀ (x.1.1,x.1.2.1,x.2)) ((z,p),p.2) :=
  ((tendsCAt_fst (p := ((z,p),p.2))).fst.prodMk (tendsCAt_fst.snd.fst.prodMk tendsCAt_snd)).andThen h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_dz (h : TendsCAt (k+1) l S S₀ (z,p)) :
    TendsCAt k l (fun i x => dz (curry (S i) x.1) x.2)
      (fun x => dz (curry S₀ x.1) x.2) (z,p) :=
  ((tendsCAt_id (x := (z,p))).prodMk tendsCAt_snd.snd).andThen (liftAngle h).ap_eth

lemma Extensions.ContDiffAt.scri_dz (h : ContDiffAt ℝ (k+1) S₀ (z,p)) :
    ContDiffAt ℝ k (fun x => dz (curry S₀ x.1) x.2) (z,p) :=
  (h.tendsCAt (l := pure ())).scri_dz.contDiffAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_dzBar (h : TendsCAt (k+1) l S S₀ (z,p)) :
    TendsCAt k l (fun i x => dzBar (curry (S i) x.1) x.2)
      (fun x => dzBar (curry S₀ x.1) x.2) (z,p) :=
  ((tendsCAt_id (x := (z,p))).prodMk tendsCAt_snd.snd).andThen (liftAngle h).ap_ethBar

lemma Extensions.ContDiffAt.scri_dzBar (h : ContDiffAt ℝ (k+1) S₀ (z,p)) :
    ContDiffAt ℝ k (fun x => dzBar (curry S₀ x.1) x.2) (z,p) :=
  (h.tendsCAt (l := pure ())).scri_dzBar.contDiffAt

/-! ### Lapse, kick and affine derivative -/

variable {L : ι → P × ℝ → Shift} {L₀ : P × ℝ → Shift}
  {v : ℝ} {u : Q}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_tilt (h : TendsCAt k l L L₀ (z,v)) (hu : u ≠ 0) :
    TendsCAt k l (fun i x => tilt (curry (L i) x.1) x.2)
      (fun x => tilt (curry L₀ x.1) x.2) (z,v,u) := by
  have h' := ((tendsCAt_fst (p := (z,v,u))).prodMk tendsCAt_snd.fst).andThen h
  exact h'.scri_aim (tendsCAt_snd.snd.ap_n hu)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_lapse (h : TendsCAt k l L L₀ (z,v)) (hu : u ≠ 0) (w : ℝ) :
    TendsCAt k l (fun i x => lapse (curry (L i) x.1) x.2)
      (fun x => lapse (curry L₀ x.1) x.2) (z,(v,w),u) :=
  (h.scri_tilt hu).scri_fill w

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_kick (h : TendsCAt k l L L₀ (z,v)) (hu : u ≠ 0)
    (hn : tilt (curry L₀ z) (v,u) ≠ 0) {e e₀} (he : TendsCAt k l e e₀ z) :
    TendsCAt k l (fun i x => kick (e i x.1) (curry (L i) x.1) x.2)
      (fun x => kick (e₀ x.1) (curry L₀ x.1) x.2) (z,v,u) := by
  have h' := ((tendsCAt_fst (p := (z,v,u))).prodMk tendsCAt_snd.fst).andThen h
  have he' := (tendsCAt_fst (p := (z,v,u))).andThen he
  exact (he'.ap_ofReal.mul (tendsCAt_snd.snd.ap_dyad h'.snd hu)).div
    (h.scri_tilt hu).ap_ofReal (Complex.ofReal_ne_zero.mpr hn)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_dot (h : TendsCAt (k+1) l S S₀ (z,p))
    (hl : TendsCAt k l L L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0) :
    TendsCAt k l (fun i x => dot (curry (L i) x.1) (curry (S i) x.1) x.2)
      (fun x => dot (curry L₀ x.1) (curry S₀ x.1) x.2) (z,p) :=
  h.scri_dvS.div (hl.scri_tilt hu).ap_ofReal (Complex.ofReal_ne_zero.mpr hn)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_flux (h : TendsCAt (k+1) l S S₀ (z,p))
    (hl : TendsCAt k l L L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0) :
    TendsCAt k l (fun i x => flux (curry (L i) x.1) (curry (S i) x.1) x.2)
      (fun x => flux (curry L₀ x.1) (curry S₀ x.1) x.2) (z,p) :=
  (hl.scri_tilt hu).mul (h.scri_dot hl hu hn).ap_normSq

lemma Extensions.ContDiffAt.scri_tilt (h : ContDiffAt ℝ k L₀ (z,v)) (hu : u ≠ 0) :
    ContDiffAt ℝ k (fun x => tilt (curry L₀ x.1) x.2) (z,v,u) :=
  ((h.tendsCAt (l := pure ())).scri_tilt hu).contDiffAt

lemma Extensions.ContDiffAt.scri_lapse (h : ContDiffAt ℝ k L₀ (z,v)) (hu : u ≠ 0) (w : ℝ) :
    ContDiffAt ℝ k (fun x => lapse (curry L₀ x.1) x.2) (z,(v,w),u) :=
  ((h.tendsCAt (l := pure ())).scri_lapse hu w).contDiffAt

lemma Extensions.ContDiffAt.scri_kick (h : ContDiffAt ℝ k L₀ (z,v)) (hu : u ≠ 0)
    (hn : tilt (curry L₀ z) (v,u) ≠ 0) {e} (he : ContDiffAt ℝ k e z) :
    ContDiffAt ℝ k (fun x => kick (e x.1) (curry L₀ x.1) x.2) (z,v,u) :=
  ((h.tendsCAt (l := pure ())).scri_kick hu hn he.tendsCAt).contDiffAt

lemma Extensions.ContDiffAt.scri_dot (h : ContDiffAt ℝ (k+1) S₀ (z,p))
    (hl : ContDiffAt ℝ k L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0) :
    ContDiffAt ℝ k (fun x => dot (curry L₀ x.1) (curry S₀ x.1) x.2) (z,p) :=
  ((h.tendsCAt (l := pure ())).scri_dot hl.tendsCAt hu hn).contDiffAt

lemma Extensions.ContDiffAt.scri_flux (h : ContDiffAt ℝ (k+1) S₀ (z,p))
    (hl : ContDiffAt ℝ k L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0) :
    ContDiffAt ℝ k (fun x => flux (curry L₀ x.1) (curry S₀ x.1) x.2) (z,p) :=
  ((h.tendsCAt (l := pure ())).scri_flux hl.tendsCAt hu hn).contDiffAt

/-! ### Triangular Weyl calculus -/

variable {e : ι → P → ℝ} {e₀ : P → ℝ}
  {m : ι → P × Sky → ℝ} {m₀ : P × Sky → ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_weyl0 (h : TendsCAt (k+1+1) l S S₀ (z,p))
    (hl : TendsCAt (k+1) l L L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0) :
    TendsCAt k l (fun i x => weyl0 (curry (L i) x.1) (curry (S i) x.1) x.2)
      (fun x => weyl0 (curry L₀ x.1) (curry S₀ x.1) x.2) (z,p) :=
  ((h.scri_dot hl hu hn).scri_dot (hl.of_le le_self_add) hu hn).ap_conj

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_weyl1 (h : TendsCAt (k+1+1) l S S₀ (z,p))
    (hl : TendsCAt (k+1) l L L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : TendsCAt k l e e₀ z) :
    TendsCAt k l (fun i x => weyl1 (e i x.1) (curry (L i) x.1) (curry (S i) x.1) x.2)
      (fun x => weyl1 (e₀ x.1) (curry L₀ x.1) (curry S₀ x.1) x.2) (z,p) :=
  he.fst'.ap_ofReal.mul (h.scri_dot hl hu hn).scri_dz.ap_conj

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_weyl2 (h : TendsCAt (k+1+1) l S S₀ (z,p))
    (hl : TendsCAt k l L L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : TendsCAt k l e e₀ z) (hm : TendsCAt k l m m₀ (z,p)) :
    TendsCAt k l (fun i x => weyl2 (e i x.1) (curry (L i) x.1) (curry (S i) x.1) x.2 (m i x))
      (fun x => weyl2 (e₀ x.1) (curry L₀ x.1) (curry S₀ x.1) x.2 (m₀ x)) (z,p) := by
  have h' := h.of_le le_self_add
  exact (((he.fst'.ap_ofReal.pow 2).mul h.scri_dz.scri_dz.ap_conj).sub
    ((h'.of_le le_self_add).mul (h'.scri_dot hl hu hn).ap_conj)).add hm.ap_ofReal

variable {f g : ι → P × Sky → ℂ} {f₀ g₀ : P × Sky → ℂ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_source (h : TendsCAt k l S S₀ (z,p))
    (hl : TendsCAt k l L L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : TendsCAt k l e e₀ z) (j : ℕ)
    (hf : TendsCAt k l f f₀ (z,p)) (hg : TendsCAt (k+1) l g g₀ (z,p)) :
    TendsCAt k l
      (fun i x => source (e i x.1) (curry (L i) x.1) (curry (S i) x.1)
        j (curry (f i) x.1) (curry (g i) x.1) x.2)
      (fun x => source (e₀ x.1) (curry L₀ x.1) (curry S₀ x.1)
        j (curry f₀ x.1) (curry g₀ x.1) x.2) (z,p) := by
  have t := (hl.scri_tilt hu).ap_ofReal
  have d := he.fst'.ap_ofReal.mul hg.scri_dzBar
  have b := ((tendsCAt_fixed (c := (j:ℂ)+1)).mul (hl.scri_kick hu hn he)).mul
    (hg.of_le le_self_add)
  have a := ((tendsCAt_fixed (c := (j:ℂ))).mul h).mul hf
  exact t.mul ((d.add b).sub a)

lemma Extensions.ContDiffAt.scri_weyl0 (h : ContDiffAt ℝ (k+1+1) S₀ (z,p))
    (hl : ContDiffAt ℝ (k+1) L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0) :
    ContDiffAt ℝ k
      (fun x => weyl0 (curry L₀ x.1) (curry S₀ x.1) x.2) (z,p) :=
  ((h.tendsCAt (l := pure ())).scri_weyl0 hl.tendsCAt hu hn).contDiffAt

lemma Extensions.ContDiffAt.scri_weyl1 (h : ContDiffAt ℝ (k+1+1) S₀ (z,p))
    (hl : ContDiffAt ℝ (k+1) L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : ContDiffAt ℝ k e₀ z) :
    ContDiffAt ℝ k
      (fun x => weyl1 (e₀ x.1) (curry L₀ x.1) (curry S₀ x.1) x.2) (z,p) :=
  ((h.tendsCAt (l := pure ())).scri_weyl1 hl.tendsCAt hu hn he.tendsCAt).contDiffAt

lemma Extensions.ContDiffAt.scri_weyl2 (h : ContDiffAt ℝ (k+1+1) S₀ (z,p))
    (hl : ContDiffAt ℝ k L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : ContDiffAt ℝ k e₀ z) (hm : ContDiffAt ℝ k m₀ (z,p)) :
    ContDiffAt ℝ k
      (fun x => weyl2 (e₀ x.1) (curry L₀ x.1) (curry S₀ x.1) x.2 (m₀ x)) (z,p) :=
  ((h.tendsCAt (l := pure ())).scri_weyl2 hl.tendsCAt hu hn he.tendsCAt hm.tendsCAt).contDiffAt

lemma Extensions.ContDiffAt.scri_source (h : ContDiffAt ℝ k S₀ (z,p))
    (hl : ContDiffAt ℝ k L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : ContDiffAt ℝ k e₀ z) (j : ℕ)
    (hf : ContDiffAt ℝ k f₀ (z,p)) (hg : ContDiffAt ℝ (k+1) g₀ (z,p)) :
    ContDiffAt ℝ k
      (fun x => source (e₀ x.1) (curry L₀ x.1) (curry S₀ x.1)
        j (curry f₀ x.1) (curry g₀ x.1) x.2) (z,p) :=
  ((h.tendsCAt (l := pure ())).scri_source hl.tendsCAt hu hn
    he.tendsCAt j hf.tendsCAt hg.tendsCAt).contDiffAt

end

/-! ### Convergence hypothesis -/

namespace Ingoing
variable {k : ℕ∞ω} {ι P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {l : Filter ι} {z : P}
  {e : ι → P → ℝ} {e₀ : P → ℝ}
  {L : ι → P → Tilt} {L₀ : P → Tilt}
  {S : ι → P → Beam} {S₀ : P → Beam}
  {a : ℝ} {b : ι → P → Q → Bill} {b₀ : P → Q → Bill} {p : Sky}
  (h : Ingoing k l z e e₀ L L₀ S S₀ a b b₀ p)

include h

lemma cut {v} (hv : v ∈ uIcc a p.1) :
    Ingoing k l z e e₀ L L₀ S S₀ a b b₀ (v,p.2) where
  order := h.order
  frame := h.frame
  scale := h.scale
  coeff w hw := h.coeff w (uIcc_subset_uIcc_left hv hw)
  init := h.init

lemma of_le {m : ℕ∞ω} (hle : m ≤ k) :
    Ingoing m l z e e₀ L L₀ S S₀ a b b₀ p where
  order := ne_of_lt (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr h.order))
  frame := h.frame
  scale := h.scale.of_le (add_le_add_left hle 4)
  coeff v hv := by
    obtain ⟨n,L,S⟩ := h.coeff v hv
    have := add_le_add_left hle 4
    exact ⟨n,L.of_le this,S.of_le this⟩
  init := h.init.of_le (add_le_add_left hle 4)

lemma ne : tilt (L₀ z) p ≠ 0 := (h.coeff _ right_mem_uIcc).1

lemma tL :
    TendsCAt (k+4) l (fun i x => L i x.1 x.2) (fun x => L₀ x.1 x.2) (z,p.1) :=
  (h.coeff _ right_mem_uIcc).2.1

lemma tS :
    TendsCAt (k+4) l (fun i x => S i x.1 x.2) (fun x => S₀ x.1 x.2) (z,p) :=
  (h.coeff _ right_mem_uIcc).2.2

omit h in
lemma fixed (hk : k ≠ ω) (hu : p.2 ≠ 0) (he : ContDiffAt ℝ (k+4) e₀ z)
    (hc : ∀ v ∈ uIcc a p.1, tilt (L₀ z) (v,p.2) ≠ 0 ∧
      ContDiffAt ℝ (k+4) (fun x => L₀ x.1 x.2) (z,v) ∧
      ContDiffAt ℝ (k+4) (fun x => S₀ x.1 x.2) (z,v,p.2))
    (hb : ContDiffAt ℝ (k+4) (fun x => b₀ x.1 x.2) (z,p.2)) :
    Ingoing k (pure ()) z (fun _ => e₀) e₀ (fun _ => L₀) L₀
      (fun _ => S₀) S₀ a (fun _ => b₀) b₀ p where
  order := hk
  frame := hu
  scale := he.tendsCAt
  coeff v hv := ⟨(hc v hv).1, (hc v hv).2.1.tendsCAt, (hc v hv).2.2.tendsCAt⟩
  init := hb.tendsCAt

end Ingoing

lemma Live.ingoing {L S a b} {p : Sky} (h : Live L S (uIcc a p.1))
    (e) (hb : Cash b) (hu : p.2 ≠ 0) :
    Ingoing ∞ (pure ()) (0:ℝ) (fun _ _ => e) (fun _ => e)
      (fun _ _ => L) (fun _ => L) (fun _ _ => S) (fun _ => S)
      a (fun _ _ => b) (fun _ => b) p := by
  refine Ingoing.fixed (by decide) hu contDiffAt_const (fun v hv => ?_) ?_
  · exact ⟨(h.pos hv _ hu).ne', (h.cdL hv).comp _ contDiffAt_snd,
      (h.cdS hv _ hu).comp (f := Prod.snd) ((0:ℝ),v,p.2) contDiffAt_snd⟩
  · exact (hb.cd hu).comp (f := Prod.snd) ((0:ℝ),p.2) contDiffAt_snd

end BlackHoleFormation.Pulse.AP.Scri

end
end

end OAI.MathematicalPhysics.VacuumCollapse
