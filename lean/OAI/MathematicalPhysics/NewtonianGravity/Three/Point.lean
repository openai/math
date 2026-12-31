module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.NormBaseDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lands
import OAI.MathematicalPhysics.NewtonianGravity.CoreNC
import OAI.MathematicalPhysics.NewtonianGravity.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.Y.NC
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Sharp
import OAI.MathematicalPhysics.NewtonianGravity.NC.Symplectic
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic

/-!
# Normalized bases: profiles, identities and packing

## Analytic profiles with degenerating widths

We model bounded quantities as NC-analytic functions of joint variables (all scales
and the normalized base point). For packing and the tensor, we split off explicit
multiples of the inverse widths before proving analyticity. In particular in the
packed tensor:

* the thin mass width never enters as a denominator, since the corresponding
  packing term is constant along the base;
* the square of the thin spin inverse width never enters, since that packing
  term has one-dimensional range, so pushes a skew tensor to zero.

Thus the sharp tensor has at most simple growth, inverse thin spin width.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.NBScale
open scoped FastCore FastNormed FastBox FastCoord FastBoxCLM
set_option maxSynthPendingDepth 3
open NC Symp Filter Topology ContinuousLinearMap

variable {D : Dim} {s : NBScale D}
variable {E F G : Type} [FastBox E] [FastBox F] [FastBox G]
variable [Coord E] [Coord F] [Coord G]

/-- A scale-dependent map, as a joint function of continuous variables. -/
def family (f : NBScale D → E → F) (I : D.Idx) (z : Record × E) : F :=
  f (ofRecord I z.1) z.2

/-- Joint NC-analyticity. -/
abbrev Regular (s : NBScale D) (p : E) (f : NBScale D → E → F) : Prop :=
  NCAt (family f s.idx) (s.record, p)

namespace Regular

variable {p : E} {f : NBScale D → E → F}

lemma fiber (h : Regular s p f) : AnalyticAt ℝ (f s) p :=
  h.analyticAt.comp (analyticAt_const.prod analyticAt_id)

private lemma post {f : E → F} {g : F → G} (hf : NCAt f p) (hg : NCAt g (f p)) :
    NCAt (g ∘ f) p := hg.comp hf

lemma chain {g : NBScale D → F → G} (hg : Regular s (f s p) g)
    (hf : Regular s p f) :
    Regular s p (fun t x => g t (f t x)) :=
  post (NCAt.id.fst.pair hf) hg

private lemma d₂ {q : F} {g : NBScale D → E × F → G}
    (hg : Regular s (p, q) g) :
    Regular s (p, q) (fun t z => fderiv ℝ (fun y => g t (z.1, y)) z.2) := by
  let L := (inr ℝ Record (E × F)).comp (inr ℝ E F)
  have hL : NCConst L := by unfold L; nc
  refine (hg.fderiv.clm_comp (.const hL)).congr ?_
  filter_upwards [hg.eventually] with z hz
  have hi : HasFDerivAt (fun y => (z.1, z.2.1, y)) L z.2.2 :=
    by
      have h := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2.2).prodMk
        ((hasFDerivAt_const z.2.1 z.2.2).prodMk (hasFDerivAt_id _))
      exact h
  exact (hz.analyticAt.differentiableAt.hasFDerivAt.comp z.2.2 hi).fderiv.symm

end Regular

lemma reg_raw (s : NBScale D) (a : Alpha) : Regular s a raw := by
  change NCAt (fun z : Record × Alpha => z.1.1 + (z.1.2.1 * z.2.1, z.1.2.2.1 • z.2.2)) _
  nc

lemma reg_jRaw (s : NBScale D) (a : Alpha) : Regular s a (fun t x => (t.raw x).1) :=
  (s.reg_raw a).fst

lemma reg_cf (s : NBScale D) (p : D.NB) : Regular s p cf := by
  have h : Regular s p (fun _ x => x.alpha) := NCAt.id.snd.fst.snd.fst
  exact ((s.reg_raw _).chain h).pair NCAt.id.snd.fst.snd.snd

lemma reg_lam (s : NBScale D) (p : D.NB) : Regular s p lam :=
  NCAt.id.fst.snd.snd.snd.mul NCAt.id.snd.fst.fst

def field (s : NBScale D) (p : D.NB) : D.Field :=
  (s.lam p, s.lam p • 1, s.lam p)

lemma reg_field (s : NBScale D) (p : D.NB) : Regular s p field :=
  let h := s.reg_lam p
  have hc : NCConst (1 : V D.d →L[ℝ] V D.d) := by nc
  h.pair ((h.smul (.const hc)).pair h)

namespace Good
open Regular
variable {p : D.NB} (h : s.Good p)
include h

lemma eventually_joint :
    ∀ᶠ z in 𝓝 (s.record, p), (ofRecord s.idx z.1).Good z.2 := by
  filter_upwards [(s.reg_cf p).continuousAt.eventually h.cf.eventually,
    continuousAt_id.snd.snd.eventually_ne h.spin] with z a b using ⟨a, b⟩

lemma reg_base : Regular s p base :=
  post ((s.reg_cf p).pair NCAt.id.snd.snd) (h.cf.ncAt_base s.idx h.spin)

lemma reg_inputs : Regular s p NBScale.inputs :=
  post ((s.reg_cf p).pair ((s.reg_field p).pair NCAt.id.snd.snd))
    (h.cf.ncAt_inputs s.idx _ h.spin)

lemma reg_par : Regular s p par :=
  NCAt.id.snd.fst.fst.pair h.reg_inputs.snd

lemma reg_c : Regular s p c :=
  post ((s.reg_cf p).pair NCAt.id.snd.snd) (h.cf.ncAt_c h.spin)

lemma reg_M : Regular s p (fun t x => (t.w x).M) :=
  post h.reg_inputs.snd.fst h.cf.pos.ncAt_M

lemma reg_sc : Regular s p sc :=
  (h.reg_M.pow 2).div h.reg_c (h.cf.c_pos h.spin).ne'

lemma reg_time : Regular s p time :=
  h.reg_M.div (h.reg_c.pow 3) (pow_ne_zero _ (h.cf.c_pos h.spin).ne')

end Good

lemma reg_phys (s : NBScale D) (r : D.NBPar) : Regular s r phys := by
  let f (z : Record × D.NBPar) := z.1.2.2.2 * z.2.1
  have h : NCAt f (s.record, r) := NCAt.id.fst.snd.snd.snd.mul NCAt.id.snd.fst
  have hc : NCConst (1 : V D.d →L[ℝ] V D.d) := by nc
  exact (h.pair ((h.smul (.const hc)).pair h)).pair NCAt.id.snd.snd

/-! ### Packing split -/

section
variable (s)

def packData (x : D.NBPar × D.Base) :=
  (s.phys x.1).cf s.idx x.2

def pack0 (x : D.NBPar × D.Base) : D.NB :=
  ((x.1.1, 0, (s.packData x).2), x.2.2)

def jump (x : D.NBPar × D.Base) : ℝ :=
  (s.packData x).j - s.center.1

def incl (D : Dim) : ℝ →L[ℝ] D.NB :=
  (0 : ℝ →L[ℝ] ℝ).prod (((1 : ℝ →L[ℝ] ℝ).prod 0).prod 0) |>.prod 0

def packJ (x : D.NBPar × D.Base) :=
  incl D (s.jump x)

def shift (r : D.NBPar) : D.NB :=
  ((0, (0, r.2.1.1 - s.center.2), 0), 0)

def packM (x : D.NBPar × D.Base) : D.NB :=
  s.shift x.1

end

private lemma pack_sum_aux {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℝ A] [Module ℝ B] [Module ℝ C]
    (a : A) (b : B) (c : C) (x : ℝ) (y : ℝ × ℝ) (u v : ℝ) :
    ((a, (x / u, v • y), b), c) =
      ((a, (0, 0), b), c) + u⁻¹ • ((0, (x, 0), 0), 0) + v • ((0, (0, y), 0), 0) := by
  simp only [Prod.mk_add_mk, Prod.smul_mk, smul_zero, zero_add, add_zero,
    smul_eq_mul, mul_zero, div_eq_inv_mul]

lemma pack_sum (s : NBScale D) (r : D.NBPar) (b : D.Base) :
    s.pack r b = s.pack0 (r, b) + s.ell⁻¹ • s.packJ (r, b) + s.ellμ⁻¹ • s.packM (r, b) :=
  pack_sum_aux ..

open Regular
variable {x : D.NBPar × D.Base}

lemma reg_packData (hx : (s.phys x.1).Good s.idx x.2) :
    Regular s x packData :=
  have hr : Regular s x (fun _ z => z.1) := NCAt.id.snd.fst
  post (((s.reg_phys _).chain hr).pair NCAt.id.snd.snd) hx.ncAt_cf

lemma reg_pack0 (hx : (s.phys x.1).Good s.idx x.2) :
    Regular s x pack0 :=
  (NCAt.id.snd.fst.fst.pair (NCAt.zero.pair (reg_packData hx).snd)).pair NCAt.id.snd.snd.snd

lemma reg_jump (hx : (s.phys x.1).Good s.idx x.2) :
    Regular s x jump :=
  (reg_packData hx).fst.fst.sub NCAt.id.fst.fst.fst

lemma reg_packJ (hx : (s.phys x.1).Good s.idx x.2) :
    Regular s x packJ :=
  (NCAt.zero.pair (((reg_jump hx).pair .zero).pair .zero)).pair .zero

lemma reg_packM (s : NBScale D) (x : D.NBPar × D.Base) :
    Regular s x packM :=
  let h := (NCAt.id (x := (s.record, x))).snd.fst.snd.fst.fst.sub NCAt.id.fst.fst.snd
  (NCAt.zero.pair ((NCAt.zero.pair h).pair .zero)).pair .zero

/-! ### Tensor split -/

def jac (f : NBScale D → D.NBPar × D.Base → D.NB) (s : NBScale D) (p : D.NB) :=
  fderiv ℝ (fun b => f s (s.par p, b)) (s.base p)

def thick (s : NBScale D) (p : D.NB) :=
  Sharp.push (D.baseTensor (s.lam p)) (jac pack0 s p)

def thin (s : NBScale D) (p : D.NB) :=
  Sharp.push (D.baseTensor (s.lam p)) (jac pack0 s p + jac packJ s p) - s.thick p

section
omit [Coord E] [Coord F]

private lemma skew_smul (c : ℝ) {P : Bivec E} (hp : Sharp.IsSkew P) :
    Sharp.IsSkew (c • P) := by
  intro a b
  rw [smul_apply, smul_apply, map_smul, map_smul, hp a b, smul_neg]

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Three.Dim.baseTensor_skew (D : Dim) (r : ℝ) :
    Sharp.IsSkew (D.baseTensor r) :=
  (skew_smul _ (Y.isSymp_omega (κ := D.Ext) (d := D.d)).sharp_isSkew).prod
    (isSymp_canon (V (D.d - 1))).sharp_isSkew

private lemma push_affine {P : Bivec E} (hp : Sharp.IsSkew P)
    (A : E →L[ℝ] F) {B : E →L[ℝ] F} (c : ℝ)
    {u : E →L[ℝ] ℝ} {v : ℝ →L[ℝ] F} (hb : B = v.comp u) :
    Sharp.push P (A + c • B) =
      Sharp.push P A + c • (Sharp.push P (A + B) - Sharp.push P A) := by
  ext a
  have hz : B (P (a.comp B)) = 0 := by
    have e : a.comp B = a (v 1) • u := by
      ext x
      rw [hb, comp_apply, comp_apply, smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul,
        ← map_smul, ← map_smul, smul_eq_mul, mul_one]
    rw [e, hb, comp_apply, map_smul, map_smul, hp.self, smul_zero, map_zero]
  simp only [add_apply, smul_apply, sub_apply, Sharp.push_apply, comp_add, comp_smul,
    map_add, map_smul, hz, smul_zero, add_zero]
  rw [add_assoc, add_assoc, add_sub_cancel_left, smul_add]

private lemma push_fderiv {P : Bivec E} (hp : Sharp.IsSkew P)
    {f : E → F} {j : E → ℝ} {v : ℝ →L[ℝ] F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hj : DifferentiableAt ℝ j x)
    {g : E → F} {c : ℝ} {d : F} (he : ∀ y, g y = f y + c • v (j y) + d) :
    Sharp.push P (fderiv ℝ g x) =
      Sharp.push P (fderiv ℝ f x) +
        c • (Sharp.push P (fderiv ℝ f x + fderiv ℝ (v ∘ j) x) -
          Sharp.push P (fderiv ℝ f x)) := by
  have hv := v.hasFDerivAt.comp x hj.hasFDerivAt
  have hd := ((hf.hasFDerivAt.add (hv.const_smul c)).add_const d).fderiv
  rw [hv.fderiv, funext he]
  exact (congrArg (Sharp.push P) hd).trans (push_affine hp _ c rfl)

end

-- Avoid expensive unfoldings of pointwise arithmetic in defeq checks.
attribute [local irreducible] HAdd.hAdd HSMul.hSMul HSub.hSub

lemma tensor_sum {p : D.NB} (h : (s.inputs p).Good s.idx (s.base p)) :
    s.tensor p = s.thick p + s.ell⁻¹ • s.thin p := by
  let x := (s.par p, s.base p)
  have hi : AnalyticAt ℝ (fun b => (x.1, b)) x.2 := analyticAt_const.prod analyticAt_id
  have hf := ((reg_pack0 (s := s) (x := x) h).fiber.comp (x := x.2) hi).differentiableAt
  have hj := ((reg_jump (s := s) (x := x) h).fiber.comp (x := x.2) hi).differentiableAt
  have e := push_fderiv (v := incl D) (d := s.ellμ⁻¹ • s.shift x.1)
    (D.baseTensor_skew (s.lam p)) hf hj (c := s.ell⁻¹) (g := s.pack x.1) (s.pack_sum x.1)
  exact e

/-! ### Regularity of the split tensor -/

private lemma nc_push {P : E → Bivec F} {A : E → F →L[ℝ] G} {x : E}
    (hp : NCAt P x) (ha : NCAt A x) :
    NCAt (fun y => Sharp.push (P y) (A y)) x :=
  .clm fun _ h => ha.clm_apply (hp.clm_apply ((NCAt.const h).clm_comp ha))

private lemma nc_prod {P : E → Bivec F} {Q : E → Bivec G} {x : E}
    (hp : NCAt P x) (hq : NCAt Q x) :
    NCAt (fun y => Sharp.prod (P y) (Q y)) x := by
  unfold Sharp.prod
  exact (nc_push hp (.const (by nc))).add (nc_push hq (.const (by nc)))

private lemma nc_omega (D : Dim) : NCConst (Y.omega D.Ext D.d) :=
  .clm fun _ hx => .clm fun _ hy =>
    NCAt.of_const (x := (0 : ℝ)) (Y.nc_omega (.const hx) (.const hy))

lemma nc_base (D : Dim) (r : ℝ) : NCAt D.baseTensor r :=
  nc_prod (NCAt.id.smul (.const (nc_omega D).inverse))
    (.const (NCConst.canon (V (D.d - 1))).inverse)

namespace Good
variable {p : D.NB} (h : s.Good p)
include h

lemma inputs : (s.inputs p).Good s.idx (s.base p) :=
  h.cf.good_inputs s.idx (s.field p) h.spin

private lemma reg_jac {f : NBScale D → D.NBPar × D.Base → D.NB}
    (hf : Regular s (s.par p, s.base p) f) :
    Regular s p (jac f) :=
  hf.d₂.chain (f := fun t b => (t.par b, t.base b)) (h.reg_par.pair h.reg_base)

lemma reg_thick : Regular s p thick :=
  nc_push (post (s.reg_lam p) (nc_base D _)) (h.reg_jac (reg_pack0 h.inputs))

lemma reg_thin : Regular s p thin :=
  let h₀ := h.reg_jac (reg_pack0 h.inputs)
  let hJ := h.reg_jac (reg_packJ h.inputs)
  (nc_push (post (s.reg_lam p) (nc_base D _)) (h₀.add hJ)).sub h.reg_thick

end Good
end OAI.MathematicalPhysics.NewtonianGravity.Three.NBScale

/-!
## Pointwise normalized-base identities

Round trips, transformation laws and Poisson tensor.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open scoped FastNormed FastBox FastBoxCLM FastCoord FastCore
set_option maxSynthPendingDepth 3
open Filter Topology Symp

namespace NBScale

variable {D : Dim} {s : NBScale D}

theorem Pos.raw_offset (h : s.Pos) (a : Alpha) : s.raw (s.offset a) = a := by
  apply Prod.ext
  · change _ + s.ell * (_ / s.ell) = _
    rw [mul_div_cancel₀ _ h.ell.ne', add_sub_cancel ..]
  · change _ + s.ellμ • (s.ellμ⁻¹ • _) = _
    rw [smul_inv_smul₀ h.ellμ.ne', add_sub_cancel ..]

theorem Pos.offset_raw (h : s.Pos) (a : Alpha) : s.offset (s.raw a) = a := by
  apply Prod.ext
  · change (_ + _ - _) / s.ell = _
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h.ell.ne']
  · change s.ellμ⁻¹ • (_ + _ - _) = _
    rw [add_sub_cancel_left, inv_smul_smul₀ h.ellμ.ne']

theorem Pos.cf_pack (h : s.Pos) (r : D.NBPar) (b : D.Base) :
    s.cf (s.pack r b) = (s.phys r).cf s.idx b :=
  Prod.ext (h.raw_offset _) rfl

variable {r : D.NBPar} {b : D.Base} {p : D.NB}

theorem Pos.good_pack (h : s.Pos) (hb : (s.phys r).Good s.idx b) :
    s.Good (s.pack r b) :=
  ⟨by rw [h.cf_pack]; exact hb.good_cf, hb.spin⟩

theorem Good.cf_inputs (h : s.Good p) : (s.inputs p).cf s.idx (s.base p) = s.cf p :=
  h.cf.cf_inputs s.idx (s.field p) h.spin

theorem Good.c_inputs (h : s.Good p) : (s.inputs p).c s.idx (s.base p).1 = s.c p :=
  h.cf.c_inputs s.idx (s.field p) h.spin

theorem Good.sc_inputs (h : s.Good p) : (s.inputs p).sc s.idx (s.base p).1 = s.sc p := by
  rw [Dim.Inputs.sc, h.c_inputs]; rfl

theorem Good.j_inputs (h : s.Good p) : (s.inputs p).j s.idx (s.base p) = s.j p :=
  congrArg Dim.CF.j h.cf_inputs

theorem Good.c_pos (h : s.Good p) : 0 < s.c p :=
  h.cf.c_pos h.spin

theorem Good.sc_pos (h : s.Good p) : 0 < s.sc p := by
  rw [← h.sc_inputs]; exact h.inputs.sc_pos

theorem Good.j_pos (h : s.Good p) : 0 < s.j p := h.cf.j_pos

theorem Good.I (h : s.Good p) : p.spin.I = s.j p * s.sc p := by
  rw [← h.j_inputs, Dim.Inputs.j, h.sc_inputs, div_mul_cancel₀ _ h.sc_pos.ne']
  rfl

theorem Pos.base_pack (h : s.Pos) (hb : (s.phys r).Good s.idx b) :
    s.base (s.pack r b) = b := by
  rw [base, h.cf_pack]; exact hb.base_cf

theorem Pos.par_pack (h : s.Pos) (hb : (s.phys r).Good s.idx b) :
    s.par (s.pack r b) = r := by
  refine Prod.ext rfl ?_
  change ((s.cf (s.pack r b)).inputs s.idx (s.phys r).1 b.2).2 = _
  rw [h.cf_pack, hb.inputs_cf]
  rfl

theorem Pos.inputs_pack (h : s.Pos) (hb : (s.phys r).Good s.idx b) :
    s.inputs (s.pack r b) = s.phys r :=
  congrArg _ (h.par_pack hb)

theorem Good.pack_base (h : s.Good p) (hs : s.Pos) :
    s.pack (s.par p) (s.base p) = p := by
  change ((p.q, s.offsetCF ((s.inputs p).cf _ _)), p.spin) = p
  rw [h.cf_inputs]
  exact Prod.ext (Prod.ext rfl (Prod.ext (hs.offset_raw _) rfl)) rfl

theorem Good.eventually (h : s.Good p) : ∀ᶠ y in 𝓝 p, s.Good y :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually_joint

theorem Good.analytic_par (h : s.Good p) : AnalyticAt ℝ s.par p :=
  h.reg_par.fiber

theorem Good.analytic_base (h : s.Good p) : AnalyticAt ℝ s.base p :=
  h.reg_base.fiber

theorem Good.analytic_inputs (h : s.Good p) : AnalyticAt ℝ s.inputs p :=
  h.reg_inputs.fiber

theorem Good.analytic_c (h : s.Good p) : AnalyticAt ℝ s.c p :=
  h.reg_c.fiber

theorem Good.analytic_sc (h : s.Good p) : AnalyticAt ℝ s.sc p :=
  h.reg_sc.fiber

theorem Good.analytic_j (_h : s.Good p) : AnalyticAt ℝ s.j p :=
  AnalyticAt.ngFst (AnalyticAt.ngFst (s.reg_cf p).fiber)

theorem Good.analytic_cf (_h : s.Good p) : AnalyticAt ℝ s.cf p :=
  (s.reg_cf p).fiber

theorem analytic_packFull (hb : (s.phys r).Good s.idx b) :
    AnalyticAt ℝ (Function.uncurry s.pack) (r, b) := by
  have h0 := (reg_pack0 (x := (r, b)) hb).fiber
  have hJ := (reg_packJ (x := (r, b)) hb).fiber
  have hM := (s.reg_packM (r, b)).fiber
  have h := (h0.add ((analyticAt_const (v := s.ell⁻¹)).smul hJ)).add
    ((analyticAt_const (v := s.ellμ⁻¹)).smul hM)
  exact h.congr (Eventually.of_forall fun _ => (s.pack_sum _ _).symm)

theorem analytic_pack (hb : (s.phys r).Good s.idx b) :
    AnalyticAt ℝ (s.pack r) b :=
  (analytic_packFull hb).comp (analyticAt_const.prod analyticAt_id)

variable {g : D.Symmetry}

theorem cf_nb (s : NBScale D) (p : D.NB) (g : D.Symmetry) : s.cf (g.nb p) = s.cf p := rfl

theorem Good.nb (h : s.Good p) (g : D.Symmetry) : s.Good (g.nb p) :=
  ⟨h.cf, fun e => h.spin (g.spinor_bijective.1 (e.trans (map_zero g.spinor).symm))⟩

theorem Good.sc_nb (h : s.Good p) (g : D.Symmetry) :
    s.sc (g.nb p) = g.action * s.sc p := by
  apply mul_left_cancel₀ h.j_pos.ne'
  have hi := (h.nb g).I
  change (g.spinor p.spin).I = s.j p * _ at hi
  rw [← hi, g.I_spinor, h.I, mul_left_comm]

theorem Good.base_nb (h : s.Good p) (hg : g.Diag) :
    s.base (g.nb p) = g.base (s.base p) :=
  h.cf.base_spinor s.idx h.spin g hg

private theorem phys_nb (r : D.NBPar) (hg : g.Diag) :
    s.phys (g.nbPar r) = g.inputs (s.phys r) :=
  (g.inputs_phys hg (s.dq * r.1) r.2.1 r.2.2).symm

theorem Good.inputs_nb (h : s.Good p) (hg : g.Diag) :
    s.inputs (g.nb p) = g.inputs (s.inputs p) := by
  have he : g.fieldMap (s.field p) = s.field p :=
    congrArg Prod.fst (phys_nb (s := s) (s.par p) hg).symm
  have hi := h.cf.inputs_spinor s.idx (s.field p) h.spin g hg
  rw [he] at hi
  exact hi

theorem Good.par_nb (h : s.Good p) (hg : g.Diag) :
    s.par (g.nb p) = g.nbPar (s.par p) :=
  have he := congrArg Prod.snd (h.inputs_nb hg)
  Prod.ext rfl he

theorem pack_nb (hb : (s.phys r).Good s.idx b) (hg : g.Diag) :
    s.pack (g.nbPar r) (g.base b) = g.nb (s.pack r b) := by
  unfold pack
  rw [phys_nb _ hg, hb.cf_symmetry g hg]
  rfl

end NBScale

namespace Dim

variable {D : Dim} {lam : ℝ}

section
open ContinuousLinearMap
variable {E F : Type} [FastBox E] [FastBox F]

private theorem inverse_pair {Ω : Bil E} {σ : Bil F} (h : IsSymp Ω)
    (g : IsSymp σ) (hlam : lam ≠ 0) :
    Sharp.prod (lam • Ω.inverse) σ.inverse = (prodForm (lam⁻¹ • Ω) σ).inverse := by
  have hn := inv_ne_zero hlam
  refine ContinuousLinearMap.ext fun a => ?_
  rw [inverse_prodForm (h.smul hn) g, h.inverse_smul hn, inv_inv, Sharp.prod_apply]

private theorem symm_inverse {Ω : Bil E} (h : IsSymp Ω)
    {A : E →L[ℝ] E} (ha : Function.Surjective A)
    {c : ℝ} (hp : Preserves (c • Ω) Ω A) :
    Sharp.push Ω.inverse A = c • Ω.inverse := by
  refine ContinuousLinearMap.ext fun b => h.injective (ContinuousLinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := ha y
  rw [Sharp.push_apply, hp, smul_apply, h.apply_inverse, smul_apply, smul_apply, map_smul,
    h.apply_inverse, smul_apply, comp_apply]

private theorem all_symm {P : ℝ → Bivec E} (hd : AnalyticAt ℝ P 0)
    {A : E →L[ℝ] E} {c : ℝ} (h : ∀ r ≠ 0, Sharp.push (P r) A = c • P r) :
    Sharp.push (P lam) A = c • P lam := by
  rcases eq_or_ne lam 0 with rfl | hn
  · have hf : ContinuousAt (fun r => Sharp.push (P r) A) 0 :=
      (Sharp.differentiableAt_push hd.differentiableAt (differentiableAt_const A)).continuousAt
    have hg : ContinuousAt (fun r => c • P r) 0 := hd.continuousAt.const_smul c
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0)
      hf.continuousWithinAt hg.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] using h
  · exact h lam hn

end

theorem baseTensor_eq (hlam : lam ≠ 0) :
    D.baseTensor lam = (D.baseForm lam).inverse :=
  inverse_pair Y.isSymp_omega (isSymp_canon _) hlam

theorem baseTensor_symm (lam : ℝ) (g : D.Symmetry) :
    Sharp.push (D.baseTensor lam) g.base = g.action • D.baseTensor lam :=
  all_symm (NBScale.nc_base D _).analyticAt fun r hr => by
    rw [baseTensor_eq hr]
    exact symm_inverse (D.baseForm_isSymp hr) g.base_bijective.2 (g.base_preserves r)

end Dim

namespace NBScale

variable {D : Dim} {s : NBScale D} {p : D.NB}

theorem Good.tensor_skew (_h : s.Good p) : Sharp.IsSkew (s.tensor p) :=
  (D.baseTensor_skew _).push _

theorem Good.analytic_tensor (h : s.Good p) : AnalyticAt ℝ s.tensor p :=
  (h.reg_thick.fiber.add
    ((analyticAt_const (v := s.ell⁻¹)).smul h.reg_thin.fiber)).congr
    (h.eventually.mono fun _ hy => (tensor_sum hy.inputs).symm)

theorem Pos.tensor_pack {r : D.NBPar} {b : D.Base} (hs : s.Pos)
    (hb : (s.phys r).Good s.idx b) :
    s.tensor (s.pack r b) =
      Sharp.push (D.baseTensor (s.dq * r.1)) (fderiv ℝ (s.pack r) b) := by
  rw [tensor, hs.par_pack hb, hs.base_pack hb]
  rfl

theorem fiber_eventually {θ : D.Inputs} {I : D.Idx} {b : D.Base} (hb : θ.Good I b) :
    ∀ᶠ y in 𝓝 b, θ.Good I y :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hb.eventually

private theorem Pos.poisson_pack {r : D.NBPar} {b : D.Base} (hs : s.Pos)
    (hb : (s.phys r).Good s.idx b) :
    Sharp.IsPoissonAt s.tensor (s.pack r b) :=
  have h := hs.good_pack hb
  (Sharp.isPoissonAt_const (D.baseTensor_skew (s.dq * r.1)) b).projects
    (analytic_pack hb).contDiffAt h.analytic_tensor.differentiableAt
    (h.eventually.mono fun _ hy => hy.tensor_skew)
    ((fiber_eventually hb).mono fun _ hy => (hs.tensor_pack hy).symm)

theorem Good.poisson (h : s.Good p) (hs : s.Pos) : Sharp.IsPoissonAt s.tensor p :=
  (h.pack_base hs) ▸ hs.poisson_pack h.inputs

section
open ContinuousLinearMap
variable {E F : Type} [FastBox E] [FastBox F]

private theorem push_twice {G : Type} [FastBox G] (P : Bivec E) (u : E →L[ℝ] F)
    (v : F →L[ℝ] G) :
    Sharp.push (Sharp.push P u) v = Sharp.push P (v.comp u) :=
  ContinuousLinearMap.ext fun _ => rfl

private theorem commute {A : E →L[ℝ] E} {B : F →L[ℝ] F}
    {P : Bivec E} {c : ℝ} (hp : Sharp.push P A = c • P)
    {f g : E → F} {x}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (A x))
    (he : g ∘ A =ᶠ[𝓝 x] B ∘ f) :
    Sharp.push (Sharp.push P (fderiv ℝ f x)) B =
      c • Sharp.push P (fderiv ℝ g (A x)) := by
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hg A.differentiableAt, fderiv_comp x B.differentiableAt hf,
    A.fderiv, B.fderiv] at hd
  rw [push_twice, ← hd]
  rw [← push_twice, hp]
  refine ContinuousLinearMap.ext fun _ => ?_
  rw [Sharp.push_apply, smul_apply, map_smul, smul_apply, Sharp.push_apply]

end

theorem Good.tensor_nb {g : D.Symmetry} (h : s.Good p) (hg : g.Diag) :
    Sharp.push (s.tensor p) g.nb = g.action • s.tensor (g.nb p) := by
  have hb : (s.phys (g.nbPar (s.par p))).Good s.idx (g.base (s.base p)) := by
    rw [phys_nb _ hg]
    exact h.inputs.symmetry g
  unfold tensor
  rw [h.par_nb hg, h.base_nb hg]
  exact commute (Dim.baseTensor_symm _ g) (analytic_pack h.inputs).differentiableAt
    (analytic_pack hb).differentiableAt
    ((fiber_eventually h.inputs).mono fun _ hy => pack_nb hy hg)

end NBScale
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Packing the physical ranges

To use normalized base estimates on the whole physical range, we show that
the corresponding normalized points approach a fixed compact set of centers.
This uses in particular that the spin and mass offsets stay bounded.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open scoped FastCore FastNormed FastBox FastBoxCLM FastCoord
set_option maxSynthPendingDepth 3

open Filter Topology

variable {D : Dim}

def Dim.NB.zeroQ (p : D.NB) : D.NB := ((0, p.data), p.spin)

namespace Setup

/-- Range of packed physical points near the setup. -/
def packRange (S : Setup D) (j : ℝ) (K : D.Env)
    (k : Knobs) (n : ℕ) (s : Setting D) : Set D.NB :=
  { p | ∃ w e b, S.Near j K n (scaleL n ^ (-2 * k.A)) w e b ∧ S.pack j k n s w e b = p }

variable {S : Setup D} {j : ℝ} {K : D.Env}
  {k : Knobs} {n : ℕ} {s : Setting D} {w : D.Weights} {e : ℝ} {b : D.Base}

lemma Near.pack_mem {r : ℝ} (h : S.Near j K n r w e b)
    (hr : r ≤ scaleL n ^ (-2 * k.A)) :
    S.pack j k n s w e b ∈ S.packRange j K k n s :=
  ⟨w, e, b, ⟨h.mem, h.mass.trans hr, h.spin.trans hr⟩, rfl⟩

lemma offset_bound (hs : s.Good S k n) (h : S.Near j K n (scaleL n ^ (-2 * k.A)) w e b) :
    ‖(S.pack j k n s w e b).alpha‖ ≤ 2 := by
  let t := S.nb j k n s
  have tp := S.nb_pos j k n s
  have hp : 0 < k.A := k.lo_pos _
  have ms : scaleL n ^ (-1.0399 * k.A) ≤ t.ellμ := by
    simp only [t, nb, Knobs.X, ← Real.rpow_mul (scaleL.pos n).le]
    exact Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _) (by linarith only [hp])
  have sm : scaleL n ^ (-2 * k.A) ≤ t.ellμ :=
    (Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _) (by linarith only [hp])).trans ms
  have me : t.ellμ ≤ t.ell :=
    Real.rpow_le_rpow_of_exponent_le (k.one_le_X _) (by norm_num)
  rw [pack_eq, Prod.norm_def, max_le_iff]
  constructor
  · change ‖((D.physical n w e).j S.idx b - j) / t.ell‖ ≤ _
    rw [norm_div, ← dist_eq_norm, Real.norm_of_nonneg tp.ell.le]
    exact ((div_le_one tp.ell).mpr ((h.spin.trans sm).trans me)).trans one_le_two
  · change ‖t.ellμ⁻¹ • (w.1 - s.mass k n)‖ ≤ _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg tp.ellμ.le, ← dist_eq_norm,
      inv_mul_le_iff₀ tp.ellμ, mul_two]
    refine (dist_triangle _ S.w.1 _).trans (add_le_add ?_ ?_)
    · exact h.mass.trans sm
    · rw [dist_comm]
      exact hs.mass.trans ms

lemma compact_zeroQ (hK : D.Bounded S.idx K) :
    ∃ M, IsCompact M ∧ M ⊆ D.nbDom ∧ ∀ j k n s, s.Good S k n →
      ∀ p ∈ S.packRange j K k n s, p.zeroQ ∈ M := by
  let f : Alpha × D.Inputs × D.Base → D.NB :=
    fun x => ((0, x.1, (x.2.1.cf S.idx x.2.2).2), x.2.2.2)
  let A := Metric.closedBall (0 : Alpha) 2
  refine ⟨f '' (A ×ˢ K), ?_, ?_, ?_⟩
  · refine (((isCompact_closedBall _ _).prod hK.compact).image_of_continuousOn
      (fun x hx => ContinuousAt.continuousWithinAt ?_))
    have h := (hK.good _ hx.2).ncAt_cf.1.continuousAt
    exact (continuousAt_const.prodMk
      (continuousAt_fst.prodMk (h.comp (x := x) (f := Prod.snd) continuousAt_snd).snd)).prodMk
        continuousAt_snd.snd.snd
  · rintro _ ⟨x, hx, rfl⟩
    have h := hK.good _ hx.2
    exact ⟨rfl, h.good_cf.toMem, h.spin⟩
  · rintro j k n s hs p ⟨w, e, b, h, rfl⟩
    refine ⟨((S.pack j k n s w e b).alpha, D.physical n w e, b),
      ⟨mem_closedBall_zero_iff.mpr (offset_bound hs h), h.mem⟩, ?_⟩
    rw [pack_eq]; rfl

lemma approaches_pack {ι : Type} {l : Filter ι} {n : ι → ℕ} {s : ι → Setting D}
    (hk : k.A < 0.1) (hn : Tendsto n l atTop) (hs : ∀ᶠ i in l, (s i).Good S k (n i))
    (hK : D.Bounded S.idx K) :
    Approaches l D.nbDom (fun i => S.packRange j K k (n i) (s i)) := by
  obtain ⟨M, hM, sM, h⟩ := compact_zeroQ hK
  refine (Approaches.compact l hM sM).perturb ((Knobs.tendsto_qPhys hk).comp hn) ?_
  filter_upwards [hs] with i hi p hp
  refine ⟨p.zeroQ, h _ _ _ _ hi p hp, ?_⟩
  have he : p.q = k.qPhys (n i) := by obtain ⟨_, _, _, _, rfl⟩ := hp; rfl
  have hp := (k.qPhys_pos (n i)).le
  change max (max (dist p.q 0) (dist p.data p.data)) (dist p.spin p.spin) ≤ k.qPhys (n i)
  rw [he, dist_zero_right, Real.norm_of_nonneg hp, dist_self, dist_self,
    max_eq_left hp, max_eq_left hp]

end Setup
end OAI.MathematicalPhysics.NewtonianGravity.Three
