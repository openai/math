module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Setting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division.AngularLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# Symbol calculus for quadratic division (V.D1)

Frequency splitting for plane-wave jets, and calculus for transporting
these symbols from frozen data to the actual coefficients on the torus.

* `Frozen`: complex symbol identities using `Setting`'s split and
  jet pages (the matrices of plane-wave jet factors). For reconstruction
  we need to replace page at a spacetime frequency by page on the
  corresponding sheet. Use an exact polynomial divided difference.
* `Ink`: compactly frequency-supported symbols on settings. We
  paint these on a form (cut off, wrap, restore actual frequency).
  This produces torus symbols of any required regularity, and stable
  under negligible perturbations.
* `Terrain`: resulting torus symbols. Key identities:
  `Valid.split`, `Valid.emits`, `Valid.read`, `Valid.reconstruct`.
  `Region` for regularity results.
* `Slot.Tuned`: polarization and regularity conditions for
  half-wave symbols. The terrain symbols furnish such slots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Ultra Render Micro EAlg Matrix Setting Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

attribute [local instance] Wave.makePolarBase

abbrev Osc := Matrix SymIx SymIx ℂ
abbrev Beam := Matrix JetIx SymIx ℂ

/-! ## Planes -/

variable {I J K : Type}

def cm : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℂ :=
  Complex.ofRealCLM.toLinearMap.mapMatrix

theorem cm_apply (A : Matrix I J ℝ) (i : I) (j : J) : cm A i j = A i j := rfl

theorem cm_col (A : Matrix I J ℝ) (j : J) : (cm A).col j = injectVec ℂ (A.col j) := rfl

theorem cm_one [DecidableEq I] : cm (1 : Matrix I I ℝ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

theorem cm_transpose (A : Matrix I J ℝ) : cm Aᵀ = (cm A)ᵀ := rfl

theorem cm_mul [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    cm (A * B) = cm A * cm B :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem cm_vec [Fintype J] (A : Matrix I J ℝ) (v : J → ℝ) :
    injectVec ℂ (A *ᵥ v) = cm A *ᵥ injectVec ℂ v := by
  funext i
  simp only [mulVec, dotProduct, injectVec_apply, cm_apply]
  push_cast
  rfl

theorem mul_col [Fintype J] {R : Type} [Semiring R] (A : Matrix I J R) (B : Matrix J K R)
    (k : K) :
    (A * B).col k = A *ᵥ B.col k := rfl

def ifreq : V 4 →ₗ[ℝ] Vec ℂ := Complex.I • injectVec ℂ

/-- Matrix of plane-wave jet factors through order two. -/
def page (k : V 4) : Beam :=
  of fun i j => i.1.monom (ifreq k) * (1 : Osc) i.2 j

def deltaMonom (k l n : Vec ℂ) : DiffSlot → ℂ
  | .val => 0
  | .grad i => n i
  | .hess i j => k i * n j + n i * l j

def pageSec (k l n : V 4) : Beam :=
  of fun i j => deltaMonom (ifreq k) (ifreq l) (ifreq n) i.1 * (1 : Osc) i.2 j

theorem page_mulVec (k : V 4) (v : Ten ℂ) :
    page k *ᵥ v = Jets.plane (ifreq k) v := by
  funext i
  simp only [mulVec, dotProduct, page, of_apply, mul_assoc, ← Finset.mul_sum]
  change _ * (1 *ᵥ v) i.2 = _
  rw [one_mulVec]
  rfl

private theorem monom_delta (l n : Vec ℂ) (t : ℂ) (d : DiffSlot) :
    d.monom (l + t • n) = d.monom l + t * deltaMonom (l + t • n) l n d := by
  cases d
  · simp [DiffSlot.monom, deltaMonom]
  · rfl
  · simp only [DiffSlot.monom, deltaMonom, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem page_sec {k l n : V 4} {t : ℝ} (hk : k = l + t • n) :
    page k = page l + t • pageSec k l n := by
  ext i j
  simp only [page, pageSec, hk, map_add, map_smul, of_apply, Matrix.add_apply, Matrix.smul_apply,
    ← Complex.coe_smul, monom_delta]
  rw [add_mul, mul_assoc, smul_eq_mul]

/-! ### Smooth calculus -/

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {b : Budget} {x : Hy X}

/-- Unit cost. -/
abbrev Jt (b : Budget) (f : Hy (X → Y)) (x : Hy X) := AllJetAt b 1 f x

theorem clmJ {A : Hy ℝ} (L : Y →L[ℝ] Z) {f : Hy (X → Y)} (hf : AllJetAt b A f x) :
    AllJetAt b A (fun y => L (f y)) x := by
  simpa only [one_mul] using hf.clm_comp (L := L) (.const _)

theorem lmJ [FiniteDimensional ℝ Y] {A : Hy ℝ} (L : Y →ₗ[ℝ] Z)
    {f : Hy (X → Y)} (hf : AllJetAt b A f x) :
    AllJetAt b A (fun y => L (f y)) x :=
  clmJ L.toContinuousLinearMap hf

theorem constJ (z : Y) : Jt b (fun _ => z) x := .const (.const _)

section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

theorem mulJ {f g : Hy (X → R)} (hf : Jt b f x) (hg : Jt b g x) :
    Jt b (fun y => f y * g y) x := by simpa only [one_mul] using hf.mul hg

theorem smulJ {f : Hy (X → ℝ)} {g : Hy (X → Y)} (hf : Jt b f x) (hg : Jt b g x) :
    Jt b (fun y => f y • g y) x := by simpa only [one_mul] using hf.smul hg

variable [Fintype I] [Fintype J] [Fintype K]

theorem trJ {A : Hy ℝ} {f : Hy (X → Matrix I J Y)} (hf : AllJetAt b A f x) :
    AllJetAt b A (fun y => (f y)ᵀ) x :=
  .pi fun j => .pi fun i => (hf.apply i).apply j

theorem mmJ {f : Hy (X → Matrix I J R)} {g : Hy (X → Matrix J K R)}
    (hf : Jt b f x) (hg : Jt b g x) :
    Jt b (fun y => f y * g y) x :=
  .pi fun i => .pi fun k => .sum fun j _ =>
    mulJ ((hf.apply i).apply j) ((hg.apply j).apply k)

theorem mvJ {f : Hy (X → Matrix I J R)} {g : Hy (X → J → R)}
    (hf : Jt b f x) (hg : Jt b g x) :
    Jt b (fun y => f y *ᵥ g y) x :=
  .pi fun i => .sum fun j _ => mulJ ((hf.apply i).apply j) (hg.apply j)

end

theorem pageJ {k : Hy (X → V 4)} (hk : Jt b k x) :
    Jt b (fun y => page (k y)) x := by
  refine .pi fun ⟨d, i⟩ => .pi fun j => mulJ ?_ (constJ _)
  have h := lmJ ifreq hk
  cases d
  · exact constJ _
  · exact h.apply _
  · exact mulJ (h.apply _) (h.apply _)

theorem pageSecJ {k l n : Hy (X → V 4)} (hk : Jt b k x) (hl : Jt b l x) (hn : Jt b n x) :
    Jt b (fun y => pageSec (k y) (l y) (n y)) x := by
  refine .pi fun ⟨d, i⟩ => .pi fun j => mulJ ?_ (constJ _)
  have h := lmJ ifreq hn
  cases d
  · exact .zero
  · exact h.apply _
  · exact (mulJ ((lmJ ifreq hk).apply _) (h.apply _)).add
      (mulJ (h.apply _) ((lmJ ifreq hl).apply _))

/-! ## Splitting jets at a frozen setting -/

namespace Frozen

variable (s : Setting) (ν : ℝ) (σ : Bool) (c : ℝ) (k : V 4) (ξ : V 3)

def z : V 4 := c • (s.W *ᵥ stretch ν k)

def key : V 4 := z s ν c (tx (s.gen ν σ ξ) ξ)

def normal : V 4 := c • ν • s.normal

def read : Osc := (cm (s.R ν σ k))ᵀ

def beam : Beam := page (key s ν σ c ξ) * cm (s.U ν σ ξ)

def slope : Beam :=
  pageSec (z s ν c k) (key s ν σ c (sp k)) (normal s ν c)

/-- Smooth part of parametrix for reconstructing jets. -/
def pageE : Beam :=
  page (z s ν c k) * (cm (s.E ν k))ᵀ +
    ∑ σ, slope s ν σ c k * cm (s.U ν σ (sp k)) * (cm (s.lift ν σ k))ᵀ

theorem z_eq :
    z s ν c k = key s ν σ c (sp k) + (k 0 - s.gen ν σ (sp k)) • normal s ν c := by
  rw [key, z, stretch_tx, W_tx, z, ← matrix_mulVec, matrix_tx, W_tx, normal]
  rw [smul_comm (_ - _) c, ← smul_add, add_assoc, smul_comm (_ - _) ν, ← mul_smul,
    ← add_smul, ← mul_add, add_sub_cancel]

variable {s ν}

theorem beam_col (hν : ν ≠ 0) (j : SymIx) :
    (beam s ν σ c ξ).col j =
      Wave.oscJet (c • s.key σ ξ) ((s.U ν σ ξ).col j) := by
  rw [beam, mul_col, cm_col]
  by_cases he : s.buffer ν ξ = 0
  · rw [zero_U he, show (0 : Mat 10 10).col j = 0 from rfl, map_zero, mulVec_zero, Wave.oscJet, map_zero]
    exact (Jets.ext fun d => by rw [Jets.part_plane, smul_zero]; rfl)
  rw [page_mulVec, key, z, ← matrix_mulVec, gen, wide_buffer he, one_mul, matrix_phase _ _ _ _ hν]
  rfl

theorem split (h : s.Valid) (hv : ν ≠ 0) :
    cm (s.ell ν k) * cm (s.E ν k) +
        ∑ σ, cm (s.R ν σ k) * (cm (s.U ν σ (sp k)))ᵀ =
      P k • (1 : Osc) := by
  simpa only [map_add, map_sum, cm_mul, cm_transpose, map_smul, cm_one] using
    congrArg cm (h.split hv k)

theorem emits (h : s.Valid) (hv : ν ≠ 0) :
    cm (s.ell ν k) * cm (s.lift ν σ k) =
      (k 0 - s.gen ν σ (sp k)) • cm (s.R ν σ k) := by
  rw [← cm_mul, h.emits_gen hv, map_smul]

theorem trans (h : s.Valid) : (cm (s.ell ν k))ᵀ = cm (s.ell ν k) := by
  rw [← cm_transpose, ell, h.transpose_symbol]

theorem read_eq (h : s.Valid) (hv : ν ≠ 0) :
    (cm (s.lift ν σ k))ᵀ * cm (s.ell ν k) =
      (k 0 - s.gen ν σ (sp k)) • read s ν σ k := by
  rw [← trans k h, ← transpose_mul, emits _ _ h hv, transpose_smul, read]

theorem read_all (h : s.Valid) (hv : ν ≠ 0) :
    (cm (s.E ν k))ᵀ * cm (s.ell ν k) +
        ∑ σ, cm (s.U ν σ (sp k)) * read s ν σ k =
      P k • (1 : Osc) := by
  simpa only [transpose_add, transpose_mul, transpose_sum, trans _ h, transpose_transpose,
    transpose_smul, transpose_one, read] using congrArg transpose (split k h hv)

theorem slope_eq (h : s.Valid) (hv : ν ≠ 0) :
    slope s ν σ c k * cm (s.U ν σ (sp k)) * (cm (s.lift ν σ k))ᵀ * cm (s.ell ν k) +
        beam s ν σ c (sp k) * read s ν σ k =
      page (z s ν c k) * (cm (s.U ν σ (sp k)) * read s ν σ k) := by
  rw [Matrix.mul_assoc, read_eq _ _ h hv, Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.smul_mul,
    beam, ← Matrix.add_mul, ← Matrix.add_mul, add_comm (_ • _), slope,
    ← page_sec (z_eq s ν σ c k), Matrix.mul_assoc]

theorem page_eq (h : s.Valid) (hv : ν ≠ 0) :
    pageE s ν c k * cm (s.ell ν k) +
        ∑ σ, beam s ν σ c (sp k) * read s ν σ k =
      P k • page (z s ν c k) := by
  rw [pageE, Matrix.add_mul, Matrix.sum_mul, add_assoc, ← Finset.sum_add_distrib]
  simp only [slope_eq _ _ _ h hv]
  rw [Matrix.mul_assoc, ← Matrix.mul_sum, ← Matrix.mul_add, read_all _ h hv,
    Matrix.mul_smul, Matrix.mul_one]

theorem pageE_zero (hp : P k = 0) : pageE s ν c k = 0 := by
  simp [pageE, zero_E hp, zero_lift hp]

end Frozen

/-! ### Variation calculus -/

variable {n : ℕ} {A B : Hy ℝ}

def Var (b : Budget) (A : Hy ℝ) (f : Hy (X → Y)) (x : Hy X) : Prop :=
  AllJetAt b A (fun y => f y - f x) x

namespace Var

variable {f g : Hy (X → Y)}

theorem center (h : Var b A f x) :
    AllJetAt b A (fun y => f y - f x) x := h

theorem mono (h : Var b A f x) (hA : A ≲[b] B) : Var b B f x := h.center.mono hA

theorem jet (h : Var b A f x) (he : ‖f x‖ ≲[b] A) : AllJetAt b A f x := by
  simpa only [sub_add_cancel] using h.center.add (.const he)

theorem cd (h : Var b A f x) (n : ℕ) : Ev (ContDiffAt ℝ n f x) :=
  (h.center n).cd.mono fun e => by
    simpa only [sub_add_cancel] using e.add (contDiffAt_const (c := f x))

theorem cont (h : Var b A f x) : Ev (ContinuousAt f x) :=
  (h.cd 0).mono fun e => e.continuousAt

theorem of_jet (h : AllJetAt b A f x) : Var b A f x :=
  h.sub (.const h.val)

theorem const (c : Hy Y) : Var b A (fun _ => c) x := by
  simp only [Var, sub_self]
  exact .zero

theorem add_const (h : Var b A f x) (c : Hy Y) :
    Var b A (fun y => f y + c) x := by simpa only [Var, add_sub_add_right_eq_sub]

theorem const_add (h : Var b A f x) (c : Hy Y) :
    Var b A (fun y => c + f y) x := by simpa only [Var, add_sub_add_left_eq_sub]

theorem const_smul {c : Hy ℝ} (h : Var b A f x) (hc : c ≲[b] B) :
    Var b (B * A) (fun y => c • f y) x := by
  simp only [Var, ← smul_sub]
  exact h.center.const_smul hc

theorem normalize (h : Var b A f x) :
    Var b 1 (fun y => A⁻¹ • f y) x :=
  (h.const_smul .rfl).mono (by ugrow [])

theorem grow (h : Var b 1 f x) (a : Hy ℝ) : Var b a (fun y => a • f y) x := by
  simpa only [mul_one] using h.const_smul (.refl a)

theorem prod {g : Hy (X → Z)} (h : Var b A f x) (hg : Var b A g x) :
    Var b A (fun y => (f y, g y)) x :=
  h.center.prodMk hg.center

theorem clm (h : Var b A f x) (L : Y →L[ℝ] Z) :
    Var b A (fun y => L (f y)) x := by
  simp only [Var, ← map_sub]
  exact clmJ L h.center

theorem tx {t : Hy (X → ℝ)} {f : Hy (X → V n)}
    (ht : Var b A t x) (h : Var b A f x) :
    Var b A (fun y => tx (t y) (f y)) x :=
  (ht.prod h).clm (txCLE n).toContinuousLinearMap

theorem sp {f : Hy (X → V (n+1))} (h : Var b A f x) :
    Var b A (fun y => sp (f y)) x :=
  h.clm (spCLM _)

theorem fst {f : Hy (X → Y × Z)} (h : Var b A f x) :
    Var b A (fun y => (f y).1) x := h.center.fst

theorem snd {f : Hy (X → Y × Z)} (h : Var b A f x) :
    Var b A (fun y => (f y).2) x := h.center.snd

theorem id : Var b 1 (fun y => y) x := by
  have h : Jt b (fun y => y) (-x+x) := .id (by
    simp only [neg_add_cancel, norm_zero]
    exact .zero)
  unfold Var
  simpa only [sub_eq_neg_add] using h.comp_add_left (-x)

end Var

/-! ### Jet estimates on frozen symbols -/

namespace Frozen

variable {s : Hy (X → Setting)} {ν c : Hy ℝ} {k : Hy (X → V 4)} {ξ : Hy (X → V 3)}
  (h : Patch b s ν x) (hc : c ≲[b] 1) (σ : Bool)
include h hc

theorem zJ (hk : Jt b k x) :
    Jt b (fun y => z (s y) ν c (k y)) x := by
  have hw := hk.clm_comp (stretch_bound h.unit.1)
  simp only [one_mul] at hw
  exact smulJ (.const (.abs hc)) (mvJ h.jet.snd.fst hw)

theorem keyJ (hx : Jt b ξ x) :
    Jt b (fun y => key (s y) ν σ c (ξ y)) x :=
  zJ h hc (Patch.tx_jet (h.gen_spot σ (Var.of_jet hx)).jet hx)

theorem normalJ :
    Jt b (fun y => normal (s y) ν c) x :=
  smulJ (.const (.abs hc)) (smulJ (.const (.abs h.unit.1)) (mvJ h.jet.snd.fst (constJ _)))

theorem beam_spot (hx : Var b 1 ξ x) :
    Spot b ξ (fun y => beam (s y) ν σ c (ξ y)) x :=
  (h.U_spot σ hx).of_zero (.of_forall fun _ hz => by rw [beam, hz, map_zero, Matrix.mul_zero])
    fun r hf => mmJ (pageJ (keyJ h hc σ r.jet)) (lmJ cm hf)

theorem slopeJ (hk : Jt b k x) :
    Jt b (fun y => slope (s y) ν σ c (k y)) x :=
  pageSecJ (zJ h hc hk) (keyJ h hc σ (clmJ (spCLM 3) hk)) (normalJ h hc)

theorem pageE_spot (hk : Var b 1 k x) :
    Spot b k (fun y => pageE (s y) ν c (k y)) x := by
  refine (Patch.P_spot hk).of_zero (.of_forall fun _ => pageE_zero c _) fun r _ => ?_
  unfold pageE
  refine AllJetAt.add ?_ (.sum fun σ _ => ?_)
  · exact mmJ (pageJ (zJ h hc r.jet)) (trJ (lmJ cm (h.E_spot hk).jet))
  · exact mmJ (mmJ (slopeJ h hc σ r.jet) (lmJ cm (h.U_spot σ hk.sp).jet))
      (trJ (lmJ cm (h.lift_spot σ hk).jet))

attribute [irreducible] beam pageE
end Frozen

/-! ## Unwrapping the torus -/

/-- Lift of a torus point, using the same lattice shift as at the base point. -/
def repr (y z : V 4) : V 4 := z + (Cyl.wrap y - y)

theorem repr_self (y : V 4) : repr y y = Cyl.wrap y := by rw [repr, add_sub_cancel]

theorem repr_lattice (y : V 4) : ∃ j : Λ 4, ∀ z, repr y z = z + grid j :=
  let ⟨j, hj⟩ := Cyl.exists_wrap_grid y
  ⟨j, fun _ => by rw [repr, ← hj, add_sub_cancel_left]⟩

theorem repr_tendsto (y : V 4) : Tendsto (repr y) (𝓝 y) (𝓝 (Cyl.wrap y)) := by
  rw [← repr_self]
  exact continuousAt_id.add continuousAt_const

theorem repr_near (y : V 4) : ∀ᶠ z in 𝓝 y, ‖repr y z‖ < 3/4 :=
  (repr_tendsto y).norm.eventually (gt_mem_nhds ((Cyl.norm_wrap y).trans_lt (by norm_num)))

theorem per_repr {E : Type} {f : V 4 → E} (h : TPer f) (y z : V 4) :
    f z = f (repr y z) := by
  obtain ⟨j, hj⟩ := repr_lattice y
  rw [hj, h z j]

theorem wrap_repr (F : Form) (hc : Cyl.Short F.cut) (y : V 4) :
    ∀ᶠ z in 𝓝 y, ∀ f : Setting → Y,
      F.wrap f z = F.cut (repr y z) • f (F.val (repr y z)) :=
  (repr_near y).mono fun z hz f =>
    (per_repr (F.per_wrap f) y z).trans (Form.wrap_eq hc f hz)

/-! ## Coefficient regularity -/

variable {p : Hy ℝ}

/-- Good setting with costs through the given budget in actual coordinates. -/
structure Room [Freq] (b : Budget) (F : Hy Form) : Prop where
  good : Form.Good F
  budget : sharp ≤ b
  unit : F.rate ≐[b] 1

namespace Room

variable [Freq] {F : Hy Form} (h : Room b F)
include h

theorem cut (y : Hy (V 4)) : Jt b F.cut y :=
  jet_of_stretch ((h.good.screen.jet _).mono_budget h.budget) h.unit

theorem val {y : Hy (V 4)} (hy : Ev (y ∈ tsupport F.cut)) : Jt b F.val y :=
  jet_of_stretch ((h.good.jet ((hy.and h.good.screen.nz).mono fun ⟨a, n⟩ => by
    rw [stretch_inv_stretch n]; exact a)).mono_budget h.budget) h.unit

theorem cd (n : ℕ) :
    Ev (∀ y ∈ tsupport F.cut, ContDiffAt ℝ n F.val y) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hy => (h.val hy n).cd

variable {t : Hy (X → V 4)} (ht : Var b 1 t x)
include ht

theorem patch (hy : Ev (t x ∈ tsupport F.cut)) :
    Patch b (fun y => F.val (t y)) F.rate x :=
  ⟨h.budget, h.unit, h.good.halo hy, (h.val hy).comp_centered ht.center⟩

/-- On a plot, a wrapped symbol either vanishes identically or can use the
regularity of the frozen symbol on good patches. -/
theorem cases_wrap (f : Hy (X → Setting → Y)) :
    Ev ((fun y => F.wrap (f y) (t y)) =ᶠ[𝓝 x] 0) ∨
    ∃ (c : Hy (X → ℝ)) (s : Hy (X → Setting)), Jt b c x ∧ Patch b s F.rate x ∧
      Ev (∀ᶠ y in 𝓝 x, F.wrap (f y) (t y) = c y • f y (s y)) := by
  let u : Hy (X → V 4) := fun y => repr (t x) (t y)
  have hv : Var b 1 u x := ht.add_const _
  have e : Ev (∀ᶠ y in 𝓝 x, F.wrap (f y) (t y) = F.cut (u y) • f y (F.val (u y))) :=
    (ht.cont.and h.good.screen.short).mono fun ⟨hc, hs⟩ =>
      (hc.eventually (wrap_repr F hs _)).mono fun _ hz => hz _
  by_cases hx : Ev (u x ∈ tsupport F.cut)
  · exact .inr ⟨_, _, (h.cut (u x)).comp_centered hv.center, h.patch hv hx, e⟩
  left
  filter_upwards [e, ev_not.mpr hx, hv.cont] with _ he hx hc
  filter_upwards [he, hc.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)] with y hey hz
  exact hey.trans (by rw [hz]; exact zero_smul ..)

theorem wrapJ (f : Hy (X → Setting → Y))
    (hf : ∀ s : Hy (X → Setting), Patch b s F.rate x → Jt b (fun y => f y (s y)) x) :
    Jt b (fun y => F.wrap (f y) (t y)) x := by
  rcases h.cases_wrap ht f with e | ⟨c, s, hc, hs, e⟩
  · exact .congr .zero e
  exact (smulJ hc (hf s hs)).congr e

end Room

/-! ## Transport of symbols -/

abbrev Ink (n : ℕ) (Y : Type) := Setting → ℝ → V n → Y

/-- Cut, wrap, rescale to actual frequencies. -/
def Ink.coat (f : Ink n Y) (F : Form) (p : ℝ) (y : V 4) (k : V n) : Y :=
  F.wrap (fun s => f s F.rate (p⁻¹ • k)) y

def Ink.paint (f : Ink 4 Y) (F : Form) (p : ℝ) (z : PS 4) : Y :=
  f.coat F p z.1 z.2

def Ink.space (f : Ink 3 Y) (F : Form) (p : ℝ) (t : ℝ) (z : PS 3) : Y :=
  f.coat F p (tx t z.1) z.2

theorem Ink.per (f : Ink n Y) (F : Form) (p : ℝ) (k : V n) :
    TPer (fun y => f.coat F p y k) := F.per_wrap _

attribute [irreducible] Ink.coat

/-- A time-dependent spatial symbol with regularity controlled even
through a smaller budget than subpower. -/
structure Mark (b : Budget) (p A : Hy ℝ) (a : Hy (ℝ → PS 3 → Y)) : Prop where
  time : Ev (Function.Periodic a 1)
  per : Ev (∀ t k, TPer (fun x => a t (x, k)))
  good (t : Hy ℝ) (x k : Hy (V 3)) : TGoodAt b 1 p 1 A a t x k
  supp ⦃t : Hy ℝ⦄ ⦃x k : Hy (V 3)⦄ :
    Ev ((t, x, k) ∈ tsupport (Function.uncurry a)) → ‖k‖ ≐[b] p

theorem time_per {E : Type} {f : V (n+1) → E} (h : TPer f) (x : V n) :
    Function.Periodic (fun t => f (tx t x)) 1 := by
  have ez : grid (0 : Λ n) = 0 := funext fun _ => Int.cast_zero
  intro t
  simpa only [gridCons, ez, ← tx_add, Int.cast_one, add_zero] using h (tx t x) (Fin.cons 1 0)

theorem joint_per {E : Type} {f : ℝ → V n → E}
    (ht : Function.Periodic f 1) (hx : ∀ t, TPer (f t)) :
    TPer (fun y => f (y 0) (sp y)) := by
  intro y k
  let l : Λ n := fun i => k i.succ
  change f (y 0 + (k 0 : ℝ)) (sp y + grid l) = _
  rw [hx]
  apply congrFun
  simpa only [mul_one] using ht.int_mul (k 0) (y 0)

/-- Compact normalized frequency, controlled on every good patch. -/
structure Dry (b : Budget) (f : Hy (Ink n Y)) : Prop where
  spot {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Hy (X → Setting)} {ν : Hy ℝ} {k : Hy (X → V n)} {x : Hy X}
    (h : Patch b s ν x) (hk : Var b 1 k x) :
    Spot b k (fun y => f (s y) ν (k y)) x

namespace Dry

variable {f : Hy (Ink n Y)}

theorem lm (h : Dry b f) [FiniteDimensional ℝ Y] (L : Y →ₗ[ℝ] Z) :
    Dry b (fun s ν k => L (f s ν k)) where
  spot hs hk := (h.spot hs hk).of_zero (.of_forall fun _ e => by rw [e, map_zero]) fun _ => lmJ L

theorem E : Dry b Setting.E := ⟨fun h hk => h.E_spot hk⟩

variable (σ : Bool)

theorem R : Dry b (fun s ν => s.R ν σ) := ⟨fun h hk => h.R_spot σ hk⟩

theorem lift : Dry b (fun s ν => s.lift ν σ) := ⟨fun h hk => h.lift_spot σ hk⟩

theorem U : Dry b (fun s ν => s.U ν σ) := ⟨fun h hk => h.U_spot σ hk⟩

theorem gen : Dry b (fun s ν => s.gen ν σ) := ⟨fun h hk => h.gen_spot σ hk⟩

theorem beam {c : Hy ℝ} (hc : c ≲[b] 1) :
    Dry b (fun s ν => Frozen.beam s ν σ c) :=
  ⟨fun h hk => Frozen.beam_spot h hc σ hk⟩

theorem pageE {c : Hy ℝ} (hc : c ≲[b] 1) :
    Dry b (fun s ν => Frozen.pageE s ν c) :=
  ⟨fun h hk => Frozen.pageE_spot h hc hk⟩

variable [Freq] {F : Hy Form} {t : Hy (X → V 4)} {k : Hy (X → V n)}

theorem coat (h : Dry b f) (r : Room b F) (ht : Var b 1 t x) (hk : Var b p k x) :
    Spot b (fun y => p⁻¹ • k y) (fun y => f.coat F p (t y) (k y)) x := by
  unfold Ink.coat
  rcases r.cases_wrap ht (fun y s => f s F.rate (p⁻¹ • k y)) with e | ⟨c, s, hc, hs, e⟩
  · exact .inl e
  rcases h.spot hs hk.normalize with eg | ⟨w, j⟩
  · left
    filter_upwards [e, eg] with _ he eg'
    filter_upwards [he, eg'] with y hy hz
    exact hy.trans (by rw [hz]; exact smul_zero _)
  exact .inr ⟨w, (smulJ hc j).congr e⟩

theorem support (h : Dry b f) (r : Room b F) (ht : Var b 1 t x) (hk : Var b p k x)
    (hx : Ev (x ∈ tsupport (fun y => f.coat F p (t y) (k y)))) :
    ‖k x‖ ≐[b] p := by
  rcases h.coat r ht hk with e | ⟨w, _⟩
  · exact (ev_not.mp (e.mono fun g => notMem_tsupport_iff_eventuallyEq.mpr g) hx).elim
  have hw := w.size
  simp only [norm_smul] at hw
  ugrow [hw]

theorem space {f : Hy (Ink 3 Y)} (h : Dry b f) (r : Room b F) (hp : 1 ≲[b] p) :
    Mark b p 1 (f.space F p) := by
  unfold Ink.space
  constructor
  · exact .of_forall fun t => funext fun z => time_per (f.per F p z.2) z.1 t
  · exact .of_forall fun t k => slicePer (f.per F p k) t
  · intro t x k
    simp only [TGoodAt, inv_one, one_mul, one_smul]
    have v := Var.id (X := ℝ × PS 3) (b := b) (x := 0)
    exact (h.coat r ((v.fst.const_add t).tx (v.snd.fst.const_add x))
      ((v.snd.snd.grow p).const_add k)).jet
  · intro t x k hx
    have v := Var.id (b := b) (x := (t, x, k))
    have e := h.support r (v.fst.tx v.snd.fst) (v.snd.snd.mono hp) hx
    exact e

theorem paint {f : Hy (Ink 4 Y)} (h : Dry subpow f) (r : Room subpow F) (p : Hy ℝ) :
    CompactBand p 1 1 (f.paint F p) := by
  unfold Ink.paint
  constructor
  · exact .of_forall (f.per F p)
  · intro x k
    simp only [GoodAt, inv_one, one_smul]
    have v := Var.id (X := PS 4) (b := subpow) (x := 0)
    exact (h.coat r (v.fst.const_add x) ((v.snd.grow p).const_add k)).jet
  · intro x k hx
    have e := h.support r (x := (0 : Hy ℝ)) (Var.const x) (Var.const k)
      (hx.mono fun g => subset_tsupport _ g)
    exact e

end Dry

attribute [irreducible] Ink.paint Ink.space

namespace Mark

variable {a : Hy (ℝ → PS 3 → Y)}

theorem per_joint (h : Mark b p A a) :
    Ev (∀ k, TPer (fun y : V 4 => a (y 0) (sp y, k))) :=
  (h.time.and h.per).mono fun ⟨t, c⟩ k =>
    joint_per (f := fun r x => a r (x, k))
      (fun r => funext fun x => congrFun (t r) (x, k)) (fun r => c r k)

theorem gen {a : Hy Angular.Gen} (h : Mark b p p a) :
    Angular.GenGood b p a :=
  ⟨h.per, h.good, fun {t x _} hx => h.supp (t := t) (x := x) (hx.mono fun g => subset_tsupport _ g)⟩

theorem compact [Freq] (h : Mark subpow p A a) (t : Hy ℝ) :
    TCompactBand p 1 A a t :=
  ⟨h.per, h.good t, h.supp (t := t)⟩

theorem of_compact [Freq] (ht : Ev (Function.Periodic a 1))
    (h : ∀ t : Hy ℝ, TCompactBand p 1 A a t) :
    Mark subpow p A a :=
  ⟨ht, (h 0).per, fun t => (h t).good, fun {t} => (h t).supp⟩

theorem plot (h : Mark b p A a) (hp : Ev (p ≠ 0))
    {t : Hy (X → ℝ)} {z k : Hy (X → V 3)}
    (ht : Var b 1 t x) (hz : Var b 1 z x) (hk : Var b p k x) :
    AllJetAt b A (fun y => a (t y) (z y, k y)) x := by
  have g := h.good (t x) (z x) (k x)
  simp only [TGoodAt, inv_one, one_mul, one_smul] at g
  have v := ht.prod (hz.prod hk.normalize)
  have j := v.center.comp_left (g.congr_point (.of_forall (sub_self _).symm))
  refine j.congr (hp.mono fun e => .of_forall fun y => ?_)
  simp only [Prod.mk_sub_mk, add_sub_cancel, ← smul_sub, smul_inv_smul₀ e]

theorem val (h : Mark b p A a) (t : Hy ℝ) (z k : Hy (V 3)) :
    ‖a t (z, k)‖ ≲[b] A := by
  have g := h.good t z k
  unfold TGoodAt at g
  simpa only [Prod.fst_zero, Prod.snd_zero, mul_zero, smul_zero, add_zero] using g.val

theorem cd_freq (h : Mark b p A a) (hp : 1 ≲[b] p) (n : ℕ) :
    Ev (∀ t z, ContDiff ℝ n (fun k => a t (z, k))) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun z => ?_
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun k =>
    (h.plot (hp.nz (.of_forall one_ne_zero)) (.const t) (.const z)
      ((Var.id (x := k)).mono hp) n).cd

theorem mono {b' : Budget} (h : Mark b p A a) (hb : b ≤ b') :
    Mark b' p A a :=
  ⟨h.time, h.per, fun t z k => AllJetAt.mono_budget (h.good t z k) hb,
    fun {t x k} hx => let g := h.supp (t := t) (x := x) (k := k) hx; ⟨g.1.mono hb, g.2.mono hb⟩⟩

theorem map (h : Mark b p A a) (f : Hy (Y → Z)) (hz : Ev (f 0 = 0))
    (hf : ∀ (g : Hy (ℝ × PS 3 → Y)), AllJetAt b A g 0 → AllJetAt b B (f ∘ g) 0) :
    Mark b p B (fun t z => f (a t z)) := by
  constructor
  · exact h.time.mono fun e t => funext fun z => congrArg f (congrFun (e t) z)
  · exact h.per.mono fun e t k => (e t k).map f
  · intro t z k
    exact hf _ (h.good t z k)
  · intro t z k hx
    refine h.supp (t := t) (x := z) ?_
    exact (hx.and hz).mono fun ⟨a, w⟩ => tsupport_comp_subset w _ a

theorem lm (h : Mark b p A a) [FiniteDimensional ℝ Y] (L : Y →ₗ[ℝ] Z) :
    Mark b p A (fun t z => L (a t z)) :=
  h.map _ (.of_forall (map_zero L)) fun _ g => lmJ L g

theorem scale (h : Mark b p 1 a) (c : Hy ℝ) :
    Mark b p c (fun t z => c • a t z) :=
  h.map (fun y => c • y) (.of_forall (smul_zero _)) fun _ g => by
    simpa only [mul_one] using! g.const_smul (.refl c)

theorem flip (h : Mark b p A a) (hp : Ev (p ≠ 0)) :
    Mark b p A (fun t z => a t (z.1, -z.2)) := by
  constructor
  · exact h.time.mono fun e t => funext fun _ => congrFun (e t) _
  · exact h.per.mono fun e t k => e t (-k)
  · intro t z k
    have w := Var.id (b := b) (X := ℝ × PS 3) (x := 0)
    simp only [TGoodAt, inv_one, one_mul, one_smul]
    exact h.plot hp (w.fst.const_add t) (w.snd.fst.const_add z)
      (((w.snd.snd.grow p).const_add k).clm (-ContinuousLinearMap.id ℝ _))
  · intro t z k hx
    have e := h.supp (t := t) (x := z) (k := -k) (hx.mono fun hz =>
      tsupport_comp_subset_preimage (Function.uncurry a)
        (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.neg)) hz)
    simpa only [norm_neg] using e

end Mark

/-! ## Stability under negligible perturbations -/

section

variable [Freq] {F G : Hy Form} (r : Room subpow F) (h : Form.Near F G)
include r h

theorem Room.near_wrap (f : Hy (Setting → ℝ → Y))
    (hf : ∀ s : Hy Setting, Around s → Jt subpow (fun z => f z F.rate) s) (y : Hy (V 4)) :
    Tiny (dist (F.wrap (fun s => f s F.rate) y) (G.wrap (fun s => f s G.rate) y)) := by
  simp only [Form.wrap_apply]
  by_cases hy : Ev (Cyl.wrap y ∈ tsupport F.cut)
  · have etiny : Tiny (dist (f (F.val (Cyl.wrap y)) F.rate) (f (G.val (Cyl.wrap y)) F.rate)) :=
      (h.tiny hy).image_jet (f := fun s => f s F.rate) fun s hs =>
        (hf s ((r.good.halo hy).perturb (fun hg => hs (hg.mono (r.budget.trans subpow_le_poly))))).mono_budget
          subpow_le_poly
    refine (etiny.mul_left ((r.cut (Cyl.wrap y)).val.mono subpow_le_poly)).of_eq ?_
    filter_upwards [h.rate, h.cut] with _ er ec
    rw [er, ec, dist_smul₀]
  refine Tiny.zero.of_eq ?_
  filter_upwards [ev_not.mpr hy, h.cut] with _ he ec
  rw [← ec, image_eq_zero_of_notMem_tsupport he, zero_smul, zero_smul, dist_self]

theorem Room.near_coat {f : Hy (Ink n Y)} (hf : Dry subpow f)
    (p : Hy ℝ) (y : Hy (V 4)) (k : Hy (V n)) :
    Tiny (dist (f.coat F p y k) (f.coat G p y k)) := by
  unfold Ink.coat
  refine r.near_wrap h (fun s ν => f s ν (p⁻¹ • k)) (fun s hs => ?_) y
  have hp : Patch subpow (fun z => z) F.rate s :=
    ⟨r.budget, r.unit, hs, .id (hs.bound.mono r.budget)⟩
  exact (hf.spot hp (.const _)).jet

theorem Room.near_paint {f : Hy (Ink 4 Y)} (hf : Dry subpow f)
    (p : Hy ℝ) :
    f.paint F p ≋ f.paint G p := by
  unfold Ink.paint
  exact fun z => r.near_coat h hf p z.1 z.2

theorem Room.near_space {f : Hy (Ink 3 Y)} (hf : Dry subpow f)
    (p t : Hy ℝ) :
    f.space F p t ≋ f.space G p t := by
  unfold Ink.space
  exact fun z => r.near_coat h hf p (tx t z.1) z.2

end

/-! ## Symbols on a terrain -/

theorem paint_eq (f : Ink 4 Y) (F : Form) (p : ℝ) (z : PS 4) :
    f.paint F p z = F.cut (Cyl.wrap z.1) • f (F.val (Cyl.wrap z.1)) F.rate (p⁻¹ • z.2) := by
  rw [Ink.paint, Ink.coat, Form.wrap_apply]

theorem space_eq (f : Ink 3 Y) (F : Form) (p : ℝ) (t : ℝ) (z : PS 3) :
    f.space F p t z = F.cut (Cyl.wrap (tx t z.1)) • f (F.val (Cyl.wrap (tx t z.1))) F.rate (p⁻¹ • z.2) := by
  rw [Ink.space, Ink.coat, Form.wrap_apply]

/-- Normalized principal symbol of the linearized equation. -/
abbrev ell (F : Form) (p : ℝ) : PS 4 → Osc :=
  Ink.paint (fun s ν k => cm (s.ell ν k)) F p

namespace Terrain

variable (t : Terrain) (p : ℝ) (σ : Bool) (c : ℝ)

abbrev middle := t.form.withCut t.m₁
abbrev wideForm := t.form.withCut t.m₂

def mask (y : V 4) : ℝ := t.m₁ (Cyl.wrap y)

abbrev slow : PS 4 → Osc :=
  Ink.paint (fun s ν k => cm (s.E ν k)) t.middle p

abbrev res : PS 4 → Osc :=
  Ink.paint (fun s ν k => cm (s.R ν σ k)) t.middle p

abbrev lift : PS 4 → Osc :=
  Ink.paint (fun s ν k => cm (s.lift ν σ k)) t.middle p

/-- Principal symbol of the physical jet. -/
abbrev sheet : PS 4 → Beam :=
  Ink.paint (fun s ν k => page (Frozen.z s ν c k)) t.middle p

abbrev sheetE : PS 4 → Beam :=
  Ink.paint (fun s ν => Frozen.pageE s ν c) t.middle p

abbrev beam : ℝ → PS 3 → Beam :=
  Ink.space (fun s ν => Frozen.beam s ν σ c) t.wideForm p

abbrev vectors : ℝ → PS 3 → Mat 10 10 :=
  Ink.space (fun s ν => s.U ν σ) t.wideForm p

abbrev pull : ℝ → PS 3 → Osc :=
  fun a z => (cm (t.vectors p σ a z))ᵀ

abbrev gen : ℝ → PS 3 → ℝ :=
  Ink.space (fun s ν => s.gen ν σ) t.form p

def clock : Angular.Gen :=
  fun a z => p • (Complex.I * t.gen p σ a z)

/-- The slot used for bilinear division. -/
def slot : Slot := ⟨t.beam p σ c, t.clock p σ⟩

/-- Normalized displacement from the sheet, multiplied by i. -/
def delta (z : PS 4) : ℂ :=
  Complex.I * ((p⁻¹ • z.2) 0 - asJoint (t.gen p σ) z)

theorem delta_clock (z : PS 4) :
    t.delta p σ z = Complex.I * (p⁻¹ • z.2) 0 - Complex.I * asJoint (t.gen p σ) z :=
  mul_sub ..

theorem delta_scale (hp : p ≠ 0) (z : PS 4) :
    p • t.delta p σ z = Complex.I * z.2 0 - asJoint (t.clock p σ) z := by
  rw [delta_clock, smul_sub, ← mul_smul_comm]
  rw [Complex.real_smul, ← Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hp]
  rfl

attribute [irreducible] clock

theorem slow_zero {z : PS 4} (he : P (p⁻¹ • z.2) = 0) : t.slow p z = 0 := by
  rw [slow, paint_eq, zero_E he, map_zero, smul_zero]

theorem res_zero {z : PS 4} (he : P (p⁻¹ • z.2) = 0) : t.res p σ z = 0 := by
  rw [res, paint_eq, zero_R he, map_zero, smul_zero]

theorem lift_zero {z : PS 4} (he : P (p⁻¹ • z.2) = 0) : t.lift p σ z = 0 := by
  rw [lift, paint_eq, zero_lift he, map_zero, smul_zero]

/-- Pointwise (internal) validity. -/
structure Valid : Prop where
  valid : ∀ y ∈ tsupport t.form.cut, (t.form.val y).Valid
  pos : 0 < t.form.rate
  n₀ : Nest t.m₀ t.m₁
  n₁ : Nest t.m₁ t.m₂
  n₂ : Nest t.m₂ t.form.cut

namespace Valid

variable {t} (h : Valid t)
include h

theorem n₁' : Nest t.m₁ t.form.cut := h.n₁.trans h.n₂

theorem n₀' : Nest t.m₀ t.form.cut := h.n₀.trans h.n₁'

theorem n₀₂ : Nest t.m₀ t.m₂ := h.n₀.trans h.n₁

theorem at_mask {y : V 4} (hy : t.m₁ y ≠ 0) :
    t.m₂ y = 1 ∧ t.form.cut y = 1 ∧ (t.form.val y).Valid :=
  let w := subset_tsupport _ hy
  ⟨h.n₁.eq_one w, h.n₁'.eq_one w, h.valid y (h.n₁'.subset w)⟩

variable (z : PS 4)

/-- Splitting on sources. -/
theorem split :
    ell t.form p z * t.slow p z + ∑ σ, t.res p σ z * asJoint (t.pull p σ) z =
      t.mask z.1 • P (p⁻¹ • z.2) • (1 : Osc) := by
  simp only [ell, slow, res, asJoint, pull, vectors, paint_eq, space_eq,
    tx_sp, ← sp_smul, middle, wideForm, Form.withCut, mask]
  by_cases e : t.m₁ (Cyl.wrap z.1) = 0
  · simp [e]
  obtain ⟨a, b, w⟩ := h.at_mask e
  simp only [a, b, one_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.smul_sum, ← smul_add]
  rw [Frozen.split _ w h.pos.ne']

theorem emits :
    Complex.I • (ell t.form p z * t.lift p σ z) =
      t.delta p σ z • t.res p σ z := by
  simp only [ell, lift, res, delta, asJoint, gen, paint_eq, space_eq,
    tx_sp, ← sp_smul, middle, Form.withCut]
  by_cases e : t.m₁ (Cyl.wrap z.1) = 0
  · simp [e]
  obtain ⟨_, b, w⟩ := h.at_mask e
  rw [b, one_smul, one_smul, Matrix.mul_smul, Frozen.emits _ _ w h.pos.ne',
    ← Complex.ofReal_sub, mul_smul, Complex.coe_smul, smul_comm (t.m₁ _)]

theorem transpose_ell : (ell t.form p z)ᵀ = ell t.form p z := by
  rw [ell, paint_eq, transpose_smul]
  by_cases e : t.form.cut (Cyl.wrap z.1) = 0
  · rw [e, zero_smul, zero_smul]
  rw [Frozen.trans _ (h.valid _ (subset_tsupport _ e))]

theorem read :
    Complex.I • ((t.lift p σ z)ᵀ * ell t.form p z) =
      t.delta p σ z • (t.res p σ z)ᵀ := by
  rw [← h.transpose_ell, ← transpose_mul, ← transpose_smul, h.emits, transpose_smul]

/-- Splitting on the input fields. -/
theorem reconstruct :
    t.sheetE p c z * ell t.form p z +
        ∑ σ, asJoint (t.beam p σ c) z * (t.res p σ z)ᵀ =
      P (p⁻¹ • z.2) • t.sheet p c z := by
  simp only [sheetE, ell, res, asJoint, beam, sheet, paint_eq, space_eq,
    tx_sp, ← sp_smul, middle, wideForm, Form.withCut]
  by_cases e : t.m₁ (Cyl.wrap z.1) = 0
  · simp [e]
  obtain ⟨a, b, w⟩ := h.at_mask e
  simp only [a, b, one_smul, Matrix.smul_mul, transpose_smul, Matrix.mul_smul,
    ← Finset.smul_sum, ← smul_add, smul_comm (P _)]
  exact congrArg _ (Frozen.page_eq c _ w h.pos.ne')

end Valid

variable [Freq]

/-- Good terrain with costs through a given budget. -/
structure Region (b : Budget) (t : Hy Terrain) : Prop where
  good : Good t
  budget : sharp ≤ b
  unit : t.form.rate ≐[b] 1

theorem Good.region [Later] {t : Hy Terrain} (h : Good t) : Region subpow t :=
  ⟨h, sharp_le, h.form.screen.rate⟩

theorem Good.valid {t : Hy Terrain} (h : Good t) : Ev t.Valid :=
  filter_all _ => ⟨¡h.form.valid, ¡h.form.screen.pos, ¡h.n₀, ¡h.n₁, ¡h.n₂⟩

namespace Region

variable {t : Hy Terrain} {p c : Hy ℝ}
  (h : Region b t) (hp : 1 ≲[b] p)
include h

theorem outer : Room b t.form := ⟨h.good.form, h.budget, h.unit⟩

theorem inner : Room b t.inner := ⟨h.good.inner, h.budget, h.unit⟩

theorem mid : Room b t.middle :=
  ⟨h.good.form.withCut h.good.s₁ (h.good.n₁'.mono fun g => g.subset), h.budget, h.unit⟩

theorem wide : Room b t.wideForm :=
  ⟨h.good.form.withCut h.good.s₂ (h.good.n₂.mono fun g => g.subset), h.budget, h.unit⟩

include hp

theorem vectors : Mark b p 1 (t.vectors p σ) := (Dry.U σ).space h.wide hp

theorem pull : Mark b p 1 (t.pull p σ) :=
  ((h.vectors σ hp).lm cm).lm (transposeLinearEquiv _ _ ℝ _).toLinearMap

theorem beam (hc : c ≲[b] 1) : Mark b p 1 (t.beam p σ c) :=
  (Dry.beam σ hc).space h.wide hp

theorem gen : Mark b p 1 (t.gen p σ) := (Dry.gen σ).space h.outer hp

theorem clock : Mark b p p (t.clock p σ) := by
  unfold Terrain.clock
  let L : ℝ →ₗ[ℝ] ℂ := Complex.I • Complex.ofRealCLM.toLinearMap
  exact ((h.gen σ hp).lm L).scale p

end Region

namespace Region

variable {t : Hy Terrain} (h : Region subpow t) (p : Hy ℝ)
include h

theorem slow : CompactBand p 1 1 (t.slow p) := (Dry.E.lm cm).paint h.mid p

theorem res : CompactBand p 1 1 (t.res p σ) := ((Dry.R σ).lm cm).paint h.mid p

theorem lift : CompactBand p 1 1 (t.lift p σ) := ((Dry.lift σ).lm cm).paint h.mid p

theorem sheetE {c : Hy ℝ} (hc : c ≲ₛ 1) : CompactBand p 1 1 (t.sheetE p c) :=
  (Dry.pageE hc).paint h.mid p

end Region

structure Near (t u : Hy Terrain) : Prop where
  form : Form.Near t.form u.form
  inner : Form.Near t.inner u.inner
  mid : Form.Near t.middle u.middle
  wide : Form.Near t.wideForm u.wideForm

namespace Near

variable {t u : Hy Terrain}
  (h : Near t u) (r : Region subpow t) (p : Hy ℝ)
include h r

theorem slow : t.slow p ≋ u.slow p := r.mid.near_paint h.mid (Dry.E.lm cm) p
theorem lift : t.lift p σ ≋ u.lift p σ := r.mid.near_paint h.mid ((Dry.lift σ).lm cm) p
theorem res : t.res p σ ≋ u.res p σ := r.mid.near_paint h.mid ((Dry.R σ).lm cm) p

theorem beam {c : Hy ℝ} (hc : c ≲ₛ 1) (a : Hy ℝ) :
    t.beam p σ c a ≋ u.beam p σ c a :=
  r.wide.near_space h.wide (Dry.beam σ hc) p a

theorem vectors (a : Hy ℝ) : t.vectors p σ a ≋ u.vectors p σ a :=
  r.wide.near_space h.wide (Dry.U σ) p a

theorem gen (a : Hy ℝ) : t.gen p σ a ≋ u.gen p σ a :=
  r.outer.near_space h.form (Dry.gen σ) p a

end Near

end Terrain

/-! ## Phase agreement near the active set -/

abbrev Active {E : Type} [Zero E] (f : ℝ → PS 3 → E) (y : V 4) (ξ : V 3) :=
  (y 0, sp y, ξ) ∈ tsupport (Function.uncurry f)

theorem not_active {E : Type} [Zero E] {f : ℝ → PS 3 → E} {y : V 4} {ξ : V 3}
    (h : ∀ᶠ z : V 4 × V 3 in 𝓝 (y, ξ), f (z.1 0) (sp z.1, z.2) = 0) :
    ¬Active f y ξ := by
  have g : Tendsto (fun z : ℝ × PS 3 => (tx z.1 z.2.1, z.2.2)) (𝓝 (y 0, sp y, ξ)) (𝓝 (y, ξ)) := by
    have c : Continuous (fun z : ℝ × PS 3 => (tx z.1 z.2.1, z.2.2)) :=
      ((txCLE 3).continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
        continuous_snd.snd
    simpa only [tx_sp] using c.tendsto (y 0, sp y, ξ)
  refine notMem_tsupport_iff_eventuallyEq.mpr ((g.eventually h).mono ?_)
  simp only [tx_zero, sp_tx]
  exact fun _ h => h

namespace Terrain

/-- Internal regularity used to verify polarization. -/
structure Ready (t : Terrain) extends t.Valid where
  short : Cyl.Short t.m₀
  cd : ∀ y ∈ tsupport t.form.cut, ContDiffAt ℝ 0 t.form.val y

theorem Region.ready [Freq] {t : Hy Terrain} (h : Region b t) : Ev t.Ready :=
  filter_all _ => ⟨¡h.good.valid, ¡h.good.s₀.short, ¡(by simpa only [Nat.cast_zero] using! h.outer.cd 0)⟩

theorem beam_active {t : Terrain} {y : V 4} {ξ : V 3} {p c : ℝ} {σ : Bool}
    (h : Active (t.beam p σ c) y ξ) :
    Active (t.vectors p σ) y ξ := by
  refine closure_mono ?_ h
  rintro ⟨a, x, k⟩ hf
  simp only [Function.mem_support, Function.uncurry, beam, space_eq, Frozen.beam] at hf
  simp only [Function.mem_support, Function.uncurry, vectors, space_eq]
  intro e
  exact hf (by rw [← Matrix.mul_smul, ← map_smul, e, map_zero, Matrix.mul_zero])

namespace Ready

variable {t : Terrain} {y : V 4} (h : t.Ready) (hy : y ∈ tsupport t.m₀)
include h hy

theorem here : y ∈ tsupport t.form.cut := h.n₀'.subset hy

theorem setting : (t.form.val y).Valid := h.valid y (h.here hy)

theorem wraps : ∀ᶠ z in 𝓝 y, Cyl.wrap z = z :=
  (continuousAt_id.norm.eventually (gt_mem_nhds
    ((mem_closedBall_zero_iff.mp (h.short.tsupp hy)).trans_lt
      (show (1:ℝ)/4 < 1/2 by norm_num)))).mono fun _ hz => Cyl.wrap_eq hz

theorem time_sq : ∀ᶠ z in 𝓝 y, (t.form.val z).timeSq < 0 :=
  near_timeSq (h.cd y (h.here hy)) (h.setting hy)

variable (p : ℝ) (σ : Bool) (ξ : V 3)

theorem vectors_eq :
    t.vectors p σ (y 0) (sp y, ξ) = (t.form.val y).U t.form.rate σ (p⁻¹ • ξ) := by
  rw [vectors, space_eq]
  simp only [tx_sp, (h.wraps hy).self_of_nhds, wideForm, Form.withCut, h.n₀₂.eq_one hy, one_smul]

theorem beam_eq (c : ℝ) :
    t.beam p σ c (y 0) (sp y, ξ) =
      Frozen.beam (t.form.val y) t.form.rate σ c (p⁻¹ • ξ) := by
  rw [beam, space_eq]
  simp only [tx_sp, (h.wraps hy).self_of_nhds, wideForm, Form.withCut, h.n₀₂.eq_one hy, one_smul]

variable {p ξ σ}

theorem wide_phase (ha : Active (t.vectors p σ) y ξ) :
    ∀ᶠ z : V 4 × V 3 in 𝓝 (y, ξ), (t.form.val z.1).wide t.form.rate (p⁻¹ • z.2) = 1 := by
  refine (buffer_germ ((h.cd y (h.here hy)).comp (y, ξ) contDiffAt_fst)
    ((contDiffAt_const (c := p⁻¹)).smul contDiffAt_snd) (h.setting hy).speed _).resolve_left fun e => ?_
  refine not_active ?_ ha
  filter_upwards [continuousAt_fst.eventually (h.wraps hy), e] with z hz he
  rw [vectors, space_eq]
  simp only [tx_sp, hz, wideForm, Form.withCut]
  change (t.form.val z.1).buffer t.form.rate (p⁻¹ • z.2) = 0 at he
  rw [zero_U he, smul_zero]

theorem clock_phase (ha : Active (t.vectors p σ) y ξ) (hp : 0 < p) :
    ∀ᶠ z : V 4 × V 3 in 𝓝 (y, ξ),
      t.clock p σ (z.1 0) (sp z.1, z.2) =
        Complex.I * (t.form.val z.1).phase t.form.rate σ z.2 := by
  filter_upwards [h.wide_phase hy ha, continuousAt_fst.eventually (h.wraps hy),
    continuousAt_fst.eventually (h.n₀' _ hy)] with z he hz hc
  rw [clock, gen, space_eq]
  simp only [tx_sp, hz, hc, one_smul]
  rw [Setting.gen, he, one_mul, phase_smul _ _ _ _ (by positivity), ← mul_smul_comm,
    Complex.real_smul, ← Complex.ofReal_mul, mul_inv_cancel_left₀ hp.ne']

theorem polar (hp : 0 < p) {r : ℝ} (hr : 0 < r) (σ : Bool) (hx : ξ ≠ 0) (j : SymIx) :
    Polar (t.form.val y).arg.g0 ((t.form.val y).key σ (r⁻¹ • ξ))
      ((t.beam p σ (p/r) (y 0) (sp y, ξ)).col j) := by
  have e : r⁻¹ • ξ = (p/r) • p⁻¹ • ξ := by
    rw [div_eq_mul_inv, mul_smul, smul_comm p, smul_inv_smul₀ hp.ne']
  rw [h.beam_eq hy, Frozen.beam_col _ _ _ h.pos.ne', e, key_smul _ _ _ (by positivity)]
  refine ⟨_, ?_, rfl⟩
  rw [lorenz_smul, smul_mulVec, (h.setting hy).U_lorenz σ
    (smul_ne_zero (inv_ne_zero hp.ne') hx), smul_zero]

omit hy in
theorem phase (hp : 0 < p) {r : ℝ} (hr : 0 < r) (σ : Bool) :
    (t.slot p σ (p/r)).Phase t σ r :=
  ⟨fun _ hy _ ha => h.clock_phase hy (beam_active ha) hp,
    fun _ hy _ hx j => h.polar hy hp hr σ hx j⟩

end Ready
end Terrain

/-! ## Tuned slots -/

def body : Jets ℂ →ₗ[ℝ] Ten ℝ :=
  LinearMap.pi fun i => Complex.reLm ∘ₗ LinearMap.proj (DiffSlot.val, i)

theorem body_osc (k : V 4) (e : Ten ℝ) : body (Wave.oscJet k e) = e := by
  funext i
  change Complex.re (1 * (e i : ℂ)) = _
  rw [one_mul, Complex.ofReal_re]

namespace Polar

variable {a : Ten ℝ} {k : V 4} {v : Jets ℂ}

theorem lor (h : Polar a k v) : lorenz a k *ᵥ body v = 0 := by
  obtain ⟨e, h, rfl⟩ := h
  rw [← Wave.oscJet, body_osc, h]

theorem plane (h : Polar a k v) : v = Wave.oscJet k (body v) := by
  obtain ⟨e, _, rfl⟩ := h
  rw [← Wave.oscJet, body_osc]

theorem neg (h : Polar a k v) : Polar a (-k) (star v) := by
  rw [h.plane, ← Wave.oscJet_neg]
  refine ⟨_, ?_, rfl⟩
  rw [← neg_one_smul ℝ, lorenz_smul, smul_mulVec, h.lor, smul_zero]

end Polar

open scoped ComplexConjugate

def conjMat : Matrix I J ℂ →ₗ[ℝ] Matrix I J ℂ :=
  Complex.conjAe.toLinearMap.mapMatrix

namespace Slot

/-- Complex conjugate in physical space. -/
def mirror (s : Slot) : Slot where
  J a z := conjMat (s.J a (z.1, -z.2))
  g a z := conj (s.g a (z.1, -z.2))

theorem Phase.mirror {s : Slot} {t : Terrain} {σ : Bool} {r : ℝ}
    (h : s.Phase t σ r) : s.mirror.Phase t (!σ) r where
  phase y hy ξ hs := by
    have ha : Active s.J y (-ξ) :=
      tsupport_comp_subset_preimage (Function.uncurry s.J)
        (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.neg))
        (tsupport_comp_subset (map_zero conjMat) _ hs)
    have hc : Continuous (fun z : V 4 × V 3 => (z.1, -z.2)) :=
      continuous_fst.prodMk continuous_snd.neg
    refine ((hc.tendsto (y, ξ)).eventually (h.phase y hy (-ξ) ha)).mono fun z hg => ?_
    have e := (t.form.val z.1).phase_neg t.form.rate σ (-z.2)
    rw [neg_neg] at e
    simp only [Slot.mirror, hg, e, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    rw [neg_mul, mul_neg]
  polar y hy ξ hx i := by
    have pol := (h.polar y hy (-ξ) (neg_ne_zero.mpr hx) i).neg
    rw [← key_neg, smul_neg, neg_neg] at pol
    exact pol

/-- Actual frequency scale `p`, plane-jet normalization `r`. -/
structure Tuned (b : Budget) (t : Hy Terrain) (p r : Hy ℝ) (σ : Bool) (s : Hy Slot) : Prop where
  markJ : Mark b p 1 s.J
  markG : Mark b p p s.g
  phase : Ev (s.Phase t σ r)

variable {t : Hy Terrain} {r : Hy ℝ} {σ : Bool} {s : Hy Slot}

theorem Tuned.mono (h : Tuned b t p r σ s) {b' : Budget} (hb : b ≤ b') :
    Tuned b' t p r σ s :=
  ⟨h.markJ.mono hb, h.markG.mono hb, h.phase⟩

theorem Tuned.mirror (h : Tuned b t p r σ s) (hp : Ev (p ≠ 0)) :
    Tuned b t p r (!σ) s.mirror :=
  ⟨(h.markJ.flip hp).lm conjMat,
    (h.markG.flip hp).lm Complex.conjAe.toLinearMap, h.phase.mono Phase.mirror⟩

theorem Good.tuned [Freq] (h : Good s t) :
    Tuned subpow t Freq.N Freq.N true s :=
  ⟨.of_compact h.periodic_J h.band_J, .of_compact h.periodic_g h.band_g, h.phase⟩

end Slot

theorem Terrain.Region.tuned [Freq] {t : Hy Terrain} {r : Hy ℝ} (h : Region b t)
    (hp : 1 ≲[b] p) (hpr : p ≲[b] r) (pos : Ev (0 < p)) (hr : Ev (0 < r)) (σ : Bool) :
    Slot.Tuned b t p r σ (t.slot p σ (p/r)) :=
  ⟨h.beam σ hp (by ugrow [hpr]), h.clock σ hp,
    filter_all _ => Ready.phase ¡h.ready ¡pos ¡hr σ⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division
