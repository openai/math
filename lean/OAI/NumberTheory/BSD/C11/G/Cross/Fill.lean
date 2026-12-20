module
public import OAI.NumberTheory.BSD.C11.G.Cross.Bundle
public import OAI.NumberTheory.BSD.C11.G.Cross.API
public import OAI.NumberTheory.BSD.AG.Rel.Relative
public import OAI.NumberTheory.BSD.AG.Rel.CurveRR
public import OAI.NumberTheory.BSD.AG.Rel.SurfaceRR
import OAI.NumberTheory.BSD.C11.G.Cross.Wiring
import OAI.NumberTheory.BSD.AG.Rel.FormCalc
import OAI.NumberTheory.BSD.AG.VB.Subquot

/-!
# Assembly of the geometric crossing theorem
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped AuxFast Matrix

/-! ## Fills for internal ingredients -/

public theorem mulFib [CurveRR] : MulFib where
  exists_eq d h y := by
    obtain ⟨C,hc,e⟩ := CurveRR.roots h y
    exact ⟨C,e,hc⟩

public theorem relative [Basic] [AuxGeom.Relative] [CurveRR] [SurfaceRR] [FibAPI] :
    Relative where
  curve h hd := AuxGeom.Relative.isSec _ (fun y => CurveRR.finrank (h y) hd)
  surf_sec h hd := AuxGeom.Relative.isSec _ (fun y => SurfaceRR.finrank (h y) hd)
  ext h := FibAPI.ext (fun y => LinearMap.ext (h y))
  inj h := FibAPI.inj h
  surj h := FibAPI.surj h
  coker h := h.coker
  desc hp f h := FibAPI.desc hp f (fun y v hv => h y v hv)
  lift hi f h := FibAPI.lift hi f (by rintro y _ ⟨v,rfl⟩; exact h y v)

variable {p : Vec} {m : ℕ} {U : AddSubgroup M.K}

section
variable [Curve.CubeAPI]

private lemma baseD (G : Grid p m) (h : ∀ i, G.level i ∈ U) : DegWith U G.base m := by
  simpa [Grid.base, pointD] using DegWith.sum Finset.univ fun i _ => DegWith.point (h i)

private lemma cutF (G : Grid p m) (h : ∀ i, G.level i ∈ U) :
    FormWith U G.cut (toll p m) := by
  have hc := (baseD G h).row (ortho p)
  rw [natCast_zsmul] at hc
  exact hc

public theorem absolute [Basic] [CurveRR] [SurfaceRR] :
    Absolute where
  step h G := h.add (cutF G (fun _ => trivial))
  degree h _ p := h.col (fun _ => trivial) p
  baseDeg G := baseD G (fun _ => trivial)
  surface_dim h hp := ⟨inferInstance, SurfaceRR.finrank' h hp⟩
  curve_dim h hp := ⟨inferInstance, CurveRR.finrank' h hp⟩
  zeros h _ hf C hc hz := CurveRR.detect' h C hc hf hz
  interpolate h C hc v := by
    obtain ⟨f,hf,e⟩ := CurveRR.interpolate' h C hc v
    exact ⟨f,hf,funext e⟩
  peel {L d} h hd {u} hu _ := by
    obtain ⟨y,hy⟩ := CurveRR.exists_zero h (by omega) hu
    obtain ⟨v,hv,e⟩ := CurveRR.divide' hu hy
    have hw := h.sub (Deg'.pt y)
    rw [add_sub_cancel_right] at hw
    exact ⟨y, _, (sub_add_cancel L (pointD y)).symm, hw, v, hv, e.trans (mul_comm ..)⟩
  unit h _ hu hn := by
    obtain ⟨e,rfl⟩ := CurveRR.unit' h hu hn
    have hv := ΓOn.mem e.symm.isSection id
    rw [zero_sub] at hv
    exact ⟨_,hv,by rw [← map_mul, Line.Iso.val_mul_symm, map_one]⟩
  primitive {p} hp t _ _ hf hz := by
    obtain ⟨g,hg,e⟩ := SurfaceRR.divide' hp t hf hz
    have he : Map.cut t p = (Map.id - Map.const (bar p t)).comp (bar p) := bar_sub_comp p t
    rw [he, add_sub_cancel_right] at hg
    refine ⟨g,hg,?_⟩
    rw [e, mul_comm, he]
    simp only [Map.comp_apply, Map.sub_apply, Map.id_apply, Map.const_apply]

end

/-! ## Final theorem -/

variable {A : Mat}

private lemma scaled_inv (hd : A.det < 0) (ha : A.IsSymm) :
    ∃ (n : ℕ) (G : Mat), 0 < n ∧ A * G = n • 1 ∧
      (-(Gᵀ * A * G)).map (Int.cast : ℤ → ℝ) = (n : ℝ)^2 • (-(A.map (Int.cast : ℤ → ℝ))⁻¹) := by
  let n := (-A.det).toNat
  let G := -A.adjugate
  have en : (n : ℤ) = -A.det := by unfold n; omega
  have h : A * G = n • 1 := by
    unfold G
    rw [mul_neg, Matrix.mul_adjugate, ← neg_smul, ← en, natCast_zsmul]
  refine ⟨n,G,by omega,h,?_⟩
  have ht : Gᵀ * A = n • 1 := by
    rw [← ha.eq, ← Matrix.transpose_mul, h, Matrix.transpose_smul, Matrix.transpose_one]
  let r := (Int.castRingHom ℝ).mapMatrix (m := Fin 2)
  have hu : IsUnit (r A).det := by
    dsimp only [r]
    rw [← RingHom.map_det, Int.coe_castRingHom, isUnit_iff_ne_zero, Int.cast_ne_zero]
    exact hd.ne
  have hr : r G = n • (r A)⁻¹ := by
    rw [← Matrix.nonsing_inv_mul_cancel_left (r A) (r G) hu, ← map_mul, h,
      map_nsmul, map_one, Matrix.mul_smul, mul_one]
  change r (-(Gᵀ * A * G)) = (n : ℝ)^2 • (-(r A)⁻¹)
  rw [ht, Matrix.smul_mul, one_mul, map_neg, map_nsmul, hr, pow_two, mul_smul,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_neg, smul_neg]

variable {B : Line surf.sp} {ι : Type} [Fintype ι]

private lemma bc_query {Y : Shape} (f : Map Y surf) (B : Line surf.sp) :
    bc f (queryLine .id B) = pair .snd (f.comp .fst) + B.pull Map.snd.hom := by
  rw [bc, queryLine, Line.add_pull, pair_pull]
  rfl

private lemma bc_transpose [Curve.CubeAPI] (C : Matrix ι (Fin 2) ℤ) (B : Line surf.sp) :
    Pic.cl (bc (Map.lin Cᵀ) (queryLine .id B)) = Pic.cl (queryLine (Map.lin C) B) := by
  rw [bc_query, queryLine, map_add, map_add, cl_pair_lin_left]

variable [Curve.CubeAPI]

private lemma rackCut (R : Rack p m) : Form R.grid.cut (toll p m) :=
  cutF _ fun i => Map.row_mem _ (pow_pt_mem (R.t i))

private lemma rackDeg (R : Rack p m) (h : Form B A) (i) :
    Deg (B.pull (R.grid.path i).hom) (form A p) :=
  h.col (pow_pt_mem (R.t i)) p

private lemma surface_base (h : Form B A) (y) :
    Form' (fiber (queryLine .id B) y) A := by
  have e : Form' (pair Map.id (Map.const y)) 0 := .poincare (fun _ => trivial)
  rw [fiber_queryLine]
  simpa only [zero_add] using e.add h.form'

private lemma axes_base (h : Form B A) (C : Matrix ι (Fin 2) ℤ) (y) :
    Form' (fiber (queryLine (Map.lin C) B) y) A := by
  have e : Form' (pair (Map.lin C) (Map.const y)) 0 := by
    simpa only [Map.const_zero, zero_add] using
      FormWith.pair_matrix_const (U := ⊤) 0 (t := y) (fun _ => trivial) C
  rw [fiber_queryLine]
  simpa only [zero_add] using e.add h.form'

/-- Polarize using the scaled inverse. -/
private lemma polar_scale (hb : Form B A) {G : Mat} {n : ℕ} (h : A * G = n • 1) :
    Pic.cl (bc (n • Map.id) (queryLine .id B)) =
    Pic.cl (B.pull (plus (Map.lin G)).hom + (-B.pull (Map.lin G).hom).pull Map.fst.hom) := by
  rw [bc_query, map_add, map_add, plus, hb.polar,
    ← Map.comp_assoc, ← Map.lin_mul, h, Map.lin_nsmul_one,
    Line.neg_pull, map_neg, Map.comp_hom, Line.pull_comp]
  rw [add_right_comm, add_neg_cancel_right, add_comm]

variable [Tors.PtAPI] [MulFib] [Curve.CoordAPI] [Curve.ThetaAPI]
variable [Basic] [Absolute] [Relative]

/-- Clear denominators, polarize, then compare grids to get the semihomogeneous type. -/
private lemma semi {p q : Bool → Vec} {R : Net p q}
    (hr : R.Fits A) (hb : Form B A) {W : VB surf.sp}
    (hm : Middle ((R.pg true).rail surf) (queryLine .id B) W) :
    Semi W (-(A.map (↑))⁻¹) := by
  obtain ⟨n,G,hn,h,e⟩ := scaled_inv (hr.rise true).det_neg hb.symm
  have hd := (hb.lin G).neg
  refine ⟨(hb.symm.map _).inv.neg,n,hn,_,_,hd,e,?_⟩
  exact (hm.baseChange (n • Map.id)).split ((hr.gp true).valid _)
    (fun _ => by rw [fiber_bc]; exact surface_base hb _) (hr.rise true)
    (hr.gp false) (swap_ne hr.cross) (hr.rise false) hb.form'
    hd.rigid (Map.lin G) (polar_scale hb h)

/-- Produce the middle on surface base and pull it to the axes.
Run the relative comparison there to get hits and presentations. -/
private lemma realizes (v : Bool → Bool → Vec)
    {R : Net (v true) (v false)} (hr : R.Fits A) (C : Matrix ι (Fin 2) ℤ) (hb : Form B A) :
    (R.plan v C).Realizes C A (R.twist v C B) (R.degree v A) := by
  have hj : Form (R.joint B) (R.jointMat v A) :=
    (hb.add (rackCut (R.P false))).add (rackCut (R.P true))
  have hg (pos a) :
      ((R.plan v C).path pos a).Good (R.twist v C B pos a) (R.degree v A pos a) := by
    cases pos
    · exact ⟨hr.dn_pos a, rackDeg (R.N a) hj, hr.sn_large a⟩
    · exact ⟨(hr.rise a).pos, rackDeg (R.P a) hb, hr.sp_large a⟩
  have he := hr.gp true
  have ha := hr.rise true
  obtain ⟨W,hm⟩ := he.exists_middle (surface_base hb) ha
  refine ⟨hg, ha.det_neg, W, hm.rank (he.valid _) 0 (surface_base hb _) ha, semi hr hb hm, ?_⟩
  obtain ⟨e⟩ := Pic.cl_eq.mp (bc_transpose C B)
  exact hr.cert v hg (axes_base hb C) ((hm.baseChange (Map.lin Cᵀ)).gauge (he.valid _) e)

public theorem api : API where
  cross {ι Λ} _ _ C D v low hlow hd prim hx large neg U T offset hp hn := by
    let matrices : Option Λ → Mat := Option.rec D (fun l => D + T l)
    obtain ⟨R,hm,h⟩ := Net.simultaneous (prim true) (prim false) hx matrices
      (Option.rec hd fun l => hd.add (offset l).symm)
      (Option.rec (fun a => hlow.trans_le (large a)) hp)
      (Option.rec neg hn)
      low
    have hr : R.Fits D := h none
    have hb : Form (mat D .id) D := .standard hd
    refine ⟨R.plan v C, R.twist v C (mat D .id), R.degree v D, ?_, realizes v hr C hb, ?_⟩
    · intro pos a
      cases pos
      · exact hm.trans (hr.dn_lb a).le
      · exact large a
    · intro l
      rw [← R.degree_add v D (T l), ← R.twist_adjust]
      exact realizes v (h (some l)) C (hb.add (offset l))

end OAI.NumberTheory.BSD.C11.G.Cross
