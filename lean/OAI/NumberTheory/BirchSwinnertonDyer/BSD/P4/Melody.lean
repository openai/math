module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HodgeTwin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRExpansion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.SignExpansion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shows

/-!
# Real Betti transfer

The Gaussian sign seam is calibrated with **one rational scalar**
`i`, visible both through the jet and through the real sector
construction. Now the movement formula transfers any invariant
Betti vector (not just an invariant integer column).

Uses multiplicity one or two.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log Common Tiles
open scoped _root_.Matrix ComplexConjugate

namespace Interval

open Coeff GeoMap Hodge

abbrev uno := (1 : Matrix Unit Unit ℤ)

lemma eqv : sign.IsKEquivariant unit uno := unit.gaussKIso.isKEquivariant

/-- The sign coefficient is geometrically trivial. -/
def bend : sign.GeoMap unit := eqv.geo

lemma bend_val : bend.matrix = uno := eqv.geo_matrix

lemma bend_plus {g : GalAbs ℚ} (h : g iQbar = iQbar) :
    bend.conj g = uno := eqv.geo_conj_mem ((mem_gaussSub g).mpr h)

lemma bend_minus {g : GalAbs ℚ} (h : g iQbar ≠ iQbar) :
    bend.conj g = -uno := by
  refine (eqv.geo_conj_notMem (mt (mem_gaussSub g).mp h)).trans ?_
  change 1 * uno * (-uno) = _
  simp [uno]

variable {p : Nat.Primes} (x : Primary.sign.dR p)

lemma expansion :
    ∃ y : Primary.unit.dR p, bend.DRFormula x (fun _ : Unit => iQbar) (fun _ => y) :=
  bend.expansion_i (by simp only [bend_val]; exact fun _ => bend_plus)
    (by simp only [bend_val]; exact fun _ => bend_minus) x

end Interval

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interval
variable {C : Context}

namespace Bell
variable (x : Bell C)

abbrev thin : Prop := x.n = 1 ∨ x.n = 2

abbrev mass : ℂ →ₗ[ℝ] (x.S.real ⟶ x.S.real) := x.b.cMassLinear x.n

lemma mass_over (h : x.thin) (z) : (x.mass z).over x.arng :=
  x.b.cMass_over z h

lemma mass_real (h : x.thin) (r : ℝ) : x.mass r = r • x.sa := x.b.cMass_real h r

lemma mass_one (h : x.thin) : x.mass 1 = x.sa := x.b.cMass_one h

lemma mass_mul (z w) : x.mass z ≫ x.mass w = x.mass (z*w) := x.b.cMass_mul z w _

abbrev dm : (x.D .sign).rational ⟶ (x.D .unit).rational :=
  (x.b.dmap .sign .unit bend x.n).rational

lemma dm_over : x.dm.over x.qrng := x.rat (x.b.dmap_over _ _ _ x.n)

lemma dm_arch : x.dm.toReal ≫ x.row .unit () = x.row .sign () := by
  refine (x.b.dmap_psi_gauss .sign .unit bend
    (fun γ => (bend_plus γ.gal_I).trans bend_val.symm) () x.n).trans ?_
  let : Unique Primary.sign.obj.ι := inferInstanceAs (Unique Unit)
  rw [Fintype.sum_unique, bend_val]
  exact one_zsmul _

abbrev tilt : x.S.rational ⟶ x.S.rational := x.b.alpha iQbar x.n

lemma tilt_arch : x.tilt.toReal = x.mass Complex.I := by
  have h : ArchSector.eval iQbar = .const _ Complex.I :=
    LocallyConstant.ext fun γ => γ.emb_I
  exact (x.b.theta_eval iQbar x.n).symm.trans (congrArg (fun z => x.b.theta z x.n) h)

variable (h : x.thin) (p : Nat.Primes)
include h

lemma tilt_fin : (x.tilt.toFinite p).over (x.frng p) := by
  rw [tilt,x.b.alpha_jet p h]
  exact x.b.jet_over p _ _

lemma dm_fin (u : Primary.sign.dR p) (v : Primary.unit.dR p)
    (e : bend.DRFormula u (fun _ : Unit => iQbar) (fun _ => v)) :
    (x.jet p .sign).col u ≫ x.dm.toFinite p =
      x.tilt.toFinite p ≫ (x.jet p .unit).col v := by
  refine (x.b.jetD_dmap .sign .unit p bend u _ _ e x.n).trans ?_
  rw [Fintype.sum_unique,tilt,x.b.alpha_jet p h]

end Bell

namespace Twin
variable (t : Twin C) (hx : t.x.thin) (hy : t.y.thin)
include hx hy

private lemma bend_fin (p : Nat.Primes) :
    tile (t.x.tilt.toFinite p) (t.y.dm.toFinite p) * (t.move .sign).map (C.R.af p) =
    (t.move .unit).map (C.R.af p) * tile (t.x.dm.toFinite p) (t.y.tilt.toFinite p) := by
  obtain ⟨_,_,b,span⟩ := (t.x.jet p .sign).span
  have H : tile (t.x.dm.toFinite p) (t.y.tilt.toFinite p) *
      tile (𝟙 ((t.x.D .sign).finite p)) (t.y.sf p) =
      tile (t.x.dm.toFinite p) (t.y.tilt.toFinite p) := by
    rw [compose (t.cf p) (t.x.fD _ p).id (t.y.tilt_fin hy p)]
    simp only [Bell.sf, Category.id_comp]
  rw [← (t.fits .sign).src_f p, ← H, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine test_cols (t.cf p) (t.y.fS p) span (fun _ => (t.x.jet_over _ p).row _) (fun i => ?_)
  obtain ⟨v,e⟩ := expansion (b i)
  rw [Matrix.mul_assoc, (t.fits .sign).col, Matrix.mul_assoc,
      compose (t.cf p) (t.x.fS p).id (t.y.fin t.y.dm_over p),
      compose (t.cf p) ((t.x.jet_over _ p).col _) (t.y.tilt_fin hy p),
      t.x.dm_fin hx p _ v e, t.y.dm_fin hy p _ v e]
  rw [Category.id_comp, Category.id_comp, ← Category.comp_id (t.y.tilt.toFinite p)]
  conv_rhs =>
    rw [← compose (t.cf p) (t.x.tilt_fin hx p) (t.y.fS p).id, ← Matrix.mul_assoc,
      (t.fits .unit).col, compose (t.cf p) (t.x.tilt_fin hx p) ((t.y.jet_over _ p).col _)]
  simp only [Bell.sf, Category.comp_id]

private lemma bend_rat :
    tile t.x.tilt t.y.dm * t.move .sign = t.move .unit * tile t.x.dm t.y.tilt := by
  obtain ⟨p⟩ := (show Nonempty Nat.Primes from ⟨⟨2, Nat.prime_two⟩⟩)
  apply Matrix.map_injective (C.R.af_injective p)
  dsimp only
  rw [Matrix.map_mul,push,Matrix.map_mul,push]
  exact t.bend_fin hx hy p

private lemma bend_arch :
    tile (t.x.mass Complex.I) t.y.dm.toReal * t.hop .sign =
      t.hop .unit * tile t.x.dm.toReal (t.y.mass Complex.I) := by
  have h := congrArg (fun T => T.map C.R.W.archAQ) (t.bend_rat hx hy)
  rw [Matrix.map_mul,push,Matrix.map_mul,push] at h
  rw [← t.x.tilt_arch, ← t.y.tilt_arch]
  exact h

private lemma bend_pitch :
    tile (t.x.mass Complex.I) (t.y.row .sign ()) * t.hop .sign =
      tile (t.x.row .sign ()) (t.y.mass Complex.I) := by
  have h := congrArg (t.pitchR .unit () * ·) (t.bend_arch hx hy)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t.hop_unit, pitchR, pitchL,
    compose t.ca (t.x.mass_over hx _) (t.y.row_over _ _), compose t.ca (t.x.arch t.x.dm_over) t.y.aS.id,
    t.x.dm_arch, t.y.dm_arch, Category.comp_id, Category.comp_id] at h
  exact h

private lemma bend_gong :
    tile (t.x.mass Complex.I) (t.y.row .sign ()) * t.hop .sign * t.response .sign () =
      tile t.x.sa (t.y.mass Complex.I) := by
  rw [t.bend_pitch hx hy,response,compose t.ca (t.x.col_over _ _) (t.y.mass_over hy _),
    t.x.col_row, ite_eq_left rfl, Category.id_comp]

theorem gong_eq : t.gong = tile (t.x.mass (-Complex.I)) (t.y.mass Complex.I) := by
  have h := congrArg (tile (t.x.mass (-Complex.I)) t.y.sa * ·) (t.bend_gong hx hy)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, compose t.ca (t.x.mass_over hx _) t.y.aS.id,
    compose t.ca t.x.aS.id t.y.aS.id, Category.id_comp, Category.comp_id, Category.comp_id,
    t.x.mass_mul, mul_neg, Complex.I_mul_I, neg_neg, t.x.mass_one hx] at h
  exact h

lemma gong_mass :
    t.gong * tile (t.x.mass Complex.I) t.y.sa = tile t.x.sa (t.y.mass Complex.I) := by
  rw [t.gong_eq hx hy, compose t.ca (t.x.mass_over hx _) (t.y.mass_over hy _), Category.id_comp,
    t.x.mass_mul, mul_neg, Complex.I_mul_I, neg_neg, t.x.mass_one hx]

abbrev tone := (left t.y.sa).comp t.x.mass.toAddMonoidHom
abbrev beat := (right t.x.sa).comp t.y.mass.toAddMonoidHom

lemma bass (r : ℝ) : t.tone r = t.beat r := by
  change tile (t.x.mass r) t.y.sa = tile t.x.sa (t.y.mass r)
  rw [t.x.mass_real hx, t.y.mass_real hy, smul_l, smul_r]

lemma treble (r : ℝ) : t.gong * t.tone (r • Complex.I) = t.beat (r • Complex.I) := by
  change t.gong * tile (t.x.mass _) t.y.sa = tile t.x.sa (t.y.mass _)
  rw [map_smul,map_smul,smul_l,smul_r,Matrix.mul_smul, t.gong_mass hx hy]

lemma melody (z : ℂ) :
    t.tone z + t.tone (conj z) + t.gong * (t.tone z - t.tone (conj z)) = t.beat z + t.beat z := by
  have a : z + conj z = ((2*z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [two_mul]
  have b : z - conj z = (2*z.im) • Complex.I := by apply Complex.ext <;> simp [two_mul]
  rw [← map_add, ← map_sub,a,b,t.bass hx hy,t.treble hx hy, ← a, ← b, ← map_add,
    show (z + conj z) + (z - conj z) = z+z by abel, map_add]

end Twin

namespace Bell

variable (x : Bell C) (V : Primary)

abbrev cc (z : V.obj.ι → ℂ) : x.S.real ⟶ (x.D V).real := x.b.cCol V z x.n
abbrev rr (r : V.obj.ι → ℂ) : (x.D V).real ⟶ x.S.real := x.b.cRow V r x.n

lemma cc_over (h : x.thin) (z) : (x.cc V z).over x.arng := x.b.cCol_over V z h
lemma rr_over (h : x.thin) (r) : (x.rr V r).over x.arng := x.b.cRow_over V r h

@[reassoc] lemma cc_row (z k) : x.cc V z ≫ x.row V k = x.mass (z k) := x.b.cCol_psi ..
@[reassoc] lemma col_rr (r k) : x.col V k ≫ x.rr V r = x.mass (r k) := x.b.psiInv_cRow ..

lemma cc_rr (z r) : x.cc V z ≫ x.rr V r = x.mass (r ⬝ᵥ z) := x.b.cCol_cRow ..

lemma entry {f g : (x.D V).real ⟶ (x.D V).real}
    (h : ∀ k j, x.col V k ≫ f ≫ x.row V j = x.col V k ≫ g ≫ x.row V j) : f = g :=
  x.b.psi_ext V fun _ => x.b.psiInv_ext V fun _ => h _ _

lemma span_cc (h : x.thin) {ι : Type*} [Fintype ι] (A : Matrix V.obj.ι ι ℂ)
    (B : Matrix ι V.obj.ι ℂ) (e : A * B = 1) :
    ∑ i, x.rr V (B i) ≫ x.cc V (A.col i) = 𝟙 _ := by
  refine x.entry V fun k j => ?_
  simp only [Category.id_comp, Preadditive.sum_comp, Category.assoc, cc_row,
    Preadditive.comp_sum, col_rr_assoc, mass_mul, ← map_sum, col_row]
  have m : ∑ i, B i k * A.col i j = if k = j then 1 else 0 := by
    simp only [mul_comm (B _ _), Matrix.col, Matrix.transpose_apply,
      ← Matrix.mul_apply, e, Matrix.one_apply, eq_comm]
  rw [m]
  split
  · exact x.mass_one h
  · exact map_zero _

end Bell


namespace Twin
variable (t : Twin C) (hx : t.x.thin) (hy : t.y.thin)
include hx hy
variable (V : Primary)

/-- Movement transfers conjugation-invariant columns. -/
theorem hop_cc {z} (hz : V.EvenCol z) :
    t.hop V * tile (t.x.cc V z) t.y.sa = tile t.x.sa (t.y.cc V z) := by
  refine t.tune V _ _ (t.x.cc_over V hx z) (fun k => ?_)
  have e : ∑ m, V.obj.conj k m • z m = conj (z k) := by
    simp only [zsmul_eq_mul]
    exact congrFun hz k
  simp only [Bell.cc_row, ← map_zsmul, ← map_sum,e]
  exact t.melody hx hy (z k)

/-- ...and invariant rows. -/
theorem rr_hop {r} (hr : V.EvenRow r) :
    tile t.x.sa (t.y.rr V r) * t.hop V = tile (t.x.rr V r) t.y.sa := by
  obtain ⟨A,B,e,ha⟩ := V.span_even
  rw [hop, ← (t.fits V).src_a, ← Matrix.mul_assoc]
  refine Eq.trans (test_cols t.ca t.y.aS (t.x.span_cc V hx A B e)
    (fun _ => t.x.rr_over V hx _) ?_)
    ((compose (f' := t.x.rr V r) t.ca (t.x.aD V).id t.y.aS.id).trans ?_)
  · intro i
    rw [Matrix.mul_assoc, t.hop_cc hx hy V (ha i),
      compose t.ca t.x.aS.id (t.y.rr_over V hy _), compose t.ca (t.x.cc_over V hx _) t.y.aS.id,
      Category.id_comp, Category.id_comp, Bell.cc_rr,Bell.cc_rr, ← V.real_dot (ha i) hr]
    exact (t.bass hx hy _).symm
  · rw [Category.id_comp, Category.id_comp]

/-! ### Polarized variant -/

variable (Y : Primary)

/-- One term on the right of `pitch_polarHop`. -/
lemma polar_pair {x} (h : V.EvenCol x) (y : Y.obj.ι → ℂ) (m n) :
    t.pitchR V m * t.hop V * t.pitchJ V Y n * tile (t.x.cc V x) (t.y.cc Y y) =
      t.beat (x m * y n) := by
  rw [pitchJ, Matrix.mul_assoc, compose t.ca (t.x.cc_over V hx _) (t.y.row_over _ _),
    Category.comp_id, Bell.cc_row]
  have e : tile (t.x.cc V x) (t.y.mass (y n)) =
      tile (t.x.cc V x) t.y.sa * t.beat (y n) := by
    change _ = tile (t.x.cc V x) t.y.sa * tile t.x.sa (t.y.mass (y n))
    rw [compose t.ca t.x.aS.id t.y.aS.id, Category.id_comp, Category.comp_id]
  rw [e, ← Matrix.mul_assoc,Matrix.mul_assoc (t.pitchR _ _), t.hop_cc hx hy V h, pitchR,
      compose t.ca t.x.aS.id (t.y.row_over _ _), Category.id_comp, Bell.cc_row]
  change _ * tile t.x.sa (t.y.mass (y n)) = _
  rw [compose t.ca t.x.aS.id (t.y.mass_over hy _), Category.id_comp, Bell.mass_mul, mul_comm]
  rfl

variable (Z : Primary) (f : V.obj.tensor Y.obj ⟶ Z.obj)

lemma polar_test (T : Matrix (t.x.S.shape * (t.y.D Z).shape : Log.Shape)
      ((t.x.D V).shape * (t.y.D Y).shape : Log.Shape) (End C.R.W.arch))
    (tgt : tile t.x.sa (𝟙 (t.y.D Z).real) * T = T)
    (row : ∀ k, t.pitchR Z k * T =
      ∑ m : V.obj.ι × Y.obj.ι, f.matrix k m •
        (t.pitchR V m.1 * t.hop V * t.pitchJ V Y m.2))
    {x : V.obj.ι → ℂ} {y : Y.obj.ι → ℂ} {z : Z.obj.ι → ℂ}
    (h : V.EvenCol x)
    (e : f.matrix.castInt ℂ *ᵥ (fun m => x m.1 * y m.2) = z) :
    T * tile (t.x.cc V x) (t.y.cc Y y) = tile t.x.sa (t.y.cc Z z) := by
  rw [← tgt, Matrix.mul_assoc]
  refine Eq.trans (test_rows t.ca t.x.aS (t.y.span Z) (t.y.col_over Z) ?_)
    ((compose (g := t.y.cc Z z) t.ca t.x.aS.id (t.y.aD Z).id).trans ?_)
  · intro k
    rw [← Matrix.mul_assoc,row,Matrix.sum_mul, compose t.ca t.x.aS.id (t.y.row_over _ _),
        Category.id_comp, Bell.cc_row]
    simp only [Matrix.smul_mul, t.polar_pair hx hy V Y h, ← map_zsmul, ← map_sum]
    have ek : ∑ m : V.obj.ι × Y.obj.ι, f.matrix k m • (x m.1 * y m.2) = z k := by
      simp only [zsmul_eq_mul]
      exact congrFun e k
    rw [ek]
    rfl
  · rw [Category.id_comp, Category.comp_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Twin
