module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLedger
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyRel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WC -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilReckon

-- internal

/-!
# Jet-lift commutation with reduced Einstein operations

Here we transfer field formulas, also for the complex fields used in
polarization. The targets are *formal* expressions on priced jets
under commuting differentiation.

* Array API for `CJ`, `RJ` (as in `Nil.Lift`) and `RealJet` (scalar real version).
  Use `HasJet` and `RealJet` to define `PolyRel`s (`cjRel`, `rjRel`) between
  fields and jets. This transports the polynomial recipes of `Wave.Einstein`.
* For complex inputs representing a sheet: evaluating `C` via adjugate,
  `F` via numerator and denominator.
* `Frozen.Lift`: given a reduced state lifting to a sheet, pass through
  the reduced equations, variation, gauge terms and auxiliary operators.
  For the complex wave equations this uses the formulas of
  `Canon.Impl.Wave`; some internal lemmas here are used again in
  `Canon.Impl.Operator`, which needs more detailed work with individual
  coefficients (and their variations).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

variable {K : Scale} {x : ℋ (X 4)}

namespace Scale

variable {ι : Type} {d a : ℝ}

lemma JBd.zero_of_all {z : K.J4} (h : ∀ a, JBd d a z) : z = 0 := /-impl-/ by
  ext w
  exact A.eq_zero.mpr fun a => by
    simpa only [sub_add_cancel] using h (a - w.length * d) w

-- begin internal

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (X 4 → F)}

private lemma zero_char {z : ι → K.J4} (hr : UCAt ⊤ f x)
    (h : ∀ b, K.Sym 0 b f x ↔ ∀ i, JBd 0 b (z i)) :
    z = 0 ↔ ∀ w, K.Negl (pds w f x) := by
  constructor
  · rintro rfl w b
    refine bd_iff_dom.mpr ?_
    simpa using ((h b).mpr (fun i => JBd.zero)).bound w le_top
  · intro hf
    have hs b : K.Sym 0 b f x :=
      ⟨hr, fun w _ _ => by simpa using (hf w b).dom⟩
    exact funext fun i => JBd.zero_of_all fun b => (h b).mp (hs b) i

private lemma hasJet_pd {z : K.J4} (hr : UCAt ⊤ f x) (L : F →L[ℝ] ℂ)
    (h : K.HasJet x (fun y => L (f y)) z) (i : Fin 4) :
    K.HasJet x (fun y => L (pd i f y)) (K.diff4 i z) := by
  apply (h.pd i).congr
  evt [hr 1 le_top] with h
  exact h.ev_nat.mono fun _ hy => (pd_clm i L (hy.diff (by simp))).symm

end

-- end internal

namespace CJ

variable [Fintype ι] {f : ℋ (X 4 → ι → ℂ)} {z : ι → K.J4}

theorem uc (h : K.CJ x f z) : UCAt ⊤ f x := /-impl-/
  .pi fun i => (h i).uc

theorem of_sym (h : K.Sym d a f x) : K.CJ x f (K.jetC4 x f) := /-impl-/
  fun i => hasJet_sym (h.apply i)

theorem sym_iff (h : K.CJ x f z) :
    K.Sym d a f x ↔ ∀ i, JBd d a (z i) := /-impl-/
  ⟨fun hf i => (h i).jBd_iff.mpr (hf.apply i),
    fun hb => Gauge.Sym.pi fun i => (h i).jBd_iff.mp (hb i)⟩

theorem zero_iff (h : K.CJ x f z) :
    z = 0 ↔ ∀ w : List (Fin 4), K.Negl (pds w f x) := /-impl-/
  zero_char h.uc fun _ => h.sym_iff

theorem pd (h : K.CJ x f z) (i : Fin 4) :
    K.CJ x (pd i f) (fun j => K.diff4 i (z j)) := /-impl-/
  fun j => hasJet_pd h.uc (.proj j) (h j) i

end CJ

/-- Scalar version of `RJ`: a real scalar field represents a complex jet. -/
@[expose] def RealJet (K : Scale) (x : ℋ (X 4)) (f : ℋ (X 4 → ℝ)) (z : K.J4) :=
  K.HasJet x (fun y => Complex.ofReal (f y)) z

namespace RealJet
variable {f g : ℋ (X 4 → ℝ)} {u v : K.J4}

theorem of_sym (h : K.Sym d a f x) :
    K.RealJet x f (K.jet x (fun y => Complex.ofReal (f y))) := /-impl-/
  hasJet_sym (h.clm Complex.ofRealCLM)

theorem sym_iff (h : K.RealJet x f u) :
    K.Sym d a f x ↔ (K.jetWorth d).pay a u := /-impl-/
  ⟨fun hs => h.jBd_iff.mpr (hs.clm Complex.ofRealCLM),
    fun hu => (h.jBd_iff.mp hu).clm Complex.reCLM⟩

theorem uc (h : K.RealJet x f u) : UCAt ⊤ f x := /-impl-/
  (HasJet.uc h).clm Complex.reCLM

theorem pd (h : K.RealJet x f u) (i : Fin 4) :
    K.RealJet x (pd i f) (K.diff4 i u) := /-impl-/
  hasJet_pd h.uc Complex.ofRealCLM h i

theorem unit_inv (h : K.RealJet x f u) (p : (K.jetWorth d).pay 0 u) (lo : K.Lo 0 (f x)) :
    IsUnit u ∧ (K.jetWorth d).pay 0 (Ring.inverse u) := /-impl-/ by
  have hc : K.Lo 0 (Complex.ofReal (f x)) := by simpa only [Lo, Complex.norm_real]
  refine ⟨h.isUnit_iff.mpr hc.not_negl, ?_⟩
  have ha : A.Lo 0 (u.coeff []) := by
    rw [← h.asc, asc_lo (h.modt [])]
    exact hc
  simpa only [neg_zero] using! JBd.inv p ha

theorem neg (h : K.RealJet x f u) :
    K.RealJet x (fun y => -f y) (-u) := /-impl-/ by
  simp only [RealJet, Complex.ofReal_neg]
  exact HasJet.neg h

theorem add (h : K.RealJet x f u) (k : K.RealJet x g v) :
    K.RealJet x (fun y => f y + g y) (u + v) := /-impl-/ by
  simp only [RealJet, Complex.ofReal_add]
  exact HasJet.add h k

theorem sub (h : K.RealJet x f u) (k : K.RealJet x g v) :
    K.RealJet x (fun y => f y - g y) (u - v) := /-impl-/ by
  simp only [RealJet, Complex.ofReal_sub]
  exact HasJet.sub h k

theorem mul (h : K.RealJet x f u) (k : K.RealJet x g v) :
    K.RealJet x (fun y => f y * g y) (u * v) := /-impl-/ by
  simp only [RealJet, Complex.ofReal_mul]
  exact HasJet.mul h k

theorem inv (h : K.RealJet x f u) (hu : IsUnit u) :
    K.RealJet x (fun y => (f y)⁻¹) (Ring.inverse u) := /-impl-/ by
  simp only [RealJet, Complex.ofReal_inv]
  exact HasJet.inv h hu

theorem rat (q : ℚ) :
    K.RealJet x (fun _ => algebraMap ℚ ℝ q) (algebraMap ℚ K.J4 q) := /-impl-/ by
  have e : Complex.ofReal ((algebraMap ℚ ℝ) q) = (algebraMap ℚ ℂ) q := by simp
  simpa only [RealJet, e] using HasJet.rat (x := x) (K := K) (R := ℂ) q

theorem two : K.RealJet x (fun _ => 2) 2 := /-impl-/ by
  simpa only [map_ofNat] using rat (x := x) (K := K) 2

theorem half (h : K.RealJet x f u) :
    K.RealJet x (fun y => f y / 2) (u * algebraMap ℚ K.J4 (1/2)) := /-impl-/ by
  simp only [div_eq_mul_inv, one_mul]
  exact h.mul (by simpa using rat (x := x) (K := K) (1/2))

theorem negl_iff (h : K.RealJet x f u) : K.Negl (f x) ↔ u.coeff [] = 0 := /-impl-/ by
  rw [← h.asc, asc_eq_zero (h.modt [])]
  change _ ↔ K.Negl (Complex.ofReal (f x))
  simp only [Negl, Bd, Complex.norm_real]

end RealJet

namespace RJ

variable [Fintype ι] {f : ℋ (X 4 → ι → ℝ)} {z : ι → K.J4}

theorem uc (h : K.RJ x f z) : UCAt ⊤ f x := /-impl-/
  .pi fun i => RealJet.uc (h i)

theorem of_sym (h : K.Sym d a f x) : K.RJ x f (K.jetR4 x f) := /-impl-/
  fun i => RealJet.of_sym (h.apply i)

theorem sym_iff (h : K.RJ x f z) :
    K.Sym d a f x ↔ ∀ i, JBd d a (z i) := /-impl-/
  ⟨fun hf i => (RealJet.sym_iff (h i)).mp (hf.apply i),
    fun hb => Gauge.Sym.pi fun i => (RealJet.sym_iff (h i)).mpr (hb i)⟩

theorem zero_iff (h : K.RJ x f z) :
    z = 0 ↔ ∀ w : List (Fin 4), K.Negl (pds w f x) := /-impl-/
  zero_char h.uc fun _ => h.sym_iff

theorem pd (h : K.RJ x f z) (i : Fin 4) :
    K.RJ x (pd i f) (fun j => K.diff4 i (z j)) := /-impl-/
  fun j => hasJet_pd h.uc (Complex.ofRealCLM.comp (.proj j)) (h j) i

end RJ

open ER

/-- Left index for PolyRel transportation of formulas on fields. -/
abbrev World4 := Cur × X 4

@[expose] def fieldAt {F : Type} (f : ℋ (X 4 → F)) (y : World4) := @f y.1 y.2

@[expose] def cjRel (K : Scale) (x : ℋ (X 4)) : PolyRel World4 ℂ K.J4 where
  rel _ f g := K.HasJet x (fun y => f (inferInstance, y)) g
  zero _ := .zero
  rat _ := .rat _
  add h g := h.add g
  mul h g := h.mul g

@[expose] def rjRel (K : Scale) (x : ℋ (X 4)) : PolyRel World4 ℝ K.J4 where
  rel _ f g := K.RealJet x (fun y => f (inferInstance, y)) g
  zero _ := HasJet.zero
  rat _ := .rat _
  add h g := h.add g
  mul h g := h.mul g

theorem RealJet.sum [Fintype ι] {f : ℋ (X 4 → ι → ℝ)} {u : ι → K.J4}
    (h : ∀ i, K.RealJet x (fun y => f y i) (u i)) :
    K.RealJet x (fun y => ∑ i, f y i) (∑ i, u i) := /-impl-/
  (K.rjRel x).sum (d := 0) (F := fun i y => fieldAt f y i) _ h

end Scale

-- begin internal

namespace ER.WC
open scoped PolyRel.Tactic
open Scale Wave

variable {ι : Type} [Fintype ι]
variable {a : ℋ (LinearEq ι)} {v : ℋ (ShortWave.Field ι)}

private theorem acc_cj {A : WC.Entry ι → K.J4} {w : ι → K.J4}
    (ha : K.RJ x (fun y => get (a y)) A) (hv : K.CJ x v w) :
    K.CJ x (fun y => (a y).acc v y) (acc K.diff4 A w) := by
  let p := K.cjRel x
  let c := fieldAt (fun y => complex (a y))
  let u := fieldAt v
  let g := fieldAt (grad4 v)
  let q := fieldAt (hes4 v)
  have hc k : p.rel 0 (fun y => c y k) (A k) := ha k
  have hu i : p.rel 0 (fun y => u y i) (w i) := hv i
  have hg i b : p.rel 0 (fun y => g y i b) (d4 K.diff4 w i b) := hv.pd i b
  have hq i j b : p.rel 0 (fun y => q y i j b) (dd4 K.diff4 w i j b) := (hv.pd j).pd i b
  intro b
  simp only [acc_eq]
  change p.rel 0 (fun y => (high (c y) (q y) + low (c y) (u y) (g y)) b) (acc K.diff4 A w b)
  unfold acc high low
  polyrel

private theorem P_cj {A : WC.Entry ι → K.J4} {w : ι → K.J4}
    (ha : K.RJ x (fun y => get (a y)) A) (hv : K.CJ x v w) :
    K.CJ x (ShortWave.P a v) (P K.diff4 A w) :=
  fun i => ((hv.pd 0).pd 0 i).sub (acc_cj ha hv i)

end ER.WC

-- end internal

namespace ER

open Scale

/-! ## Working directly with complex inputs -/

section
variable {R : Type} [CommRing R] [Algebra ℚ R] {s : Sheet R}

lemma Sheet.Good.den_unit (h : s.Good) (D : Diff (Fin 4) R) :
    IsUnit (s.inp D).den := /-impl-/ by
  change IsUnit (Raw.det s.g * unpack (Raw.adj s.g) 0 0)
  rw [Raw.adj_eq h.inv]
  exact h.det.mul (h.det.mul h.u00)

lemma Sheet.Good.num_eq_F (h : s.Good) (D : Diff (Fin 4) R) (i : IdS) :
    (s.inp D).num i = (s.inp D).den * s.F D i := /-impl-/
  congrFun (Inp.num_eq_F (j := s.inp D) h.inv h.mul) i

lemma Sheet.good_iff_den_unit (D : Diff (Fin 4) R) :
    s.Good ↔ IsUnit (s.inp D).den := /-impl-/ by
  refine ⟨fun h => h.den_unit D, fun h => ?_⟩
  obtain ⟨_, _, e⟩ := Inp.exists_of_den _ h
  exact (good_iff.mp e).1

end

variable {s : Sheet K.J4}

lemma Sheet.jet_den {f : ℋ (X 4 → Inp ℂ)} (hj : K.CJ x f (s.inp K.diff4)) :
    K.HasJet x (fun y => (f y).den) (s.inp K.diff4).den := /-impl-/
  Inp.den.polyrel (K.cjRel x) 0 (fieldAt f) _ hj

lemma Sheet.good_iff_den_nonneglect {f : ℋ (X 4 → Inp ℂ)} (hj : K.CJ x f (s.inp K.diff4)) :
    s.Good ↔ ¬ K.Negl (f x).den := /-impl-/
  (good_iff_den_unit K.diff4).trans (jet_den hj).isUnit_iff

/-- Complex input arrays representing a well-formed sheet jet. -/
theorem Sheet.Good.input_C (good : s.Good)
    {f : ℋ (X 4 → Inp ℂ)} (hj : K.CJ x f (s.inp K.diff4)) :
    K.CJ x (fun y =>
      (f y).C ((Raw.det (f y).g)⁻¹ • Raw.adj (f y).g)) (s.C K.diff4) := /-impl-/ by
  let P := K.cjRel x
  let G := fieldAt (fun y => (f y).g)
  have hd := Raw.det.polyrel P G s.g (fun i => hj (.g i))
  have ha := Raw.adj.polyrel P G s.g (fun i => hj (.g i))
  exact Inp.C.polyrel P 0 (fieldAt f) _ hj
    (fun y => (Raw.det (G y))⁻¹ • Raw.adj (G y)) s.u
    (fun i => HasJet.mul (HasJet.inv hd good.det) (ha i))

theorem Sheet.Good.input_F (good : s.Good)
    {f : ℋ (X 4 → Inp ℂ)} (hj : K.CJ x f (s.inp K.diff4)) :
    K.CJ x (fun y => (f y).den⁻¹ • (f y).num) (s.F K.diff4) := /-impl-/ by
  have hd := good.den_unit K.diff4
  have hi := (jet_den hj).inv hd
  intro i
  have hn := Inp.num.polyrel (K.cjRel x) 0 (fieldAt f) (s.inp K.diff4) hj i
  have h := hi.mul hn
  rwa [good.num_eq_F, ← mul_assoc, Ring.inverse_mul_cancel _ hd, one_mul] at h

theorem wave_CJ {h : ℋ (X 4 → Ten ℂ)} {z : Ten K.J4} (hj : K.CJ x h z) :
    K.CJ x (fun y => Inp.mk (h y) (grad4 h y) (hes4 h y) 0)
      ((Sheet.wave z).inp K.diff4) := /-impl-/ by
  rw [Sheet.wave_inp]
  intro k
  cases k with
  | g i => exact hj i
  | p j i => exact hj.pd j i
  | q j l i => exact (hj.pd l).pd j i
  | data i => exact .zero

/-! ## Real state and operators -/

namespace Frozen.Lift
open scoped Reckon

variable {fr : ℋ Frozen} {g : ℋ TenF}

theorem invTen_adj (q : Ten ℝ) :
    invTen q = (Raw.det q)⁻¹ • Raw.adj q := /-impl-/ by
  apply ext_ten
  intro i j
  rw [invTen_unpack]
  change (Raw.matrix q)⁻¹ i j = _ * unpack (Raw.adj q) i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Raw.unpack_adj]
  rfl

theorem det_jet (jet : K.RJ x (fr.sheet g) s) :
    K.HasJet x (fun y => Complex.ofReal (tensor g y).det) (Raw.det s.g) := /-impl-/
  Raw.det.polyrel (K.rjRel x) (fieldAt g) s.g (fun i => jet (.g i))

-- begin internal

private theorem ten_jet (jet : K.RJ x (fr.sheet g) s) (h : IsUnit (Raw.det s.g)) :
    K.RJ x (fun y => invTen (g y)) s.u := by
  have adj := Raw.adj.polyrel (K.rjRel x) (fieldAt g) s.g (fun i => jet (.g i))
  intro i
  simp only [invTen_adj]
  exact (RealJet.inv (det_jet jet) h).mul (adj i)

private theorem time_jet (jet : K.RJ x (fr.sheet g) s) (h : IsUnit (Raw.det s.g)) :
    K.HasJet x (fun y => Complex.ofReal ((tensor g y).inv 0 0)) (unpack s.u 0 0) := by
  simp only [tensor, ← invTen_unpack]
  exact ten_jet jet h _

-- end internal

/-- Turn mild pointwise nondegeneracy into a good lift. -/
theorem of_sheet (jet : K.RJ x (fr.sheet g) s)
    (det : ¬ K.Negl (tensor g x).det)
    (time : ¬ K.Negl ((tensor g x).inv 0 0)) :
    Lift K x fr g s := /-impl-/ by
  have hd : IsUnit (Raw.det s.g) := by
    rw [(det_jet jet).isUnit_iff]
    simpa only [Negl, Bd, Complex.norm_real] using det
  refine ⟨jet, hd, ?_⟩
  rw [(time_jet jet hd).isUnit_iff]
  simpa only [Negl, Bd, Complex.norm_real] using time

theorem input_RJ (jet : K.RJ x (fr.sheet g) s) :
    K.RJ x (fr.input g) (s.inp K.diff4) := /-impl-/ by
  have hg : K.RJ x g s.g := fun i => jet (.g i)
  have ha : K.RJ x fr.a s.a := fun i => jet (.a i)
  intro k
  cases k with
  | g i => exact hg i
  | p j i => exact hg.pd j i
  | q j l i => exact (hg.pd l).pd j i
  | data i =>
    cases i with
    | a i => exact ha i
    | da j i => exact ha.pd j i
    | lam => exact jet .lam
    | f i => exact jet (.f i)

variable (l : Lift K x fr g s)
include l

theorem invTen : K.RJ x (fun y => invTen (g y)) s.u := /-impl-/
  ten_jet l.jet l.good.det

theorem r_jet :
    K.HasJet x (fun y => Complex.ofReal (normalizer (g y))) s.r := /-impl-/
  RealJet.inv (l.invTen _) l.good.u00

-- begin internal
-- Feed standard triples of field / jet / relation inputs to the polyrel rules.

local notation "state%(" p ")" =>
  (p (fieldAt (fr.input g)) _ (input_RJ l.jet)
     (fieldAt (fun y => ER.invTen (g y))) _ l.invTen)

local notation "norm%(" p ")" =>
  (state%(p) (fieldAt (fun y => normalizer (g y))) _ l.r_jet)

-- end internal

theorem F : K.RJ x (fr.F g) (s.F K.diff4) := /-impl-/
  norm%(Inp.F.polyrel (K.rjRel x) 0 0)

theorem varF {fr' : ℋ Frozen} {h : ℋ TenF} {t : Sheet K.J4}
    (jet : K.RJ x (fr'.sheet h) t) :
    K.RJ x (fr.varF g fr' h) (s.linF K.diff4 t) := /-impl-/
  norm%(Inp.linF.polyrel (K.rjRel x) 0 0)
    (fieldAt (fr'.input h)) _ (input_RJ jet)

-- begin internal

omit l in
private theorem wave_jet {h : ℋ TenF} {z : Ten K.J4} (jet : K.RJ x h z) :
    K.RJ x ((0 : Frozen).sheet h) (Sheet.wave z) := by
  rintro (i | _ | _ | _)
  · exact jet i
  all_goals exact .zero

private theorem eCoeff :
    K.RJ x (fun y => WC.get (fr.eWave g y)) (WC.eA K.diff4 s) := by
  simp only [Frozen.eWave, WC.get_e]
  exact norm%(WC.e.polyrel (K.rjRel x) 0)

private theorem xCoeff :
    K.RJ x (fun y => WC.get (fr.xWave g y)) (WC.xA K.diff4 s) := by
  simp only [Frozen.xWave, WC.get_x]
  exact norm%(WC.xo.polyrel (K.rjRel x) 0)

private theorem cCoeff :
    K.RJ x (fun y => WC.get (fr.cWave g y)) (WC.cA K.diff4 s) := by
  simp only [Frozen.cWave, WC.get_c]
  exact norm%(WC.c.polyrel (K.rjRel x) 0)

-- end internal

theorem linF {h : ℋ TenF} {z : Ten K.J4} (jet : K.RJ x h z) :
    K.RJ x (fr.linF g h) (s.linF K.diff4 (Sheet.wave z)) := /-impl-/
  l.varF (wave_jet jet)

/-- On metric perturbations the wave operator passes to the linearized reduced operator. -/
theorem linFℂ {h : ℋ (X 4 → Ten ℂ)} {z : Ten K.J4} (jet : K.CJ x h z) :
    K.CJ x (ShortWave.P (fr.eWave g) h) (s.linF K.diff4 (Sheet.wave z)) := /-impl-/ by
  rw [← WC.P_e l.good]
  exact WC.P_cj l.eCoeff jet

theorem C : K.RJ x (fr.C g) (s.C K.diff4) := /-impl-/
  state%(Inp.C.polyrel (K.rjRel x) 0)

theorem varC {fr' : ℋ Frozen} {h : ℋ TenF} {t : Sheet K.J4}
    (jet : K.RJ x (fr'.sheet h) t) :
    K.RJ x (fr.varC g fr' h) (s.linC K.diff4 t) := /-impl-/
  state%(Inp.linC.polyrel (K.rjRel x) 0 0)
    (fieldAt (fr'.input h)) _ (input_RJ jet)

theorem linC {h : ℋ TenF} {z : Ten K.J4} (jet : K.RJ x h z) :
    K.RJ x (fr.linC g h) (s.linC K.diff4 (Sheet.wave z)) := /-impl-/
  l.varC (wave_jet jet)

theorem linCℂ {h : ℋ (X 4 → Ten ℂ)} {z : Ten K.J4} (jet : K.CJ x h z) :
    K.CJ x (fr.linCℂ g h) (s.linC K.diff4 (Sheet.wave z)) := /-impl-/
  Inp.linC.polyrel (K.cjRel x) 0 0
    (fieldAt (fun y i => Complex.ofReal (fr.input g y i))) _ (input_RJ l.jet)
    (fieldAt (fun y i => Complex.ofReal (ER.invTen (g y) i))) _ l.invTen
    (fieldAt (fun y => Inp.mk (h y) (grad4 h y) (hes4 h y) 0)) _ (wave_CJ jet)

theorem xF {v : ℋ VecF} {z : Four K.J4} (jet : K.RJ x v z) :
    K.RJ x (fr.xF g v) (s.xAux K.diff4 z) := /-impl-/
  norm%(Inp.xF.polyrel (K.rjRel x) 0 0)
    (fieldAt v) _ jet
    (fieldAt (grad4 v)) (d4 K.diff4 z) jet.pd
    (fieldAt (hes4 v)) _ (fun i j => (jet.pd j).pd i)

theorem xFℂ {v : ℋ (X 4 → Four ℂ)} {z : Four K.J4} (jet : K.CJ x v z) :
    K.CJ x (ShortWave.P (fr.xWave g) v) (s.xAux K.diff4 z) := /-impl-/ by
  rw [← WC.P_x l.good]
  exact WC.P_cj l.xCoeff jet

theorem cF {v : ℋ VecF} {z : Four K.J4} (jet : K.RJ x v z) :
    K.RJ x (fr.cF g v) (s.cAux K.diff4 z) := /-impl-/
  norm%(Inp.cF.polyrel (K.rjRel x) 0 0)
    (fieldAt v) _ jet
    (fieldAt (grad4 v)) (d4 K.diff4 z) jet.pd
    (fieldAt (hes4 v)) _ (fun i j => (jet.pd j).pd i)

theorem cFℂ {v : ℋ (X 4 → Four ℂ)} {z : Four K.J4} (jet : K.CJ x v z) :
    K.CJ x (ShortWave.P (fr.cWave g) v) (s.cAux K.diff4 z) := /-impl-/ by
  rw [← WC.P_c l.good]
  exact WC.P_cj l.cCoeff jet

theorem J {v : ℋ VecF} {z : Four K.J4} (jet : K.RJ x v z) :
    K.RJ x (fr.J g v) (s.J K.diff4 z) := /-impl-/ by
  have hg : K.RJ x g s.g := fun i => l.jet (.g i)
  exact Raw.J.polyrel (K.rjRel x) 0 0 0
    (fieldAt g) _ hg
    (fieldAt (grad4 g)) (d4 K.diff4 s.g) hg.pd
    (fieldAt (fun y i => fr.a y (.z i))) s.z (fun i => l.jet (.a (.z i)))
    (fieldAt v) _ jet (fieldAt (grad4 v)) (d4 K.diff4 z) jet.pd

theorem Jℂ {v : ℋ (X 4 → Four ℂ)} {z : Four K.J4} (jet : K.CJ x v z) :
    K.CJ x (fr.Jℂ g v) (s.J K.diff4 z) := /-impl-/ by
  have hg : K.RJ x g s.g := fun i => l.jet (.g i)
  exact Raw.J.polyrel (K.cjRel x) 0 0 0
    (fieldAt (fun y i => Complex.ofReal (g y i))) _ hg
    (fieldAt (fun y i j => Complex.ofReal (pd i g y j))) (d4 K.diff4 s.g) hg.pd
    (fieldAt (fun y i => Complex.ofReal (fr.a y (.z i)))) s.z (fun i => l.jet (.a (.z i)))
    (fieldAt v) _ jet (fieldAt (grad4 v)) (d4 K.diff4 z) jet.pd

theorem funded {d : ℝ} (b : Sheet.Budget (K.jetWorth d) d 0 s)
    (det : K.Lo 0 (tensor g x).det)
    (time : K.Lo 0 ((tensor g x).inv 0 0)) :
    Sheet.Funded (K.jetWorth d) d s := /-impl-/ by
  have hd := (RealJet.unit_inv (d := d) (det_jet l.jet) (by reckon only [b.metric]) det).2
  have hu : (K.jetWorth d).vec 0 s.u := by
    unfold Sheet.u
    reckon only [b.metric, hd]
  have hr := (RealJet.unit_inv (time_jet l.jet l.good.det) (hu _) time).2
  rcases b with ⟨metric, aux, lam, f⟩
  rw [zero_add] at aux lam f
  exact ⟨l.good, metric, aux, lam, f, hu, hr⟩

end Frozen.Lift
end ER

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
