module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

-- internal

/-!
# Symbol API in a ring (V A2, E1; Stock)

We give
* algebra of the null symbol splitting, TT crossing forms;
* the transport identities in pointwise form along rays (formal
  derivatives with dual numbers), which require no background equations;
* plane quadratic identity.

See `SymbolAPI` for the existence of the splitting data in the real
Lorentzian case.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw

set_option autoImplicit false

open scoped PolyRel.Tactic Tensor

variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable {g u : Ten R}
variable {ξ η : Four R}

/-! ## Einstein symbol, gauge and crossing -/

lemma deWitt_linear (u h : Ten R) : IsLinearMap R (deWitt u h) := /-impl-/ by
  polylinear

lemma symC_linear (u : Ten R) (ξ : Four R) : IsLinearMap R (symC u ξ) := /-impl-/ by
  polylinear

lemma symJ_linear (g : Ten R) (ξ : Four R) : IsLinearMap R (symJ g ξ) := /-impl-/ by
  polylinear

lemma liftC_right_of_bil (hu : IsInv g u) (h : bil u ξ η = 1) (c : Four R) :
    symC u ξ (liftC g u ξ η c) = c := /-impl-/ by
  ein_tensor [liftC, rev, tr, symC, symMul, mv, bil] with [hu, h]

lemma readX_left_of_bil (hu : IsInv g u) (h : bil u ξ η = 1) (v : Four R) :
    readX u ξ η (symJ g ξ v) = v := /-impl-/ by
  ein_tensor [readX, symJ, symMul, mv, bil] with [hu, h]

lemma liftC_linear (g u : Ten R) (ξ η : Four R) : IsLinearMap R (liftC g u ξ η) := /-impl-/ by
  polylinear

lemma readX_linear (u : Ten R) (ξ η : Four R) : IsLinearMap R (readX u ξ η) := /-impl-/ by
  polylinear

section
variable (hu : IsInv g u)
include hu

lemma pair_rev (h k : Ten R) : pair u h (rev g u k) = deWitt u h k := /-impl-/ by
  ein_tensor [rev, pair, deWitt, tr, raiseBoth_pair] with [hu]

lemma deWitt_symJ (ξ v : Four R) (h : Ten R) :
    deWitt u h (symJ g ξ v) = 2 * (symC u ξ h ⬝ᵥ v) := /-impl-/ by
  rw [symJ, (deWitt_linear u h).map_smul, deWitt_symMul, ← dot_mv, hu.symm.mv_mv, smul_eq_mul]

lemma pair_symEin (ξ : Four R) (h k : Ten R) :
    pair u h (symEin g u ξ k) =
    half * quad u ξ * deWitt u h k - bil u (symC u ξ h) (symC u ξ k) := /-impl-/ by
  rw [symEin, pair_rev hu, (deWitt_linear u h).map_sub, (deWitt_linear u h).map_smul,
    deWitt_symMul, smul_eq_mul]

set_option linter.unusedSectionVars false in -- hu for uniformity (can omit)
lemma symC_symJ (ξ v : Four R) :
    symC u ξ (symJ g ξ v) = quad u ξ • mv g v := /-impl-/ by
  ein_tensor [symC, mv, symJ, symMul, quad, bil, tr]

lemma symEin_symJ (ξ v : Four R) :
    symEin g u ξ (symJ g ξ v) = 0 := /-impl-/ by
  rw [symEin, symC_symJ hu]
  ein_tensor [symJ, symMul, rev, tr]

lemma symEin_rev (ξ : Four R) (h : Ten R) :
    quad u ξ • h =
      symJ g ξ (mv u (symC u ξ h)) + (2 : R) • rev g u (symEin g u ξ h) := /-impl-/ by
  rw [symEin, hu.rev_rev, symJ, hu.mv_mv]
  ein_tensor

lemma symEin_eq_zero (hn : PairNull u ξ η) (h : Ten R) :
    symEin g u ξ h = 0 ↔ symC u ξ h = 0 := /-impl-/ by
  constructor
  · intro he
    have eqn := symEin_rev hu ξ h
    rw [he, hn.left, zero_smul, (rev_linear g u).map_zero, smul_zero, add_zero] at eqn
    have e := readX_left_of_bil hu hn.paired (mv u (symC u ξ h))
    rw [← eqn, (readX_linear ..).map_zero] at e
    rw [← hu.mv_mv (symC u ξ h), ← e]
    ein_tensor [mv]
  · intro he
    rw [symEin, he, hn.left]
    ein_tensor [rev, tr, symMul]

omit hu in
lemma symC_withVar_freq (h : Ten R) (ξ ζ : Four R) :
    symC (withVar u 0) (withVar ξ ζ) (withVar h 0) =
    withVar (symC u ξ h) (symC u ζ h) := /-impl-/ by
  funext i
  apply TrivSqZeroExt.ext <;> ein_dual [symC, mv, tr]

omit hu in
lemma rev_snd (h : Ten (DualNumber R)) :
    getVar (rev (withVar g 0) (withVar u 0) h) = rev g u (getVar h) := /-impl-/ by
  ein_dual [rev, tr]

/-- Derivative of symbol in frequency, paired on kernel polarizations. -/
lemma crossing {h k : Ten R} (hh : symC u ξ h = 0) (hk : symC u ξ k = 0) (ζ : Four R) :
    pair u h (getVar (symEin (withVar g 0) (withVar u 0) (withVar ξ ζ) (withVar k 0))) =
    bil u ξ ζ * deWitt u h k := /-impl-/ by
  rw [symEin, rev_snd, pair_rev hu, symC_withVar_freq, hk, show getVar _ =
    bil u ξ ζ • k - symMul ξ (symC u ζ k) by ein_dual [symMul, quad, bil]]
  rw [(deWitt_linear u h).map_sub, (deWitt_linear u h).map_smul, deWitt_symMul, hh]
  ein_tensor [bil]

end

/-! ## Null splitting -/

lemma partner_pair {ζ : Four R} (hn : quad u ξ = 0) (hζ : bil u ξ ζ = 1) :
    PairNull u ξ (partner u ξ ζ) := /-impl-/ by
  refine ⟨hn, ?_, ?_⟩ <;> ein_tensor [partner, quad, bil] with [hn, hζ]

section
variable (hu : IsInv g u) (hn : PairNull u ξ η)
include hu hn

lemma liftC_right (c : Four R) :
    symC u ξ (liftC g u ξ η c) = c := /-impl-/
  liftC_right_of_bil hu hn.paired c

lemma readX_left (v : Four R) :
    readX u ξ η (symJ g ξ v) = v := /-impl-/
  readX_left_of_bil hu hn.paired v

lemma readX_liftC (c : Four R) :
    readX u ξ η (liftC g u ξ η c) = 0 := /-impl-/ by
  ein_tensor [readX, liftC, rev, tr, symMul, mv, quad, bil] with [hu, hn.right]

lemma symC_projTT (h : Ten R) :
    symC u ξ (projTT g u ξ η h) = 0 := /-impl-/ by
  have hl := symC_linear u ξ
  rw [projTT, hl.map_sub, hl.map_sub, liftC_right hu hn, symC_symJ hu, hn.left,
    zero_smul, sub_self, sub_self]

lemma readX_projTT (h : Ten R) :
    readX u ξ η (projTT g u ξ η h) = 0 := /-impl-/ by
  have hl := readX_linear u ξ η
  rw [projTT, hl.map_sub, hl.map_sub, readX_liftC hu hn, readX_left hu hn,
    sub_zero, sub_self]

lemma ker_readX {h : Ten R} (hr : readX u ξ η h = 0) :
    mv h (mv u η) = 0 := /-impl-/ by
  calc
    _ = mv g (readX u ξ η h) + (η ⬝ᵥ readX u ξ η h) • ξ := by
      ein_tensor [readX, mv, bil, dotProduct] with [hu, hn.paired]
    _ = _ := by rw [hr]; ein_tensor [mv, dotProduct]

omit hu in
lemma kerC_trace {h : Ten R} (hh : symC u ξ h = 0) :
    tr u h = 2 * bil h (mv u ξ) (mv u η) := /-impl-/ by
  ein_tensor [symC, mv, bil] with [hh, hn.paired]

lemma tr_projTT (h : Ten R) :
    tr u (projTT g u ξ η h) = 0 := /-impl-/ by
  rw [kerC_trace hn (symC_projTT hu hn h), ← dot_mv,
    ker_readX hu hn (readX_projTT hu hn h), dotProduct_zero, mul_zero]

lemma projTT_symJ (v : Four R) : projTT g u ξ η (symJ g ξ v) = 0 := /-impl-/ by
  rw [projTT, readX_left hu hn, symC_symJ hu, hn.left, zero_smul,
    (liftC_linear ..).map_zero, sub_zero, sub_self]

lemma projTT_liftC (c : Four R) : projTT g u ξ η (liftC g u ξ η c) = 0 := /-impl-/ by
  rw [projTT, liftC_right hu hn, readX_liftC hu hn,
    (symJ_linear ..).map_zero, sub_self, sub_self]

lemma projTT_idem (h : Ten R) :
    projTT g u ξ η (projTT g u ξ η h) = projTT g u ξ η h := /-impl-/ by
  rw [projTT, symC_projTT hu hn, readX_projTT hu hn,
    (liftC_linear ..).map_zero, (symJ_linear ..).map_zero, sub_zero, sub_zero]

omit hn in
lemma deWitt_liftC (h : Ten R) (c : Four R) :
    deWitt u h (liftC g u ξ η c) = 2 * (readX u ξ η h ⬝ᵥ c) := /-impl-/ by
  rw [liftC, ← pair_rev hu, hu.rev_rev]
  ein_tensor [pair, tr, raiseBoth_pair, symMul, readX, bil, mv, dotProduct]

set_option linter.unusedSectionVars false in -- hn for uniformity
lemma deWitt_projTT (h k : Ten R) :
    deWitt u (projTT g u ξ η h) k = deWitt u h (projTT g u ξ η k) := /-impl-/ by
  rw [deWitt_comm]
  unfold projTT
  simp only [(deWitt_linear u h).map_sub, (deWitt_linear u k).map_sub,
    deWitt_liftC hu, deWitt_symJ hu]
  rw [deWitt_comm]
  ein_tensor [dotProduct]

end

/-! ## Screen -/

variable {e : Basis2 R}

lemma readTT_linear (e : Basis2 R) : IsLinearMap R (readTT e) := /-impl-/ by
  polylinear

lemma liftTT_linear (g : Ten R) (e : Basis2 R) : IsLinearMap R (liftTT g e) := /-impl-/ by
  polylinear

omit [Algebra ℚ R] in
lemma Screen.unit (he : Screen g ξ e) (i : Fin 2) :
    bil g (e i) (e i) = 1 := /-impl-/ by
  rw [he.ortho, ite_eq_left rfl]

omit [Algebra ℚ R] in
lemma Screen.cross (he : Screen g ξ e) : bil g (e 0) (e 1) = 0 := /-impl-/
  he.ortho 0 1

lemma readTT_symJ (he : Screen g ξ e) (v : Four R) :
    readTT e (symJ g ξ v) = 0 := /-impl-/ by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    ein_tensor [readTT, Matrix.cons_val_zero, Matrix.cons_val_one, symJ, symMul, bil, dotProduct]
      with [he.ker 0, he.ker 1]

lemma readTT_lift (he : Screen g ξ e) (v : Two R) :
    readTT e (liftTT g e v) = v := /-impl-/ by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    ein_tensor [readTT, Matrix.cons_val_zero, Matrix.cons_val_one, liftTT, symMul, bil, mv]
      with [he.unit 0, he.unit 1, he.cross]

section
variable (hu : IsInv g u)
include hu

lemma deWitt_lift (he : Screen g ξ e) (h : Ten R) (v : Two R) :
    deWitt u h (liftTT g e v) = 2 * (readTT e h ⬝ᵥ v) := /-impl-/ by
  rw [dotProduct, Fin.sum_univ_two]
  ein_tensor [deWitt, pair, tr, raiseBoth_pair, readTT, Matrix.cons_val_zero, Matrix.cons_val_one,
    liftTT, symMul, bil, mv] with [hu, he.unit 0, he.unit 1, he.cross]

lemma tr_lift (he : Screen g ξ e) (v : Two R) :
    tr u (liftTT g e v) = 0 := /-impl-/ by
  ein_tensor [tr, liftTT, symMul, bil, mv] with [hu, he.unit 0, he.unit 1, he.cross]

lemma symC_lift (he : Screen g ξ e) (v : Two R) :
    symC u ξ (liftTT g e v) = 0 := /-impl-/ by
  rw [symC, tr_lift hu he]
  ein_tensor [liftTT, symMul, mv, dotProduct] with [hu, he.ker 0, he.ker 1]

lemma readX_lift (ξ : Four R) (he : Screen g η e) (v : Two R) :
    readX u ξ η (liftTT g e v) = 0 := /-impl-/ by
  ein_tensor [readX, liftTT, symMul, bil, mv, dotProduct] with [hu, he.ker 0, he.ker 1]

variable (hn : PairNull u ξ η) (he : Screen g ξ e)
include hn he

lemma adapt_left : Screen g ξ (adapt u ξ η e) := /-impl-/ by
  constructor
  · intro i; ein_tensor [adapt, dotProduct, mv, quad, bil] with [he.ker i, hn.left]
  · intro i j; rw [← he.ortho]
    ein_tensor [adapt, dotProduct, mv, quad, bil] with [hu, he.ker i, he.ker j, hn.left]

lemma adapt_right : Screen g η (adapt u ξ η e) := /-impl-/ by
  refine ⟨fun i => ?_, (adapt_left hu hn he).ortho⟩
  ein_tensor [adapt, dotProduct, mv, bil] with [hn.paired]

/-- Resolution of the inverse metric in a null frame. We use that a left
inverse of a square matrix is also a right inverse. -/
lemma decomposition (he' : Screen g η e) :
    u = (2 : R) • symMul (mv u ξ) (mv u η) +
      symMul (e 0) (e 0) + symMul (e 1) (e 1) := /-impl-/ by
  let rows := ![ξ, η, mv g (e 0), mv g (e 1)]
  let cols := ![mv u η, mv u ξ, e 0, e 1]
  let A := Matrix.of rows
  let B := Matrix.transpose (Matrix.of cols)
  have hAB : A * B = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change rows i ⬝ᵥ cols j = _
    have dot (v w : Four R) : mv g v ⬝ᵥ mv u w = w ⬝ᵥ v := by
      ein_tensor [mv, dotProduct] with [hu]
    have dot' (v w : Four R) : mv g v ⬝ᵥ w = bil g v w := by
      rw [dotProduct_comm, dot_mv, bil_comm]
    have p := hn.paired
    have q : bil u η ξ = 1 := by rw [bil_comm]; exact p
    have x : bil u ξ ξ = 0 := hn.left
    have y : bil u η η = 0 := hn.right
    fin_cases i <;> fin_cases j <;>
      simp [rows, cols, dot, dot', dot_mv, p, q, x, y, he.ker, he'.ker, he.ortho]
  have h (i j : Fin 4) := congrArg (fun m => m i j) (mul_eq_one_comm.mp hAB)
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four] at h
  have hx (i j : Fin 4) :
      unpack u i j = ∑ k, (mv u η i * ξ k + mv u ξ i * η k +
        e 0 i * mv g (e 0) k + e 1 i * mv g (e 1) k) * unpack u k j := by
    change unpack u i j = ∑ k, (B i 0 * A 0 k + B i 1 * A 1 k +
      B i 2 * A 2 k + B i 3 * A 3 k) * unpack u k j
    simp [h]
  apply ext_ten
  intro i j
  rw [hx]
  ein_tensor [symMul, mv] with [hu]

lemma adapted_trace (he' : Screen g η e) {h : Ten R} (hh : symC u ξ h = 0) :
    bil h (e 0) (e 0) + bil h (e 1) (e 1) = 0 := /-impl-/ by
  have ht := kerC_trace hn hh
  conv at ht => lhs; rw [decomposition hu hn he he']
  ein_tensor [tr, symMul, bil] with [ht]

omit hu hn he in
lemma readTT_liftC (he' : Screen g η e) (c : Four R) :
    readTT e (liftC g u ξ η c) = 0 := /-impl-/ by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    ein_tensor [readTT, Matrix.cons_val_zero, Matrix.cons_val_one,
      liftC, rev, symMul, bil, dotProduct]
      with [he'.unit 0, he'.unit 1, he'.cross, he'.ker 0, he'.ker 1]

omit hn hu in
lemma readTT_proj (he' : Screen g η e) (h : Ten R) :
    readTT e (projTT g u ξ η h) = readTT e h := /-impl-/ by
  rw [projTT, (readTT_linear e).map_sub, (readTT_linear e).map_sub, readTT_liftC he',
    readTT_symJ he, sub_zero, sub_zero]

/-- Screen core of the projection. It has both null legs in its kernel,
and is tracefree, so can be reconstructed from its screen readout. -/
lemma lift_read (he' : Screen g η e) (h : Ten R) :
    liftTT g e (readTT e h) = projTT g u ξ η h := /-impl-/ by
  rw [← readTT_proj (u := u) he he']
  let P := projTT g u ξ η h
  have hh : symC u ξ P = 0 := symC_projTT hu hn h
  have hp : mv P (mv u ξ) = 0 := by
    rwa [symC, show tr u P = 0 from tr_projTT hu hn h, mul_zero, zero_smul,
      sub_zero] at hh
  have hq : mv P (mv u η) = 0 := ker_readX hu hn (readX_projTT hu hn h)
  calc
    liftTT g e (readTT e P) = raiseBoth g (raiseBoth u P) := by
      rw [decomposition hu hn he he']
      ein_tensor [liftTT, readTT, Matrix.cons_val_zero, Matrix.cons_val_one,
        symMul, raiseBoth_pair, mv, bil] with [hp, hq, adapted_trace hu hn he he' hh]
    _ = P := by ein_tensor [raiseBoth_pair] with [hu]

omit hu in
lemma bil_adapt {h : Ten R} (hh : symC u ξ h = 0) (i j : Fin 2) :
    bil h (adapt u ξ η e i) (adapt u ξ η e j) = bil h (e i) (e j) := /-impl-/ by
  ein_tensor [adapt, symC, mv, quad, bil, dotProduct] with [hh, he.ker i, he.ker j, hn.left]

set_option linter.unusedSectionVars false in -- hu for uniformity
lemma read_adapt {h : Ten R} (hh : symC u ξ h = 0) :
    readTT (adapt u ξ η e) h = readTT e h := /-impl-/ by
  simp only [readTT, bil_adapt hn he hh]

lemma screen_trace {h : Ten R} (hh : symC u ξ h = 0) :
    bil h (e 0) (e 0) + bil h (e 1) (e 1) = 0 := /-impl-/ by
  have ht := adapted_trace hu hn (adapt_left hu hn he) (adapt_right hu hn he) hh
  simpa only [bil_adapt hn he hh] using ht

lemma gauge_sub {h : Ten R} (hh : symC u ξ h = 0) :
    liftTT g (adapt u ξ η e) (readTT e h) = h - symJ g ξ (readX u ξ η h) := /-impl-/ by
  rw [← read_adapt hu hn he hh,
    lift_read hu hn (adapt_left hu hn he) (adapt_right hu hn he),
    projTT, hh, (liftC_linear ..).map_zero, sub_zero]

lemma deWitt_screen {h k : Ten R} (hh : symC u ξ h = 0) (hk : symC u ξ k = 0) :
    deWitt u h k = 2 * (readTT e h ⬝ᵥ readTT e k) := /-impl-/ by
  have hx := deWitt_lift hu (adapt_left hu hn he) h (readTT e k)
  rw [read_adapt hu hn he hh, gauge_sub hu hn he hk,
    (deWitt_linear u h).map_sub, deWitt_symJ hu, hh, zero_dotProduct, mul_zero, sub_zero] at hx
  exact hx

lemma gauge_of_read_zero {h : Ten R} (hh : symC u ξ h = 0) (hr : readTT e h = 0) :
    h = symJ g ξ (readX u ξ η h) := /-impl-/ by
  rw [← sub_eq_zero, ← gauge_sub hu hn he hh, hr, (liftTT_linear ..).map_zero]

end

/-! ## Transport

All derivatives here along velocity l. Identities for action-normalized
transport; extra scalar growth or time changes are immediate.
-/

/-! Use a connection matrix along the ray, from the *physical*
connection. Then eDrift is parallel transport modulo a gauge term
and a term factoring through the constraint symbol. These two
corrections also control the drifts for X and C respectively. -/

namespace Parallel

abbrev End4 (R : Type*) := Four (Four R)

def along (G : Four (Ten R)) (l : Four R) : End4 R :=
  fun k => mv (G k) l

def act (P : End4 R) (v : Four R) : Four R :=
  fun i => P i ⬝ᵥ v

def dual (P : End4 R) (c : Four R) : Four R :=
  fun i => ∑ k, P k i * c k

/-- Rate for parallel transport of a two-tensor in rescaled components:
`P` connection matrix, `r` log-scale rate. -/
def both (P : End4 R) (r : R) (h : Ten R) : Ten R :=
  (2 : R) • pack (fun i j => ∑ k, P k i * unpack h k j) - (2*r) • h

def errorC (g u : Ten R) (G : Four (Ten R)) (a : Aux R) (c : Four R) : Ten R :=
  (∑ k, c k • (conn a k - G k)) + rev g u (symMul (mv g (T a)) c)

def pchrist (g u : Ten R) (p : Four (Ten R)) (a : Aux R) : Four (Ten R) :=
  gamma u (physD g p (z a))

end Parallel

open Parallel

lemma xDrift_eq (u : Ten R) (a : Aux R) (w ξ v : Four R) :
    xDrift u a w ξ v =
    -act (along (conn a) (mv u ξ)) v -
      (half * bil u (w - b a) ξ) • v -
      (half * ((w - b a) ⬝ᵥ v)) • mv u ξ := /-impl-/ by
  ein_tensor [xDrift, xFirst, trConn, mv, act, along, bil, dotProduct]

lemma cDrift_eq (g u : Ten R) (a : Aux R) (w ξ c : Four R) :
    cDrift g u a w ξ c =
    dual (along (conn a) (mv u ξ)) c +
      (half * ((T a + mv u (w - b a)) ⬝ᵥ c)) • ξ +
      (half * (ξ ⬝ᵥ T a)) • c +
      (half * bil u ξ c) • mv g (T a) := /-impl-/ by
  ein_tensor [cDrift, cFirst, trConn, gSourceUpper, lorenz, connAct,
    tr, mv, dual, along, dotProduct, bil]

lemma Parallel.errorC_zero (g u : Ten R) (G : Four (Ten R)) (a : Aux R) :
    errorC g u G a 0 = 0 := /-impl-/ by
  ein_tensor [errorC, rev, symMul, tr]

lemma correction_smul (g u : Ten R) (a : Aux R) (G : Four (Ten R))
    (r : R) (h : Ten R) :
    correction g u a G (r • h) = r • correction g u a G h := /-impl-/ by
  exact (show IsLinearMap R (correction g u a G) by polylinear).map_smul _ _

section
variable (hu : IsInv g u) (p : Four (Ten R)) (a : Aux R)

lemma quad_freqDrift :
    (quad (withU u (gDrift u p ξ)) (withVar ξ (freqDrift u p ξ))).snd = 0 := /-impl-/ by
  ein_dual [quad, bil, withU, gDrift, freqDrift, raiseBoth_pair, mv]

include hu

lemma trConn_pchrist :
    trConn u a (C g u p a) = fun k => tr u (pchrist g u p a k) := /-impl-/
  funext (trConn_C hu p a)

lemma gDrift_eq :
    gDrift u p ξ =
    both (along (pchrist g u p a) (mv u ξ)) (bil u (z a) ξ) g := /-impl-/ by
  ein_tensor [gDrift, both, along, mv, pchrist, gamma_pair, physD, bil] with [hu]

lemma freqDrift_eq (hn : quad u ξ = 0) :
    freqDrift u p ξ = dual (along (pchrist g u p a) (mv u ξ)) ξ := /-impl-/ by
  ein_tensor [freqDrift, dual, along, mv, pchrist, gamma_pair, physD, quad, bil] with [hu, hn]

omit hu in
lemma lorenz_symbol (u : Ten R) (ξ : Four R) (h : Ten R) :
    lorenz u (fun i => ξ i • h) = symC u ξ h := /-impl-/ by
  ein_tensor [lorenz, symC, tr, mv]

lemma eDrift_eq (h : Ten R) :
    eDrift g u p a ξ h =
    both (along (pchrist g u p a) (mv u ξ)) (bil u (z a) ξ) h +
      errorC g u (pchrist g u p a) a (symC u ξ h) -
      symMul ξ (correction g u a (pchrist g u p a) h) := /-impl-/ by
  rw [eDrift, trConn_pchrist hu, eFirst, lorenz_symbol]
  ein_tensor [both, along, mv, bil, boxFirst, errorC, symMul, dotProduct,
    pchrist, correction_smul]

lemma cDrift_parallel (c : Four R) :
    cDrift g u a (C g u p a) ξ c =
    dual (along (pchrist g u p a) (mv u ξ)) c +
      symC u ξ (errorC g u (pchrist g u p a) a c) := /-impl-/ by
  rw [cDrift_eq]
  ein_tensor [symC, errorC, rev, tr, symMul, mv, dual, along, dotProduct, bil,
    trConn, gSourceUpper]
    with [hu, trConn_pchrist hu p a]

lemma xDrift_parallel (v : Four R) :
    xDrift u a (C g u p a) ξ v =
    -act (along (pchrist g u p a) (mv u ξ)) v -
      (half : R) • mv u (correction g u a (pchrist g u p a) (symJ g ξ v)) := /-impl-/ by
  rw [xDrift_eq]
  ein_tensor [act, along, mv, correction, tr, symJ, symMul, raiseBoth_pair, bil,
    dotProduct, trConn]
    with [hu, trConn_pchrist hu p a]

/-- Taking the constraint symbol of an E polarization intertwines
E and C transport. -/
lemma intertwine_C (hn : quad u ξ = 0) (h : Ten R) :
    getVar (symC (withU u (gDrift u p ξ)) (withVar ξ (freqDrift u p ξ))
      (withVar h (eDrift g u p a ξ h))) =
    cDrift g u a (C g u p a) ξ (symC u ξ h) := /-impl-/ by
  rw [gDrift_eq hu p a, freqDrift_eq hu p a hn, eDrift_eq hu, cDrift_parallel hu]
  generalize errorC g _ _ _ _ = E, along (pchrist g u p a) (mv u ξ) = P, bil u (z a) ξ = r
  ein_dual [withU, symC, mv, tr, both, dual, symMul, raiseBoth_pair, quad, bil]
    with [hu, hn]

/-- The infinitesimal gauge symbol intertwines X and E transport. -/
lemma intertwine_J (hn : quad u ξ = 0) (v : Four R) :
    getVar (symJ (withVar g (gDrift u p ξ)) (withVar ξ (freqDrift u p ξ))
      (withVar v (xDrift u a (C g u p a) ξ v))) =
    eDrift g u p a ξ (symJ g ξ v) := /-impl-/ by
  rw [gDrift_eq hu p a, freqDrift_eq hu p a hn, eDrift_eq hu, xDrift_parallel hu,
    symC_symJ hu, hn, zero_smul, errorC_zero, add_zero]
  generalize correction g _ _ _ _ = E, along (pchrist g u p a) (mv u ξ) = P
  ein_dual [symJ, symMul, mv, both, act, dual] with [hu]

lemma deWitt_conserved {h k : Ten R}
    (hh : symC u ξ h = 0) (hk : symC u ξ k = 0) :
    (deWitt (withU u (gDrift u p ξ))
      (withVar h (eDrift g u p a ξ h))
      (withVar k (eDrift g u p a ξ k))).snd = 0 := /-impl-/ by
  rw [gDrift_eq hu p a, eDrift_eq hu, eDrift_eq hu, hh, hk, errorC_zero, add_zero, add_zero]
  generalize along (pchrist g u p a) (mv u ξ) = P, bil u (z a) ξ = r
  ein_dual [deWitt, pair, withU, tr, raiseBoth_pair, both, symMul, symC, mv] with [hu, hh, hk]

lemma screen_pair (hn : PairNull u ξ η) (he : Screen g ξ e)
    (v : Four R) (hv : ξ ⬝ᵥ v = 0) {h : Ten R} (hh : symC u ξ h = 0) (i : Fin 2) :
    bil h (e i) v =
      bil h (e i) (e 0) * bil g (e 0) v + bil h (e i) (e 1) * bil g (e 1) v := /-impl-/ by
  conv_lhs =>
    rw [← hu.symm.mv_mv v, decomposition hu hn (adapt_left hu hn he) (adapt_right hu hn he)]
  ein_tensor [adapt, symMul, bil, mv, dotProduct, symC] with [hu, hv, hh, he.ker i]

lemma spin_parallel (he : Screen g ξ e) (de : Basis2 R) :
    spin g u p ξ e de =
    bil g (e 0)
      (de 1 + act (along (pchrist g u p a) (mv u ξ)) (e 1) - bil u (z a) ξ • e 1) := /-impl-/ by
  ein_tensor [spin, pchrist, act, along, mv, gamma_pair, physD, bil, dotProduct]
    with [hu, he.ker 0, he.ker 1]

/-- TT transport law on Lorenz polarizations; `de` is the frame variation,
with screen conditions assumed to first order. -/
lemma readTT_transport (hn : PairNull u ξ η) {de : Basis2 R}
    (he : Screen (withVar g (gDrift u p ξ)) (withVar ξ (freqDrift u p ξ))
      (fun i => withVar (e i) (de i)))
    {h : Ten R} (hh : symC u ξ h = 0) :
    getVar (readTT (fun i => withVar (e i) (de i)) (withVar h (eDrift g u p a ξ h))) =
      ttDrift (spin g u p ξ e de) (readTT e h) := /-impl-/ by
  have hs : Screen g ξ e := by
    constructor
    · intro i
      ein_dual with [congrArg TrivSqZeroExt.fst (he.ker i)]
    · intro i j
      ein_dual [bil, apply_ite TrivSqZeroExt.fst] with [congrArg TrivSqZeroExt.fst (he.ortho i j)]
  rw [spin_parallel hu p a hs, eDrift_eq hu, hh, errorC_zero, add_zero]
  rw [gDrift_eq hu p a, freqDrift_eq hu p a hn.left] at he
  generalize along (pchrist g u p a) (mv u ξ) = P, bil u (z a) ξ = r at he ⊢
  -- D is derivative referred to parallel transport at frame scale.
  -- Thus D lies in the screen hyperplane, and its screen inner
  -- products are skew-symmetric with the frame index (spin).
  let D (i : Fin 2) := de i + act P (e i) - r • e i
  have ker (i : Fin 2) : ξ ⬝ᵥ D i = 0 := by
    ein_dual [D, act, dual] with [congrArg TrivSqZeroExt.snd (he.ker i), hs.ker i]
  have skew (i j : Fin 2) : bil g (e i) (D j) = -bil g (e j) (D i) := by
    ein_dual [D, act, both, bil, apply_ite TrivSqZeroExt.snd, ite_self]
      with [congrArg TrivSqZeroExt.snd (he.ortho i j)]
  generalize correction g _ _ _ _ = W
  -- Differentiate screen components. Gauge correction drops out.
  have db (i j : Fin 2) :
      (bil (withVar h (both P r h - symMul ξ W)) (withVar (e i) (de i))
        (withVar (e j) (de j))).snd = bil h (e i) (D j) + bil h (e j) (D i) := by
    ein_dual [bil, both, D, act, symMul] with [hs.ker i, hs.ker j]
  change _ = ttDrift (bil g (e 0) (D 1)) _
  have pairD (i j : Fin 2) := screen_pair hu hn hs _ (ker j) hh i
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    ein_dual [readTT, ttDrift, Matrix.cons_val_zero, Matrix.cons_val_one]
      with [db 0 0, db 1 1, db 0 1, pairD 0 0, pairD 0 1, pairD 1 0, pairD 1 1,
        bil_comm h (e 1) (e 0), skew 0 0, skew 1 1, skew 1 0]

end

/-! ## Plane quadratic

These identities give the mean quadratic stress as follows. Write the
Ricci tensor using `Raw.ric`. The gradient-of-constraint term is a
total derivative. With null waveforms in the Lorenz kernel, the quadratic
contribution of the second-derivative wave term vanishes by the second
lemma below. Thus (up to total derivatives) the Ricci mean term is from
`quadratic`. Passing to Einstein mean term adds nothing (first-order
output vanishes and mean has zero trace).
-/

lemma quadratic_null (hn : quad u ξ = 0) {h : Ten R} (hh : symC u ξ h = 0) :
    quadratic u (fun i => ξ i • h) =
    (-(half * half * deWitt u h h)) • symMul ξ ξ := /-impl-/ by
  rw [quadratic, lorenz_symbol, hh]
  ein_tensor [raiseBoth_pair, gamma_pair, deWitt, pair, tr, symMul, symC, mv, quad, bil]
    with [hh, hn]

lemma quad_raise_null (hn : quad u ξ = 0) {h : Ten R} (hh : symC u ξ h = 0) :
    quad (raiseBoth u h) ξ = 0 := /-impl-/ by
  ein_tensor [raiseBoth_pair, symC, mv, quad, bil] with [hh, hn]

lemma ric_symbol (u : Ten R) (ξ : Four R) (h : Ten R) :
    ric u 0 (fun i j => (ξ i * ξ j) • h) =
      symMul ξ (symC u ξ h) - (half * quad u ξ) • h := /-impl-/ by
  ein_tensor [ric, dLorenz, lorenz, quadratic, gamma_pair, wave, symMul, symC, mv, tr, quad, bil]

lemma ein_symbol (g u : Ten R) (ξ : Four R) (h : Ten R) :
    einPhys g u 0 (fun i j => (ξ i * ξ j) • h) 0 0 =
      -symEin g u ξ h := /-impl-/ by
  rw [einPhys, ricPhys, show physD g 0 0 = 0 by ein_tensor [physD],
    show physDDlow g 0 0 0 = 0 by ein_tensor [physDDlow], add_zero, ric_symbol]
  ein_tensor [rev, symEin, tr]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw
