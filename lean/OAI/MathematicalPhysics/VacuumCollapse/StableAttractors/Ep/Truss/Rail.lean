module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeatFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.FifthScatterRailLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysFlagAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDeliveryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthPullFormula
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane.Proof
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

/-!
# Exact polarization and damping

First we develop polarization algebra and splitters for abstract
frames and relays (`Oriented.polar`, `Oriented.splits`). Then we
give the estimate `damping` suppressing splitter debris on a wire,
using constraint and gauge damping on respective halves.

In the second half of the file we specialize to relays on the duct.
We obtain estimates on the relays, assuming frame control at
their ends and suitable orientation. In particular:

* `Leg.damps` for long wires;
* `remoteLaw` for the print continuation (with a parallel frame);
* `Hop` results for short excursions around a gate end.

Thus the remaining work (`RailAPI`) is to analyze the frames
themselves and verify the wire coefficient formula.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Rail

noncomputable section
open scoped Dominance Est EvRW

set_option autoImplicit false

section
open scoped ER.Tensor

open Fifth ER
open scoped Matrix

open scoped Accelerate
open ER.Raw
open Complex (I)

/-- An adapted frame. The leading vector is `ω` times the metric dual
of the frequency; the partner vector is corrected accordingly in
`Stage.n`. -/
structure Frame (S : Stage) (ω : ℝ) : Prop where
  basis : NullFrame (unpack S.g) S.F
  ne : ω ≠ 0
  freq : Mat.mv (unpack S.g) (S.F.tp 0) = ω • S.p

variable {S : Stage} {ω : ℝ}

namespace Frame
variable (h : Frame S ω)
include h

lemma inv : IsInv S.g (invTen S.g) := invTen_isInv h.basis.lorentz.det

lemma col (i j : Fin 4) :
    Mat.bil (unpack S.g) (S.F.tp i) (S.F.tp j) = nullMink i j := h.basis.bil_col i j

lemma freq_dot (i : Fin 4) :
    ω * (S.p ⬝ᵥ S.F.tp i) = nullMink i 0 := by
  rw [← smul_eq_mul, ← smul_dotProduct, ← h.freq, dotProduct_comm, ← Mat.bil_eq_dot, h.col]

lemma last : S.p ⬝ᵥ S.F.tp 3 = ω⁻¹ := by
  exact eq_inv_of_mul_eq_one_right (h.freq_dot 3)

lemma n : S.n = ω • S.F.tp 3 := by rw [Stage.n, h.last, inv_inv]

lemma basisOK : S.BasisOK where
  norm := by rw [h.n, dotProduct_smul]; exact h.freq_dot 3
  null := by
    change Mat.bil _ _ _ = _
    rw [h.n, Mat.bil_smul_left, Mat.bil_smul_right, h.col,
      show nullMink 3 3 = 0 by rfl, smul_zero, smul_zero]
  frame i j := by
    fin_cases i <;> fin_cases j
    · exact h.col 1 1
    · exact h.col 1 2
    · exact h.col 2 1
    · exact h.col 2 2
  perp i := by
    apply (mul_eq_zero.mp _).resolve_left h.ne
    fin_cases i
    · exact h.freq_dot 1
    · exact h.freq_dot 2
  orth i := by
    change Mat.bil _ _ _ = _
    rw [h.n, Mat.bil_smul_right, smul_eq_mul]
    apply mul_eq_zero_of_right
    fin_cases i
    · exact h.col 1 3
    · exact h.col 2 3

lemma screen : Screen S.g S.p S.e := ⟨h.basisOK.perp, h.basisOK.frame⟩

lemma pair : PairNull (invTen S.g) S.p (mv S.g S.n) where
  left := by
    have e : S.p = mv S.g (ω⁻¹ • S.F.tp 0) := by
      change _ = Mat.mv _ _
      rw [Mat.mv_smul, h.freq, inv_smul_smul₀ h.ne]
    rw [quad, ← dot_mv]
    nth_rw 2 [e]
    rw [h.inv.symm.mv_mv, dotProduct_smul,
      show S.p ⬝ᵥ S.F.tp 0 = 0 from (mul_eq_zero.mp (h.freq_dot 0)).resolve_left h.ne, smul_zero]
  right := by
    rw [quad, ← dot_mv, h.inv.symm.mv_mv, dotProduct_comm, dot_mv, h.basisOK.null]
  paired := by rw [← dot_mv, h.inv.symm.mv_mv, h.basisOK.norm]

lemma complete {u v : X 4} (hu : S.p ⬝ᵥ u = 0) (hv : S.p ⬝ᵥ v = 0) :
    bil S.g u v = bil S.g (S.e 0) u * bil S.g (S.e 0) v +
                  bil S.g (S.e 1) u * bil S.g (S.e 1) v := by
  have e : Screen S.g (mv S.g S.n) S.e :=
    ⟨fun i => by rw [dotProduct_comm, dot_mv]; exact h.basisOK.orth i, h.screen.ortho⟩
  have a : bil S.g u v = bil (invTen S.g) (mv S.g u) (mv S.g v) := by
    rw [← dot_mv, ← dot_mv, h.inv.symm.mv_mv, dotProduct_comm _ v, dot_mv, dot_mv, bil_comm]
  rw [a, decomposition h.inv h.pair h.screen e]
  ein_tensor [symMul, bil, dotProduct, mv] with [h.inv, hu, hv]

end Frame

/-! ## Complexified screen decomposition -/

def cx {ι : Type} (x : ι → ℝ) : ι → ℂ := fun i => x i

lemma bil_cx (g : Ten ℝ) (x y : X 4) :
    bil (cx g) (cx x) (cx y) = bil g x y := by simp [bil, cx, unpack]

lemma screen_cx {g : Ten ℝ} {p : X 4} {e : Basis2 ℝ} (he : Screen g p e) :
    Screen (cx g) (cx p) (Plane.complexify e) where
  ker i := by simpa [cx, Plane.complexify, dotProduct] using congrArg Complex.ofReal (he.ker i)
  ortho i j := by
    change bil _ (cx _) (cx _) = _
    simp [bil_cx, he.ortho, apply_ite Complex.ofReal]

def constraint (S : Stage) := symC (cx (invTen S.g)) (cx S.p)
def gauge (S : Stage) := symJ (cx S.g) (cx S.p)
def corrector (S : Stage) :=
  liftC (cx S.g) (cx (invTen S.g)) (cx S.p) (cx (mv S.g S.n))
def potential (S : Stage) :=
  readX (cx (invTen S.g)) (cx S.p) (cx (mv S.g S.n))

private lemma sequence {A B C : Type} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    [Module ℂ A] [Module ℂ B] [Module ℂ C] {f : B → C} {g : A → B}
    (hf : IsLinearMap ℂ f) (hg : IsLinearMap ℂ g) : IsLinearMap ℂ (f ∘ g) :=
  ((hf.mk' _).comp (hg.mk' _)).isLinear

lemma read_linear (S : Stage) : IsLinearMap ℂ S.read :=
  Plane.Proof.read_linear _

lemma rep_linear (S : Stage) : IsLinearMap ℂ S.rep :=
  sequence (liftTT_linear _ _) Plane.inverseSplit_linear

lemma constraint_linear (S : Stage) : IsLinearMap ℂ (constraint S) := symC_linear ..

lemma lorenz_sub {x y : Ten ℂ} (hx : S.Lorenz x) (hy : S.Lorenz y) : S.Lorenz (x-y) := by
  change constraint S x = _ at hx
  change constraint S y = _ at hy
  change constraint S _ = 0
  rw [(constraint_linear S).map_sub, hx, hy, sub_self]

namespace Frame
variable (h : Frame S ω)
include h

lemma inv_cx : IsInv (cx S.g) (cx (invTen S.g)) := by
  intro i j
  simpa [cx, unpack, apply_ite Complex.ofReal] using congrArg Complex.ofReal (h.inv i j)

lemma pair_cx : PairNull (cx (invTen S.g)) (cx S.p) (cx (mv S.g S.n)) where
  left := by rw [quad, bil_cx, ← quad, h.pair.left, Complex.ofReal_zero]
  right := by rw [quad, bil_cx, ← quad, h.pair.right, Complex.ofReal_zero]
  paired := by rw [bil_cx, h.pair.paired, Complex.ofReal_one]

lemma read_rep (x : Amp) : S.read (S.rep x) = x :=
  (congrArg Plane.split
    (readTT_lift (screen_cx h.screen) (Plane.inverseSplit x))).trans (Plane.split_inverseSplit _)

lemma lorenz (x : Amp) : S.Lorenz (S.rep x) := symC_lift h.inv_cx (screen_cx h.screen) _

lemma correct (x : Ten ℂ) : S.Lorenz (x - corrector S (constraint S x)) := by
  have e : constraint S (corrector S (constraint S x)) = constraint S x :=
    liftC_right h.inv_cx h.pair_cx _
  change constraint S _ = 0
  rw [(constraint_linear S).map_sub, e, sub_self]

lemma pure_gauge {x : Ten ℂ} (hx : S.Lorenz x) (hz : S.read x = 0) :
    x = gauge S (potential S x) := by
  apply gauge_of_read_zero h.inv_cx h.pair_cx (screen_cx h.screen) hx
  exact Plane.helicities.map_eq_zero_iff.mp hz

lemma other {e : Basis2 ℝ} (he : Screen S.g S.p e)
    {x : Ten ℂ} (hx : S.Lorenz x) :
    readTT (Plane.complexify e) x = readTT (Plane.complexify e) (S.rep (S.read x)) := by
  rw [← sub_eq_zero, ← (readTT_linear _).map_sub]
  rw [h.pure_gauge (lorenz_sub hx (h.lorenz _)) (by rw [(read_linear S).map_sub,
    h.read_rep, sub_self])]
  exact readTT_symJ (screen_cx he) _

end Frame

/-! ## Rotation of the readings -/

lemma bil_lift (g : Ten ℂ) (e : Basis2 ℂ) (v : Two ℂ) (x y : Four ℂ) :
    bil (liftTT g e v) x y =
      v 0 * (bil g (e 0) x * bil g (e 0) y - bil g (e 1) x * bil g (e 1) y) +
      v 1 * (bil g (e 0) x * bil g (e 1) y + bil g (e 1) x * bil g (e 0) y) := by
  ein_tensor [bil, liftTT, mv, symMul]

/-- Screen columns of e in the screen of S. -/
def cross (S : Stage) (e : Basis2 ℝ) : Mat 2 := fun i j => bil S.g (S.e i) (e j)

lemma Frame.orth (h : Frame S ω) {e : Basis2 ℝ} (he : Screen S.g S.p e) :
    (cross S e).tp.mm (cross S e) = Mat.one 2 := by
  ext i j
  rw [Mat.mm_apply, Mat.one_apply, ← he.ortho, h.complete (he.ker i) (he.ker j)]
  simp [cross, Mat.tp_apply, Fin.sum_univ_two]

structure Positive (R : Mat 2) : Prop where
  norm : R 0 0 ^ 2 + R 1 0 ^ 2 = 1
  sin : R 0 1 = -R 1 0
  cos : R 1 1 = R 0 0

lemma positive {R : Mat 2} (ho : R.tp.mm R = Mat.one 2) (hp : 0 < R.det) : Positive R := by
  have a : R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by
    simpa [sq, Mat.mm_apply, Mat.tp_apply, Mat.one_apply, Fin.sum_univ_two]
      using congrFun (congrFun ho 0) 0
  have b : R 0 0 * R 0 1 + R 1 0 * R 1 1 = 0 := by
    simpa [Mat.mm_apply, Mat.tp_apply, Mat.one_apply, Fin.sum_univ_two]
      using congrFun (congrFun ho 0) 1
  have det : R.det = 1 := by
    have t := congrArg Mat.det ho
    rw [Mat.det_mm, Mat.det_tp, Mat.det_one] at t
    nlinarith only [t, hp]
  have c : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := (Matrix.det_fin_two R.toMatrix).symm.trans det
  refine ⟨a, ?_, ?_⟩
  · linear_combination R 0 0 * b - R 1 0 * c - R 0 1 * a
  · linear_combination R 1 0 * b + R 0 0 * c - R 1 1 * a

lemma Positive.unit {R : Mat 2} (h : Positive R) (i : Hel) : ‖spin R i‖ = 1 := by
  have e := h.norm
  simp only [sq] at e
  cases i <;> simp [spin, Complex.sq_norm, Complex.normSq_mk, e]

lemma Positive.mul_star {R : Mat 2} (h : Positive R) (i : Hel) :
    spin R i * star (spin R i) = 1 := by
  rw [← starRingEnd_apply, Complex.mul_conj, ← Complex.sq_norm, h.unit, one_pow, Complex.ofReal_one]

lemma spin_read (S : Stage) {e : Basis2 ℝ} (hp : Positive (cross S e)) (a : Amp) (i : Hel) :
    Plane.read e (S.rep a) i = star (spin (cross S e) i) * a i := by
  have e' (j k : Fin 2) :
      bil (fun i => (S.g i : ℂ)) (Plane.complexify S.e j) (Plane.complexify e k)
        = cross S e j k := bil_cx ..
  change Plane.read e (liftTT _ _ (Plane.inverseSplit a)) i = _
  cases i <;>
    simp only [Plane.read, Plane.split, readTT, bil_lift, e', Plane.inverseSplit, hp.sin, hp.cos,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_neg,
      spin, reduceCtorEq, ↓reduceIte, star_pow, star_neg, Complex.mk_eq_add_mul_I, star_add,
      star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I] <;>
    ein_tensor [] with [Complex.I_sq]

lemma Frame.rotate (h : Frame S ω) {e : Basis2 ℝ} (he : Screen S.g S.p e)
    (hp : Positive (cross S e)) {x : Ten ℂ} (hx : S.Lorenz x) (i : Hel) :
    S.read x i = spin (cross S e) i * Plane.read e x i := by
  have e : Plane.read e x = Plane.read e (S.rep (S.read x)) :=
    congrArg Plane.split (h.other he hx)
  rw [e, spin_read S hp, ← mul_assoc, hp.mul_star, one_mul]

/-! ## Transport on the Lorenz subspace -/

def Flag (r : Relay) : Prop :=
  Action.Flag r.src.g r.dst.g r.src.p r.dst.p r.parallel r.gain r.E r.C r.X

/-- Adequate relay data for exact polarization (u and v are source
and destination frequency factors, as in `Frame`). -/
structure Oriented (r : Relay) (u v : ℝ) : Prop where
  src : Frame r.src u
  dst : Frame r.dst v
  flag : Flag r
  gain : 0 < r.gain
  det : 0 < r.rotation.det

variable {r : Relay} {u v : ℝ}

lemma Flag.C (f : Flag r) (x : Ten ℂ) :
    constraint r.dst (r.send x) = r.C.map Complex.ofReal *ᵥ constraint r.src x :=
  Action.Flag.intertwine_C_complex f _

lemma Flag.X (f : Flag r) (k : Four ℂ) :
    r.send (gauge r.src k) = gauge r.dst (r.X.map Complex.ofReal *ᵥ k) :=
  Action.Flag.intertwine_J_complex f _

lemma Flag.lorenz (f : Flag r) {x : Ten ℂ} (hx : r.src.Lorenz x) :
    r.dst.Lorenz (r.send x) := by
  change constraint r.src x = 0 at hx
  change constraint r.dst _ = 0
  rw [f.C, hx, Matrix.mulVec_zero]

def axes (r : Relay) : Basis2 ℝ := fun i => r.parallel.mv (r.src.e i)

namespace Oriented
variable (h : Oriented r u v)
include h

lemma screen : Screen r.dst.g r.dst.p (axes r) := Action.Flag.screen h.flag h.src.screen

lemma rotation : Positive r.rotation := positive (h.dst.orth h.screen) h.det

lemma polar : r.Polar := by
  intro x hx
  have hd := h.flag.lorenz hx
  have w : Plane.read (axes r) (r.send x) = (r.gain : ℂ) • r.src.read x :=
    (congrArg Plane.split (Action.Flag.read_complex h.flag h.src.screen hx)).trans
      (Plane.split_linear.map_smul _ _)
  refine ⟨hd, fun i => ?_⟩
  rw [h.dst.rotate h.screen h.rotation hd, w, Pi.smul_apply, smul_eq_mul, Relay.weight,
    ← mul_assoc, mul_comm _ (r.gain : ℂ)]
  rfl

lemma norm (i : Hel) : ‖r.weight i‖ = r.gain := by
  rw [Relay.weight, norm_mul, h.rotation.unit, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h.gain.le]

lemma ne (i : Hel) : r.weight i ≠ 0 := norm_ne_zero_iff.mp ((h.norm i).symm ▸ h.gain.ne')

lemma lift_read (a : Amp) : r.dst.read (r.lift a) = a := by
  ext1 i
  rw [Relay.lift, (h.polar _ (h.src.lorenz _)).2, h.src.read_rep]
  exact mul_inv_cancel_left₀ (h.ne i) _

end Oriented

/-! ## The splitter -/

lemma send_linear (r : Relay) : IsLinearMap ℂ r.send :=
  ⟨Matrix.mulVec_add _, Matrix.mulVec_smul _⟩

def unweight (r : Relay) (a : Amp) : Amp := fun i => (r.weight i)⁻¹ * a i

lemma lift_linear (r : Relay) : IsLinearMap ℂ r.lift :=
  sequence (send_linear r) (sequence (f := r.src.rep) (g := unweight r) (rep_linear _)
    ⟨fun _ _ => funext fun _ => mul_add .., fun _ _ => funext fun _ => mul_left_comm ..⟩)

lemma send_star (r : Relay) (x : Ten ℂ) : r.send (star x) = star (r.send x) := by
  ext1 i; simp [Relay.send, Matrix.mulVec, dotProduct]

lemma read_star (S : Stage) (x : Ten ℂ) : S.read (star x) = Amp.mirror (S.read x) := by
  unfold Stage.read Plane.read
  rw [← split_star]
  congr 1
  have e (i j : Fin 2) :
      bil (star x) (Plane.complexify S.e i) (Plane.complexify S.e j) =
      star (bil x (Plane.complexify S.e i) (Plane.complexify S.e j)) := by
    simp [bil, unpack, Plane.complexify]
  ext1 i
  fin_cases i <;> simp [readTT, e, half]

lemma rep_mirror (S : Stage) (a : Amp) : S.rep (Amp.mirror a) = star (S.rep a) := by
  rw [Stage.rep, join_mirror, Stage.rep]
  ext1 i
  induction i using Sym2.ind with | _ i j =>
    simp [liftTT, mv, Plane.complexify, unpack, symMul, pack, half]

lemma lift_mirror (r : Relay) (a : Amp) : r.lift (Amp.mirror a) = star (r.lift a) := by
  rw [Relay.lift, Relay.lift, ← send_star, ← rep_mirror]
  congr 2
  ext1 i
  cases i <;> simp [Amp.mirror, Hel.flip, Relay.weight, spin]

namespace Oriented
variable (h : Oriented r u v)
include h

lemma splits : r.Splits r.splitter := by
  apply Classical.epsilon_spec
  exact ⟨⟨((read_linear _).mk' _).toContinuousLinearMap,
    ((lift_linear _).mk' _).toContinuousLinearMap,
    ((rep_linear _).mk' _).toContinuousLinearMap,
    h.lift_read, h.dst.read_rep, read_star _, lift_mirror _, rep_mirror _⟩, rfl, rfl, rfl⟩

lemma feeds (a : Amp) : r.dst.Lorenz (r.splitter.mount a) := by
  rw [h.splits.2.2]
  exact h.flag.lorenz (h.src.lorenz _)

lemma debris (x : Ten ℂ) :
    r.splitter.debris x = x - r.lift (r.dst.read x) := by
  change x - r.splitter.mount (r.splitter.read x) = _
  rw [h.splits.2.2, h.splits.1]

lemma kills (a : Amp) : r.splitter.debris (r.send (r.src.rep a)) = 0 := by
  rw [h.debris, Relay.lift, sub_eq_zero]
  congr 2
  ext1 i
  rw [(h.polar _ (h.src.lorenz _)).2, h.src.read_rep, inv_mul_cancel_left₀ (h.ne i)]

end Oriented

/-! ## Matching to plane frames -/

lemma col_mm {n m k : ℕ} (A : Mat n m) (B : Mat m k) (i : Fin k) :
    (A.mm B).tp i = A.mv (B.tp i) := rfl

lemma bil_pullSymℂ (A : Mat 4) (v : Ten ℂ) (x y : X 4) :
    bil (pullSymℂ A v) (cx x) (cx y) = bil v (cx (A.mv x)) (cx (A.mv y)) := by
  simp only [bil, cx, Mat.mv_apply]
  push_cast
  ein_tensor [pullSymℂ_pack]

lemma ext_bil {v w : Ten ℂ}
    (h : ∀ x y : X 4, bil v (cx x) (cx y) = bil w (cx x) (cx y)) : v = w := by
  apply ext_ten
  intro i j
  simpa [bil, cx, Pi.single_apply, apply_ite Complex.ofReal] using h (Pi.single i 1) (Pi.single j 1)

lemma bil_eta (x y : X 4) : bil Plane.eta (cx x) (cx y) = (mink 3).bil x y :=
  Plane.Proof.B_up ..

lemma cov_col (L : Label) : (mink 3).mv (L.frame.tp 0) = L.cov := by
  change (mink 3).mv (L.freq • X.cons 1 L.dir) = _
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Mat.mv_apply, mink, Label.cov, X.cons]

def patch (S : Stage) (L : Label) := L.frame.mm S.F.inv

variable {L : Label}

namespace Frame
variable (h : Frame S ω) (hl : L.Ok)
include h

lemma axes (L : Label) : (patch S L).mm S.F = L.frame := by
  rw [patch, Mat.mm_assoc, Mat.inv_mm_self h.basis.det, Mat.mm_one]

lemma listen (L : Label) (x : Ten ℂ) :
    S.read (pullSymℂ (patch S L) x) = Plane.read (Plane.axes L) x := by
  have a (i : Fin 4) : (patch S L).mv (S.F.tp i) = L.frame.tp i := by
    rw [← col_mm, h.axes]
  have b (i : Fin 2) : (patch S L).mv (S.e i) = Plane.axes L i := by
    fin_cases i
    · exact a 1
    · exact a 2
  have p (e : Basis2 ℝ) : Plane.complexify e = fun i => cx (e i) := rfl
  simp only [Stage.read, Plane.read, readTT, p, bil_pullSymℂ, b]

include hl

lemma det : (patch S L).det ≠ 0 := by
  rw [patch, Mat.det_mm, Mat.det_inv]
  exact mul_ne_zero hl.nullFrame.det (inv_ne_zero h.basis.det)

lemma metric : (mink 3).pull (patch S L) = unpack S.g := by
  apply Mat.pull_injective h.basis.det
  beta_reduce
  rw [← Mat.pull_mm, h.axes]
  exact hl.nullFrame.trans h.basis.symm

lemma pull_freq : S.p = ω⁻¹ • (patch S L).tp.mv L.cov := by
  have e := h.freq
  rw [← h.metric hl, Mat.pull, Mat.mm_mv, Mat.mm_mv] at e
  rw [← cov_col, ← h.axes, col_mm, e, inv_smul_smul₀ h.ne]

lemma match_iff (x : Ten ℂ) :
    S.Lorenz (pullSymℂ (patch S L) x) ↔ Plane.Lorenz L x := by
  let A := patch S L
  have g : pullSymℂ A Plane.eta = cx S.g := by
    apply ext_bil; intro x y
    rw [bil_pullSymℂ, bil_eta, ← Mat.pull_bil, h.metric hl, bil_cx]; rfl
  have p : cx S.p = (ω : ℂ)⁻¹ • Plane.pullVec A (cx L.cov) := by
    rw [h.pull_freq hl]; ext1 i
    simp [cx, Mat.mv_apply, Mat.tp_apply, Plane.pullVec, A]
  change symC _ (cx S.p) _ = 0 ↔ _
  rw [p]
  exact Plane.Proof.lorenz_pull (h.det hl) (g.symm ▸ h.inv_cx)
    (inv_ne_zero (by exact_mod_cast h.ne)) _ _

lemma enter (x : Ten ℂ) (hx : S.Lorenz x) :
    Plane.Lorenz L (pullSymℂ (patch S L).inv x) ∧
    Plane.read (Plane.axes L) (pullSymℂ (patch S L).inv x) = S.read x := by
  rw [← h.match_iff hl, ← h.listen, ← pullSymℂ_mm, Mat.inv_mm_self (h.det hl), pullSymℂ_one]
  exact ⟨hx, rfl⟩

lemma leave (x : Ten ℂ) (hx : Plane.Lorenz L x) :
    S.Lorenz (pullSymℂ (patch S L) x) ∧
    S.read (pullSymℂ (patch S L) x) = Plane.read (Plane.axes L) x :=
  ⟨(h.match_iff hl x).mpr hx, h.listen L x⟩

end Frame

/-! ## Symbol control of read, rep, splitter -/

open scoped EstAuto
open scoped Matrix.Norms.Elementwise
open Filter Topology

section Regularity

variable {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D ι]

structure Regular (f : ℋ (D → Stage)) (x : ℋ D) (c : ℋ (ι → ℝ)) : Prop where
  g : K.g.Sym ⊤ (fun y => (f y).g) x c 1
  frame : K.g.Sym ⊤ (fun y => (f y).F) x c 1

variable {f : ℋ (D → Stage)} {x : ℋ D} {c : ℋ (ι → ℝ)}

lemma Regular.axes (hf : Regular f x c) :
    K.g.Sym ⊤ (fun y => (f y).e) x c 1 := by
  unfold Stage.e; est [hf.frame]

variable {s : ℋ ℝ} {t : ℋ (D → Ten ℂ)} {a : ℋ (D → Amp)}

lemma Regular.read (hf : Regular f x c) (ht : K.g.Sym ⊤ t x c s) :
    K.g.Sym ⊤ (fun y => (f y).read (t y)) x c s := by
  have he : K.g.Sym ⊤ (fun y => Plane.complexify (f y).e) x c 1 := by
    unfold Plane.complexify; est [hf.axes]
  have v : K.g.Sym ⊤ (fun y => readTT (Plane.complexify (f y).e) (t y)) x c s := by
    dsimp only [readTT, bil, unpack]; est
  apply Gauge.Sym.pi; intro i
  cases i <;> dsimp only [Stage.read, Plane.read, Plane.split] <;> est

lemma Regular.rep (hf : Regular f x c) (ha : K.g.Sym ⊤ a x c s) :
    K.g.Sym ⊤ (fun y => (f y).rep (a y)) x c s := by
  have j : K.g.Sym ⊤ (fun y => Plane.inverseSplit (a y)) x c s := by
    unfold Plane.inverseSplit; est
  let e : ℋ (D → Basis2 ℂ) := fun y i => mv (cx (f y).g) (Plane.complexify (f y).e i)
  have he : K.g.Sym ⊤ e x c 1 := by
    unfold e
    apply Gauge.Sym.pi; intro i; apply Gauge.Sym.pi; intro j
    dsimp only [mv, unpack, cx, Plane.complexify]; est [hf.g, hf.axes]
  have t (i k : Fin 2) : K.g.Sym ⊤ (fun y => symMul (e y i) (e y k)) x c 1 := by
    apply Gauge.Sym.pi; intro z; induction z using Sym2.ind with
    | _ i j => dsimp [symMul, pack]; est
  change K.g.Sym ⊤ (fun y =>
    Plane.inverseSplit (a y) 0 • (symMul (e y 0) (e y 0) - symMul (e y 1) (e y 1)) +
      (2 * Plane.inverseSplit (a y) 1) • symMul (e y 0) (e y 1)) x c s
  est

structure Moving (r : ℋ (D → Relay)) (x : ℋ D) (c : ℋ (ι → ℝ)) : Prop where
  src : Regular (fun y => (r y).src) x c
  dst : Regular (fun y => (r y).dst) x c
  par : K.g.Sym ⊤ (fun y => (r y).parallel) x c 1
  gain : K.g.Sym ⊤ (fun y => (r y).gain) x c 1

variable {l : ℋ (D → Relay)}

lemma Moving.rotation (h : Moving l x c) : K.g.Sym ⊤ (fun y => (l y).rotation) x c 1 := by
  unfold Relay.rotation turn bil unpack
  est [h.dst.g, h.dst.axes, h.src.axes, h.par]

lemma Moving.weight (h : Moving l x c) : K.g.Sym ⊤ (fun y => (l y).weight) x c 1 := by
  apply Gauge.Sym.pi; intro i
  cases i <;> simp only [Relay.weight, spin, Complex.mk_eq_add_mul_I,
      ← starRingEnd_apply, ite_true, reduceCtorEq, ite_false] <;> est [h.rotation, h.gain]

set_option backward.isDefEq.respectTransparency.types false in
lemma send_sym {p : ℋ ℝ} (hE : K.g.Sym ⊤ (fun y => (l y).E) x c p)
    (ht : K.g.Sym ⊤ t x c s) :
    K.g.Sym ⊤ (fun y => (l y).send (t y)) x c (p*s) := by
  unfold Relay.send Matrix.mulVec dotProduct
  simp only [Matrix.map_apply]
  est
  exact hE

lemma clm_sym {I J : Type} [Fintype I] [Fintype J]
    {L : ℋ (D → (I → ℂ) →L[ℂ] (J → ℂ))}
    (h : ∀ a : I → ℂ, K.g.Sym ⊤ (fun y => L y a) x c s) :
    K.g.Sym ⊤ L x c s := by
  let e : (I → J → ℂ) ≃ₗ[ℂ] ((I → ℂ) →L[ℂ] (J → ℂ)) :=
    ((Pi.basisFun ℂ I).constr ℂ).trans LinearMap.toContinuousLinearMap
  have h' : K.g.Sym ⊤ (fun y => e.symm (L y)) x c s :=
    Gauge.Sym.pi (fun i => h (Pi.basisFun ℂ I i))
  apply (h'.clm (e.restrictScalars ℝ).toLinearMap.toContinuousLinearMap).congr
  evt []
  exact Eventually.of_forall fun _ => (e.apply_symm_apply _).symm

lemma Moving.split {p : ℋ ℝ} (h : Moving l x c)
    (hs : Ev (∀ᶠ y in 𝓝 x, (l y).Splits (l y).splitter))
    (hw : ∀ i : Hel, K.Mag 0 ((l x).weight i))
    (hE : K.g.Sym ⊤ (fun y => (l y).E) x c p) :
    K.g.Sym ⊤ (fun y => (l y).splitter.read) x c 1 ∧
      K.g.Sym ⊤ (fun y => (l y).splitter.mount) x c p ∧
      K.g.Sym ⊤ (fun y => (l y).splitter.rep) x c 1 := by
  refine ⟨clm_sym (fun a => ?_), clm_sym (fun a => ?_), clm_sym (fun a => ?_)⟩
  · apply (h.dst.read (.fixed a)).congr
    exact hs.mono fun h => h.mono fun _ s => congrFun s.1 _
  · have wi (i : Hel) : K.g.Sym ⊤ (fun y => ((l y).weight i)⁻¹) x c 1 := by
      simpa using (h.weight.apply i).inv (by dominance only [hw i]) (hw i).2.ne_zero
    have wa : K.g.Sym ⊤ (fun y => unweight (l y) a) x c 1 := by unfold unweight; est
    have q := send_sym hE (h.src.rep wa)
    simp only [mul_one] at q
    exact q.congr (hs.mono fun h => h.mono fun _ s => congrFun s.2.2 _)
  · apply (h.dst.rep (.fixed a)).congr
    exact hs.mono fun h => h.mono fun _ s => congrFun s.2.1 _

end Regularity

/-! ## Quantitative flag estimates -/

structure Bounded (S : ℋ Stage) (ω : ℋ ℝ) : Prop where
  frame : Ev (Frame S ω)
  mag : K.Mag 0 ω
  F : K.Bd 0 S.F
  g : K.Bd 0 S.g
  inv : K.Bd 0 (invTen S.g)
  p : K.Bd 0 S.p

section Bounds

variable {d k : ℝ}

@[local est]
lemma bd_real {x : ℋ ℝ} (hx : K.Bd d x) : K.Bd d (Complex.ofReal x) :=
  Scale.bd_iff_dom.mpr (hx.dom.clm Complex.ofRealCLM)

@[local est]
lemma bd_cx {ι : Type} [Fintype ι] {x : ℋ (ι → ℝ)} (hx : K.Bd d x) : K.Bd d (cx x) := by
  unfold cx; est

@[local est]
lemma bd_mv {g : ℋ (Ten ℂ)} {x : ℋ (Four ℂ)} (hg : K.Bd d g) (hx : K.Bd k x) :
    K.Bd (d+k) (mv g x) := by unfold mv unpack; est

@[local est]
lemma bd_sym {x y : ℋ (Four ℂ)} (hx : K.Bd d x) (hy : K.Bd k y) :
    K.Bd (d+k) (symMul x y) := by
  apply Scale.Bd.pi
  intro i
  induction i using Sym2.ind with
  | _ i j => dsimp [symMul, pack]; est

set_option backward.isDefEq.respectTransparency.types false in
lemma bd_mulVec {ι : Type} [Fintype ι] {A : ℋ (Matrix ι ι ℝ)} {x : ℋ (ι → ℂ)}
    (hA : K.Bd d A) (hx : K.Bd k x) :
    K.Bd (d+k) (A.map Complex.ofReal *ᵥ x) := by
  change K.Bd _ (fun i => ∑ j, (A i j : ℂ) * x j)
  est

namespace Bounded
variable {P : ℋ Stage} {w : ℋ ℝ} (h : Bounded P w)
include h

lemma n : K.Bd 0 P.n := by
  evrw [h.frame.mono fun h => h.n]; est [h.mag.1, h.F]

lemma partner : K.Bd 0 (mv P.g P.n) := by unfold mv unpack; est [h.g, h.n]

lemma C {x : ℋ (Ten ℂ)} (hx : K.Bd d x) : K.Bd d (constraint P x) := by
  unfold constraint symC tr unpack; est [h.inv, h.p]

lemma X {x : ℋ (Ten ℂ)} (hx : K.Bd d x) : K.Bd d (potential P x) := by
  dsimp only [potential, readX, bil, unpack]; est [h.inv, h.partner, h.p]

lemma J {x : ℋ (Four ℂ)} (hx : K.Bd d x) : K.Bd d (gauge P x) := by
  unfold gauge symJ
  est [h.p, h.g]

lemma correct {x : ℋ (Four ℂ)} (hx : K.Bd d x) : K.Bd d (corrector P x) := by
  unfold corrector liftC
  have v {z : ℋ (Ten ℂ)} (hz : K.Bd d z) :
      K.Bd d (rev (cx P.g) (cx (invTen P.g)) z) := by
    unfold rev tr unpack; est [h.g, h.inv]
  apply v
  unfold bil unpack
  est [h.partner, h.p, h.inv]

lemma regular : Regular (fun (_ : ℝ) => P) 0 1 :=
  ⟨.const (by dominance only [h.g]), .const (by dominance only [h.F])⟩

lemma rep {a : ℋ Amp} (ha : K.Bd d a) : K.Bd d (P.rep a) :=
  Scale.bd_iff_dom.mpr (h.regular.rep (.const ha.dom)).val

lemma read {x : ℋ (Ten ℂ)} (hx : K.Bd d x) : K.Bd d (P.read x) :=
  Scale.bd_iff_dom.mpr (h.regular.read (.const hx.dom)).val

end Bounded

lemma bd_send {l : ℋ Relay} {x : ℋ (Ten ℂ)} (hl : K.Bd k l.E) (hx : K.Bd d x) :
    K.Bd (d+k) (l.send x) := add_comm k d ▸ bd_mulVec hl hx

lemma mag_weight {l : ℋ Relay} {u v : ℋ ℝ} (ho : Ev (Oriented l u v))
    (hm : K.Mag 0 l.gain) (i : Hel) :
    K.Mag 0 (l.weight i) := by
  have : K.Mag 0 ‖l.weight i‖ := hm.congr (ho.mono fun h => (h.norm i).symm)
  dominance only [this]

/-- The bounds for TT lifts in addition to exact polarization. We
use these for the full wire and also the first half. -/
structure Arm (l : ℋ Relay) (u v : ℋ ℝ) : Prop where
  src : Bounded l.src u
  dst : Bounded l.dst v
  ok : Ev (Oriented l u v)
  gain : K.Mag 0 l.gain
  E : K.Bd 0.000001 l.E

namespace Arm
variable {l : ℋ Relay} {u v : ℋ ℝ} (h : Arm l u v)
include h

lemma passing : Relay.Passing l 0.000001 :=
  ⟨h.ok.mono fun h => h.polar, fun hx => bd_send h.E hx⟩

lemma weight (i : Hel) : K.Mag 0 (l.weight i) := mag_weight h.ok h.gain i

lemma unweight_bd {a : ℋ Amp} (ha : K.Bd d a) :
    K.Bd d (unweight l a) := by
  unfold unweight
  apply Scale.Bd.pi
  intro i
  have ai : K.Bd d (a i) := by est
  dominance only [ai, h.weight i]

lemma lift {a : ℋ Amp} (ha : K.Bd d a) : K.Bd (d + 0.000001) (l.lift a) :=
  bd_send h.E (h.src.rep (h.unweight_bd ha))

lemma debris {x : ℋ (Ten ℂ)} (hx : K.Bd d x) :
    K.Bd (d + 0.000001) (l.splitter.debris x) := by
  evrw [h.ok.mono fun h => h.debris x]
  exact (hx.mono (by linarith only)).sub (h.lift (h.dst.read hx))

/-- Separate what arrives by the TT lift. -/
lemma separate {x : ℋ (Ten ℂ)} (hx : K.Bd 1 x) (hc : K.Bd (-10) (constraint l.dst x)) :
    ∃ (a : ℋ Amp) (y : ℋ (Four ℂ)) (e : ℋ (Ten ℂ)), K.Bd 2 y ∧ K.Bd (-10) e ∧
      Ev (x = l.send (l.src.rep a) + (gauge l.dst y + e)) := by
  let e : ℋ (Ten ℂ) := corrector l.dst (constraint l.dst x)
  let c : ℋ (Ten ℂ) := x - e
  let g : ℋ (Ten ℂ) := c - l.lift (l.dst.read c)
  have he : K.Bd (-10) e := h.dst.correct hc
  have cc : K.Bd 1 c := hx.sub (he.mono (by norm_num))
  have gg : K.Bd 2 g :=
    (cc.mono (by norm_num)).sub ((h.lift (h.dst.read cc)).mono (by norm_num))
  refine ⟨unweight l (l.dst.read c), potential l.dst g, e, h.dst.X gg, he, ?_⟩
  evt [h.ok] with o
  have lorenz : l.dst.Lorenz g :=
    lorenz_sub (o.dst.correct x) (o.flag.lorenz (o.src.lorenz _))
  have zero : l.dst.read g = 0 := by
    rw [show g = c - l.lift (l.dst.read c) from rfl, (read_linear _).map_sub,
      o.lift_read, sub_self]
  change x = l.lift (l.dst.read c) + _
  rw [← o.dst.pure_gauge lorenz zero]
  unfold g c; abel

end Arm

end Bounds

/-- Suppress debris for propagation with two consecutive legs: split
at the joint (`Arm.separate`), so each error benefits from constraint
or gauge damping on a *whole* leg; debris kills the remaining TT lift. -/
lemma damping {l r s : ℋ Relay} {u v w : ℋ ℝ}
    (hl : Arm l u v) (hr : Arm r u w) (hs : Ev (Flag s))
    (a : Ev (l.src = r.src)) (b : Ev (r.dst = s.src)) (c : Ev (s.dst = l.dst))
    (mul : Ev (∀ x, s.send (r.send x) = l.send x))
    (C : K.Bd (-20) r.C) (X : K.Bd (-20) s.X) (E : K.Bd 0.000001 s.E)
    {x : ℋ (Ten ℂ)} (hx : K.Bd 0.001 x) :
    K.Bd (-1) (l.splitter.debris (l.send x)) := by
  have ic : K.Bd (-10) (constraint r.dst (r.send x)) := by
    evrw [hr.ok.mono fun h => h.flag.C x]
    exact (bd_mulVec C (hr.src.C hx)).mono (by norm_num)
  obtain ⟨t, y, e, hy, he, dec⟩ := hr.separate ((bd_send hr.E hx).mono (by norm_num)) ic
  have err : K.Bd (-5) (s.send (gauge r.dst y + e)) := by
    apply (((hl.dst.J (bd_mulVec X hy)).mono (by norm_num)).add
      ((bd_send E he).mono (by norm_num))).congr
    evt [b, c, hs] with hb hc flag
    rw [hb, (send_linear _).map_add, flag.X, hc]
  apply ((hl.debris err).mono (by norm_num)).congr
  evt [a, hl.ok, mul, dec] with ha o hm hd
  symm
  rw [← hm x, hd, (send_linear _).map_add, hm, ← ha, map_add, o.kills, zero_add]

end

open Filter Topology
open Fifth ER
open scoped Matrix Matrix.Norms.Elementwise EstAuto Accelerate

/-! ## Arbitrary duct segments -/

variable [Epoch]
local notation "G" => (tensor g0)

section
variable [Cur]

/-- A stage over a tube point. -/
def station (d : Duct) (q : X 4) (F : Mat 4) : Stage :=
  ⟨g0 (d.emb q), d.cov (d.emb q), F⟩

def line (d : Duct) (s t : ℝ) (y : X 3) (F U : Mat 4) (b : ℝ) : Relay :=
  relay d s t y (station d (X.cons s y) F) (station d (X.cons t y) U) b

def slide (d : Duct) (s t : ℝ) (y : X 3) (F : Mat 4) : Mat 4 :=
  (d.parallel g0 s t y).mm F

variable {d : Duct} {q : X 4} {F : Mat 4} {ω : ℝ}

lemma station_frame :
    Frame (station d q F) ω ↔ NullFrame (G (d.emb q)) F ∧ ω ≠ 0 ∧
      F.tp 0 = ω • d.k G (d.emb q) := by
  constructor
  · intro h
    refine ⟨h.basis, h.ne, ?_⟩
    unfold Duct.k
    rw [← Mat.mv_smul]
    exact (Mat.inv_mv_mv h.basis.lorentz.det (F.tp 0)).symm.trans
      (congrArg (G (d.emb q)).inv.mv h.freq)
  · rintro ⟨h, n, e⟩
    refine ⟨h, n, ?_⟩
    change (G (d.emb q)).mv (F.tp 0) = ω • d.cov (d.emb q)
    rw [e, Mat.mv_smul, Duct.k, Mat.mv_inv_mv h.lorentz.det]

omit [Epoch] [Cur] in
lemma duct_event (d : Duct) (q : X 4) :
    Ray.event (d.cyl q) (d.pose (d.emb q)) = d.emb q :=
  X.cons_tail _

lemma duct_velocity (h : d.Works G q) :
    Ray.velocity G 0 (d.cyl q) (d.pose (d.emb q)) = d.k G (d.emb q) := by
  unfold Duct.k Ray.velocity Ray.vel
  rw [h.cov, Ray.momentum, duct_event]

lemma slide_frame {s t : ℝ} {y : X 3}
    (hs : d.Works G (X.cons s y)) (ht : d.Works G (X.cons t y))
    (hf : Frame (station d (X.cons s y) F) ω) :
    Frame (station d (X.cons t y) (slide d s t y F)) ω := by
  obtain ⟨h, n, c⟩ := station_frame.mp hf
  obtain ⟨flows, f⟩ := hs.ray ht (by simp)
  have iso := flows.transport_iso
  have vel := flows.transport_velocity_null
  rw [f, duct_event, duct_event] at iso
  rw [f, duct_velocity hs, duct_velocity ht] at vel
  apply station_frame.mpr
  unfold slide Duct.parallel
  rw [← hs.transport ht (by simp), NullFrame, Mat.pull_mm, iso, col_mm, c, Mat.mv_smul, vel]
  exact ⟨h, n, rfl⟩

lemma slide_axes {s t b : ℝ} {y : X 3} :
    let r := line d s t y F (slide d s t y F) b
    axes r = r.dst.e := by
  intro r; ext1 i; fin_cases i <;> rfl

omit [Epoch] [Cur] in
lemma spin_one (i : Hel) : spin (Mat.one 2) i = 1 := by
  simp [spin, Mat.one_apply, Complex.mk_eq_add_mul_I]

lemma rotation_slide {s t b : ℝ} {y : X 3}
    (hf : Frame (station d (X.cons t y) (slide d s t y F)) ω) :
    (line d s t y F (slide d s t y F) b).rotation = Mat.one 2 := by
  let r := line d s t y F (slide d s t y F) b
  change cross r.dst (axes r) = _
  have e : axes r = r.dst.e := slide_axes
  rw [e]
  ext i j; exact hf.basisOK.frame i j

end

variable {d : ℋ Duct} {s t : ℋ ℝ} {y : ℋ (X 3)}
variable {F U : ℋ (Mat 4)} {u v b : ℋ ℝ}

/-- A path on the duct, with delivery estimates available. -/
structure Journey (d : ℋ Duct) (s t : ℋ ℝ) (y : ℋ (X 3)) : Prop where
  law : Duct.Delivery d frozenStar g0
  start : Duct.Here d (X.cons s y)
  finish : Duct.Here d (X.cons t y)

/-- Framed endpoint. -/
structure Framed (d : ℋ Duct) (q : ℋ (X 4)) (F : ℋ (Mat 4)) (u : ℋ ℝ) : Prop where
  frame : Ev (Frame (station d q F) u)
  mag : K.Mag 0 u
  bd : K.Bd 0 F

omit [Epoch] in
lemma tensor_dom {g : ℋ (Ten ℝ)} (hg : K.g.Dom (unpack g) 1) : K.Bd 0 g := by
  have : K.g.Dom g 1 := by
    apply Gauge.Dom.pi; intro i; induction i using Sym2.ind with
    | _ i j => change K.g.Dom (unpack g i j) 1; est
  dominance only [this]

lemma Framed.bounded {q : ℋ (X 4)} {r w : ℝ} (hf : Framed d q F u)
    (hs : Duct.Sound d G q r w) :
    Bounded (station d q F) u where
  frame := hf.frame
  mag := hf.mag
  F := hf.bd
  g := tensor_dom hs.metric.val
  inv := tensor_dom (by simp only [invTen_unpack]; exact hs.metric_inv.val)
  p := by
    have hp : K.g.Dom (station d q F).p 1 := hs.cov_pull.val
    dominance only [hp]

namespace Journey
variable (h : Journey d s t y)
include h

lemma flag : Ev (Flag (line d s t y F U b)) :=
  (h.law.flag h.start h.finish).mono fun f => Action.Flag.scale f b

lemma oriented
    (hf : Framed d (X.cons s y) F u) (hg : Framed d (X.cons t y) U v)
    (hb : Ev (0 < b)) (hp : Ev (0 < (line d s t y F U b).rotation.det)) :
    Ev (Oriented (line d s t y F U b) u v) := by
  evt [hf.frame, hg.frame, h.flag (F := F) (U := U) (b := b), hb,
    h.law.gain_pos h.start h.finish, hp] with f g l n m p
  exact ⟨f, g, l, mul_pos n m, p⟩

lemma slide_end (hf : Framed d (X.cons s y) F u) :
    Framed d (X.cons t y) (slide d s t y F) u := by
  have cs := h.law.clear.sound h.start
  have ct := h.law.clear.sound h.finish
  refine ⟨?_, hf.mag, ?_⟩
  · evt [cs.works, ct.works, hf.frame] with ws wt f
    exact slide_frame ws wt f
  · have a := (ct.par.val.mm cs.par_inv.val).mm hf.bd.dom
    change K.g.Dom (slide d s t y F) _ at a
    dominance only [a]

lemma rot (hf : Framed d (X.cons s y) F u) :
    Ev ((line d s t y F (slide d s t y F) b).rotation = Mat.one 2) :=
  (h.slide_end hf).frame.mono rotation_slide

lemma slide_ok (hf : Framed d (X.cons s y) F u) (hb : Ev (0 < b)) :
    Ev (Oriented (line d s t y F (slide d s t y F) b) u u) :=
  h.oriented hf (h.slide_end hf) hb ((h.rot hf).mono fun e => by rw [e, Mat.det_one]; norm_num)

end Journey

/-! ## A half-wire and a whole wire -/

local notation "clearTime" => 2 * a
local notation "gateRate" => 0.99 * a

def normLine [Cur] (d : Duct) (s t : ℝ) (y : X 3) (F U : Mat 4) : Relay :=
  line d s t y F U (Real.exp (s-t))

structure Wide (d : ℋ Duct) : Prop where
  clear : Duct.Clear d G clearTime gateRate
  radius : K.Lo (-gateRate) d.radius

omit [Epoch] in
lemma between {r : ℋ ℝ}
    (hs : Duct.Here d (X.cons s y)) (ht : Duct.Here d (X.cons t y))
    (hr : Ev (r ∈ Set.uIcc s t)) : Duct.Here d (X.cons r y) := by
  simpa only [X.tail_cons] using hs.time_between ht (t := r) (by simpa only [X.cons_zero])

lemma Journey.send_split (h : Journey d s t y) {r : ℋ ℝ} (V : ℋ (Mat 4))
    (hr : Duct.Here d (X.cons r y)) :
    Ev (∀ x, (normLine d r t y V U).send ((normLine d s r y F V).send x) =
      (normLine d s t y F U).send x) := by
  evt [h.law.prop_mul h.start hr h.finish .red] with e
  intro x
  dsimp only [Relay.send, normLine, line, relay]
  rw [Matrix.mulVec_mulVec]
  congr 1
  refine (Matrix.map_mul (f := Complex.ofRealHom)).symm.trans ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, e, smul_smul, ← Real.exp_add,
    add_comm (r-t), sub_add_sub_cancel]
  rfl

/-- For long wires: the full wire or a half. -/
structure Leg (d : ℋ Duct) (s t : ℋ ℝ) (y : ℋ (X 3)) : Prop extends Journey d s t y where
  wide : Wide d
  gap : K.Lo 0.25 (Real.exp (t-s))

namespace Leg
variable (h : Leg d s t y)
include h

lemma forward : ∃ c : ℝ, Ev (s ≤ t + c) := by
  have : Ev (1 < Real.exp (t-s)) := by
    have pos : Ev (0 < Real.exp (t-s)) := .all (Real.exp_pos _)
    dominance only [pos, h.gap]
  exact ⟨0, this.mono fun e => by rw [Real.one_lt_exp_iff] at e; linarith only [e]⟩

lemma prop (sh : Fourth.Shape) :
    K.g.Dom (Real.exp (s-t) • d.prop sh frozenStar g0 s t y)
      (Real.exp (s-t) * Duct.size sh clearTime s t) :=
  Gauge.Dom.refl.smul (h.law.prop_sym_all h.start h.finish (by linarith only [a_pos])
    (by linarith only [a_pos]) h.wide.clear h.wide.radius h.forward sh).val

lemma E [Ladder] : K.Bd 0.000001 (normLine d s t y F U).E := by
  apply Scale.bd_iff_dom.mpr
  apply (h.prop .red).trans
  dsimp only [Duct.size]
  have e : Ev (Real.exp (s-t) = (Real.exp (t-s))⁻¹) := .all (by intro; rw [← Real.exp_neg, neg_sub])
  evrw [e]
  dominance only [h.gap]

lemma decay : K.Bd (-20) (Real.exp (s-t) * Real.exp (-99*(t-s))) := by
  have e : Ev (Real.exp (s-t) * Real.exp (-99*(t-s)) = ((Real.exp (t-s))^100)⁻¹) :=
    .all (by intro; rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_neg]; push_cast; congr 1; ring)
  evrw [e]
  dominance only [h.gap]

lemma C : K.Bd (-20) (normLine d s t y F U).C :=
  Scale.bd_iff_dom.mpr ((h.prop .c).trans h.decay.dom)

lemma X_bd : K.Bd (-20) (normLine d s t y F U).X :=
  Scale.bd_iff_dom.mpr ((h.prop .x).trans h.decay.dom)

variable [Ladder]

lemma arm (hf : Framed d (X.cons s y) F u) (hg : Framed d (X.cons t y) U v)
    (hp : Ev (0 < (normLine d s t y F U).rotation.det)) :
    Arm (normLine d s t y F U) u v where
  src := hf.bounded (h.law.clear.sound h.start)
  dst := hg.bounded (h.law.clear.sound h.finish)
  ok := h.oriented hf hg (.all (Real.exp_pos _)) hp
  gain := (h.law.gain_mag h.start h.finish).congr (.all (mul_comm _ _))
  E := h.E

lemma damps (gap : K.Lo 0.5 (Real.exp (t-s)))
    (hf : Framed d (X.cons s y) F u) (hg : Framed d (X.cons t y) U v)
    (hp : Ev (0 < (normLine d s t y F U).rotation.det))
    {x : ℋ (Ten ℂ)} (hx : K.Bd 0.001 x) :
    K.Bd (-1) ((normLine d s t y F U).splitter.debris ((normLine d s t y F U).send x)) := by
  let r : ℋ ℝ := (s+t)/2
  have hr := between (r := r) h.start h.finish (.all (by
    intro; unfold r; rw [Set.mem_uIcc]; grind only))
  have g : K.Lo 0.5 ((Real.exp (r-s)) ^ 2) := by
    apply gap.congr; evt []; rw [sq, ← Real.exp_add]; congr 1; unfold r; ring
  have g₁ : K.Lo 0.25 (Real.exp (r-s)) := by dominance only [g]
  have l : Leg d s r y := ⟨⟨h.law, h.start, hr⟩, h.wide, g₁⟩
  have k : Leg d r t y := ⟨⟨h.law, hr, h.finish⟩, h.wide, g₁.congr
    (.all (by intro; congr 1; unfold r; ring))⟩
  let V : ℋ (Mat 4) := slide d s r y F
  have det : Ev (0 < (normLine d s r y F V).rotation.det) :=
    (l.rot hf).mono fun e => by unfold V normLine; rw [e, Mat.det_one]; norm_num
  exact damping (s := normLine d r t y V U)
    (h.arm hf hg hp) (l.arm hf (l.slide_end hf) det) k.flag
    (.all rfl) (.all rfl) (.all rfl) (h.send_split V hr) l.C k.X_bd k.E hx

end Leg

/-! ## Smooth motion of near-end relays -/

abbrev Trip := ℝ × ℝ × X 3

def triple [Cur] (d : Duct) (f g : X 4 → Mat 4) (b : ℝ) (p : Trip) : Relay :=
  line d p.1 p.2.1 p.2.2 (f (X.cons p.1 p.2.2)) (g (X.cons p.2.1 p.2.2)) b

def rate [Cur] := K.val ^ (0.99 * a)

/-- Frame data at a gate, regular enough to read TT with good
symbol control at the near-end rates. -/
structure Tip (d : ℋ Duct) (q : ℋ (X 4)) (f : ℋ (X 4 → Mat 4)) (u : ℋ ℝ) : Prop extends
    Framed d q (f q) u where
  here : Duct.Here d q
  sound : Duct.Sound d G q gateRate gateRate
  sym : K.g.Sym ⊤ f q (fun _ => rate) 1

section Motion
open scoped Price

variable {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D ι]
variable {x : ℋ D} {c : ℋ (ι → ℝ)}
variable {f g : ℋ (X 4 → Mat 4)} {q : ℋ (D → X 4)}

lemma fits_cap (dq : K.g.Drift ⊤ q x c rate⁻¹) :
    K.g.Fits ⊤ q x c (Duct.cap gateRate gateRate) :=
  dq.fits fun i => by simp only [Duct.cap, ite_self, rate]; dominance only

lemma Tip.regular (h : Tip d (q x) f u) (dq : K.g.Drift ⊤ q x c rate⁻¹) :
    Regular (fun x => station d (q x) (f (q x))) x c where
  frame := h.sym.comp (dq.fits fun i => by unfold rate; dominance only)
  g := by
    have m := h.sound.metric.comp (fits_cap dq)
    apply Gauge.Sym.pi; intro i; induction i using Sym2.ind with
    | _ i j => exact (m.apply i).apply j

variable {p : ℋ (D → Trip)}
local notation "s₀" => Prod.fst (p x)
local notation "t₀" => Prod.fst (Prod.snd (p x))
local notation "y₀" => Prod.snd (Prod.snd (p x))

lemma fits_rates (hp : K.g.Drift ⊤ p x c rate⁻¹) :
    K.g.Fits ⊤ p x c (Duct.rates gateRate gateRate gateRate) :=
  hp.fits fun i => by rcases i with _ | (_ | _) <;> simp only [Duct.rates, rate] <;> dominance only

open scoped SymbolEst.Linear in
lemma journey_moves (hp : K.g.Drift ⊤ p x c rate⁻¹)
    (law : Duct.Delivery d frozenStar g0)
    (hf : Tip d (X.cons s₀ y₀) f u) (hg : Tip d (X.cons t₀ y₀) g v)
    (hb : K.g.Dom (b * Real.exp (t₀-s₀)) 1) :
    Moving (triple d f g b ∘ p) x c := by
  have ds : K.g.Drift ⊤ (fun y => X.cons (p y).1 (p y).2.2) x c rate⁻¹ := by est
  have dt : K.g.Drift ⊤ (fun y => X.cons (p y).2.1 (p y).2.2) x c rate⁻¹ := by est
  refine ⟨Tip.regular hf ds, Tip.regular hg dt, ?_, ?_⟩
  · exact ((hg.sound.par.comp (f := fun y => X.cons (p y).2.1 (p y).2.2)
      (fits_cap dt)).mm (hf.sound.par_inv.comp
      (f := fun y => X.cons (p y).1 (p y).2.2) (fits_cap ds))).mono
      (by rw [mul_one]; exact .refl)
  · have m := law.gain_sym hf.here hg.here (by linarith only [a_pos])
      le_rfl le_rfl hf.sound hg.sound
    exact ((Gauge.Sym.const Gauge.Dom.refl).mul (m.comp (f := p) (fits_rates hp))).mono hb

lemma Leg.sym [Ladder] (h : Leg d s₀ t₀ y₀)
    (hp : K.g.Drift ⊤ p x c rate⁻¹)
    (hf : Tip d (X.cons s₀ y₀) f u) (hg : Tip d (X.cons t₀ y₀) g v)
    (hb : K.g.Dom (b * Real.exp (t₀-s₀)) 1) :
    K.g.Sym ⊤ (fun y => (triple d f g b (p y)).E) x c (K.val ^ (0.000001 : ℝ)) := by
  have e := h.law.prop_sym h.start h.finish (by price) (by price)
    h.wide.clear h.wide.radius h.forward le_rfl le_rfl hf.sound hg.sound .red
  apply ((Gauge.Sym.const Gauge.Dom.refl).smul (e.comp (f := p) (fits_rates hp))).mono
  dsimp only [Duct.size]
  dominance only [hb]

lemma journey_quick
    (h : Journey d s t y)
    (hs : ∀ r : ℋ ℝ, Ev (r ∈ Set.uIcc s t) → Duct.Sound d G (X.cons r y) gateRate gateRate)
    (hd : ¬ K.Lo (-gateRate) (t-s)) :
    K.Bd 0 (line d s t y F U 1).E := by
  have e := (h.law.prop_sym_short h.start h.finish (by linarith only [a_pos]) le_rfl hs hd .red).val
  change K.g.Dom (d.prop .red frozenStar g0 s t y) 1 at e
  change K.Bd 0 ((1 : ℝ) • _)
  dominance only [e]

end Motion

/-! ## Remote printing from a birth tip -/

def tipFrame [Cur] (d : Duct) (P : Pad) := P.frame d ∘ d.emb

def stretched [Cur] (d : Duct) (P : Pad) (x : X 4) : Relay :=
  relay d P.sill.time (d.time x) (d.labels x) (P.seat d (d.labels x)) (remote d P x) 1

structure Printing (d : ℋ Duct) (P : ℋ Pad) (x : ℋ (X 4)) (u : ℋ ℝ) : Prop where
  inside : Duct.Inside d x
  law : Duct.Delivery d frozenStar g0
  tip : Tip d (X.cons P.sill.time (d.labels x)) (tipFrame d P) u

namespace Printing
variable {P : ℋ Pad} {x : ℋ (X 4)}
local notation "birth" => P.sill.time

omit [Epoch] in
lemma q_eq (d : Duct) (x : X 4) :
    X.cons (d.time x) (d.labels x) = d.back x := X.cons_tail _

variable (h : Printing d P x u)
include h

lemma journey : Journey d birth (d.time x) (d.labels x) :=
  ⟨h.law, h.tip.here, by simp_rw [q_eq]; exact h.inside.here⟩

lemma line_eq : Ev (stretched d P x =
    line d birth (d.time x) (d.labels x) (tipFrame d P (X.cons birth (d.labels x)))
      (slide d birth (d.time x) (d.labels x) (tipFrame d P (X.cons birth (d.labels x)))) 1) := by
  evt [h.inside.eq] with e
  unfold stretched line station
  rw [q_eq, e]; rfl

lemma oriented : Ev (Oriented (stretched d P x) u u) := by
  evrw [h.line_eq]
  exact h.journey.slide_ok h.tip.toFramed (.all zero_lt_one)

lemma weight (ht : K.Mag 0 (Real.exp (d.time x - birth))) :
    ∃ c : ℋ ℂ, K.Mag 0 c ∧ Ev (∀ i, (stretched d P x).weight i = c) := by
  have r : Ev ((stretched d P x).rotation = Mat.one 2) := by
    evrw [h.line_eq]
    exact h.journey.rot h.tip.toFramed
  refine ⟨↑(stretched d P x).gain, ?_, r.mono fun e i => by rw [Relay.weight, e, spin_one, mul_one]⟩
  have m := h.law.gain_mag h.journey.start h.journey.finish
  have a : K.Mag 0 (stretched d P x).gain := by
    apply (show K.Mag 0 _ from zero_add (0 : ℝ) ▸ m.mul ht).congr
    evt []; rw [mul_assoc, ← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, mul_comm]; rfl
  dominance only [a]

local notation "cost" => (fun _ : Fin 4 => K.val ^ z)
variable [Ladder]

omit [Ladder] in
lemma sound : Duct.Sound d G (d.back x) z z :=
  h.law.clear.sound h.inside.here

open scoped SymbolEst.Linear in
lemma frame : K.g.Sym ⊤ (fun x => (remote d P x).F) x cost 1 := by
  have db : K.g.Drift ⊤ d.back x cost (K.val ^ (-z)) := by
    evrw [← h.inside.eq]; exact h.sound.back_drift
  have dl : K.g.Drift ⊤ (fun x => X.cons birth (d.labels x)) x cost rate⁻¹ := by
    unfold rate Duct.labels
    est
  dsimp only [remote, Duct.parallel]
  simp only [q_eq]
  let b : ℋ (X 4 → X 4) := fun x => X.cons birth (d.labels x)
  have m := ((h.sound.par.comp (f := d.back) (db.fits fun i => by
    simp only [Duct.cap, ite_self]; dominance only)).mm
      (h.tip.sound.par_inv.comp (f := b) (fits_cap dl))).mm
    (h.tip.sym.comp (f := b) (dl.fits fun i => by unfold rate; dominance only))
  exact m.mono (by dominance only)

lemma e : K.g.Sym ⊤ (fun x => (remote d P x).e) x cost 1 := by
  unfold Stage.e; est [h.frame]

lemma n : K.g.Sym ⊤ (fun x => (remote d P x).n) x cost 1 := by
  have m : K.Mag 0 ((remote d P x).p ⬝ᵥ (remote d P x).F.tp 3) := by
    have e := h.oriented.mono fun h => h.dst.last
    change Ev ((remote d P x).p ⬝ᵥ (remote d P x).F.tp 3 = u⁻¹) at e
    evrw [e]; dominance only [h.tip.mag]
  have p : K.g.Sym ⊤ (fun x => (remote d P x).p) x cost 1 := by
    evrw [← h.inside.eq]; exact h.sound.world le_rfl h.sound.cov_pull
  have q : K.g.Sym ⊤ (fun x => (remote d P x).p ⬝ᵥ (remote d P x).F.tp 3) x cost 1 := by est [h.frame]
  exact ((q.inv (by dominance only [m]) m.2.ne_zero).smul (h.frame.tp.apply 3)).mono
    (by dominance only)

end Printing

theorem remoteLaw [Ladder] {p : ℋ Port} {j : ℋ ℤ} {x : ℋ (X 4)}
    (h : Printing (duct p j) (here p j) x u)
    (ht : K.Mag 0 (Real.exp ((duct p j).time x - (here p j).sill.time))) : RemoteLaw p j x where
  e := h.e
  n := h.n
  basis := h.oriented.mono fun h => h.dst.basisOK
  polar := h.oriented.mono fun h => h.polar
  weight := h.weight ht

/-! ## Short excursions about a pad -/

lemma rapid_change {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℋ (ℝ → A)}
    (hd : H.Bd (-0.997) (t-s))
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Set.uIcc s t) →
      K.g.Sym ⊤ f r (fun _ => rate) 1) :
    H.Bd (-0.005) (f t - f s) := by
  have m : K.g.Dom (f t - f s) ((1 * K.val ^ (0.99 * a)) * ‖t-s‖) := by
    refine Gauge.dom_segment fun r hr => ?_
    have g := hf r (by simpa only [segment_eq_uIcc] using hr)
    exact ⟨g.uc.diff le_top, fun i => (g.pd (l := 0) i le_top).val⟩
  dominance only [m, hd]

/-- Short excursion about a gate end: a move with Tip control throughout. -/
structure Hop (d : ℋ Duct) (s t : ℋ ℝ) (y : ℋ (X 3)) (f : ℋ (X 4 → Mat 4)) : Prop where
  law : Duct.Delivery d frozenStar g0
  tips : ∀ r : ℋ ℝ, Ev (r ∈ Set.uIcc s t) → ∃ u, Tip d (X.cons r y) f u
  width : H.Bd (-0.997) (t-s)

namespace Hop

variable {f : ℋ (X 4 → Mat 4)}
local notation "hop" => (triple d f f 1)
local notation "reach" => (Set.uIcc s t)

variable (h : Hop d s t y f)
include h

lemma exp {r : ℋ ℝ} (hr : Ev (r ∈ reach)) :
    K.g.Dom (1 * Real.exp (r-s)) 1 := by
  have w : Ev (|t-s| ≤ 1) := by dominance only [h.width]
  have : Ev (‖Real.exp (r-s)‖ ≤ Real.exp 1) := by
    evt [w, hr] with b m
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (le_abs_self _).trans ((Set.abs_sub_left_of_mem_uIcc m).trans b)
  dominance only [this]

open scoped SymbolEst.Linear in
lemma slice {r : ℋ ℝ} (hr : Ev (r ∈ reach)) :
    Moving (fun r => hop (s, r, y)) r (fun _ => rate) := by
  obtain ⟨_, l⟩ := h.tips s (.all Set.left_mem_uIcc)
  obtain ⟨_, k⟩ := h.tips r hr
  exact journey_moves (p := fun r => (s, r, y)) (by unfold rate; est) h.law l k (h.exp hr)

lemma diagonal :
    Ev ((hop (s, s, y)).rotation = Mat.one 2 ∧ (hop (s, s, y)).weight = 1) := by
  obtain ⟨_, l⟩ := h.tips s (.all Set.left_mem_uIcc)
  evt [l.frame, l.sound.works, h.law.flux_pos l.here] with f₀ w p
  have e := w.transport w rfl
  rw [Ray.transport_self] at e
  have r : (hop (s, s, y)).rotation = Mat.one 2 := by
    dsimp only [Relay.rotation, triple, line, relay, Duct.parallel]
    rw [← e]
    ext i j; unfold turn; rw [Mat.one_mv]; exact f₀.basisOK.frame i j
  refine ⟨r, funext fun i => ?_⟩
  rw [Relay.weight, r, spin_one]
  simp [triple, line, relay, Duct.gain, p.ne']

lemma identity : H.Bd (-0.0001) ((hop (s, t, y)).weight - 1) := by
  apply ((rapid_change (f := fun t => (hop (s, t, y)).weight)
    h.width (fun _ hr => (h.slice hr).weight)).mono (by norm_num)).congr
  exact h.diagonal.mono fun e => by rw [e.2]

lemma det : Ev (0 < (hop (s, t, y)).rotation.det) := by
  have m := rapid_change (f := fun t => (hop (s, t, y)).rotation.det)
    h.width (fun _ hr => by est [(h.slice hr).rotation])
  evrw [h.diagonal.mono fun e => e.1] at m
  simp_rw [Mat.det_one] at m
  have : Ev (|(hop (s, t, y)).rotation.det - 1| < 1) := by dominance only [m]
  exact this.mono fun e => by linarith only [(abs_lt.mp e).1]

lemma passing : Relay.Passing (hop (s, t, y)) 0 := by
  obtain ⟨_, l⟩ := h.tips s (.all Set.left_mem_uIcc)
  obtain ⟨_, k⟩ := h.tips t (.all Set.right_mem_uIcc)
  have j : Journey d s t y := ⟨h.law, l.here, k.here⟩
  have hd : ¬ K.Lo (-gateRate) (t-s) := by dominance only [h.width]
  have E : K.Bd 0 (hop (s, t, y)).E := journey_quick j
    (fun r m => (h.tips r m).choose_spec.sound) hd
  exact ⟨(j.oriented l.toFramed k.toFramed (.all zero_lt_one) h.det).mono fun h => h.polar,
    fun hx => bd_send E hx⟩

open scoped SymbolEst.Linear in
lemma weight :
    K.g.Sym ⊤ (fun p => (hop p).weight) (s, t, y) (fun _ => H.val ^ (0.995 : ℝ)) 1 := by
  obtain ⟨_, l⟩ := h.tips s (.all Set.left_mem_uIcc)
  obtain ⟨_, k⟩ := h.tips t (.all Set.right_mem_uIcc)
  apply Moving.weight (l := hop)
  exact journey_moves (b := 1) (p := fun p => p) (by unfold rate; est) h.law l k
    (h.exp (.all Set.right_mem_uIcc))

end Hop

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Rail
