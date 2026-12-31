module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Shared
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic

/-!
# Algebra of normalized encoding

Coding (`encode`, `code`) and inverse, `Adapted` characterization,
spin weights, and solving for tangent vectors (`liftN`) from prescribed
coframe and vertical components when nondegenerate. The normalization
and meaning for AP solutions are checked later (`coded_vacuum_iff`).

Throughout the seam, `[local irreducible]` is useful in particular
to control which atoms participate in ring computations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam

set_option autoImplicit false

noncomputable section

open scoped AP.CR AP.Reg

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open AP hiding Pt
open AP.Bundle

/-! ## Coding the cylinder unknowns by normalized forms

The cylinder coordinates are (t,x,u), corresponding to affine
coordinates v=exp t, w=x/v. A cylinder state is the AP state zoomed
by v as usual. Its code consists of

* a pair (A,N) of matrix-valued 1-forms: connection, and physical
  solder form divided by v;
* the physical Weyl spinor times v².

Here we give pointwise conversions independent of t. We only work
where x is close to 1.
-/

@[expose] public section Code

abbrev MatForm := Pt →L[ℝ] M2
abbrev Forms := MatForm × MatForm
abbrev Code := Forms × W

def onFiber (u : Q) : AP.Pt := (0, u)
def delta (x : ℝ) : Form := dwf - x • dvf

/-- Normalized radial value for the coframe. -/
def radialN (x : ℝ) : M2 := mat 0 0 0 (x⁻¹ ^ 2 : ℝ)

/-- Constraints characterizing encoded pairs. -/
structure Adapted (x : ℝ) (u : Q) (f : Forms) : Prop where
  trace d : (f.1 d).tr = 0
  herm d : (f.2 d).star = f.2 d
  top (d : Pt) : (f.2 d).a = d.t
  radA : f.1 dw = 0
  radN : f.2 dw = radialN x
  vertA c : f.1 (vertical (onFiber u) c) = -Weight.vert c
  vertN c : f.2 (vertical (onFiber u) c) = 0

variable (x : ℝ) (u : Q)

/- Intermediate representation: forms (a,b,c,t,q). -/

abbrev Five := Form × Form × Form × Form × Form

def toFive (s : Conn) : Five :=
  let g := form (onFiber u)
  (g s.a, g s.b, g s.c, g s.t, g s.q)

def fromFive (r : Five) : Conn :=
  let g := readRow (onFiber u)
  Conn.mk (g r.1) (g r.2.1) (g r.2.2.1) (g r.2.2.2.1) (g r.2.2.2.2)

def join (r : Five) : Forms :=
  let a := r.1
  let b := r.2.1
  let c := r.2.2.1
  let t := r.2.2.2.1
  let q := r.2.2.2.2
  let diag := a + omega (onFiber u)
  let z := t - x⁻¹ • b
  let y := q + x⁻¹ • (a + cc a) + x⁻¹ ^ 2 • delta x
  (M2.packL diag b c (-diag), M2.packL dvf z (cc z) y)

def split (f : Forms) : Five :=
  let a := M2.aL.comp f.1 - omega (onFiber u)
  let b := M2.bL.comp f.1
  let c := M2.cL.comp f.1
  let t := M2.bL.comp f.2 + x⁻¹ • b
  let q := M2.dL.comp f.2 - x⁻¹ • (a + cc a) - x⁻¹ ^ 2 • delta x
  (a, b, c, t, q)

def encode (s : Conn) : Forms := join x u (toFive u s)
def decode (f : Forms) : Conn := fromFive u (split x u f)

/-- Apply powers of x to convert the zoomed ψ's. Use again with
x⁻¹ for the inverse. -/
def weigh (w : W) : W := fun j => (x : ℂ) ^ (j.val + 1) * w j

def code (s : State) : Code := (encode x u s.conn, weigh x s.psi)
def uncode (f : Code) : State := State.ofConn (decode x u f.1) (weigh x⁻¹ f.2)

variable {x u}

structure Valid (x : ℝ) (u : Q) : Prop where
  x : x ≠ 0
  u : u ≠ 0

breg cd_t [Pt] : Pt.t := by intros; unfold Pt.t; ap_reg
breg cd_x [Pt] : Pt.x := by intros; unfold Pt.x; ap_reg
breg cd_q [Pt] : Pt.q := by intros; unfold Pt.q; ap_reg
breg cd_onFiber [Q] : onFiber := by intros; unfold onFiber; ap_reg

breg cd_radialN [ℝ] : radialN if (fun x : ℝ => x ≠ 0) := by
  intros; unfold radialN; ap_reg
  assumption

breg cd_weigh [ℝ, W] : weigh := by intros; unfold weigh; ap_reg

breg cd_encode [ℝ, Q, Conn] : encode if (fun x u (_ : Conn) => Valid x u) := by
  intros; rename_i h
  unfold encode join toFive delta
  ap_reg <;> first | exact h.x | exact h.u

breg cd_decode [ℝ, Q, Forms] : decode if (fun x u (_ : Forms) => Valid x u) := by
  intros; rename_i h
  unfold decode fromFive split delta
  ap_reg <;> first | exact h.x | exact h.u

breg cd_code [ℝ, Q, State] : code if (fun x u (_ : State) => Valid x u) := by
  intros; rename_i h
  unfold code
  ap_reg; exact h

breg cd_uncode [ℝ, Q, Code] : uncode if (fun x u (_ : Code) => Valid x u) := by
  intros; rename_i h
  unfold uncode
  ap_reg <;> first | exact h | exact h.x

end Code

/-! ## Characterization of AP-gauge form pairs -/

section Decode

variable {x : ℝ} {u : Q}

section

attribute [local irreducible] omega

lemma split_join (x u r) : split x u (join x u r) = r := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    refine ContinuousLinearMap.ext fun d => ?_ <;> apring

lemma join_split {f : Forms} (h : Adapted x u f) :
    join x u (split x u f) = f := by
  refine Prod.ext ?_ ?_ <;> refine ContinuousLinearMap.ext fun d => ?_
  · apring [h.trace d]
  · apring [h.top d, h.herm d]

end

lemma from_to (hu : u ≠ 0) (s) : fromFive u (toFive u s) = s := by
  have hu' : (onFiber u).u ≠ 0 := hu
  simp only [fromFive, toFive, readRow_form hu']
  exact Conn.mk_self s

def evalFive (r : Five) (d : Pt) :=
  (r.1 d, r.2.1 d, r.2.2.1 d, r.2.2.2.1 d, r.2.2.2.2 d)

/-- Constraints characterizing intermediate quintuples:
radial gauge, horizontal, q real. -/
structure Clean (u : Q) (r : Five) : Prop where
  rad : evalFive r dw = 0
  vert c : evalFive r (vertical (onFiber u) c) = 0
  real d : conj (r.2.2.2.2 d) = r.2.2.2.2 d

lemma clean_to (u s) : Clean u (toFive u s) where
  rad := by simp only [evalFive, toFive, form_dw]; rfl
  vert c := by simp only [evalFive, toFive, form_vertical]; rfl
  real d := by
    change cc (form (onFiber u) s.q) d = _
    rw [← form_rc, Conn.rc_q]
    rfl

lemma to_from {r : Five} (hu : u ≠ 0) (h : Clean u r) : toFive u (fromFive u r) = r := by
  have hu' : (onFiber u).u ≠ 0 := hu
  rcases r with ⟨a, b, c, t, q⟩
  obtain ⟨hr, hv, hq⟩ := h
  simp only [evalFive, Prod.mk_eq_zero] at hr hv
  have eq := form_readRow hu' (A := q) (fun z => (hv z).2.2.2.2)
  have real : rc (readRow (onFiber u) q) = readRow (onFiber u) q := by
    apply form_injective hu'
    rw [form_rc, eq]
    exact ContinuousLinearMap.ext hq
  have r3 (A : Form) : readRow (onFiber u) A 3 = A dw := rfl
  simp only [fromFive, toFive, Conn.mk_a, Conn.mk_b, Conn.mk_c, Conn.mk_t, Conn.mk_q, real,
    r3, hr, form_readRow hu' (A := a) (fun z => (hv z).1),
    form_readRow hu' (A := b) (fun z => (hv z).2.1),
    form_readRow hu' (A := c) (fun z => (hv z).2.2.1),
    form_readRow hu' (A := t) (fun z => (hv z).2.2.2.1), eq]

lemma omega_dw (p : AP.Pt) : omega p dw = 0 :=
  (aForm p.u).map_zero

section

attribute [local irreducible] omega

lemma clean_split {f : Forms} (hu : u ≠ 0) (h : Adapted x u f) :
    Clean u (split x u f) where
  rad := by apring [h.radA, h.radN, omega_dw (onFiber u)]
  vert c := by apring [h.vertA c, h.vertN c, omega_vertical (p := onFiber u) hu c]
  real d := by apring [h.herm d]

lemma adapted_join (x : ℝ) {r : Five} (hu : u ≠ 0) (h : Clean u r) :
    Adapted x u (join x u r) where
  trace d := by apring
  herm d := by apring [h.real d]
  top d := rfl
  radA := by apring [h.rad, omega_dw (onFiber u)]
  radN := by apring [h.rad]
  vertA c := by apring [h.vert c, omega_vertical (p := onFiber u) hu c]
  vertN c := by apring [h.vert c]

end

public section

lemma adapted_encode (x : ℝ) (hu : u ≠ 0) (s) : Adapted x u (encode x u s) :=
  adapted_join x hu (clean_to _ _)

lemma decode_encode (x : ℝ) (hu : u ≠ 0) (s) :
    decode x u (encode x u s) = s := by
  rw [decode, encode, split_join, from_to hu]

lemma encode_decode {f : Forms} (hu : u ≠ 0) (h : Adapted x u f) :
    encode x u (decode x u f) = f := by
  rw [encode, decode, to_from hu (clean_split hu h), join_split h]

lemma weigh_weigh (x y w) : weigh x (weigh y w) = weigh (x * y) w := by
  ext i : 1
  simp [weigh, mul_pow, mul_assoc]

@[simp] lemma weigh_one (w) : weigh 1 w = w := by ext i : 1; simp [weigh]

lemma uncode_code (h : Valid x u) (s) : uncode x u (code x u s) = s := by
  simp only [uncode, code, decode_encode x h.u, weigh_weigh, inv_mul_cancel₀ h.x, weigh_one]
  rfl

lemma code_uncode (h : Valid x u) {f : Code} (ha : Adapted x u f.1) :
    code x u (uncode x u f) = f := by
  refine Prod.ext (encode_decode h.u ha) ?_
  change weigh x (weigh x⁻¹ f.2) = _
  rw [weigh_weigh, mul_inv_cancel₀ h.x, weigh_one]

end
end Decode

/-! ## Spin equivariance of the encoding -/

@[expose] public section Spin

/-- Turn a spatial point (or tangent). -/
def swing (c : ℂ) (p : Pt) : Pt := AP.Pt.turn c p

def swingL (c : ℂ) : Pt →L[ℝ] Pt :=
  fdCLM (swing c) (by intros; apring) (by intros; apring)

variable {c : ℂ}

open AP.Bundle.Weight

lemma swing_surj (hc : c ≠ 0) : Function.Surjective (swing c) :=
  fun p => ⟨swing c⁻¹ p, AP.Pt.turn_turn_inv p hc⟩

structure Turns (c : ℂ) (f g : Code) : Prop where
  A d : g.1.1 (swing c d) = act (rot c) (f.1.1 d)
  N d : g.1.2 (swing c d) = act (rot c) (f.1.2 d)
  W : g.2 = weyl (rot c) f.2

lemma Turns.unique (hc : c ≠ 0) {f g g' : Code} (h : Turns c f g) (h' : Turns c f g') :
    g = g' := by
  refine Prod.ext (Prod.ext ?_ ?_) (h.W.trans h'.W.symm)
  · exact ContinuousLinearMap.ext <| (swing_surj hc).forall.mpr (fun d => by rw [h.A, h'.A])
  · exact ContinuousLinearMap.ext <| (swing_surj hc).forall.mpr (fun d => by rw [h.N, h'.N])

section

attribute [local irreducible] omega form rot Conn.turn Conn.a Conn.b Conn.c Conn.t Conn.q

lemma turns_encode (hc : c ≠ 0) (x : ℝ) (u : Q) (s : Conn) (d : Pt) :
    (encode x (c • u) (s.turn c)).1 (swing c d) = act (rot c) ((encode x u s).1 d) ∧
    (encode x (c • u) (s.turn c)).2 (swing c d) = act (rot c) ((encode x u s).2 d) := by
  have H (j : ℤ) (r r' : Row) (h : r' = turn j c r) :
      rot c ^ j * form (onFiber u) r d = form (onFiber (c • u)) r' (swing c d) := by
    subst r'; exact (form_turn j hc (onFiber u) r d).symm
  have ha1 := H 0 s.a (s.turn c).a (funext (s.turn_a c))
  have hb1 := H 1 s.b (s.turn c).b (funext (s.turn_b c))
  have hc1 := H (-1) s.c (s.turn c).c (funext (s.turn_c c))
  have ht1 := H 1 s.t (s.turn c).t (funext (s.turn_t c))
  have hq1 := H 0 s.q (s.turn c).q (funext (s.turn_q c))
  rw [zpow_zero] at ha1 hq1
  rw [zpow_one] at hb1 ht1
  rw [zpow_neg, zpow_one, ← conj_rot] at hc1
  have hw : omega (onFiber u) d = omega (onFiber (c • u)) (swing c d) :=
    (omega_turn hc (onFiber u) d).symm
  constructor
  · apring [ha1, hb1, hc1, hw]
  · apring [ha1, hb1, ht1, hq1]

end

lemma turns_code (hc : c ≠ 0) (x u s) :
    Turns c (code x u s) (code x (c • u) (s.turn c)) where
  A d := (turns_encode hc x u s.conn d).1
  N d := (turns_encode hc x u s.conn d).2
  W := by
    funext j
    rw [weyl_apply (rot_unit hc)]
    exact mul_left_comm _ _ _

lemma turn_of_code (hc : c ≠ 0) {x u} (hv : Valid x u) {s s' : State}
    (h : Turns c (code x u s) (code x (c • u) s')) :
    s' = s.turn c := by
  have hv' : Valid x (c • u) := ⟨hv.x, smul_ne_zero hc hv.u⟩
  have eq := Turns.unique hc h (turns_code hc x u s)
  exact (Function.LeftInverse.injective (uncode_code hv')) eq

end Spin

/-! ## Lifting prescribed coframe components to tangent vectors -/

@[expose] public section Lift

def zr (x : ℝ) (s : Conn) : Row := (State.ofConn s 0).z x
def kr (x : ℝ) (s : Conn) : Row := (State.ofConn s 0).k x
def det (x : ℝ) (s : Conn) := (State.ofConn s 0).det x

/-- Evaluate a row with zero last component. -/
def head3 (r : Row) (t : ℝ) (z : ℂ) : ℂ :=
  r 0 * t + r 1 * z + r 2 * conj z

def evalA (s : Conn) (t : ℝ) (z w : ℂ) : M2 :=
  let a := head3 s.a t z + w
  mat a (head3 s.b t z) (head3 s.c t z) (-a)

/-- Evaluate N; d stands for dx - x dt. -/
def evalN (x : ℝ) (s : Conn) (t d : ℝ) (z : ℂ) : M2 :=
  let b := x⁻¹ • head3 (zr x s) t z
  mat t b (conj b) ((d * x⁻¹ ^ 2 : ℝ) + x⁻¹ • head3 (kr x s) t z)

section
attribute [local irreducible] zForm aForm

lemma encode_A (x u s) (d : Pt) :
    (encode x u s).1 d = evalA s d.t (zForm u d.q) (aForm u d.q) := by apring

lemma encode_N {x : ℝ} (hx : x ≠ 0) (u s) (d : Pt) :
    (encode x u s).2 d = evalN x s d.t (d.x - x * d.t) (zForm u d.q) := by
  apring [mul_inv_cancel₀ hx]

end

/-- Invert head3 at given t for the angular coframe row. -/
def solveZ (x : ℝ) (s : Conn) (t : ℝ) (y : ℂ) : ℂ :=
  let z := zr x s
  let b := y - z 0 * t
  (det x s)⁻¹ • (conj (z 1) * b - z 2 * conj b)

def assembleQ (u : Q) (z c : ℂ) : Q :=
  c • u + ((Real.sqrt 2 : ℂ) * z) • horiz u

/-- Solve N(v) = Y, vert(v) = c. -/
def liftN (x : ℝ) (u : Q) (s : Conn) (Y : M2) (c : ℂ) : Pt :=
  let t := Y.a.re
  let z := solveZ x s t (x * Y.b)
  let d := x ^ 2 * Y.d.re - x * (head3 (kr x s) t z).re
  ((t, d + x * t), assembleQ u z c)

lemma det_eq (x s) :
    det x s = Complex.normSq (zr x s 1) - Complex.normSq (zr x s 2) := rfl

lemma kr_rc (x s) : rc (kr x s) = kr x s := State.rc_k ..

variable {x : ℝ} {s : Conn} {u : Q}

section
attribute [local irreducible] zr kr det

lemma head_solveZ (h : det x s ≠ 0) (t y) :
    head3 (zr x s) t (solveZ x s t y) = y := by
  apring [mul_inv_cancel₀ h, det_eq x s]

lemma solveZ_head (h : det x s ≠ 0) (t z) :
    solveZ x s t (head3 (zr x s) t z) = z := by
  apring [mul_inv_cancel₀ h, det_eq x s]

end

lemma vert_assembleQ (hu : u ≠ 0) (z c) : vertForm u (assembleQ u z c) = c := by
  rw [assembleQ, map_add, vertForm_vertical hu, vertForm_horiz, add_zero]

lemma z_assembleQ (hu : u ≠ 0) (z c) : zForm u (assembleQ u z c) = z := by
  rw [assembleQ, map_add, zForm_vertical, zero_add, zForm_horiz hu]
  exact mul_div_cancel_left₀ _ spin_sqrt_ne

lemma liftN_vert (x s Y c) (hu : u ≠ 0) : vertForm u (liftN x u s Y c).q = c :=
  vert_assembleQ hu _ _

section
attribute [local irreducible] zr kr solveZ zForm

lemma liftN_right (hv : Valid x u) (h : det x s ≠ 0) {Y : M2} (hY : Y.star = Y) (c) :
    (encode x u s).2 (liftN x u s Y c) = Y := by
  rw [encode_N hv.x]
  dsimp only [liftN, Pt.t, Pt.x, Pt.q, evalN]
  rw [z_assembleQ hv.u, head_solveZ h]
  apring [mul_inv_cancel₀ hv.x, kr_rc x s, hY]

lemma liftN_left (hv : Valid x u) (h : det x s ≠ 0) (v : Pt) :
    liftN x u s ((encode x u s).2 v) (vertForm u v.q) = v := by
  rw [encode_N hv.x]
  dsimp only [liftN, evalN, mat, M2.a, M2.b, M2.d, Complex.ofReal_re]
  have hx (y : ℂ) : x * (x⁻¹ • y) = y := by apring [mul_inv_cancel₀ hv.x]
  rw [hx, solveZ_head h]
  exact Prod.ext (Prod.ext rfl (by apring [mul_inv_cancel₀ hv.x])) (vert_z_decomp hv.u v.q)

end

variable {c : ℂ}

lemma det_turn (hc : c ≠ 0) (x) (s : Conn) : det x (s.turn c) = det x s :=
  State.turn_det hc (State.ofConn s 0) x

lemma zr_turn (hc : c ≠ 0) (x) (s : Conn) (i) :
    zr x (s.turn c) i = rot c ^ (1 + wt i) * zr x s i :=
  State.turn_z hc (State.ofConn s 0) x i

lemma kr_turn (hc : c ≠ 0) (x) (s : Conn) (i) :
    kr x (s.turn c) i = rot c ^ wt i * kr x s i := by
  rw [← zero_add (wt i)]
  exact State.turn_k hc (State.ofConn s 0) x i

lemma liftN_swing (hc : c ≠ 0) (hv : Valid x u) (h : det x s ≠ 0)
    {Y : M2} (hY : Y.star = Y) (v) :
    liftN x (c • u) (s.turn c) (Weight.act (rot c) Y) v = swing c (liftN x u s Y v) := by
  let d := liftN x u s Y v
  have hv' : Valid x (c • u) := ⟨hv.x, smul_ne_zero hc hv.u⟩
  have h' : det x (s.turn c) ≠ 0 := by rwa [det_turn hc]
  have hq : vertForm (c • u) (swing c d).q = v :=
    (vertForm_smul hc u d.q).trans (liftN_vert _ _ _ _ hv.u)
  have eq := liftN_left hv' h' (swing c d)
  rw [hq, (turns_encode hc x u s d).2, liftN_right hv h hY] at eq
  exact eq

breg cd_zr [ℝ, Conn] : zr := by intros; unfold zr; ap_reg
breg cd_kr [ℝ, Conn] : kr := by intros; unfold kr; ap_reg
breg cd_det [ℝ, Conn] : det := by intros; unfold det; ap_reg
breg cd_head3 [Row, ℝ, ℂ] : head3 := by intros; unfold head3; ap_reg
breg cd_evalA [Conn, ℝ, ℂ, ℂ] : evalA := by intros; unfold evalA; ap_reg

breg cd_evalN [ℝ, Conn, ℝ, ℝ, ℂ] : evalN
    if (fun x _ _ _ _ => x ≠ 0) := by
  intros; unfold evalN; ap_reg
  assumption

breg cd_solveZ [ℝ, Conn, ℝ, ℂ] : solveZ
    if (fun x s _ _ => det x s ≠ 0) := by
  intros; unfold solveZ; ap_reg
  assumption

breg cd_assembleQ [Q, ℂ, ℂ] : assembleQ := by
  intros; unfold assembleQ horiz; ap_reg

breg cd_liftN [ℝ, Q, Conn, M2, ℂ] : liftN
    if (fun x _ s _ _ => det x s ≠ 0) := by
  intros; unfold liftN; ap_reg
  assumption

end Lift

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam
