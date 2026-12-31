module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations

/-! # Pointwise lemmas for AP -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

/-! ## Point rotations -/

namespace Pt
variable (p : Pt) (c d : ℂ)

@[simp] theorem turn_fst : (p.turn c).1 = p.1 := rfl
@[simp] theorem turn_v : (p.turn c).v = p.v := rfl
@[simp] theorem turn_w : (p.turn c).w = p.w := rfl
@[simp] theorem turn_u : (p.turn c).u = c • p.u := rfl
@[simp] theorem turn_snd : (p.turn c).2 = c • p.2 := rfl
@[simp] theorem turn_one : p.turn 1 = p := Prod.ext rfl (one_smul _ _)

theorem turn_mul : p.turn (c * d) = (p.turn d).turn c := Prod.ext rfl (mul_smul _ _ _)
theorem turn_turn : (p.turn d).turn c = p.turn (c * d) := (p.turn_mul c d).symm

@[simp] theorem turn_inv_turn {c} (hc : c ≠ 0) : (p.turn c).turn c⁻¹ = p := by
  rw [turn_turn, inv_mul_cancel₀ hc, turn_one]

@[simp] theorem turn_turn_inv {c} (hc : c ≠ 0) : (p.turn c⁻¹).turn c = p := by
  rw [turn_turn, mul_inv_cancel₀ hc, turn_one]

theorem turn_ne {p : Pt} (hp : p.u ≠ 0) {c} (hc : c ≠ 0) :
    (p.turn c).u ≠ 0 := smul_ne_zero hc hp

end Pt

/-! ## Rows -/

@[simp] theorem flip_0 : flip 0 = 0 := rfl
@[simp] theorem flip_1 : flip 1 = 2 := rfl
@[simp] theorem flip_2 : flip 2 = 1 := rfl
@[simp] theorem flip_3 : flip 3 = 3 := rfl
@[simp] theorem wt_0 : wt 0 = 0 := rfl
@[simp] theorem wt_1 : wt 1 = -1 := rfl
@[simp] theorem wt_2 : wt 2 = 1 := rfl
@[simp] theorem wt_3 : wt 3 = 0 := rfl
@[simp] theorem wt_flip (i : Fin 4) : wt (flip i) = -wt i := by fin_cases i <;> rfl

section
variable (u v w : Row) (i : Fin 4)

@[simp] theorem rc_zero : rc 0 = 0 := funext fun _ => map_zero _
@[simp] theorem rc_neg : rc (-u) = -rc u := funext fun _ => map_neg _ _
@[simp] theorem rc_add : rc (u + v) = rc u + rc v := funext fun _ => map_add _ _ _
@[simp] theorem rc_sub : rc (u - v) = rc u - rc v := funext fun _ => map_sub _ _ _
@[simp] theorem rc_smul (c : ℂ) : rc (c • u) = conj c • rc u :=
  funext fun _ => map_mul _ _ _
@[simp] theorem rc_real_smul (c : ℝ) : rc (c • u) = c • rc u := by
  ext : 1; simp [rc]

theorem rc_apply : rc u i = conj (u (flip i)) := rfl

theorem rc_flip : rc u (flip i) = conj (u i) := by simp [rc]
theorem rc_0 : rc u 0 = conj (u 0) := rfl
theorem rc_1 : rc u 1 = conj (u 2) := rfl
theorem rc_2 : rc u 2 = conj (u 1) := rfl
theorem rc_3 : rc u 3 = conj (u 3) := rfl

theorem pair_comm : pair u v = pair v u := by simp [pair, mul_comm]

@[simp] theorem pair_zero_left : pair 0 v = 0 := by simp [pair]
@[simp] theorem pair_zero_right : pair u 0 = 0 := by rw [pair_comm, pair_zero_left]

theorem pair_add_left : pair (u + v) w = pair u w + pair v w := by
  simp only [pair, Pi.add_apply, add_mul]; abel

theorem pair_add_right : pair u (v + w) = pair u v + pair u w := by
  rw [pair_comm, pair_add_left, pair_comm v, pair_comm w]

theorem pair_smul_left (c : ℂ) (u v : Row) : pair (c • u) v = c * pair u v := by
  simp [pair, mul_assoc, mul_add]

theorem pair_smul_right (c : ℂ) (u v : Row) : pair u (c • v) = c * pair u v := by
  rw [pair_comm, pair_smul_left, pair_comm]

@[simp] theorem pair_neg_left : pair (-u) v = -pair u v := by
  simpa only [neg_one_smul, neg_one_mul] using pair_smul_left (-1) u v

@[simp] theorem pair_neg_right : pair u (-v) = -pair u v := by
  rw [pair_comm, pair_neg_left, pair_comm]

theorem pair_sub_left : pair (u - v) w = pair u w - pair v w := by
  simp [sub_eq_add_neg, pair_add_left]

theorem pair_sub_right : pair u (v - w) = pair u v - pair u w := by
  simp [sub_eq_add_neg, pair_add_right]

theorem pair_real_smul_left (c : ℝ) (u v : Row) : pair (c • u) v = c * pair u v := by
  simpa only [Complex.coe_smul] using pair_smul_left c u v

theorem pair_real_smul_right (c : ℝ) (u v : Row) : pair u (c • v) = c * pair u v := by
  rw [pair_comm, pair_real_smul_left, pair_comm]

@[simp] theorem pair_rc_rc : pair (rc u) (rc v) = conj (pair u v) := by
  simp only [pair, rc_0, rc_1, rc_2, rc_3, map_add, map_mul]
  rw [add_right_comm _ (conj (u 2) * _)]

theorem basis_apply (i j : Fin 4) : basis i j = if i = j then 1 else 0 := by simp [basis]

@[simp] theorem pair_basis_right : pair u (basis i) = u i := by
  fin_cases i <;> simp [pair, basis_apply]

@[simp] theorem pair_basis_left (i : Fin 4) (u : Row) : pair (basis i) u = u i := by
  rw [pair_comm, pair_basis_right]

@[simp] theorem rc_basis : rc (basis i) = basis (flip i) := by
  ext j : 1
  have : i = flip j ↔ flip i = j := ⟨fun h => by rw [h, flip_flip], fun h => by rw [← h, flip_flip]⟩
  simp [rc, basis_apply, this]

@[simp] theorem X_0 : X 0 = 0 := rfl
@[simp] theorem X_1 : X 1 = 0 := rfl
@[simp] theorem X_2 : X 2 = 0 := rfl
@[simp] theorem X_3 : X 3 = 1 := rfl
@[simp] theorem y_0 (l) : y l 0 = l := rfl
@[simp] theorem y_1 (l) : y l 1 = 0 := rfl
@[simp] theorem y_2 (l) : y l 2 = 0 := rfl
@[simp] theorem y_3 (l) : y l 3 = 0 := rfl

theorem X_basis : X = basis 3 := by ext i : 1; fin_cases i <;> rfl

@[simp] theorem rc_X : rc X = X := by rw [X_basis, rc_basis, flip_3]
@[simp] theorem rc_y (l) : rc (y l) = y l := by
  ext i : 1; fin_cases i <;> simp [rc]

@[simp] theorem pair_X_right : pair u X = u 3 := by rw [X_basis, pair_basis_right]
@[simp] theorem pair_X_left : pair X u = u 3 := by rw [X_basis, pair_basis_left]
theorem pair_y_left (l) (u) : pair (y l) u = l * u 0 := by simp [pair]
theorem pair_y_right (l) : pair u (y l) = l * u 0 := by rw [pair_comm, pair_y_left]

theorem wed_comm (j) : wed u v i j = -wed u v j i := by simp [wed]
@[simp] theorem wed_self : wed u v i i = 0 := sub_self _

@[simp] theorem toTriple_ofTriple (t : Triple) : toTriple (ofTriple t) = t := by
  ext i : 1; fin_cases i <;> rfl

@[simp] theorem ofTriple_toTriple {u : Row} (h : u 3 = 0) : ofTriple (toTriple u) = u := by
  ext i : 1
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact h.symm

end

/-! ## Constructors and accessors -/

namespace Conn
variable (s : Conn)

@[simp] theorem a_3 : s.a 3 = 0 := rfl
@[simp] theorem b_3 : s.b 3 = 0 := rfl
@[simp] theorem c_3 : s.c 3 = 0 := rfl
@[simp] theorem t_3 : s.t 3 = 0 := rfl
@[simp] theorem q_3 : s.q 3 = 0 := rfl

@[simp] theorem rc_q : rc s.q = s.q := by
  ext i : 1; fin_cases i <;> simp [rc, q]

section
variable {a b c t q : Row}

@[simp] theorem mk_a (h : a 3 = 0) : (mk a b c t q).a = a := ofTriple_toTriple h
@[simp] theorem mk_b (h : b 3 = 0) : (mk a b c t q).b = b := ofTriple_toTriple h
@[simp] theorem mk_c (h : c 3 = 0) : (mk a b c t q).c = c := ofTriple_toTriple h
@[simp] theorem mk_t (h : t 3 = 0) : (mk a b c t q).t = t := ofTriple_toTriple h

@[simp] theorem mk_q (h : q 3 = 0) (hr : rc q = q) : (mk a b c t q).q = q := by
  ext i : 1
  fin_cases i
  · exact Complex.conj_eq_iff_re.mp (congrFun hr 0)
  · rfl
  · exact congrFun hr 2
  · exact h.symm

end

@[simp] theorem mk_self : mk s.a s.b s.c s.t s.q = s := by
  simp only [mk, a, b, c, t, q, toTriple_ofTriple]; rfl

@[ext] theorem ext {s s' : Conn} (ha : s.a = s'.a) (hb : s.b = s'.b)
    (hc : s.c = s'.c) (ht : s.t = s'.t) (hq : s.q = s'.q) : s = s' := by
  rw [← mk_self s, ha, hb, hc, ht, hq, mk_self]

end Conn

namespace State
variable (s : State)

@[simp] theorem a_3 : s.a 3 = 0 := rfl
@[simp] theorem b_3 : s.b 3 = 0 := rfl
@[simp] theorem c_3 : s.c 3 = 0 := rfl
@[simp] theorem t_3 : s.t 3 = 0 := rfl
@[simp] theorem q_3 : s.q 3 = 0 := rfl

@[simp] theorem rc_q : rc s.q = s.q := s.conn.rc_q

theorem conn_a : s.conn.a = s.a := rfl
theorem conn_b : s.conn.b = s.b := rfl
theorem conn_c : s.conn.c = s.c := rfl
theorem conn_t : s.conn.t = s.t := rfl
theorem conn_q : s.conn.q = s.q := rfl

theorem ψ_of_lt {j} (h : j < 5) : s.ψ j = s.psi ⟨j, h⟩ := dite_eq_left h
theorem ψ_fin (j : Fin 5) : s.ψ j.val = s.psi j := s.ψ_of_lt j.isLt
theorem ψ_of_ge {j} (h : 5 ≤ j) : s.ψ j = 0 := dite_eq_right (Nat.not_lt.mpr h)

section
variable (d : Conn) (g : Fin 5 → ℂ)

@[simp] theorem ofConn_conn : (ofConn d g).conn = d := rfl
@[simp] theorem ofConn_psi : (ofConn d g).psi = g := rfl
@[simp] theorem ofConn_a : (ofConn d g).a = d.a := rfl
@[simp] theorem ofConn_b : (ofConn d g).b = d.b := rfl
@[simp] theorem ofConn_c : (ofConn d g).c = d.c := rfl
@[simp] theorem ofConn_t : (ofConn d g).t = d.t := rfl
@[simp] theorem ofConn_q : (ofConn d g).q = d.q := rfl
variable {d g}
@[simp] theorem ofConn_ψ {j} (h : j < 5) : (ofConn d g).ψ j = g ⟨j, h⟩ := ψ_of_lt _ h

end

section
variable (a b c t q : Row) (g : Fin 5 → ℂ)

@[simp] theorem mk_conn : (mk a b c t q g).conn = Conn.mk a b c t q := rfl
@[simp] theorem mk_psi : (mk a b c t q g).psi = g := rfl

variable {a b c t q g}

@[simp] theorem mk_a (h : a 3 = 0) : (mk a b c t q g).a = a := Conn.mk_a h
@[simp] theorem mk_b (h : b 3 = 0) : (mk a b c t q g).b = b := Conn.mk_b h
@[simp] theorem mk_c (h : c 3 = 0) : (mk a b c t q g).c = c := Conn.mk_c h
@[simp] theorem mk_t (h : t 3 = 0) : (mk a b c t q g).t = t := Conn.mk_t h

@[simp] theorem mk_q (h : q 3 = 0) (hr : rc q = q) :
    (mk a b c t q g).q = q := Conn.mk_q h hr

@[simp] theorem mk_ψ {j} (h : j < 5) : (mk a b c t q g).ψ j = g ⟨j, h⟩ := ψ_of_lt _ h

end

@[simp] theorem ofConn_self : ofConn s.conn s.psi = s := rfl
@[simp] theorem mk_self : mk s.a s.b s.c s.t s.q s.psi = s := by
  simp only [mk, a, b, c, t, q, Conn.mk_self, ofConn_self]

@[ext] theorem ext {s s' : State} (hc : s.conn = s'.conn) (hp : s.psi = s'.psi) : s = s' :=
  Prod.ext hc hp

theorem ext_ψ {s s' : State} (hc : s.conn = s'.conn)
    (hp : ∀ j, j < 5 → s.ψ j = s'.ψ j) : s = s' :=
  ext hc (funext fun j => (s.ψ_fin j).symm.trans ((hp j j.isLt).trans (s'.ψ_fin j)))

end State

/-! ## Linear maps -/

/-- Bundle a linear map between normed real spaces, using finite dimensionality
of the source. -/
def fdCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (f : E → F) (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (c : ℝ) x, f (c • x) = c • f x) : E →L[ℝ] F :=
  let L : E →ₗ[ℝ] F := ⟨⟨f, ha⟩, hs⟩
  ⟨L, L.continuous_of_finiteDimensional⟩

@[simp] theorem fdCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (f : E → F) (ha hs x) : fdCLM f ha hs x = f x := rfl

def rcL : Row →L[ℝ] Row := fdCLM rc rc_add (fun c u => rc_real_smul u c)
@[simp] theorem rcL_apply (u) : rcL u = rc u := rfl

def yL : ℝ →L[ℝ] Row :=
  fdCLM y
    (fun _ _ => funext fun i => by fin_cases i <;> simp)
    (fun _ _ => funext fun i => by fin_cases i <;> simp [Complex.real_smul])
@[simp] theorem yL_apply (l) : yL l = y l := rfl

def ofTripleL : Triple →L[ℝ] Row :=
  fdCLM ofTriple
    (fun _ _ => funext fun i => by fin_cases i <;> simp [ofTriple])
    (fun _ _ => funext fun i => by fin_cases i <;> simp [ofTriple])

def toTripleL : Row →L[ℝ] Triple :=
  fdCLM toTriple
    (fun _ _ => funext fun i => by fin_cases i <;> rfl)
    (fun _ _ => funext fun i => by fin_cases i <;> rfl)

@[simp] theorem ofTripleL_apply (t) : ofTripleL t = ofTriple t := rfl
@[simp] theorem toTripleL_apply (u) : toTripleL u = toTriple u := rfl

namespace Conn

theorem mk_add (a a' b b' c c' t t' q q' : Row) :
    mk (a + a') (b + b') (c + c') (t + t') (q + q') = mk a b c t q + mk a' b' c' t' q' :=
  Prod.ext (Prod.ext (toTripleL.map_add a a') (toTripleL.map_add b b'))
    (Prod.ext (Prod.ext (toTripleL.map_add c c') (toTripleL.map_add t t')) rfl)

theorem mk_smul (r : ℝ) (a b c t q : Row) :
    mk (r • a) (r • b) (r • c) (r • t) (r • q) = r • mk a b c t q :=
  Prod.ext (Prod.ext (toTripleL.map_smul r a) (toTripleL.map_smul r b))
    (Prod.ext (Prod.ext (toTripleL.map_smul r c) (toTripleL.map_smul r t))
      (Prod.ext (show (r • q 0).re = r • (q 0).re from by simp) rfl))

def mkL : (Row × Row × Row × Row × Row) →L[ℝ] Conn :=
  fdCLM (fun p => mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun _ _ => mk_add _ _ _ _ _ _ _ _ _ _) (fun _ _ => mk_smul _ _ _ _ _ _)

@[simp] theorem mkL_apply (p) : mkL p = mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := rfl

def aL : Conn →L[ℝ] Row :=
  fdCLM a (fun s t => ofTripleL.map_add s.1.1 t.1.1) (fun r s => ofTripleL.map_smul r s.1.1)
def bL : Conn →L[ℝ] Row :=
  fdCLM b (fun s t => ofTripleL.map_add s.1.2 t.1.2) (fun r s => ofTripleL.map_smul r s.1.2)
def cL : Conn →L[ℝ] Row :=
  fdCLM c (fun s t => ofTripleL.map_add s.2.1.1 t.2.1.1) (fun r s => ofTripleL.map_smul r s.2.1.1)
def tL : Conn →L[ℝ] Row :=
  fdCLM t (fun s t => ofTripleL.map_add s.2.1.2 t.2.1.2) (fun r s => ofTripleL.map_smul r s.2.1.2)

def qL : Conn →L[ℝ] Row :=
  fdCLM q
    (fun s t => funext fun i => by
      change quad (α := ℂ) (s.2.2.1 + t.2.2.1 : ℝ) (s.2.2.2 + t.2.2.2)
        (conj (s.2.2.2 + t.2.2.2)) 0 i = _
      fin_cases i <;> simp [q])
    (fun r s => funext fun i => by
      change quad (α := ℂ) (r • s.2.2.1 : ℝ) (r • s.2.2.2) (conj (r • s.2.2.2)) 0 i = _
      fin_cases i <;> simp [q, Complex.real_smul])

end Conn

-- Generate simp lemmas for linear accessors.

open Lean in
local macro "accessor " f:ident : command => do
  let g := mkIdentFrom f (f.getId.appendAfter "L")
  let ap := mkIdentFrom f (g.getId.appendAfter "_apply")
  let lam := fun s : String => mkIdentFrom f (f.getId.appendBefore (s ++ "_"))
  `(section
      @[simp] theorem $ap (s) : $g s = $f s := rfl
      @[simp] theorem $(lam "zero"):ident : $f 0 = 0 := ($g).map_zero
      @[simp] theorem $(lam "add"):ident (s t) : $f (s + t) = $f s + $f t :=
        ($g).map_add s t
      @[simp] theorem $(lam "neg"):ident (s) : $f (-s) = -$f s :=
        ($g).map_neg s
      @[simp] theorem $(lam "sub"):ident (s t) : $f (s - t) = $f s - $f t :=
        ($g).map_sub s t
      @[simp] theorem $(lam "smul"):ident (r : ℝ) (s) : $f (r • s) = r • $f s :=
        ($g).map_smul r s
    end)

namespace Conn
accessor a
accessor b
accessor c
accessor t
accessor q
end Conn

namespace State

def ofConnL : (Conn × (Fin 5 → ℂ)) →L[ℝ] State :=
  fdCLM (fun p => ofConn p.1 p.2) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem ofConnL_apply (p) : ofConnL p = ofConn p.1 p.2 := rfl

theorem mk_add (a a' b b' c c' t t' q q' : Row) (g g' : Fin 5 → ℂ) :
    mk (a + a') (b + b') (c + c') (t + t') (q + q') (g + g') =
      mk a b c t q g + mk a' b' c' t' q' g' :=
  ext (Conn.mk_add a a' b b' c c' t t' q q') rfl

theorem mk_smul (r : ℝ) (a b c t q : Row) (g : Fin 5 → ℂ) :
    mk (r • a) (r • b) (r • c) (r • t) (r • q) (r • g) = r • mk a b c t q g :=
  ext (Conn.mk_smul r a b c t q) rfl

def mkL : (Row × Row × Row × Row × Row × (Fin 5 → ℂ)) →L[ℝ] State :=
  fdCLM (fun p => mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (fun _ _ => mk_add _ _ _ _ _ _ _ _ _ _ _ _) (fun _ _ => mk_smul _ _ _ _ _ _ _)

@[simp] theorem mkL_apply (p) :
    mkL p = mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := rfl

def connL : State →L[ℝ] Conn := fdCLM conn (fun _ _ => rfl) (fun _ _ => rfl)
def psiL : State →L[ℝ] (Fin 5 → ℂ) := fdCLM psi (fun _ _ => rfl) (fun _ _ => rfl)

def aL : State →L[ℝ] Row := Conn.aL.comp connL
def bL : State →L[ℝ] Row := Conn.bL.comp connL
def cL : State →L[ℝ] Row := Conn.cL.comp connL
def tL : State →L[ℝ] Row := Conn.tL.comp connL
def qL : State →L[ℝ] Row := Conn.qL.comp connL

accessor conn
accessor psi
accessor a
accessor b
accessor c
accessor t
accessor q

def ψL (j : ℕ) : State →L[ℝ] ℂ :=
  fdCLM (fun s => s.ψ j)
    (fun _ _ => by by_cases h : j < 5 <;> simp [ψ, h])
    (fun _ _ => by by_cases h : j < 5 <;> simp [ψ, h])

@[simp] theorem ψL_apply (j s) : ψL j s = s.ψ j := rfl

@[simp] theorem zero_ψ (j) : (0 : State).ψ j = 0 := (ψL j).map_zero
@[simp] theorem add_ψ (s t : State) (j) : (s + t).ψ j = s.ψ j + t.ψ j := (ψL j).map_add _ _
@[simp] theorem sub_ψ (s t : State) (j) : (s - t).ψ j = s.ψ j - t.ψ j := (ψL j).map_sub _ _
@[simp] theorem neg_ψ (s : State) (j) : (-s).ψ j = -s.ψ j := (ψL j).map_neg _
@[simp] theorem smul_ψ (r : ℝ) (s : State) (j) :
    (r • s).ψ j = r • s.ψ j := (ψL j).map_smul _ _

end State

/-! ## Frame and dual frame -/

namespace State
variable (s : State) (w l : ℝ)

theorem z_row : s.z w = -s.b + (w : ℂ) • s.t := rfl
theorem k_row : s.k w = s.a + rc s.a + (w : ℂ) • s.q := rfl
theorem x_row : s.x w = X + (w : ℂ) • s.k w := rfl

@[simp] theorem rc_k : rc (s.k w) = s.k w := by
  rw [k_row, rc_add, rc_add, rc_rc, rc_smul, Complex.conj_ofReal, rc_q, add_comm (rc s.a)]
@[simp] theorem rc_x : rc (s.x w) = s.x w := by simp [x_row]

@[simp] theorem z_3 : s.z w 3 = 0 := by simp [z]
@[simp] theorem k_3 : s.k w 3 = 0 := by simp [k, rc_3]
@[simp] theorem x_3 : s.x w 3 = 1 := by simp [x]

@[simp] theorem Z_0 : s.Z w 0 = 0 := rfl

theorem Z_3 :
    s.Z w 3 = -(w : ℂ) * (s.k w 1 * s.Z w 1 + s.k w 2 * s.Z w 2) := rfl

@[simp] theorem pair_y_Z : pair (y l) (s.Z w) = 0 := by simp [pair_y_left]
@[simp] theorem pair_y_rcZ : pair (y l) (rc (s.Z w)) = 0 := by simp [pair_y_left, rc_0]

@[simp] theorem pair_x_Z : pair (s.x w) (s.Z w) = 0 := by
  rw [x_row, pair_add_left, pair_X_left, pair_smul_left, Z_3]
  simp [pair]

@[simp] theorem pair_x_rcZ : pair (s.x w) (rc (s.Z w)) = 0 := by
  rw [← rc_x, pair_rc_rc]; simp

@[simp] theorem pair_rcz_Z : pair (rc (s.z w)) (s.Z w) = 0 := by
  simp only [pair, Z_0, rc_1, rc_2, rc_3, z_3, map_zero, mul_zero, zero_mul, add_zero, zero_add]
  simp only [Z, quad_1, quad_2, ← mul_div_assoc, mul_neg, neg_div]
  rw [mul_comm (conj (s.z w 2)), add_neg_cancel]

@[simp] theorem pair_z_rcZ : pair (s.z w) (rc (s.Z w)) = 0 := by
  rw [← rc_rc (s.z w), pair_rc_rc]; simp

theorem pair_z_Z {s : State} {w} (h : s.det w ≠ 0) :
    pair (s.z w) (s.Z w) = 1 := by
  have hn : (s.det w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  simp only [pair, Z_0, z_3, mul_zero, zero_mul, add_zero, zero_add]
  simp only [Z, quad_1, quad_2, ← mul_div_assoc, ← add_div, mul_neg, Complex.mul_conj]
  rw [← sub_eq_add_neg, ← Complex.ofReal_sub]
  exact div_self hn

theorem Y_row :
    s.Y w l = (l : ℂ)⁻¹ • (basis 0 - s.z w 0 • s.Z w -
      conj (s.z w 0) • rc (s.Z w) - ((w : ℂ) * s.k w 0) • X) := by
  ext i : 1
  exact div_eq_inv_mul ..

@[simp] theorem Y_0 : s.Y w l 0 = (l : ℂ)⁻¹ := by
  simp [Y, basis_apply, rc_0]

@[simp] theorem rc_Y : rc (s.Y w l) = s.Y w l := by
  have hk : conj (s.k w 0) = s.k w 0 := congrFun (rc_k s w) 0
  rw [Y_row]
  simp only [rc_smul, rc_sub, rc_basis, flip_0, rc_rc, rc_X, map_inv₀, map_mul,
    Complex.conj_ofReal, starRingEnd_self_apply, hk]
  rw [sub_right_comm (basis 0)]

@[simp] theorem pair_x_Y : pair (s.x w) (s.Y w l) = 0 := by
  rw [Y_row]
  simp only [pair_smul_right, pair_sub_right, pair_basis_right, pair_x_Z, pair_x_rcZ,
    pair_X_right, x_3, mul_zero, sub_zero, mul_one]
  simp [x]

namespace Good

variable {s w l}

theorem pair_z_Z (h : s.Good w l) : pair (s.z w) (s.Z w) = 1 :=
  State.pair_z_Z h.2.ne'

theorem pair_rcz_rcZ (h : s.Good w l) :
    pair (rc (s.z w)) (rc (s.Z w)) = 1 := by rw [pair_rc_rc, h.pair_z_Z, map_one]

theorem pair_y_Y (h : s.Good w l) :
    pair (y l) (s.Y w l) = 1 := by
  rw [pair_y_left, Y_0, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h.1.ne')]

theorem pair_z_Y (h : s.Good w l) :
    pair (s.z w) (s.Y w l) = 0 := by
  simp [Y_row, pair_smul_right, pair_sub_right, h.pair_z_Z]

theorem pair_rcz_Y (h : s.Good w l) :
    pair (rc (s.z w)) (s.Y w l) = 0 := by
  rw [← rc_Y, pair_rc_rc, h.pair_z_Y, map_zero]

end Good

/-- Coframe and frame rows in the order y,z,conj z,x. -/
def cofr : Fin 4 → Row := quad (y l) (s.z w) (rc (s.z w)) (s.x w)
def fr : Fin 4 → Row := quad (s.Y w l) (s.Z w) (rc (s.Z w)) X

@[simp] theorem cofr_0 : s.cofr w l 0 = y l := rfl
@[simp] theorem cofr_1 : s.cofr w l 1 = s.z w := rfl
@[simp] theorem cofr_2 : s.cofr w l 2 = rc (s.z w) := rfl
@[simp] theorem cofr_3 : s.cofr w l 3 = s.x w := rfl
@[simp] theorem fr_0 : s.fr w l 0 = s.Y w l := rfl
@[simp] theorem fr_1 : s.fr w l 1 = s.Z w := rfl
@[simp] theorem fr_2 : s.fr w l 2 = rc (s.Z w) := rfl
@[simp] theorem fr_3 : s.fr w l 3 = X := rfl

theorem Good.duality {s : State} {w l} (h : s.Good w l) (i j : Fin 4) :
    pair (s.cofr w l i) (s.fr w l j) = basis i j := by
  fin_cases i <;> fin_cases j <;>
    simp [basis_apply, h.pair_y_Y, h.pair_z_Z, h.pair_z_Y, h.pair_rcz_Y, rc_3]

end State

theorem row_expand_of_duality (a b : Fin 4 → Row)
    (h : ∀ i j, pair (a i) (b j) = basis i j) (u : Row) :
    pair u (b 0) • a 0 + pair u (b 1) • a 1 +
      pair u (b 2) • a 2 + pair u (b 3) • a 3 = u := by
  let analyze : Row →ₗ[ℂ] Row := {
    toFun v j := pair v (b j)
    map_add' v w := funext fun _ => pair_add_left v w _
    map_smul' c v := funext fun _ => pair_smul_left c v _
  }
  let synth (v : Row) := v 0 • a 0 + v 1 • a 1 + v 2 • a 2 + v 3 • a 3
  have hinv (v : Row) : analyze (synth v) = v := by
    ext j : 1
    change pair (synth v) (b j) = _
    simp only [synth, pair_add_left, pair_smul_left, h]
    fin_cases j <;> simp [basis_apply]
  have hi : Function.Injective analyze :=
    LinearMap.injective_iff_surjective.mpr (fun v => ⟨_, hinv v⟩)
  exact hi (hinv (analyze u))

namespace State.Good
variable {s : State} {w l : ℝ}

theorem row_expand (h : s.Good w l) (u : Row) :
    pair u (s.Y w l) • y l + pair u (s.Z w) • s.z w +
      pair u (rc (s.Z w)) • rc (s.z w) + pair u X • s.x w = u :=
  row_expand_of_duality _ _ h.duality u

theorem col_expand (h : s.Good w l) (u : Row) :
    pair (y l) u • s.Y w l + pair (s.z w) u • s.Z w +
      pair (rc (s.z w)) u • rc (s.Z w) + pair (s.x w) u • X = u := by
  have hd (i j) : pair (s.fr w l i) (s.cofr w l j) = basis i j := by
    simp only [pair_comm (s.fr w l i), h.duality, basis_apply, eq_comm]
  rw [pair_comm _ u, pair_comm (s.z w), pair_comm (rc _), pair_comm (s.x w)]
  exact row_expand_of_duality _ _ hd u

theorem pair_expand (h : s.Good w l) (u v : Row) :
    pair u (s.Y w l) * pair (y l) v + pair u (s.Z w) * pair (s.z w) v +
      pair u (rc (s.Z w)) * pair (rc (s.z w)) v + pair u X * pair (s.x w) v =
    pair u v := by
  simpa only [pair_add_left, pair_smul_left] using congrArg (pair · v) (h.row_expand u)

end State.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
