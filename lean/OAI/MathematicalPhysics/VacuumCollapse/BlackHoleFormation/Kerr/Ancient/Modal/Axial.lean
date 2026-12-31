module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.ModalGauge
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Liouville

/-!
# Axial modes

We construct a conserved spin charge at angular number one, and prove that
axial modes with zero charge satisfying the estimates are pure gauge. In
ℓ ≥ 2 we pass through the Regge–Wheeler equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal.Axial

set_option autoImplicit false
noncomputable section
open Set

open Dir Bi Slot
variable [Strip]
attribute [local irreducible] D N eig

section

/-!
# Axial equations

On odd-parity modes we will arrange by gauge that
the vector slots with first index p vanish.
In this gauge the entire field is determined by three scalars

* u and v: vector slots (d,p) and (n,p),
* c: rotation slot (p,dn).

We derive the reduced first-order equations and also
give the extreme curvature component.
-/

section

/-- A row of odd parity (first index d or n), or an odd gauge parameter.
Inputs are slot values at p,dp,np,pq. -/
def row (u i j k : Scalar) : Z Scalar
  | vec .p => u
  | vec .q => -u
  | rot .dp => i
  | rot .dq => -i
  | rot .np => j
  | rot .nq => -j
  | rot .pq => k
  | _ => 0

def angular (c i j i' j' k : Scalar) : Z Scalar
  | rot .dn => c
  | rot .dp => i
  | rot .np => j
  | rot .dq => i'
  | rot .nq => j'
  | rot .pq => k
  | vec _ => 0

def rows (rd rn rp : Z Scalar) : A Scalar
  | d => rd
  | n => rn
  | p => rp
  | q => -rp.mirror

/-- Raising coefficient at spin one (zero for ℓ=1). -/
abbrev σ (ℓ : ℕ) := raiseCoeff ℓ 1

def form (ℓ : ℕ) (u v c : Scalar) : A Scalar :=
  rows (row u (-(F*u)) (-u-c) (-(eig ℓ • u)))
       (row v (c-F*v) (-v) (-(eig ℓ • v)))
       (angular c (σ ℓ • u) (σ ℓ • v) 0 0 0)

structure Equations (ℓ : ℕ) (u v c : Scalar) : Prop where
  torsion : D v - N u + u + (x-F)*v + 2*c = 0
  dc : D c + 2*F*c = (eig ℓ - 1) • u
  nc : N c + 2*c = -((eig ℓ - 1) • v)

end

lemma form_zero (ℓ : ℕ) : form ℓ 0 0 0 = 0 := by
  funext i k
  cases k with
  | vec j | rot j => cases i <;> cases j <;> strip_ring

lemma row_odd (u i j k : Scalar) : (row u i j k).mirror = -row u i j k := by
  funext s
  cases s with
  | vec l | rot l => cases l <;> strip_ring

lemma row_of_odd (z : Z Scalar) (hz : z.mirror = -z) :
    z = row (z p) (z dp) (z np) (z pq) := by
  funext s
  have h := congrFun hz s
  cases s with
  | vec l | rot l => cases l <;> strip_ring [h]

variable {a : A Scalar}

lemma exists_rows (ho : a.mirror = -a) (hg : ∀ i : Dir, a p i = 0) :
    ∃ u v c id_ jd kd in_ jn kn i j i' j' k,
      a = rows (row u id_ jd kd) (row v in_ jn kn) (angular c i j i' j' k) := by
  refine ⟨a d p, a n p, a p dn,
          a d dp, a d np, a d pq, a n dp, a n np, a n pq,
          a p dp, a p np, a p dq, a p nq, a p pq, ?_⟩
  have hp : a p = angular (a p dn) (a p dp) (a p np) (a p dq) (a p nq) (a p pq) := by
    funext s
    cases s with
    | vec i => exact hg i
    | rot l => cases l <;> rfl
  rw [← hp]
  funext i
  cases i with
  | d => exact row_of_odd _ (congrFun ho d)
  | n => exact row_of_odd _ (congrFun ho n)
  | p => rfl
  | q =>
    have h : (a p).mirror = -a q := congrFun ho q
    change _ = -(a p).mirror
    rw [h, neg_neg]

variable {ℓ : ℕ}

theorem representation (ho : a.mirror = -a) (hg : ∀ i : Dir, a p i = 0)
    (hw : IsWeyl ((scalarOps ℓ).curl a)) :
    a = form ℓ (a d p) (a n p) (a p dn) := by
  obtain ⟨u,v,c,id_,jd,kd,in_,jn,kn,i,j,i',j',k,rfl⟩ := exists_rows ho hg
  have hi' : i' = 0 := by strip_ring [hw.tor pq d]
  have hj' : j' = 0 := by strip_ring [hw.tor pq n]
  have hk  : k = 0 := by strip_ring [hw.tor pq q]
  subst i'; subst j'; subst k
  have d0 : D (0 : Scalar) = 0 := map_zero _
  have n0 : N (0 : Scalar) = 0 := map_zero _
  have hid : id_ = -(F*u) := by strip_ring [d0, hw.tor dp d]
  have hjd : jd = -u-c := by strip_ring [d0, hw.tor dp n]
  have hi : i = σ ℓ • u := by strip_ring [d0, hw.tor dp p]
  have hkd : kd = -(eig ℓ • u) := by strip_ring [d0, hw.tor dp q]
  have hin : in_ = c-F*v := by strip_ring [n0, hw.tor np d]
  have hjn : jn = -v := by strip_ring [n0, hw.tor np n]
  have hj : j = σ ℓ • v := by strip_ring [n0, hw.tor np p]
  have hkn : kn = -(eig ℓ • v) := by strip_ring [n0, hw.tor np q]
  rw [hid, hjd, hkd, hin, hjn, hkn, hi, hj]
  rfl

omit [Strip] in
lemma σ_high (hℓ : 2 ≤ ℓ) : σ ℓ = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rfl

omit [Strip] in
lemma eig_mul_σ : (eig ℓ - 1) * σ ℓ = eig ℓ - 1 := by
  cases ℓ with
  | zero => exact mul_one _
  | succ ℓ =>
    cases ℓ with
    | zero => change (eig 1 - 1) * _ = _; rw [eig_one, sub_self, zero_mul]
    | succ _ => exact mul_one _

variable {u v c : Scalar}

lemma equations_of_form (hw : IsWeyl ((scalarOps ℓ).curl (form ℓ u v c))) :
    Equations ℓ u v c := by
  have e := eig_mul_σ (ℓ := ℓ)
  constructor
  · strip_ring [hw.tor dn p]
  · strip_ring [!e, hw.dP]
  · strip_ring [!e, hw.nP]

lemma extreme (hℓ : 2 ≤ ℓ) :
    (scalarOps ℓ).curl (form ℓ u v c) dp dp = D u + (F-x)*u := by
  have s : D (σ ℓ • u) = D u := by rw [σ_high hℓ, one_smul]
  strip_ring [!σ_high hℓ, s]

end

section

/-!
# Axial master scalar

For ℓ ≥ 2, r times the reduced connection component c
satisfies Regge–Wheeler. The extreme curvature component controls
the asymptotic Hessian appearing in the Liouville theorem.
-/

variable {ℓ : ℕ} {u v c : Scalar}

omit [Strip] in
lemma eig_ge (hℓ : 2 ≤ ℓ) : 3 ≤ eig ℓ := by
  unfold eig
  have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  nlinarith

theorem master (hℓ : 2 ≤ ℓ)
    (eqs : Equations ℓ u v c) (hu : Regular 1 u) (hv : Regular 1 v) (hc : Regular 2 c)
    (bu : Bdd u) (bv : Bdd v) (bc : Bdd c)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (far : Far δ (D u + (F-x)*u)) :
    r*c = 0 := by
  let ψ := r*c
  let k := eig ℓ - 1
  have hc' : Regular 1 c := hc.of_le (by decide)
  have hψ : Regular 2 ψ := r_regular.mul hc
  have hψ' : Regular 1 ψ := hψ.of_le (by decide)
  have bψ : Bdd ψ := bdd_r.mul bc

  have hd : D ψ + F*ψ = k • (r*u) := by
    rw [D_mul r_regular hc', D_r]
    strip_ring [eqs.dc]
  have hn : N ψ + ψ = -(k • (r*v)) := by
    rw [N_mul r_regular hc', N_r]
    strip_ring [eqs.nc]
  have bd : Bdd (D ψ) := by
    rw [eq_sub_of_add_eq hd]
    exact ((bdd_r.mul bu).const_smul k).sub (bdd_F.mul bψ)
  have bn : Bdd (N ψ) := by
    rw [eq_sub_of_add_eq hn]
    exact ((bdd_r.mul bv).const_smul k).neg.sub bψ

  let V := fun ρ : ℝ => eig ℓ - 3*ρ
  have wave : N (D ψ) - D ψ = (V ∘ x) * ψ := by
    have nd := congrArg N hd
    have dn := congrArg D hn
    rw [map_add, N_mul F_regular hψ', N_F, map_smul, N_mul r_regular hu, N_r] at nd
    rw [map_add, map_neg, map_smul, D_mul r_regular hv, D_r] at dn
    linear_combination (norm := strip_ring)
      (nd + dn + N_D hψ - k • (r * eqs.torsion) - 2 * hd - (2*F-x) * hn) / 2

  have dd : D (D ψ) + (F-x)*D ψ = k • (r * (D u + (F-x)*u)) := by
    have h := congrArg D hd
    rw [map_add, D_mul F_regular hψ', D_F, map_smul, D_mul r_regular hu, D_r] at h
    linear_combination (norm := strip_ring) h - x*hd
  have far' : Far δ (x * (D (D ψ) + (F-x)*D ψ)) := by
    rw [dd, mul_smul_comm, ← mul_assoc, x_mul_r, one_mul]
    exact far.const_smul k

  refine Liouville.vanish V ?_ ?_ hψ bψ bd bn wave
    (a := 1) (c := 0) zero_lt_one le_rfl hδ.1 hδ.2 ?_
  · exact contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)
  · intro ρ hρ
    dsimp [V]
    linarith [hρ.2, eig_ge hℓ]
  · convert far' using 1
    strip_ring

theorem high_zero (hℓ : 2 ≤ ℓ)
    (hs : RegSolution ℓ (form ℓ u v c)) (he : Estimates ℓ (form ℓ u v c)) :
    form ℓ u v c = 0 := by
  have eqs := equations_of_form hs.eqn
  have hu : Regular 1 u := (hs.reg d p).of_le (by decide)
  have hv : Regular 1 v := (hs.reg n p).of_le (by decide)
  have bu : Bdd (σ ℓ • u) := he.pb dp
  have bv : Bdd (σ ℓ • v) := he.pb np
  rw [σ_high hℓ, one_smul] at bu bv
  obtain ⟨δ,hδ,far⟩ := he.far
  rw [extreme hℓ] at far
  have m := master hℓ eqs hu hv (hs.reg p dn) bu bv (he.pb dn) hδ far
  have hc : c = 0 := by
    rw [← one_mul c, ← x_mul_r, mul_assoc, m, mul_zero]
  have hk : eig ℓ - 1 ≠ 0 := by linarith [eig_ge hℓ]
  have hd := eqs.dc.symm
  have hn := eqs.nc.symm
  simp only [hc, map_zero, mul_zero, add_zero, neg_eq_zero] at hd hn
  rw [hc, (smul_eq_zero.mp hd).resolve_left hk, (smul_eq_zero.mp hn).resolve_left hk]
  exact form_zero ℓ

end

/-!
# Axial modes

For ℓ=1 the reduced scalar c now carries a conserved charge.
When zero-charge, the remaining field is a potential.

Finally, to reach the reduced gauge in all modes, we simply solve
a system in four angular components.
-/

variable {ℓ : ℕ} {a : A Scalar} {u v c : Scalar}

/-! ## In reduced gauge -/

lemma row_mem (S : Submodule ℝ Scalar) {i j k : Scalar}
    (hu : u ∈ S) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
    ∀ s, row u i j k s ∈ S := by
  rintro (s | s) <;> cases s <;> simp [row, hu, hi, hj, hk]

lemma row_mode (u i j k : Scalar) (h : ℓ = 0 → u = 0 ∧ i = 0 ∧ j = 0) :
    Z.Moded ℓ (row u i j k) := by
  rintro (s | s) hs <;> cases s <;>
    simp [Slot.spin, Bi.spin, Bi.left, Bi.right, Dir.spin] at hs <;>
    obtain ⟨rfl,rfl,rfl⟩ := h (by omega) <;> simp [row]

abbrev Pure (ℓ : ℕ) (a : A Scalar) :=
  ∃ z : Z Scalar, z.mirror = -z ∧ Primitive ℓ a z

lemma pure_zero : Pure ℓ 0 :=
  ⟨0, by funext s; cases s with
         | vec i | rot i => cases i <;> strip_ring,
      fun _ _ => rfl, fun _ => Regular.zero, Ops.gauge_zero _⟩

lemma spin_form : spin (form 1 u v c) = r * r * c := by strip_ring

lemma dipole_charge (hs : RegSolution 1 (form 1 u v c)) :
    ∀ y y', spin (form 1 u v c) y = spin (form 1 u v c) y' := by
  have e := equations_of_form hs.eqn
  have hc : Regular 1 c := (hs.reg p dn).of_le (by decide)
  have hr : Regular 1 (r*r) := r_regular.mul r_regular
  rw [spin_form]
  refine constant_of_DN_zero (hr.mul hc) ?_ ?_
  · rw [D_mul hr hc, D_mul r_regular r_regular, D_r]
    strip_ring [!eig_one, e.dc]
  · rw [N_mul hr hc, N_mul r_regular r_regular, N_r]
    strip_ring [!eig_one, e.nc]

lemma dipole_pure (hs : RegSolution 1 (form 1 u v c)) (hz : spin (form 1 u v c) = 0) :
    Pure 1 (form 1 u v c) := by
  have hc : c = 0 := by
    rw [spin_form] at hz
    funext y
    exact (mul_eq_zero.mp (congrFun hz y)).resolve_left
      (mul_ne_zero (r_pos y).ne' (r_pos y).ne')
  subst c
  have tor := (equations_of_form hs.eqn).torsion
  rw [mul_zero, add_zero] at tor
  have hu : Regular 1 u := (hs.reg d p).of_le (by decide)
  have hv : Regular 1 v := (hs.reg n p).of_le (by decide)
  obtain ⟨g,hg,hd,hn⟩ := exists_primitive hu hv le_rfl (by decide) tor

  let z := row g (-(F*g)) (-g) (-g)
  have hz' : ∀ k, Regular 2 (z k) :=
    row_mem (regularSubmodule ℝ 2) hg (F_regular.mul hg).neg hg.neg hg.neg
  have ho : z.mirror = -z := row_odd ..
  let a := (scalarOps 1).gauge z
  have hgp : ∀ i : Dir, a p i = 0 := by intro i; cases i <;> strip_ring [!eig_one]
  have hdu : a d p = u := by strip_ring [hd]
  have hnv : a n p = v := by strip_ring [hn]
  have hc' : a p dn = 0 := by strip_ring
  refine ⟨z, ho, row_mode _ _ _ _ (by simp), hz', ?_⟩
  exact (representation (a := a) (gauge_odd 1 ho) hgp (curl_gauge_full 1 z hz').1).trans
    (by rw [hdu, hnv, hc'])

lemma pure_form (hs : RegSolution ℓ (form ℓ u v c))
    (he : Estimates ℓ (form ℓ u v c)) (hz : ℓ = 1 → spin (form ℓ u v c) = 0) :
    Pure ℓ (form ℓ u v c) := by
  match ℓ with
  | 0 =>
    have hu : u = 0 := hs.mode d p (by decide)
    have hv : v = 0 := hs.mode n p (by decide)
    have hc : c = 0 := hs.mode p dn (by decide)
    rw [hu, hv, hc, form_zero]
    exact pure_zero
  | 1 => exact dipole_pure hs (hz rfl)
  | _ + 2 =>
    rw [high_zero (by omega) hs he]
    exact pure_zero

/-! ## Gauge reduction -/

lemma mirror_add (z w : Z Scalar) : (z+w).mirror = z.mirror + w.mirror := by
  funext k
  cases k with
  | vec i | rot i => cases i <;> strip_ring

public theorem solve (ho : a.mirror = -a) (hs : Solution ℓ a) :
    (ℓ = 1 → ∀ y y', spin a y = spin a y') ∧
    (Estimates ℓ a → (ℓ = 1 → spin a = 0) →
      ∃ z : Z Scalar, z.mirror = -z ∧ Primitive ℓ a z) := by
  -- Clear the vector slots (p,*).
  let u := a p p
  let z := row u (-(a p d) - F*u) (-(a p n) - u) (a p q - eig ℓ • u)
  let g := a - (scalarOps ℓ).gauge z

  have hg : ∀ i : Dir, g p i = 0 := by
    intro i
    cases i with
    | p =>
      by_cases h : 2 ≤ ℓ
      · strip_ring [!σ_high h]
      · have hu : u = 0 := hs.mode p p (by change ℓ < 2; omega)
        strip_ring [hu]
    | d | n | q => strip_ring

  -- This correction preserves spin charge as an algebraic identity.
  have spin_eq : spin g = spin a := by strip_ring

  have zm : Z.Moded ℓ z := by
    refine row_mode _ _ _ _ ?_
    rintro rfl
    have hu : u = 0 := hs.mode p p (by decide)
    rw [hu, hs.mode p d (by decide), hs.mode p n (by decide)]
    simp
  have zr : ∀ k, Regular 3 (z k) :=
    let hu := hs.reg p p
    row_mem (regularSubmodule ℝ 3) hu
      ((hs.reg p d).neg.sub (F_regular.mul hu))
      ((hs.reg p n).neg.sub hu)
      ((hs.reg p q).sub (hu.const_smul _))
  have zo : z.mirror = -z := row_odd ..

  have gs : RegSolution ℓ g := hs.sub_gauge zm zr
  have go : g.mirror = -g := by
    unfold g
    rw [A.mirror_sub, ho, gauge_odd ℓ zo]
    abel
  have rep := representation go hg gs.eqn

  constructor
  · rintro rfl
    rw [← spin_eq, rep]
    exact dipole_charge (rep ▸ gs)
  intro he hz
  have zb : ∀ k, Bdd (z k) :=
    let hu := he.pb p
    row_mem (bddSpace ℝ) hu
      ((he.pb d).neg.sub (bdd_F.mul hu))
      ((he.pb n).neg.sub hu)
      ((he.pb q).sub (hu.const_smul _))
  have ge : Estimates ℓ g := he.sub_gauge zr zb
  have gz : ℓ = 1 → spin g = 0 := spin_eq.symm ▸ hz
  have gp : Pure ℓ g := by
    rw [rep] at gs ge gz ⊢
    exact pure_form gs ge gz
  obtain ⟨w,wo,wp⟩ := gp
  refine ⟨w+z, ?_, wp.mode.add zm,
    fun k => (wp.reg k).add ((zr k).of_le (by decide)), ?_⟩
  · rw [mirror_add, wo, zo]; abel
  · rw [Ops.gauge_add, wp.eqn]; exact sub_add_cancel ..

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal.Axial
