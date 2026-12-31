module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof.Rays

/-!
# Shaft equation

Internal proof file. The reduced Jacobi ODE of `Geod.API`.
Here `Path` bundles the readiness hypotheses apart from axes,
`Frame` contains formulas for the frame, `Law` the results requiring
nonconjugacy.

* Use phase Jacobi fields `J` on the axis; Wronskians are explicit from
  the shot parameter law, including on strip-leaf tangents (`Leaf.keys0`
  in the preceding file). Also obtain the frame volume identity.
* For a nonconjugate point: subtract the matched central Jacobi field
  from a displaced-leaf Jacobi field. The difference is tile speed
  times the `lag` field (zero position there), so its velocity is tile
  speed times exactly the mismatch `M`. Testing against U,N by the
  Wronskian gives the RHS in the reduced system; differentiating the
  position decomposition gives the LHS.
* At launch this also gives control of length derivative via the focus.
* These exact formulas are on the through-segment in K. For liftability,
  even when det is of poor price with no specified margin, we lift the
  Jacobi fields themselves (fixed launch variations and the `move`
  API) and read off the coefficients from Gram matrices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Set Filter ZoomCalc DSL
open ZoomCalc.Cart (size)
open scoped Matrix

attribute [local irreducible] HasDifZ HolAt High Low

variable [Zoom]

/-! ## Linear algebra on a null frame -/

section
variable {n : Type} [Fintype n] (g : Matrix n n K)

theorem bil_add (x y z) : bil g x (y+z) = bil g x y + bil g x z := by
  rw [bil,Matrix.mulVec_add,dotProduct_add]; rfl

theorem bil_smul (x) (c : K) (y) : bil g x (c • y) = c * bil g x y := by
  rw [bil,Matrix.mulVec_smul,dotProduct_smul]; rfl

theorem add_bil (x y z) : bil g (x+y) z = bil g x z + bil g y z :=
  add_dotProduct ..

theorem smul_bil (c : K) (x y) : bil g (c • x) y = c * bil g x y :=
  smul_dotProduct ..

variable {m : Type} [Fintype m]

theorem pull_bil (p : Matrix n m K) (x y) :
    bil g (p *ᵥ x) (p *ᵥ y) = bil (pᵀ * g * p) x y := by
  rw [bil, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl

end

/-- Column matrix [q | x y | L]. -/
def quad (q x y L : K4) : Mat4 K :=
  Matrix.of (fun i => ![q i, x i, y i, L i])

theorem nullVolume {g : Mat4 K} (hs : g.IsSymm) (q x y L : K4)
    (x0 : bil g L x = 0) (y0 : bil g L y = 0) (z : bil g L L = 0) :
    g.det * (quad q x y L).det ^ 2 =
      -((bil g L q)^2 * (gram g x y).det) := by

  let p := quad q x y L
  let b := pᵀ * (g * p)
  have : g.det * p.det ^ 2 = b.det := by
    unfold b; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have x0' : bil g x L = 0 := (bil_comm hs ..).trans x0
  have y0' : bil g y L = 0 := (bil_comm hs ..).trans y0
  have x' : b 3 1 = 0 := x0
  have y' : b 3 2 = 0 := y0
  have z' : b 3 3 = 0 := z
  have a' : b 3 0 = bil g L q := rfl
  refine this.trans ?_
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four, x',y',z',a']
  simp only [mul_zero, zero_mul, add_zero]
  rw [Matrix.det_succ_column _ 2, Fin.sum_univ_three]

  change (-1)^3 * bil g L q *
    ((-1)^2 * bil g q L * _ + _ * bil g x L * _ + _ * bil g y L * _) = _
  rw [x0',y0',bil_comm hs q]
  simp only [mul_zero, zero_mul, add_zero]
  have c : (b.submatrix (Fin.succAbove 3) (Fin.succAbove 0)).submatrix
      (Fin.succAbove 0) (Fin.succAbove 2) = gram g x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [c]; ring

theorem quad_map (p : Mat4 K) (q x y L) :
    quad (p *ᵥ q) (p *ᵥ x) (p *ᵥ y) (p *ᵥ L) = p * quad q x y L := by
  ext i j; fin_cases j <;> rfl

theorem det_quad (u v : Launch K) :
    (quad (pack (Pi.single 0 1) 0) (pack u 0) (pack v 0) (pack 0 1)).det = (tails u v).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  change (-1)^0 * 1 * _ + _ * 0 * _ + _ * 0 * _ + _ * 0 * _ = _
  simp only [pow_zero, mul_zero, zero_mul, one_mul, add_zero]
  rw [Matrix.det_succ_column _ 2, Fin.sum_univ_three]
  change _ * 0 * _ + _ * 0 * _ + (-1)^4 * 1 * _ = _
  have : (-1:K)^4 = 1 := by ring
  simp only [this,mul_zero,zero_mul,zero_add,one_mul]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem tails_mul (u v : Launch K) (p) :
    tails u v *ᵥ p = Fin.tail (p 0 • u + p 1 • v) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm _ (p 0), mul_comm _ (p 1)]
  fin_cases i <;> rfl

theorem tail0 {j v : Launch K} (hn : j 0 ≠ 0) (jv : j ⬝ᵥ v = 0) (ht : Fin.tail v = 0) :
    v = 0 := by
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [dotProduct,Fin.sum_univ_succ] at jv
    change j 0 * v 0 + Fin.tail j ⬝ᵥ Fin.tail v = 0 at jv
    rw [ht,dotProduct_zero,add_zero] at jv
    exact (mul_eq_zero.mp jv).resolve_left hn
  | succ i => exact congrFun ht i

theorem resolve {j u v z : Launch K} (hn : j 0 ≠ 0)
    (ju : j ⬝ᵥ u = 0) (jv : j ⬝ᵥ v = 0) (jz : j ⬝ᵥ z = 0)
    (hd : (tails u v).det ≠ 0) :
    let p := (tails u v)⁻¹ *ᵥ Fin.tail z
    z = p 0 • u + p 1 • v := by
  intro p
  apply sub_eq_zero.mp
  apply tail0 hn
  · rw [dotProduct_sub, dotProduct_add,dotProduct_smul,dotProduct_smul,ju,jv,jz]
    simp
  · change Fin.tail z - Fin.tail (p 0 • u + p 1 • v) = 0
    rw [← tails_mul, vm_cancel hd, sub_self]

/-! ## Jacobi fields on a shot -/

-- Internal proofs. Bundle the hypotheses throughout.

set_option linter.unusedSectionVars false
section
variable [ArcTheory] [TravelAPI] [ActionAPI] [ElemTheory] [GenericTheory]
variable {h : ℝ} {w : Scale}

section

variable {d : Guide K} {a : Coord K} (R : d.Ready h w a)
include R

theorem heading :
    d.heading a = vel d.g (d.ride a) := by
  unfold Guide.heading Guide.Z; rw [(rideHol R).difZ_fst, rideTime R]
  rfl

theorem det_launch :
    (d.jac (a.1,0)).det = (d.frame a.1).det * K.sqrt (d.target a).delta := by
  have R0 := subtime R (left_mem_Icc.mpr zero_le_one)
  rw [mul_zero] at R0
  have dq (u) : difZ d.Z (a.1,0) (u,0) = difZ d.q a.1 u := by
    have i := HasDifZ.id (x := a.1) (v := u)
    simpa only [Guide.Z, Guide.ride, Guide.run, sail_zero]
      using! ((i.pair (.const (0:K))).comp (g := d.Z) (zHol R0)).difZ.symm
  have v := (lawsAim R).valid
  simp only [Guide.jac,dq]
  rw [basis_det (show (d.frame a.1).det ≠ 0 from v.section_ne),
      heading R0, Guide.ride, Guide.run, sail_zero, vel,dotProduct_neg]
  exact congrArg (fun x => (d.frame a.1).det * x) (Root.valid v).2

end

/-- Ready without any axes assumptions. -/
structure Path (o : Shaft) (h : ℝ) (w : Scale) (s : K) : Prop where
  g : o.d.Ready h w (o.ℓ,s)
  f : o.f.Ready h o.d o.ℓ

namespace Path

section
variable (o : Shaft)

/-- Central phase and field. -/
def Z (s : K) := o.d.ride (o.ℓ,s)
def H (s : K) := ham o.d.g (Z o s)

def trip := Function.uncurry (o.f.trip o.d)
def head (p : K × Coord K) := difZ (o.f.hit o.d p.1) p.2 (0,1)

/-- Jacobi field, with variation of shooting duration allowed. -/
def J (η : K × Coord K) (s : K) :=
  difZ (trip o) (0,o.ℓ,s) η

def k (η : K × Coord K) : Cast :=
  (difZ (keys o.f o.d) (0,o.ℓ) (η.1,η.2.1),η.2.2)

def u : K × Coord K := (0,o.u,0)
def n : K × Coord K := (0,o.v,0)
def v : K × Coord K := o.f.leaf o.ℓ (o.leafV,0)

end

variable {o : Shaft} {s : K} (r : Path o h w s)
include r

theorem near : ∀ᶠ t in nhdsZ s, Path o h w t :=
  (nearTime r.g).mono fun _ hr => ⟨hr,r.f⟩

theorem L : o.L s = (H o s).1 := heading r.g

theorem hasZ : HasDifZ (Z o) s 1 (H o s) :=
  ((((HasDifZ.const o.ℓ).pair HasDifZ.id).comp (rideHol r.g))).congr_value (rideTime r.g)

theorem reg : Regular o.d.g (Z o s) := regularEnd r.g.safe

theorem sym : (o.g s).IsSymm := (lawsAim r.g).symm _ mem_disc_self

theorem holZ : HolAt (Z o) s := (rideHol r.g).comp ((HolAt.const _).pair HolAt.id)

theorem holTrip : HolAt (trip o) (0,o.ℓ,s) :=
  Leaf.trip_hol ((keysStep r.f r.g).hol.at_disc mem_disc_self)
    (by rw [castZero]; exact (lawsAim r.g).hol)

theorem fire (η) :
    J o η s = difZ o.d.fire (o.d.aim (o.ℓ,s)) (k o η) := by
  rcases η with ⟨μ,v⟩
  rw [← castZero o.f]
  exact (Leaf.trip ((keysStep r.f r.g).hol.at_disc mem_disc_self)
    (by rw [castZero]; exact (lawsAim r.g).hol) μ v).difZ

theorem ride (ξ) :
    J o (0,ξ) s = difZ o.d.ride (o.ℓ,s) ξ := by
  symm
  have i := HasDifZ.id (x := (o.ℓ,s)) (v := ξ)
  have j := ((HasDifZ.const (0:K)).pair i).comp (g := trip o) r.holTrip
  exact (j.congr (.of_forall fun _ => o.f.trip_zero o.d _)).difZ

theorem uEq : J o (u o) s = o.U s := r.ride _
theorem nEq : J o (n o) s = o.N s := r.ride _

theorem tEq : J o (0,0,1) s = H o s := (r.ride _).trans (rideTime r.g)

theorem holJ (η) : HolAt (J o η) s :=
  (r.holTrip.holAt_difZ_const η).comp
    (f := fun s => (0,o.ℓ,s)) ((HolAt.const _).pair ((HolAt.const _).pair HolAt.id))

theorem timeGerm : ∀ᶠ p in nhdsZ ((0:K),o.ℓ,s),
    difZ (trip o) p (0,0,1) = ham o.d.g (trip o p) ∧
    head o p = vel o.d.g (trip o p) := by
  filter_upwards [r.holTrip.eventually,disc_mem_nhdsZ (fee h)]
  rintro ⟨μ,c⟩ hc hm
  have law := Leaf.laws r.f r.g hm
  have i := HasDifZ.id (x := c) (v := ((0:Launch K),(1:K)))
  have t := ((HasDifZ.const μ).pair i).comp (g := trip o) hc
  have eq := t.difZ.symm.trans law.time
  exact ⟨eq, t.fst.difZ.trans (congrArg Prod.fst eq)⟩

omit r in
theorem mid : trip o (0,o.ℓ,s) = Z o s := o.f.trip_zero ..

/-- Differential equation for Jacobi fields. -/
theorem jacobi (η) :
    HasDifZ (J o η) s 1 (difZ (ham o.d.g) (Z o s) (J o η s)) := by
  have i := (HasDifZ.const (0:K)).pair
    ((HasDifZ.const o.ℓ).pair (HasDifZ.id (x := s) (v := 1)))
  refine (i.comp (r.holTrip.holAt_difZ_const η)).congr_value ?_
  rw [r.holTrip.difZ_comm, difZ_congr (r.timeGerm.mono fun _ h => h.1), ← mid]
  exact ((r.holTrip.hasDifZ η).comp (g := ham o.d.g) (mid.symm ▸ r.reg.hol_ham)).difZ

theorem holHead : HolAt (head o) (0,o.ℓ,s) := by
  have q : HolAt (vel o.d.g) (trip o (0,o.ℓ,s)) := mid.symm ▸ r.reg.hol_vel
  exact (q.comp r.holTrip).congr (r.timeGerm.mono fun _ h => h.2.symm)

/-- Parameter vector differentiating in strip-offset, with
compensation by the central chart. -/
def pitch (o : Shaft) (s : K) : K × Coord K :=
  (1,0) - (0,o.f.correction o.d (o.ℓ,s))

def lag (o : Shaft) (s) := J o (pitch o s) s

theorem lag_zero (hd : (o.jac s).det ≠ 0) :
    (lag o s).1 = 0 := by
  have i := (HasDifZ.id (x := (0:K)) (v := 1)).pair (HasDifZ.const (o.ℓ,s))
  have x := (i.comp (g := trip o) r.holTrip).fst
  simp only [lag,pitch,J,r.holTrip.difZ_dir_sub,Prod.fst_sub]
  apply sub_eq_zero.mpr
  refine x.difZ.symm.trans (Eq.symm ?_)
  rw [show difZ (trip o) (0, o.ℓ, s) (0,o.f.correction o.d (o.ℓ,s)) = _ from r.ride _,
    ← (rideHol r.g).difZ_fst]
  exact (to_chart (zHol r.g) hd).2 _

omit r in
theorem head_zero (o : Shaft) : (fun x => head o (0,x)) = o.d.heading := by
  funext a
  have k : o.f.hit o.d 0 = o.d.Z := funext (o.f.hit_zero _)
  simp only [head,k,Guide.heading]

theorem mismatch :
    o.M s = difZ (vel o.d.g) (Z o s) (lag o s) := by
  have i := (HasDifZ.id (x := (0:K)) (v := 1)).pair (HasDifZ.const (o.ℓ,s))
  have j := (HasDifZ.const (0:K)).pair
    (HasDifZ.id (x := (o.ℓ,s)) (v := o.f.correction o.d (o.ℓ,s)))
  have c := (j.comp (g := head o) r.holHead).difZ
  rw [head_zero] at c
  have k := congrArg₂ (· - ·) (i.comp (g := head o) r.holHead).difZ c
  refine k.trans ?_
  rw [← r.holHead.difZ_dir_sub, difZ_congr (r.timeGerm.mono fun _ h => h.2), ← mid]
  exact ((r.holTrip.hasDifZ _).comp (g := vel o.d.g) (mid.symm ▸ r.reg.hol_vel)).difZ

theorem wr_lag (hd : (o.jac s).det ≠ 0) (y : Phase K) :
    wr y (lag o s) = bil (o.g s) y.1 (o.M s) := by
  have eq := r.reg.dvel_relation (lag o s)
  rw [r.lag_zero hd, difZ_dir_zero, Matrix.zero_mulVec,zero_add, ← r.mismatch] at eq
  change o.g s *ᵥ _ = _ at eq
  rw [wr, bil, eq, dotProduct_neg, dotProduct_comm y.1, r.lag_zero hd,
      dotProduct_zero, zero_sub]

theorem pairing (η η') :
    wr (J o η s) (J o η' s) =
      (k o η).1.2 ⬝ᵥ (k o η').1.1 - (k o η').1.2 ⬝ᵥ (k o η).1.1 := by
  rw [r.fire,r.fire]
  exact (lawsAim r.g).wr_eq ..

theorem bil_L (η) :
    bil (o.g s) (o.L s) (J o η s).1 =
      -(o.d.j o.ℓ ⬝ᵥ (k o η).1.1) := by
  rw [bil_comm r.sym,r.L,r.fire]
  exact (r.reg.bil_v _).trans (congrArg Neg.neg ((lawsAim r.g).pull _))

theorem k0 (ξ) : k o (0,ξ) = dAim o.d o.ℓ ξ := by
  simp [k,dAim,Leaf.keys0 r.f (jHol r.g)]

theorem wr_H (η) : wr (J o η s) (H o s) = 0 := by
  rw [← r.tEq, r.pairing, r.k0, dAim]
  simp

theorem holU : HolAt o.U s :=
  (r.holJ _).congr (r.near.mono fun _ n => n.uEq)

theorem holN : HolAt o.N s :=
  (r.holJ _).congr (r.near.mono fun _ n => n.nEq)

theorem holV : HolAt o.V s := r.holJ (v o)

theorem holL : HolAt o.L s :=
  (r.holJ _).fst.congr (r.near.mono fun _ n =>
    (congrArg Prod.fst n.tEq).trans n.L.symm)

theorem holG : HolAt o.g s := r.reg.hol.comp (f := fun t => (Z o t).1) r.holZ.fst

end Path
end

/-! ## Gram matrix helpers -/

section
variable {a b : K → K} {s : K} {I : Set K}

theorem pairDif {x y} (ha : HasDifZ a s 1 x) (hb : HasDifZ b s 1 y) :
    HasDifZ (fun s => ![a s,b s]) s 1 ![x,y] := by
  refine hasDifZ_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact ha
  · exact hb

theorem pairLift (ha : LiftsOn a I) (hb : LiftsOn b I) :
    LiftsOn (fun s => ![a s,b s]) I := by
  refine LiftsOn.pi fun i => ?_
  fin_cases i
  · exact ha
  · exact hb

variable {g : K → Mat4 K} {X Y : K → K4}

theorem gramHol (hg : HolAt g s) (hx : HolAt X s) (hy : HolAt Y s) :
    HolAt (fun s => gram (g s) (X s) (Y s)) s := by
  refine holAt_matrix_iffZ.mpr fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact hx.dotZ (hg.mulVecZ hx)
  · exact hx.dotZ (hg.mulVecZ hy)
  · exact hy.dotZ (hg.mulVecZ hx)
  · exact hy.dotZ (hg.mulVecZ hy)

theorem gramLift (hg : LiftsOn g I) (hx : LiftsOn X I) (hy : LiftsOn Y I) :
    LiftsOn (fun s => gram (g s) (X s) (Y s)) I := by
  refine LiftsOn.matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact hx.dotGeo (hg.mulVec hx)
  · exact hx.dotGeo (hg.mulVec hy)
  · exact hy.dotGeo (hg.mulVec hx)
  · exact hy.dotGeo (hg.mulVec hy)

theorem invLift {A : K → Mat2 K} (h : LiftsOn A I) (hd : ∀ s ∈ I, (A s).det ≠ 0) :
    LiftsOn (fun s => (A s)⁻¹) I := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  have d : LiftsOn (fun s => (A s).det) I := by
    simp only [Matrix.det_fin_two]
    exact ((h.entry _ _).mul (h.entry _ _)).sub ((h.entry _ _).mul (h.entry _ _))
  refine (d.inv hd).smul (.matrix ?_)
  intro i j
  fin_cases i <;> fin_cases j
  · exact h.entry 1 1
  · exact (h.entry 0 1).neg
  · exact (h.entry 1 0).neg
  · exact h.entry 0 0

end

theorem gramSymm {g : Mat4 K} (hs : g.IsSymm) (X Y) : (gram g X Y).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact bil_comm hs Y X
  · exact bil_comm hs X Y
  · rfl

def duo (x y : K4) : Matrix (Fin 4) (Fin 2) K :=
  Matrix.of (fun i => ![x i, y i])

theorem duo_mul (x y p) :
    duo x y *ᵥ p = p 0 • x + p 1 • y := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm _ (p 0), mul_comm _ (p 1)]
  rfl

theorem duo_gram (g x y) :
    (duo x y)ᵀ * g * duo x y = gram g x y := by
  rw [Matrix.mul_assoc]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem screen_pair {g : Mat4 K} (hs : g.IsSymm) {x y L : K4}
    (z : bil g L L = 0) (xn : bil g L x = 0) (yn : bil g L y = 0) (p q) (a b : K) :
    bil g (duo x y *ᵥ p + a • L) (duo x y *ᵥ q + b • L) =
      bil (gram g x y) p q := by
  have f (p) : bil g L (duo x y *ᵥ p) = 0 := by
    rw [duo_mul, bil_add, bil_smul, bil_smul,xn,yn,mul_zero,mul_zero,add_zero]
  rw [add_bil,bil_add,bil_smul, bil_comm hs _ L,smul_bil,bil_add,bil_smul,z,f,f,
    pull_bil, duo_gram]
  simp only [mul_zero,add_zero]

theorem screen_change {g : Mat4 K} (hs : g.IsSymm) {x y L : K4}
    (z : bil g L L = 0) (xn : bil g L x = 0) (yn : bil g L y = 0)
    (p : Mat2 K) (a b : K) {u v}
    (hu : u = duo x y *ᵥ column p 0 + a • L)
    (hv : v = duo x y *ᵥ column p 1 + b • L) :
    gram g u v = pᵀ * gram g x y * p := by
  rw [hu,hv,Matrix.mul_assoc]
  simp only [gram, screen_pair hs z xn yn]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Evaluate both test inner products. -/

theorem screen_tests {g : Mat4 K} (hs : g.IsSymm) {x y L : K4}
    (xn : bil g L x = 0) (yn : bil g L y = 0)
    (a b c : K) {v} (hv : v = a • x + b • y + c • L) :
    gram g x y *ᵥ ![a,b] = ![bil g x v, bil g y v] := by
  funext i
  rw [hv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i
  · change bil g x x * a + bil g x y * b = bil g x (_+c • L)
    rw [bil_add, bil_add, bil_smul, bil_smul,bil_smul,bil_comm hs x L,xn]
    ring
  · change bil g y x * a + bil g y y * b = bil g y (_+c • L)
    rw [bil_add, bil_add, bil_smul, bil_smul,bil_smul,bil_comm hs y L,yn]
    ring

/-! ## Frame laws -/

variable [ArcTheory] [TravelAPI] [ActionAPI] [ElemTheory] [GenericTheory]
  {h : ℝ} {w : Scale} {o : Shaft} {s : K}

open Proof.Path

section
variable (r : Path o h w s)
include r

theorem Path.tv : difZ o.f.tile o.ℓ o.leafV = o.tv := by
  have t := (smooth r.f).tile.at_disc mem_disc_self
  rw [Shaft.leafV,t.difZ_dir_sub,t.difZ_dir_smul,r.f.bias_tile,smul_zero,sub_zero,Shaft.tv]

theorem Path.shared (hu : difZ o.f.tile o.ℓ o.u = 0) :
    J o (o.f.leaf o.ℓ (o.u,0)) s = o.U s := by
  rw [Fringe.leaf]
  dsimp only
  rw [hu]
  exact r.uEq

theorem Path.vKey :
    k o (v o) = ((o.v, difZ o.d.j o.ℓ o.v + o.tv • offset o.f o.ℓ),0) := by
  simp only [k,v,Fringe.leaf,r.tv,Leaf.keys0 r.f (jHol r.g)]
  rw [Shaft.leafV,sub_add_cancel]

end

namespace Frame

variable (R : o.Ready h w s)
include R

theorem path : Path o h w s := ⟨R.guide,R.fringe⟩

theorem twist : o.twist = difZ o.f.tilt o.ℓ o.u * o.tv := by
  rw [Shaft.twist,Leaf.curl R.fringe (jHol R.guide),R.axes.tile_u,mul_zero,sub_zero,Shaft.tv]

theorem j_leaf : o.d.j o.ℓ ⬝ᵥ o.leafV = 0 := by
  rw [Shaft.leafV,dotProduct_sub,dotProduct_smul,R.axes.jv,R.fringe.bias_j,smul_zero,sub_zero]

theorem wr_un : wr (o.U s) (o.N s) = o.twist := by
  have r := path R
  rw [← r.uEq, ← r.nEq, r.pairing, u,n,r.k0,r.k0]; rfl

theorem wr_uv : wr (o.U s) (o.V s) = 0 := by
  have r := path R
  rw [← r.uEq, show o.V s = J o (v o) s from rfl, r.pairing,r.vKey,u,r.k0,dAim]
  dsimp only
  rw [add_dotProduct,smul_dotProduct,Leaf.offset_dot R.fringe,R.axes.tile_u]
  dsimp only [smul_eq_mul]
  have t := twist R
  unfold Shaft.twist at t
  linear_combination t

theorem wr_nv : wr (o.N s) (o.V s) = -o.kappa := by
  have r := path R
  rw [← r.nEq, show o.V s = J o (v o) s from rfl, r.pairing,r.vKey,n,r.k0,dAim]
  dsimp only
  rw [add_dotProduct,smul_dotProduct,Leaf.offset_dot R.fringe,smul_eq_mul,Shaft.kappa,
    Shaft.tv]
  abel

theorem tails_det : (tails o.u o.v).det ≠ 0 := by
  intro hd
  obtain ⟨p,hp,hq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [tails_mul] at hq
  have eq := tail0 R.axes.j_zero_ne (by
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,R.axes.ju,R.axes.jv]
    simp) hq
  have t := (smooth R.fringe).tile.at_disc mem_disc_self
  have k := congrArg (difZ o.f.tile o.ℓ) eq
  rw [t.difZ_dir_add,t.difZ_dir_smul,t.difZ_dir_smul,difZ_dir_zero,R.axes.tile_u,
    smul_zero,zero_add] at k
  have p1 := (smul_eq_zero.mp k).resolve_right R.axes.tv_ne
  rw [p1,zero_smul,add_zero] at eq
  apply hp
  funext i; fin_cases i
  · exact (smul_eq_zero.mp eq).resolve_right R.axes.u_ne
  · exact p1

/-- Read off second coefficient using the tile. -/
theorem resolveTile {z : Launch K} (jz : o.d.j o.ℓ ⬝ᵥ z = 0) (b : K)
    (t : difZ o.f.tile o.ℓ z = b * o.tv) :
    z = ((tails o.u o.v)⁻¹ *ᵥ Fin.tail z) 0 • o.u + b • o.v := by

  let p := (tails o.u o.v)⁻¹ *ᵥ Fin.tail z
  have eq : z = p 0 • o.u + p 1 • o.v :=
    resolve R.axes.j_zero_ne R.axes.ju R.axes.jv jz (tails_det R)
  have k := (smooth R.fringe).tile.at_disc mem_disc_self
  rw [eq, k.difZ_dir_add, k.difZ_dir_smul, k.difZ_dir_smul,R.axes.tile_u,
      smul_zero,zero_add] at t
  rw [← (mul_right_cancel₀ R.axes.tv_ne t)]
  exact eq

theorem loDet : o.lo.det = (tails o.u o.v).det := by
  have eq := resolveTile R (j_leaf R) 1 ((path R).tv.trans (one_mul _).symm)
  rw [Shaft.lo, eq]
  simp [tails,Matrix.det_fin_two]
  ring

theorem orth (l : Launch K) (t : K) :
    bil (o.g s) (o.L s) (difZ o.d.Z (o.ℓ,s) (l,t)) = -(o.d.j o.ℓ ⬝ᵥ l) := by
  have r := path R
  unfold Guide.Z
  rw [(rideHol R.guide).difZ_fst, ← r.ride,r.bil_L,r.k0]; rfl

theorem orth_ll : bil (o.g s) (o.L s) (o.L s) = 0 := by
  exact (orth R 0 1).trans (by simp)

theorem orth_u : bil (o.g s) (o.L s) (o.U s).1 = 0 := by
  rw [← (path R).uEq, (path R).bil_L,u,(path R).k0,dAim]
  simp only [R.axes.ju,neg_zero]

theorem orth_n : bil (o.g s) (o.L s) (o.N s).1 = 0 := by
  rw [← (path R).nEq, (path R).bil_L,n,(path R).k0,dAim]
  simp only [R.axes.jv,neg_zero]

theorem orth_v : bil (o.g s) (o.L s) (o.V s).1 = 0 := by
  rw [show o.V s = J o (v o) s from rfl, (path R).bil_L,(path R).vKey]
  simp only [R.axes.jv,neg_zero]

def q (o : Shaft) (s : K) := difZ o.d.Z (o.ℓ,s) (Pi.single 0 1,0)

theorem q_test : bil (o.g s) (o.L s) (q o s) = -(o.d.j o.ℓ 0) := by
  rw [q,orth R,dotProduct_single,mul_one]

theorem z_u : difZ o.d.Z (o.ℓ,s) (o.u,0) = (o.U s).1 := (rideHol R.guide).difZ_fst _
theorem z_n : difZ o.d.Z (o.ℓ,s) (o.v,0) = (o.N s).1 := (rideHol R.guide).difZ_fst _

theorem volume :
    (o.g s).det * (o.jac s).det ^ 2 * o.lo.det ^ 2 =
      -((o.d.j o.ℓ 0)^2 * (o.C s).det) := by
  have k := nullVolume (path R).sym (q o s) _ _ _ (orth_u R) (orth_n R) (orth_ll R)
  rw [q_test R, neg_sq] at k
  have t := quad_map (o.d.jac (o.ℓ,s)) (pack (Pi.single 0 1) 0)
    (pack o.u 0) (pack o.v 0) (pack 0 1)
  simp only [jac_pack (zHol R.guide)] at t
  -- last column heading; first column q, rewrite

  rw [z_u R,z_n R] at t
  change quad (q o s) _ _ (o.L s) = _ at t
  rw [t,Matrix.det_mul,det_quad,mul_pow] at k
  rw [loDet R,mul_assoc]
  exact k

theorem lo_ne : o.lo.det ≠ 0 := loDet R ▸ tails_det R

theorem frame : o.Frame s := by
  have r := path R
  refine ⟨r.shared R.axes.tile_u, orth_ll R,orth_u R,orth_n R,orth_v R,
    wr_un R,wr_uv R,wr_nv R,
    r.holL,r.holG,r.holU,r.holN,r.holV,
    gramHol r.holG r.holU.fst r.holN.fst,
    gramHol r.holG r.holU.fst r.holV.fst, ?_⟩
  have g : (o.g s).det ≠ 0 := r.reg.det
  simpa [g, lo_ne R, R.axes.j_zero_ne] using
    (not_congr (eq_iff_eq_cancel_right.mpr (volume R) (c := 0)))

end Frame

/-! ## Nonconjugate points -/

theorem holJac {d : Guide K} {a} (hz : HolAt d.Z a) : HolAt d.jac a := by
  refine holAt_matrix_iffZ.mpr fun i j => ?_
  cases j using Fin.lastCases with
  | last => simp only [Guide.jac,basis_last]; exact (hz.holAt_difZ_const _).apply i
  | cast j => simp only [Guide.jac,basis_cast]; exact (hz.holAt_difZ_const _).apply i

open Proof.Frame Ultra.Frame

theorem nearby (R : o.Ready h w s) :
    ∀ᶠ t in nhdsZ s, o.Ready h w t :=
  (nearTime R.guide).mono fun _ hr => ⟨hr,R.fringe,R.axes⟩

namespace Law

variable (R : o.Ready h w s)
include R

theorem lagFormula :
    o.V s = difZ o.d.ride (o.ℓ,s) (o.coord s) + o.tv • lag o s := by
  have r := path R
  change J o (v o) s = _
  rw [← r.ride, lag, J,J,J, ← r.holTrip.difZ_dir_smul, ← r.holTrip.difZ_dir_add]
  congr 1
  simp [pitch,v,Fringe.leaf,Shaft.coord,r.tv,Prod.mk_add_mk,Prod.mk_sub_mk]

theorem jac : HolAt o.jac s :=
  (holJac (zHol R.guide)).comp ((HolAt.const _).pair HolAt.id)

variable (hd : (o.jac s).det ≠ 0)
include hd

theorem near :
    ∀ᶠ t in nhdsZ s, o.Ready h w t ∧ (o.jac t).det ≠ 0 :=
  (nearby R).and (near_ne (jac R).detZ hd)

theorem positionCoord :
    (o.V s).1 = difZ o.d.Z (o.ℓ,s) (o.coord s) := by

  rw [lagFormula R,Prod.fst_add,Prod.smul_fst,(path R).lag_zero hd,smul_zero,add_zero]
  exact ((rideHol R.guide).difZ_fst _).symm

theorem toCoord :
    o.coord s = unpack ((o.jac s)⁻¹ *ᵥ (o.V s).1) := by
  rw [positionCoord R hd]
  exact ((to_chart (zHol R.guide) hd).1 _).symm

theorem coord :
    (o.coord s).1 = o.a s • o.u + o.b s • o.v := by
  have i := orth R (o.coord s).1 (o.coord s).2
  rw [← positionCoord R hd,orth_v R] at i
  refine resolveTile R (neg_eq_zero.mp i.symm) _ ?_
  have t := (smooth R.fringe).tile.at_disc mem_disc_self
  rw [Shaft.coord,Prod.fst_add,Prod.smul_fst,t.difZ_dir_add,t.difZ_dir_smul]
  dsimp only
  rw [(path R).tv,Shaft.b,Fringe.ratio,smul_eq_mul]; ring

theorem phase :
    o.V s = o.a s • o.U s + o.b s • o.N s + o.r s • H o s + o.tv • lag o s := by
  have c : o.coord s = o.a s • (o.u,(0:K)) + o.b s • (o.v,(0:K)) +
      o.r s • ((0:Launch K),(1:K)) := by
    apply Prod.ext
    · simp [coord R hd]
    · simp [Shaft.r]
  have h := rideHol R.guide
  rw [lagFormula R, c]
  simp only [h.difZ_dir_add,h.difZ_dir_smul,rideTime R.guide]; rfl

theorem position :
    (o.V s).1 = o.a s • (o.U s).1 + o.b s • (o.N s).1 + o.r s • o.L s := by
  rw [phase R hd,(path R).L,Prod.fst_add, Prod.smul_fst,(path R).lag_zero hd,
    smul_zero,add_zero]
  rfl

theorem cdet : (o.C s).det ≠ 0 := (frame R).det_iff.mp hd

theorem coeff :
    o.coeff s = (o.C s)⁻¹ *ᵥ
      ![bil (o.g s) (o.U s).1 (o.V s).1, bil (o.g s) (o.N s).1 (o.V s).1] := by
  rw [← screen_tests (path R).sym (orth_u R) (orth_n R) _ _ _ (position R hd)]
  exact (vm_inv (cdet R hd) _).symm

theorem hol_coeff : HolAt o.coeff s := by
  have f := frame R
  have z := f.hol_g.mulVecZ f.hol_v.fst
  refine HolAt.congr
    (f := fun t => (o.C t)⁻¹ *ᵥ
      ![bil (o.g t) (o.U t).1 (o.V t).1, bil (o.g t) (o.N t).1 (o.V t).1]) ?_
    ((near R hd).mono fun _ h => (coeff h.1 h.2).symm)
  refine (f.hol_c.matrix_invZ (cdet R hd)).mulVecZ (holAt_pi_iff.mpr fun i => ?_)
  fin_cases i
  · exact f.hol_u.fst.dotZ z
  · exact f.hol_n.fst.dotZ z

theorem hol_a : HolAt o.a s := (hol_coeff R hd).apply 0
theorem hol_b : HolAt o.b s := (hol_coeff R hd).apply 1

theorem hol_r : HolAt o.r s :=
  ((((jac R).matrix_invZ hd).mulVecZ (path R).holV.fst).apply (Fin.last 3)).congr
    ((near R hd).mono fun _ h => congrArg Prod.snd (toCoord h.1 h.2).symm)

end Law

def FieldJac (o : Shaft) (y : K → Phase K) (s) :=
  HasDifZ y s 1 (difZ (ham o.d.g) (Z o s) (y s))

namespace Path
variable (r : Path o h w s)
include r

theorem jacField (η) {y} (e : J o η =ᶠ[nhdsZ s] y) : FieldJac o y s := by
  unfold FieldJac
  rw [← of_eventually_nhdsZ e]
  exact (r.jacobi η).congr e

theorem jacU : FieldJac o o.U s := r.jacField _ (r.near.mono fun _ n => n.uEq)
theorem jacN : FieldJac o o.N s := r.jacField _ (r.near.mono fun _ n => n.nEq)
theorem jacV : FieldJac o o.V s := r.jacobi (v o)
theorem jacH : FieldJac o (H o) s := r.jacField _ (r.near.mono fun _ n => n.tEq)

theorem fst {y} (hy : FieldJac o y s) :
    (difZ y s 1).1 = difZ (vel o.d.g) (Z o s) (y s) := by
  rw [(show HasDifZ .. from hy).difZ]
  exact (r.reg.hol_ham.difZ_fst _).symm

theorem rateL : difZ o.L s 1 = difZ (vel o.d.g) (Z o s) (H o s) := by
  have a : HasDifZ .. := r.jacH

  rw [(a.fst.congr (g := o.L) (r.near.mono fun _ n => n.L.symm)).difZ]
  exact (r.reg.hol_ham.difZ_fst _).symm

end Path

namespace Law
variable (R : o.Ready h w s) (hd : (o.jac s).det ≠ 0)
include R hd

theorem v_rate :
    (difZ o.V s 1).1 =
      o.a s • (difZ o.U s 1).1 + o.b s • (difZ o.N s 1).1 +
      o.r s • difZ o.L s 1 + o.tv • o.M s := by
  have r := path R
  rw [r.fst r.jacV,r.fst r.jacU,r.fst r.jacN,r.rateL,r.mismatch,phase R hd]
  simp only [r.reg.hol_vel.difZ_dir_add,r.reg.hol_vel.difZ_dir_smul]

theorem mism :
    o.tv • o.M s =
      difZ o.a s 1 • (o.U s).1 + difZ o.b s 1 • (o.N s).1 + difZ o.r s 1 • o.L s := by
  have f := frame R
  have u := ((hol_a R hd).hasDifZ 1).smul (f.hol_u.hasDifZ _).fst
  have n := ((hol_b R hd).hasDifZ 1).smul (f.hol_n.hasDifZ _).fst
  have l := ((hol_r R hd).hasDifZ 1).smul (f.hol_l.hasDifZ _)
  have e := (f.hol_v.hasDifZ 1).fst.difZ
  rw [difZ_congr ((near R hd).mono fun _ h => position h.1 h.2),
    ((u.add n).add l).difZ, v_rate R hd] at e
  rw [← add_right_inj (_ + _ + _), ← e]; abel

theorem tests :
    bil (o.g s) (o.U s).1 (o.tv • o.M s) = -o.twist * o.b s ∧
    bil (o.g s) (o.N s).1 (o.tv • o.M s) = o.twist * o.a s - o.kappa := by
  have r := path R
  have u := wr_uv R
  have n := wr_nv R
  rw [phase R hd] at u n
  simp only [wr_add,wr_smul, wr_un R, wr_self,r.wr_lag hd] at u n
  rw [show wr (o.U s) (H o s) = 0 by rw [← r.uEq,r.wr_H]] at u
  rw [wr_swap (o.N s) (o.U s), wr_un R,
    show wr (o.N s) (H o s) = 0 by rw [← r.nEq,r.wr_H]] at n
  rw [bil_smul,bil_smul]
  constructor
  · linear_combination u
  · linear_combination n

theorem pivot :
    bil (o.g s) (o.U s).1 (o.M s) = -difZ o.f.tilt o.ℓ o.u * o.b s := by
  apply mul_left_cancel₀ R.axes.tv_ne
  rw [← bil_smul, (tests R hd).1, twist R]; ring

theorem shaft :
    o.C s *ᵥ ![difZ o.a s 1, difZ o.b s 1] =
      ![-o.twist * o.b s, o.twist * o.a s - o.kappa] := by
  rw [Shaft.C, screen_tests (path R).sym (orth_u R) (orth_n R) _ _ _ (mism R hd),
    (tests R hd).1,(tests R hd).2]

theorem gramEq :
    o.G s = (o.change s)ᵀ * o.C s * o.change s := by
  refine screen_change (path R).sym (orth_ll R) (orth_u R) (orth_n R)
    _ 0 (o.r s) ?_ ?_
  · rw [duo_mul]
    change _ = (1:K) • _ + (0:K) • _ + _
    rw [one_smul, zero_smul,zero_smul,add_zero,add_zero]
  · rw [duo_mul]
    exact position R hd

theorem law : o.Law s := by
  refine ⟨hol_a R hd, hol_b R hd, hol_r R hd,coord R hd,position R hd,mism R hd,
    v_rate R hd,pivot R hd,shaft R hd,gramEq R hd,?_⟩
  intro P D
  have d : HasDifZ o.change s 1 D := by
    refine hasDifZ_matrix_iffZ.mpr fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact HasDifZ.const (1:K)
    · exact (hol_a R hd).hasDifZ 1
    · exact HasDifZ.const (0:K)
    · exact (hol_b R hd).hasDifZ 1
  rw [difZ_congr ((near R hd).mono fun _ h => gramEq h.1 h.2),
    ((d.transposeZ.matMulZ ((frame R).hol_c.hasDifZ 1)).matMulZ d).difZ, Matrix.add_mul]

end Law

/-! ## Initial length rate -/

theorem segment (R : o.Ready h w s) {t} (ht : t ∈ uIcc 0 s) :
    o.Ready h w t := by
  rw [segment_image] at ht
  obtain ⟨t,ht,rfl⟩ := ht
  exact ⟨subtime R.guide ht,R.fringe,R.axes⟩

namespace Initial

variable (R : o.Ready h w 0)
include R

theorem launch (l : Label) :
    (difZ o.d.fire (o.d.aim (o.ℓ,0)) (l,0)).1 = difZ o.d.q o.ℓ l.1 := by
  have i := HasDifZ.id (x := (o.d.aim (o.ℓ,0)).1) (v := l)
  have y := ((i.pair (.const (0:K))).comp (g := o.d.fire) (lawsAim R.guide).hol).fst.difZ
  simp only [Guide.fire,Guide.run,sail_zero, Guide.start] at y
  exact y.symm.trans (i.fst.comp (g := o.d.q) ((qHol R.guide).at_disc mem_disc_self)).difZ

theorem v_zero : (o.V 0).1 = (o.N 0).1 := by
  have r := path R
  change (J o (v o) 0).1 = _
  rw [← r.nEq,r.fire,r.fire,r.vKey,n,r.k0,dAim,launch R,launch R]

theorem hd : (o.jac 0).det ≠ 0 := by
  have v := (lawsAim R.guide).valid
  exact (det_launch R.guide).symm ▸ mul_ne_zero v.section_ne (K.sqrt_pos.mpr v.pos_delta).ne'

theorem initial : o.Initial := by
  have h := hd R
  have L := Law.law R h
  have coord : o.coord 0 = (o.v,0) := by
    rw [Law.toCoord R h,v_zero R, ← z_n R]
    exact (to_chart (zHol R.guide) h).1 _
  have p : tails o.u o.v *ᵥ ![o.a 0,o.b 0] = tails o.u o.v *ᵥ ![0,1] := by
    rw [tails_mul,tails_mul]
    change Fin.tail (o.a 0 • _ + o.b 0 • _) = Fin.tail ((0:K) • _ + (1:K) • _)
    rw [← L.coord,coord, zero_smul,one_smul,zero_add]
  have eq := congrArg ((tails o.u o.v)⁻¹ *ᵥ ·) p
  simp only [vm_inv (tails_det R)] at eq
  have a : o.a 0 = 0 := congrFun eq 0
  have b : o.b 0 = 1 := congrFun eq 1
  have one : o.change 0 = 1 := by
    rw [Shaft.change,a,b]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨twist R,tails_det R,lo_ne R,j_leaf R,(path R).tv,h,v_zero R,
    by rw [Shaft.G, v_zero R]; rfl, a,b,congrArg Prod.snd coord, ?_⟩
  have k := congrFun L.shaft 1
  have rate := L.gram_rate
  dsimp only at rate
  let D := !![0,difZ o.a 0 1; 0,difZ o.b 0 1]
  have sym : (o.C 0).IsSymm := gramSymm (path R).sym ..
  have tr : Dᵀ * o.C 0 = (o.C 0 * D)ᵀ := by rw [Matrix.transpose_mul,sym]

  have last : (o.C 0 * D) 1 1 = -o.kappa := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,a,mul_zero,zero_sub] at k
    exact k
  rw [rate,one,Matrix.transpose_one,Matrix.mul_one,Matrix.mul_one,
    Matrix.one_mul,Matrix.one_mul,tr,Matrix.add_apply,Matrix.add_apply,
    Matrix.transpose_apply,last]
  ring

end Initial

/-! ## Through the segment -/

section
variable (R : o.Ready h w s)
include R

theorem liftsZ : LiftsOn (Z o) (uIcc 0 s) := R.guide.safe.reach.flow.lifts
theorem liftsH : LiftsOn (H o) (uIcc 0 s) := R.guide.safe.reach.flow.lifts_rhs

theorem liftsG : LiftsOn o.g (uIcc 0 s) := by
  obtain ⟨_,_,_,T,_⟩ := R.guide.safe.tank
  obtain ⟨_,lift,_⟩ := T.breathes
  refine lift.comp (f := fun t => (Z o t).1) (liftsZ R).fst ?_
  rw [segment_image]
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨_, ⟨t,ht,?_⟩,mem_disc_self⟩
  change size ((Z o (s*t)).1 - (Z o (s*t)).1) ≤ _
  rw [sub_self, Cart.size_zero]
  exact (mul_pos T.pos_r T.pos_x).le

theorem liftsJ (η) : LiftsOn (J o η) (uIcc 0 s) := by
  have frac {t} (ht : t ∈ uIcc 0 s) : t*s⁻¹ ∈ Icc (0 : K) 1 ∧ s*(t*s⁻¹) = t := by
    rw [segment_image] at ht
    obtain ⟨t,ht,rfl⟩ := ht
    by_cases hs : s = 0
    · simp [hs]
    · dsimp only; rw [mul_comm s t, mul_assoc, mul_inv_cancel₀ hs,mul_one, mul_comm s t]
      exact ⟨ht,rfl⟩
  let x := difZ (start o.d) (o.ℓ,o.d.j o.ℓ) (k o η).1

  have lm := (R.guide.safe.move_lifts x).comp
    (U := uIcc 0 s) (LiftsOn.id.mul (.const s⁻¹)) (fun _ ht => (frac ht).1)
  refine (lm.add ((LiftsOn.const (k o η).2).smul (liftsH R))).congr ?_
  intro t ht
  have r := path (segment R ht)
  dsimp only
  rw [(frac ht).2,r.fire]
  exact (fire_dif (lawsAim r.g).hol_start (lawsAim r.g).safe _).symm

theorem through : o.Through (uIcc 0 s) := by
  have u := (liftsJ R (u o)).congr (f' := o.U) (fun _ h => (path (segment R h)).uEq)
  have n := (liftsJ R (n o)).congr (f' := o.N) (fun _ h => (path (segment R h)).nEq)
  have v := liftsJ R (v o)
  exact ⟨(liftsH R).fst.congr (fun _ h => (path (segment R h)).L.symm), liftsG R, u,n,v,
    gramLift (liftsG R) u.fst n.fst, gramLift (liftsG R) u.fst v.fst⟩

theorem solves [SolveTheory] (hd : ∀ t ∈ uIcc 0 s, (o.jac t).det ≠ 0) :
    SolvesZ o.rhs o.coeff (uIcc 0 s) := by
  have f := through R
  have gi := invLift f.c (fun t ht => Law.cdet (segment R ht) (hd t ht))
  have v := f.g.mulVec f.v.fst
  have p : LiftsOn o.coeff (uIcc 0 s) :=
    (gi.mulVec (pairLift (f.u.fst.dotGeo v) (f.n.fst.dotGeo v))).congr
      (fun _ ht => (Law.coeff (segment R ht) (hd _ ht)).symm)
  refine SolvesZ.of_hasDifZ p
    (gi.mulVec (pairLift ((LiftsOn.const _).mul (p.apply 1))
      (((LiftsOn.const _).mul (p.apply 0)).sub (.const _)))) ?_
  intro t ht
  have Rt := segment R ht.mem
  have dt := hd t ht.mem
  have L := Law.law Rt dt
  refine (pairDif (L.hol_a.hasDifZ 1) (L.hol_b.hasDifZ 1)).congr_value ?_
  refine (vm_inv (Law.cdet Rt dt) _).symm.trans ?_
  rw [L.shaft]; rfl

end

omit [Zoom] in
theorem shaftAPI [SolveTheory] : ShaftAPI where
  toChart R := to_chart (zHol R)
  det_launch := det_launch
  initial R := Initial.initial (segment R left_mem_uIcc)
  frame := frame
  law := Law.law
  through := through
  solves R := solves R

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof
