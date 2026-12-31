module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof.Sway

/-!
# Measuring the response at the plane

We compute the Lie derivative extending the edge motion constantly
in the normal direction, then read one momentum slot. This is the
connection between essential oscillator non-resonance and the
displacement reduction (`Dispatch` in Circuit).

The calculation uses twice-momentum, as in Skin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof.AtPlane

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

variable {p : Plane} {w : ℝ}

local notation "Mat" => Matrix (Fin 4) (Fin 4) KC

/-! ## Two fixed small derivative arrays -/

open Plane (getFour)

omit [Zoom] in
private theorem every {P : Fin 4 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0,h 1,h 2,h 3⟩, fun h => Plane.byFour h.1 h.2.1 h.2.2.1 h.2.2.2⟩

private theorem g_eq (p : Plane) (X) :
    p.rest.gc X =
      let x : KC := X 2
      let t := X 3
      let b := castC p.B t * x
      !![castC (sqA p) t, 0, 0, b;
         0, 0, 0, 1;
         0, 0, 1, 0;
         b, 1, 0, castC p.C t * x^2] := by
  apply Matrix.ext
  simp only [Rest.gc, Plane.rest, Plane.metric, Matrix.map_apply, every,
    Matrix.of_apply, getFour, castC, sqA, map_zero, map_one, map_mul, map_pow,
    true_and, and_true]
  simp

def lamp (a j : Fin 4) : KC := if a = j then 1 else 0

theorem poke (X : K4) (j a : Fin 4) {f : K → KC} {d}
    (hf : HasDifZ f (X j) 1 d) :
    HasDifZ (fun Y => f (Y j)) X (Pi.single a 1) (lamp a j * d) := by
  by_cases e : a = j
  · subst a
    simpa [HasDifZ,lamp] using hf
  · intro p
    refine ⟨0,fun t _ _ => ?_⟩
    simp [lamp,e,Ne.symm e]

theorem poke_else (X : K4) {j a : Fin 4} (e : a ≠ j) (f : K → KC) :
    HasDifZ (fun Y => f (Y j)) X (Pi.single a 1) 0 :=
  fun _ => ⟨0, fun t _ _ => by simp [Ne.symm e]⟩

theorem radial_poke (X : K4) (a : Fin 4) :
    HasDifZ (fun Y => (↑(Y 2) : KC)) X (Pi.single a 1) (lamp a 2) := by
  nth_rw 1 [← mul_one (lamp a 2)]
  apply poke
  rw [← KC.ofK_one]
  exact HasDifZ.id.linear (Algebra.linearMap K KC)

def sparse (a b c : KC) : Mat :=
  !![a,0,0,b; 0,0,0,0; 0,0,0,0; b,0,0,c]

private theorem dg [ArcTheory] (hp : p.Valid w) (X) (a) :
    EE.Spot.dm p.rest.gc X a =
      let x : KC := X 2
      let t := X 3
      let T := lamp a 3
      let R := lamp a 2
      sparse (T * rise p t)
        (T * du (castC p.B) t * x + castC p.B t * R)
        (T * du (castC p.C) t * x^2 + castC p.C t * (2*x*R)) := by
  have fn (f : K → K) (hf : UniformZ w f) :
      HasDifZ (fun Y => castC f (Y 3)) X (Pi.single a 1) (lamp a 3 * du (castC f) (X 3)) :=
    poke X 3 a ((hf.ofK.holAt _).hasDifZ 1)
  have d₁ := (fn (sqA p) (hp.A_reg.uniform.pow 2)).difZ
  have d₂ := ((fn _ hp.B_reg.uniform).mul (radial_poke X a)).difZ
  have d₃ := ((fn _ hp.C_reg.uniform).mul ((radial_poke X a).pow 2)).difZ
  simp only [Nat.cast_ofNat, show 2-1 = 1 from rfl, pow_one] at d₃
  apply Matrix.ext
  simp only [EE.Spot.dm, Matrix.of_apply, Cal.D_zoom, g_eq, sparse, every, getFour, rise,
    d₁,d₂,d₃,difZ_const,and_true]

/-! ## Reading the key momentum slot -/

def switch (r h : KC) : Mat :=
  !![r,0,0,0; 0,0,0,1; 0,0,h,0; 0,1,0,0]

def reciprocal (p : Plane) (t : K) := (castC (sqA p) t)⁻¹

open WAction.Skin

private theorem inv (hp : p.Valid w) {X : K4} (hx : X 2 = 0) :
    (p.rest.gc X)⁻¹ = switch (reciprocal p (X 3)) 1 := by
  rw [g_eq]
  apply Matrix.inv_eq_right_inv
  apply Matrix.ext
  have nz : castC (sqA p) (X 3) ≠ 0 := by
    simp [castC,sqA,(hp.A_pos _).ne']
  simp only [switch, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
    Matrix.of_apply, every, getFour, hx, KC.ofK_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, mul_zero, zero_add, add_zero, one_mul, reciprocal, mul_inv_cancel₀ nz]
  simp

private theorem P (hp : p.Valid w) {X : K4} (hx : X 2 = 0) :
    tangent p.rest.gc radial X = switch (reciprocal p (X 3)) 0 := by
  have e : WAction.Skin.w p.rest.gc radial X = radial X := by
    funext i
    simp only [WAction.Skin.w, inv hp hx, Matrix.mulVec, dotProduct, radial,
      Fin.sum_univ_four]
    revert i
    simp [switch,every]
  unfold tangent lsq
  rw [e,inv hp hx]
  apply Matrix.ext
  simp [Matrix.vecMulVec,dotProduct,radial,switch,every]

private theorem half : (EE.half : KC) = 2⁻¹ := by unfold EE.half; rw [map_inv₀,map_ofNat]

variable [ArcTheory]

private theorem dg0 (hp : p.Valid w) {X : K4} (hx : X 2 = 0) (a) :
    EE.Spot.dm p.rest.gc X a =
      sparse (lamp a 3 * rise p (X 3)) (castC p.B (X 3) * lamp a 2) 0 := by
  rw [dg hp,hx]
  simp

private theorem Ksecond (hp : p.Valid w) {X : K4} (hx : X 2 = 0) :
    second p.rest.gc radial X = sparse 0 (2⁻¹ * castC p.B (X 3)) 0 := by
  apply Matrix.ext
  intro i j
  simp only [second, Matrix.of_apply, EE.Spot.nablaCov, EE.nablaCov, EE.Spot.christ,
    EE.Spot.dv, radial, Cal.D_zoom, difZ_const]
  rw [Finset.sum_eq_single 2]
  case h₀ => intros b _ h; rw [ite_eq_right h,mul_zero]
  case h₁ => simp
  simp only [inv hp hx,EE.christ, half, Fin.sum_univ_four, dg0 hp hx, switch,
    Matrix.of_apply, getFour, zero_mul, zero_add, add_zero, one_mul]
  revert i j
  simp [sparse,lamp,every]

private theorem dK (hp : p.Valid w) {X : K4} (hx : X 2 = 0) (h : MF) :
    dSecond p.rest.gc radial h X 3 3 =
      - EE.Spot.dm h X 3 3 2 + 2⁻¹ * EE.Spot.dm h X 2 3 3 := by
  simp only [dSecond, Matrix.of_apply, radial]
  rw [Finset.sum_eq_single 2]
  case h₀ => intros b _ h; rw [ite_eq_right h,mul_zero]
  case h₁ => simp
  simp [EE.Spot.linChrist,EE.linChrist, inv hp hx, EE.christ,half, Fin.sum_univ_four,
    dg0 hp hx, switch, sparse, lamp]
  ring

private theorem dmom_edge (hp : p.Valid w) {X : K4} (hx : X 2 = 0) (h : MF)
    (sym : (h X).IsSymm) :
    dmom p.rest h X 1 1 = (2 * p.rest.mu X) *
      (dSecond p.rest.gc radial h X 3 3 -
        reciprocal p (X 3) * h X 3 0 * castC p.B (X 3)) := by
  simp only [dmom,dMom,mom,meanNum,P hp hx,Ksecond hp hx,EE.pair,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Fin.sum_univ_four, sparse,switch, Matrix.of_apply,getFour,zero_mul,mul_zero,zero_add,
    add_zero,one_mul,mul_one,sub_zero]
  simp only [dTangent,P hp hx,EE.linInv,EE.raise,Matrix.neg_apply,Matrix.mul_apply,
    Fin.sum_univ_four,switch,Matrix.of_apply,getFour,zero_mul,mul_zero,zero_add,add_zero,
    one_mul,mul_one]
  rw [sym.apply 3 0]
  ring

/-! ## Evaluating on displacement -/

variable {Z : Song} {m : K}

def h (p : Plane) (Z : Song) : MF := pullLie p.rest (fun X => Z (X 3))

private theorem h_raw (hz : Voiced m w Z) (X i j) :
    h p Z X i j =
      ∑ a : Fin 4,
        (Z (X 3) a * EE.Spot.dm p.rest.gc X a i j +
          lamp i 3 * du (part Z a) (X 3) * p.rest.gc X a j +
          lamp j 3 * du (part Z a) (X 3) * p.rest.gc X i a) := by
  rw [h,pullLie_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e (i) : Cal.D i (fun Y => Z (Y 3) a) X = _ :=
    (poke X 3 i ((hz a).has _)).difZ
  rw [e,e]
  rfl

private theorem h_edge (hp : p.Valid w) (hz : Voiced m w Z) {X : K4} (hx : X 2 = 0) :
    let t := X 3
    h p Z X 3 1 = du (part Z 3) t ∧
    h p Z X 0 0 = rise p t * part Z 3 t ∧
    h p Z X 3 3 = 2 * du (part Z 1) t ∧
    h p Z X 3 0 = castC (sqA p) t * du (part Z 0) t + castC p.B t * part Z 2 t := by
  simp [h_raw hz,dg0 hp hx,g_eq,hx,Fin.sum_univ_four,lamp,sparse,part]
  exact ⟨mul_comm ..,(two_mul _).symm,congrArg₂ _ (mul_comm ..) (mul_comm ..)⟩

private theorem h32 (hp : p.Valid w) (hz : Voiced m w Z) (X) :
    h p Z X 3 2 = du (part Z 2) (X 3) := by
  simp [h_raw hz,dg hp,g_eq,Fin.sum_univ_four,lamp,sparse]

def line (p : Plane) (Z : Song) (t : K) :=
  2 * (castC p.B t * du (part Z 0) t + castC p.C t * Z t 2)

def quad (p : Plane) (Z : Song) (t : K) :=
  2 * castC p.C t * du (part Z 3) t + du (castC p.C) t * Z t 3

private theorem h33 (hp : p.Valid w) (hz : Voiced m w Z) (X) :
    h p Z X 3 3 =
      2 * du (part Z 1) (X 3) + line p Z (X 3) * ↑(X 2) + quad p Z (X 3) * (↑(X 2) : KC)^2 := by
  simp [h_raw hz,dg hp,g_eq,Fin.sum_univ_four,lamp,sparse,line,quad]
  ring

private theorem dh233 (hp : p.Valid w) (hz : Voiced m w Z) {X : K4} (hx : X 2 = 0) :
    EE.Spot.dm (h p Z) X 2 3 3 = line p Z (X 3) := by
  change difZ (fun Y => h p Z Y 3 3) X (Pi.single 2 1) = _
  have t := ((((poke_else X (by decide : (2:Fin 4) ≠ 3)
    (fun t => 2 * du (part Z 1) t)).add
      ((poke_else X (by decide : (2:Fin 4) ≠ 3) (line p Z)).mul (radial_poke X 2))).add
      ((poke_else X (by decide : (2:Fin 4) ≠ 3) (quad p Z)).mul ((radial_poke X 2).pow 2)))).difZ
  simp only [h33 hp hz]
  simpa [hx,lamp] using t

variable [TransferTheory] [FilterTheory]

private theorem dh332 (hp : p.Valid w) (hz : Voiced m w Z) (X) :
    EE.Spot.dm (h p Z) X 3 3 2 = du (du (part Z 2)) (X 3) := by
  change difZ (fun Y => h p Z Y 3 2) X (Pi.single 3 1) = _
  simp only [h32 hp hz]
  simpa [lamp] using (poke X 3 3 ((hz 2).du.has _)).difZ

variable [PlaneTheory] [ProfileTheory]

private theorem result (hp : p.Valid w) (hz : Voiced m w Z) {X : K4} (hx : X 2 = 0) :
    dmom p.rest (h p Z) X 1 1 = -2 * castC p.A (X 3) * osc p (part Z 2) (X 3) := by
  have vol : p.rest.mu X = castC p.A (X 3) := congrArg _ (hp.geometry.vol X)
  rw [dmom_edge hp hx (h p Z) (hp.geometry.valid.field.sym_lie (fun Y => Z (Y 3)) X), dK hp hx, dh332 hp hz,
    dh233 hp hz hx, (h_edge hp hz hx).2.2.2, vol]
  have nz : (↑(p.A (X 3)) : KC) ≠ 0 := by simp [(hp.A_pos _).ne']
  simp [osc, Plane.k, castC, sqA, reciprocal, part, line]
  field_simp
  ring

/-- The displacement response has exactly the four measured slots
of the circuit inversion (plus one DC pivot reading). -/
theorem dispatch [Request] [Design] [Forecast] {s : Stage} {i : Beat}
    (hp : s.toPlane.Valid w) (hz : Voiced (twist s i) w Z) :
    Dispatch s i Z (sway s.rest (tint s i) Z) := by
  have e : sway s.rest (tint s i) Z = pat s i (h s.toPlane Z) := by
    rw [sway,show winds (tint s i) Z = (fun X => Z (X 3)) from ?_]
    · rfl
    · funext X j; simp [winds,paint,Label.b,Label.q,tint,part]
  rw [e]
  have eq (a b) (f : K → KC)
      (he : ∀ u, slot s.rest (h s.toPlane Z) (section4 0 u) a b = f u) (k) :
      pat s i (h s.toPlane Z) (k,a,b) = coeff (twist s i) f k :=
    congrFun (congrArg _ (funext he)) _
  have tr u := h_edge hp hz (X := section4 0 u) rfl
  exact ⟨eq _ _ _ (fun u => by
    change 1 * dmom _ _ _ 1 1 = _
    rw [one_mul,result hp hz (X := section4 0 u) rfl]
    rfl),
    eq _ _ _ fun u => (tr u).1,
    eq _ _ _ fun u => (tr u).2.1,
    eq _ _ _ fun u => (tr u).2.2.1,
    eq _ _ _ fun u => (tr u).2.2.2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof.AtPlane
