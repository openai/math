module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt.BeltMeridian

/-!
# Cartesian map of the glider belt

Towards `Belt.Geometry`, continuing from the meridian dictionary.
We calculate the frame (columns, equivariance, determinant and
uniform bounds), chart Jacobian, and regularity and bi-geometric
information on this patch. The precise approximation of the finding
map, and the Lipschitz estimates, come later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc ZoomCalc.Cart Ultra Stage
open scoped Matrix Matrix.Norms.Elementwise

open scoped KBnd KArith

variable [Zoom]

/-! ### Frame calculation -/

omit [Zoom] in
lemma all4 {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

omit [Zoom] in
lemma diag2_diag {α : Type} [Semiring α] (a b : Fin 2 → α) :
    diag2 (Matrix.diagonal a) (Matrix.diagonal b) =
      Matrix.diagonal (vec4 (a 0) (a 1) (b 0) (b 1)) := by
  apply Matrix.ext
  apply all4 <;> apply all4 <;> rfl

lemma col_zero (q : KV 4) : ∀ i, AxK.polarJac q i 0 = AxK.dt i :=
  all4 rfl rfl rfl rfl

lemma col_one (q : KV 4) : ∀ i, AxK.polarJac q i 1 = AxK.axis (AxK.polar q) i := by
  refine all4 rfl ?_ ?_ rfl
  · change -q 2 * _ * _ = -(q 2 * (_ * _)); karith
  · exact mul_assoc ..

lemma col_rev (q : KV 4) :
    AxK.polarJac (AxK.polarRev q) = AxK.revM * AxK.polarJac q * signM := by
  unfold AxK.revM signM
  apply Matrix.ext
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, AxK.polarJac, AxK.polarRev,
    vec4_1, vec4_2, vec4_3, K.cos_neg, K.sin_neg]
  apply all4 <;> apply all4 <;>
    dsimp only [rows4_0, rows4_1, rows4_2, rows4_3, vec4_0, vec4_1, vec4_2, vec4_3] <;>
    karith

lemma col_shift [AxK.Theory] (q : KV 4) (u : K) :
    AxK.polarJac (AxK.shiftZ u q) = AxK.rotM u * AxK.polarJac q := by
  apply Matrix.ext
  have e (i j) : (AxK.rotM u * AxK.polarJac q) i j =
      AxK.rot u (fun k => AxK.polarJac q k j) i :=
    congrFun (AxK.rotM_mulVec u _) i
  simp only [e]
  simp only [AxK.rot, AxK.polarJac, AxK.shiftZ, vec4_1, vec4_2, vec4_3, K.sin_add,
    K.cos_add, rows4_0, rows4_1, rows4_2, rows4_3]
  apply all4
  · intro; rfl
  · apply all4 <;>
      dsimp only [rows4_1, vec4_0, vec4_1, vec4_2, vec4_3] <;>
      karith
  · apply all4 <;>
      dsimp only [rows4_2, vec4_0, vec4_1, vec4_2, vec4_3] <;>
      karith
  · intro; rfl

lemma dt_abs : ∀ i, |AxK.dt i| ≤ 1 := by
  apply all4 <;> dsimp only [AxK.dt, vec4_0, vec4_1, vec4_2, vec4_3] <;> kbnd []

lemma limInv {n : ℕ} {A : KMat n n} (h : ∀ i j, Limited (A i j)) (d : Limited A.det⁻¹) :
    Limited A⁻¹ := by
  let L : Subring K := {
    carrier := {x | Limited x}
    zero_mem' := Limited.zero
    one_mem' := Limited.one
    add_mem' := Limited.add
    mul_mem' := Limited.mul
    neg_mem' := Limited.neg }
  have det (B : KMat n n) (h : ∀ i j, B i j ∈ L) : B.det ∈ L := by
    rw [Matrix.det_apply']
    exact L.sum_mem (fun _ _ => L.mul_mem (intCast_mem L _) (L.prod_mem (fun _ _ => h _ _)))
  rw [Matrix.inv_def, Ring.inverse_eq_inv, limited_matrix_iff]
  intro i j
  rw [Matrix.smul_apply, Matrix.adjugate_apply]
  refine d.mul (det _ ?_)
  intro a b
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split
  · split
    · exact L.one_mem
    · exact L.zero_mem
  · exact h _ _

lemma room_of_near [AxK.Theory] {X} (hr : |AxK.srad X - 3| ≤ 0.05) (hk : |X 3| ≤ 0.05) :
    X ∈ room := by
  have e : AxK.cylrad X = K.sqrt (AxK.srad X ^ 2 - X 3 ^ 2) := by
    rw [AxK.srad_sq', add_sub_cancel_right, K.sqrt_sq (AxK.cylrad_nonneg X)]
  exact ⟨by kbnd [hr], by rw [e]; kbnd [hr,hk]⟩

section

variable [Request] [Design] [Block] [Ridge] [Loop]

section

variable (b : Belt) (t y : K) (z : KV 2)

lemma polar_eq : b.polar t y z = vec4 t y (b.toPolar z 0) (b.toPolar z 1) :=
  ext4 rfl rfl rfl rfl

lemma frame_eq : b.frame t y z = AxK.polarJac (b.polar t y z) *
    Matrix.diagonal (vec4 (K.real (√3)) (1/3) (b.mag.scaleR (b.x z 0)) b.mag.rad⁻¹) := by
  rw [frame, Magnitude.merJac, diag2_diag]
  rfl

lemma jac_eq : b.jac t y z = AxK.polarJac (b.polar t y z) *
    Matrix.diagonal (vec4 1 1 (b.len * b.mag.scaleR (b.x z 0)) (b.len * b.mag.rad⁻¹)) := by
  rw [jac, ← Matrix.diagonal_one, Magnitude.merJac, ← Matrix.diagonal_smul, diag2_diag]
  rfl

lemma jac_zero (i) : b.jac t y z i 0 = AxK.dt i := by
  rw [jac_eq, Matrix.mul_diagonal, col_zero, vec4_0, mul_one]

lemma jac_one (i) : b.jac t y z i 1 = AxK.axis (b.send t y z) i := by
  rw [jac_eq, Matrix.mul_diagonal, col_one, vec4_1, mul_one]; rfl

lemma frame_zero (i) : b.frame t y z i 0 = K.real (√3) * AxK.dt i := by
  rw [frame_eq, Matrix.mul_diagonal, col_zero, vec4_0, mul_comm]

lemma frame_one (i) : b.frame t y z i 1 = AxK.axis (b.send t y z) i / 3 := by
  rw [frame_eq, Matrix.mul_diagonal, col_one, vec4_1, mul_one_div]; rfl

lemma jac_mer (i) : ∀ j, 2 ≤ j → b.jac t y z i j = b.len * b.frame t y z i j := by
  simp only [jac_eq, frame_eq, Matrix.mul_diagonal]
  apply all4
  · intro h; exact ((by decide : ¬ (2:Fin 4) ≤ 0) h).elim
  · intro h; exact ((by decide : ¬ (2:Fin 4) ≤ 1) h).elim
  · exact fun _ => mul_left_comm ..
  · exact fun _ => mul_left_comm ..

lemma polar_rev : b.polar (-t) (-y) (mirror z) = AxK.polarRev (b.polar t y z) := by
  refine ext4 rfl rfl rfl ?_
  change (0 + b.len * -z 1) / _ = -((0 + b.len * z 1) / _)
  karith

lemma frame_rev :
    b.frame (-t) (-y) (mirror z) = AxK.revM * b.frame t y z * signM := by
  rw [frame_eq, frame_eq, polar_rev, col_rev, show b.x (mirror z) 0 = b.x z 0 from rfl]
  apply Matrix.ext
  intro i j
  simp only [signM, AxK.revM, Matrix.mul_diagonal, Matrix.diagonal_mul]
  karith

variable [AxK.Theory]

lemma send_rev : b.send (-t) (-y) (mirror z) = AxK.rev (b.send t y z) := by
  rw [send, polar_rev]; exact AxK.polar_polarRev _

lemma send_shift (dt dy : K) :
    b.send (t+dt) (y+dy) z = AxK.rot dy (AxK.shiftT dt (b.send t y z)) := by
  rw [send, send, ← AxK.polar_shiftT, ← AxK.polar_shiftZ]
  exact congrArg _ (ext4 rfl rfl rfl rfl)

lemma frame_shift (dt dy : K) :
    b.frame (t+dt) (y+dy) z = AxK.rotM dy * b.frame t y z := by
  rw [frame_eq, frame_eq, ← Matrix.mul_assoc, ← col_shift]
  rfl

end

variable {b : Belt} {w : ℝ}

namespace Small

variable (s : b.Small w)
include s

/-! ### Size bounds and location -/

lemma send_inv [AxK.Theory] {X y} (hr : |AxK.srad X - 3| ≤ 0.5)
    (h : X ∈ AxK.polarTarget y) :
    b.send (X 0) (AxK.longitude y X) (b.find X) = X := by
  rw [send, polar_eq, find, s.toPolar_ofPolar hr]
  exact AxK.polar_polarInv h

lemma send_find [AxK.Theory] {X} (hr : |AxK.srad X - 3| ≤ 0.5) (h : 0 < AxK.cylrad X) :
    ∃ t y, b.send t y (b.find X) = X := by
  obtain ⟨y, -, hy⟩ := AxK.exists_target h
  exact ⟨_, _, s.send_inv hr hy⟩

section

variable [GenericAPI.SizeTheory] (t y : K) {z : KV 2}

lemma polar_mem (h : size z ≤ 20) : b.polar t y z ∈ AxK.polarDom := by
  change 0 < b.toPolar z 0 ∧ |b.toPolar z 1| < _
  kbnd [s.toPolarLoc h, pi_bounds]

lemma frame_mer (h : size z ≤ 20) : ∀ i,
    |b.frame t y z i 2| ≤ 0.9 ∧ |b.frame t y z i 3| ≤ 1.1 := by
  simp only [frame_eq, Matrix.mul_diagonal]
  rw [polar_eq]
  dsimp only [AxK.polarJac, vec4_1, vec4_2, vec4_3]
  apply all4 <;>
    dsimp only [rows4_0, rows4_1, rows4_2, rows4_3, vec4_2, vec4_3] <;>
    kbnd [s.scaleR_bounds h, s.rad, s.toPolarLoc h]

variable [AxK.Theory]

lemma axis_i (h : size z ≤ 20) : ∀ i, |AxK.axis (b.send t y z) i| ≤ 4 := by
  rw [send, AxK.polar_eq, polar_eq]
  apply all4 <;>
    dsimp only [AxK.axis, vec4_0, vec4_1, vec4_2, vec4_3] <;>
    kbnd [s.toPolarLoc h]

lemma axis_bound (h : size z ≤ 20) : size (AxK.axis (b.send t y z)) ≤ 4 := by
  refine size_le_iff.mpr ⟨by kbnd [], ?_⟩
  rintro ⟨i,_⟩; exact s.axis_i t y h i

lemma frame_i (h : size z ≤ 20) (i) : ∀ j, |b.frame t y z i j| ≤ 2 := by
  apply all4
  · rw [frame_zero, rt3]; kbnd [dt_abs i]
  · rw [frame_one]; kbnd [s.axis_i t y h i]
  · kbnd [s.frame_mer t y h i]
  · kbnd [s.frame_mer t y h i]

lemma frame_bound (h : size z ≤ 20) : size (b.frame t y z) ≤ 2 := by
  refine size_le_iff.mpr ⟨by kbnd [], ?_⟩
  rintro ⟨i,j,_⟩; exact s.frame_i t y h i j

lemma det (h : size z ≤ 20) :
    (b.frame t y z).det ∈ Set.Icc (-2) (-0.5) := by
  rw [frame_eq, Matrix.det_mul, AxK.det_polarJac, Matrix.det_diagonal, Fin.prod_univ_four,
    polar_eq, rt3]
  dsimp only [vec4_0, vec4_1, vec4_2, vec4_3]
  kbnd [s.toPolarLoc h, s.rad, s.scaleR_bounds h]

lemma frame_det (h : size z ≤ 20) : ExactPrice 0 (b.frame t y z).det :=
  ⟨(lim100 (by kbnd [s.det t y h])).price, low100 (by kbnd [s.det t y h])⟩

lemma frame_inv (h : size z ≤ 20) : Limited ((b.frame t y z)⁻¹) :=
  limInv (fun i j => lim100 (by kbnd [s.frame_i t y h i j]))
    (lim100 (by kbnd [s.det t y h]))

lemma srad_send (h : size z ≤ 20) : AxK.srad (b.send t y z) = b.toPolar z 0 :=
  AxK.srad_polar (s.polar_mem t y h)

lemma latitude_send (h : size z ≤ 20) : AxK.latitude (b.send t y z) = b.toPolar z 1 :=
  AxK.latitude_polar (s.polar_mem t y h)

lemma find_send (h : size z ≤ 20) : b.find (b.send t y z) = z := by
  rw [find, s.srad_send t y h, s.latitude_send t y h]
  simpa only [vec2_eta] using s.ofPolar_toPolar h

lemma send_near (h : size z ≤ 20) :
    |AxK.srad (b.send t y z) - 3| ≤ 0.000001 ∧
    |AxK.cylrad (b.send t y z) - 3| ≤ 0.000001 ∧
    |b.send t y z 3| ≤ 0.000001 := by
  rw [s.srad_send t y h, send, AxK.cylrad_polar (s.polar_mem t y h), AxK.polar_eq, polar_eq]
  dsimp only [vec4_2, vec4_3]
  kbnd [s.toPolarLoc h]

lemma send_mem (h : size z ≤ 20) : b.send t y z ∈ room := by
  change |_ - 3| ≤ _ ∧ 2 ≤ _
  kbnd [s.send_near t y h]

lemma ridge [IntegrationTheory] [ElemTheory] (h : size z ≤ 20) :
    |(AxK.srad (b.send t y z) - 3) / b.mag.s - 1/200| ≤ 0.000001 := by
  have bound := s.toPolar_bound h
  rw [← s.margin_eq] at bound
  have d : |b.toPolar z 0 - b.mag.rad| ≤ b.mag.s * 1e-20 :=
    atom (bound.trans s.margin_s) 0
  rw [s.srad_send t y h, div_sub' s.s_pos.ne']
  have e : b.toPolar z 0 - 3 - b.mag.s * (1/200) = b.toPolar z 0 - b.mag.rad := by
    rw [Magnitude.rad, ridgeR, map_div₀, map_one, map_ofNat]; karith
  rw [e, abs_div, abs_of_pos s.s_pos]
  apply le_trans _ (by kbnd [] : (1e-20:K) ≤ _)
  rw [div_le_iff₀ s.s_pos, mul_comm]; exact d

end

section
variable [GenericAPI.SizeTheory] [ElemTheory] [ArcTheory] [AxK.Theory]

lemma sendChain {A : Type} [Add A] [SMul K A] {f : A → KV 4} {x u : A} {v : KV 4}
    (hf : HasDifZ f x u v) (h : f x ∈ patch) :
    HasDifZ (fun p => b.send4 (f p)) x u
      (b.jac (f x 0) (f x 1) (bot2 (f x)) *ᵥ v) := by
  let g p := b.polar (f p 0) (f p 1) (bot2 (f p))
  have dz : HasDifZ (fun p => bot2 (f p)) x u (bot2 v) := by
    apply hasDifZ_pi_iff.mpr
    intro i
    fin_cases i
    · exact hf.apply 2
    · exact hf.apply 3
  have dp := s.toPolarChain dz h
  have dg : HasDifZ g x u
      (diag2 1 (b.len • b.mag.merJac (b.x (bot2 (f x)))) *ᵥ v) := by
    rw [diag2_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    apply hasDifZ_pi_iff.mpr
    exact all4 (hf.apply 0) (hf.apply 1) (dp.apply 0) (dp.apply 1)
  refine (dg.comp (g := AxK.polar) ⟨_, AxK.hol_polar _⟩).congr_value ?_
  rw [AxK.difZ_polar, Matrix.mulVec_mulVec]; rfl

lemma send_hasDifZ {q} (h : q ∈ patch) (v) :
    HasDifZ b.send4 q v (b.jac (q 0) (q 1) (bot2 q) *ᵥ v) :=
  s.sendChain .id h

lemma jac_send {q} (h : q ∈ patch) : Glide.jac b.send4 q = b.jac (q 0) (q 1) (bot2 q) := by
  apply Matrix.ext
  intro i j
  have hd := s.send_hasDifZ h (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at hd
  exact (hd.apply i).difZ

end
end Small
end

/-! ### Transfer and rates -/

structure Clear (q : KV 4) (f : KV 4 → K) (g : Hy (V 4 → ℝ)) : Prop where
  draw : DrawsAt f g q
  hol : Hol f (disc 0 q)
  maps : Set.MapsTo f (disc 0 q) (disc 0 (f q))

section
variable {q : KV 4} {f : KV 4 → K} {g : Hy (V 4 → ℝ)}

lemma Clear.proj (i : Fin 4) : Clear q (fun p => p i) (fun p => p i) :=
  ⟨DrawsAt.id.apply i, Hol.id.apply i, fun _ hy => High.apply hy i⟩

lemma Smooth.clear [ArcTheory] (h : Smooth q f g) : Clear q f g :=
  ⟨h.draw, h.fair.hol, by
    simpa only [mul_zero, add_zero] using h.fair.mapsTo (q := 0) (by rw [neg_zero])⟩

lemma Smooth.inv [ArcTheory] (h : Smooth q f g) (d : 0.01 ≤ |f q|) :
    Smooth q (fun p => (f p)⁻¹) (fun p => (g p)⁻¹) := by
  simpa only [one_div] using Smooth.one.div h d

lemma Smooth.three : Smooth q (fun _ => 3) (fun _ => 3) :=
  .const (.ofNat 3) (Shadows.ofNat 3).price

variable [ElemTheory]

lemma Clear.cos (h : Clear q f g) :
    Smooth q (fun p => (f p).cos) (fun p => Real.cos (g p)) :=
  ⟨h.draw.cos, le_rfl, (hol_cos _).comp h.hol h.maps, fun _ _ => by rw [neg_zero]; exact .cos _⟩

lemma Clear.sin (h : Clear q f g) :
    Smooth q (fun p => (f p).sin) (fun p => Real.sin (g p)) :=
  ⟨h.draw.sin, le_rfl, (hol_sin _).comp h.hol h.maps, fun _ _ => by rw [neg_zero]; exact .sin _⟩

end

variable [GenericAPI.SizeTheory]

lemma sBottom {q} (h : q ∈ patch) (i) :
    Smooth q (fun p => bot2 p i) (fun p => bot2 p i) := by
  have hd : |bot2 q i| ≤ 20 := atom h i
  have hp : Price 0 (bot2 q i) := (lim100 (by kbnd [hd])).price
  fin_cases i
  · exact Smooth.proj 2 hp
  · exact Smooth.proj 3 hp

namespace Small

variable [Request] [Design] [Block] [Ridge] [Loop] {b : Belt} {w : ℝ} {r : Hy BeltR}
variable [ElemTheory] [ArcTheory] [TransferTheory]
variable (s : b.Small w) (l : b.Link r)
include s

section

variable {q} (h : q ∈ patch)
include l h

lemma sRadiusPolar : Smooth q
    (fun p => b.toPolar (bot2 p) 0) (fun p => r.toPolar (bot2 p) 0) :=
  s.sTo l (sBottom h) h _

lemma sLatitude : Clear q
    (fun p => b.toPolar (bot2 p) 1) (fun p => r.toPolar (bot2 p) 1) :=
  (s.sTo l (sBottom h) h 1).clear

lemma sSend : ∀ i, Clear q (fun p => b.send4 p i) (fun p => r.send4 p i) :=
  let R := s.sRadiusPolar l h
  let L := s.sLatitude l h
  let Y := Clear.proj (q := q) 1
  all4 (Clear.proj 0) (R.mul (L.cos.mul Y.cos)).clear
    (R.mul (L.cos.mul Y.sin)).clear (R.mul L.sin).clear

lemma send_draw : DrawsAt b.send4 r.send4 q :=
  .pi (fun i => (s.sSend l h i).draw)

lemma sPolarJac : ∀ i j, Smooth q
    (fun p => AxK.polarJac (b.polar (p 0) (p 1) (bot2 p)) i j)
    (fun p => Ax.polarJac (r.polar (p 0) (p 1) (bot2 p)) i j) := by
  have R := s.sRadiusPolar l h
  have L := s.sLatitude l h
  have Y := Clear.proj (q := q) 1
  apply all4
  · exact all4 Smooth.one Smooth.zero Smooth.zero Smooth.zero
  · exact all4 Smooth.zero ((R.neg.mul L.cos).mul Y.sin) (L.cos.mul Y.cos)
      ((R.neg.mul L.sin).mul Y.cos)
  · exact all4 Smooth.zero ((R.mul L.cos).mul Y.cos) (L.cos.mul Y.sin)
      ((R.neg.mul L.sin).mul Y.sin)
  · exact all4 Smooth.zero Smooth.zero L.sin (R.mul L.cos)

lemma sFrame (i j) : Smooth q (fun p => b.frame4 p i j) (fun p => r.frame4 p i j) := by
  simp only [frame4, frame_eq, BeltR.frame4, BeltR.frame, BeltR.merJac, diag2_diag,
    Matrix.mul_diagonal]
  apply (s.sPolarJac l h i j).mul
  revert j
  exact all4 (Smooth.const (.real _) (Shadows.real _).price)
    (Smooth.one.div .three (by kbnd []))
    (s.sScale l (s.sX l (sBottom h) 0) (s.x_small h 0))
    ((s.sRad l).inv s.rFloor)

lemma frame_draw : DrawsAt b.frame4 r.frame4 q :=
  .matrix (fun i j => (s.sFrame l h i j).draw)

end

lemma send_rate : ShiftRate 0 patch b.send4 := by
  obtain ⟨r,l⟩ := exists_link b
  have lift : LiftsOn b.send4 patch :=
    ⟨r.send4, modelsOn_of_drawsAt (fun _ h => s.send_draw l h)⟩
  exact ⟨⟨lift, fun _ h => hol_pi_iff.mpr (fun i => (s.sSend l h i).hol)⟩,
    fun _ h _ d => high_pi_iff.mpr (fun i => (s.sSend l h i).maps d)⟩

lemma frame_rate : Rate 0 patch b.frame4 := by
  obtain ⟨r,l⟩ := exists_link b
  have lift : LiftsOn b.frame4 patch :=
    ⟨r.frame4, modelsOn_of_drawsAt (fun _ h => s.frame_draw l h)⟩
  have fair q (h : q ∈ patch) : FairZ 0 q b.frame4 :=
    .matrix le_rfl (fun i j => (s.sFrame l h i j).fair)
  exact ⟨⟨lift, fun _ h => (fair _ h).hol⟩, fun _ h => (fair _ h).bound⟩

end Small

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt
