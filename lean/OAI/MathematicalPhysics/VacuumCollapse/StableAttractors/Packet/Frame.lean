module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Tester

/-!
# Positive branch coordinates

[EPacket.Symbol, Slice.3] After `Lead`, `Tester`: assemble the coordinates
and compute the generator through the second term.

The constraint rows are normalized linearized constraint readings;
the gauge rows are left at their principal formulas. Taken with
the physical rows these give coordinates on the positive
branch, with a full symbolic inverse.

* `Frame.reading`, `writing`: mutually inverse.
* `Frame.has_gen_prime`: generator through linear term.
* `Frame.response`: gauge column; prepare for leakage bounds.

We have not used even approximate vacuum: how well the constraint/gauge
subspaces are actually invariant is the issue for `Leakage`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section

open scoped Est Tester

open ER PS Pad
open scoped Matrix Matrix.Norms.Elementwise

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {S : Scope} {P : Patch S}

/-! ## Row blocks -/

namespace Frame

def sel {σ : Type} (i : σ → BIndex) : Mx σ BIndex :=
  (1 : Mx BIndex BIndex).submatrix i id

def put {σ : Type} (i : σ → BIndex) : Mx BIndex σ :=
  (1 : Mx BIndex BIndex).submatrix id i

omit [Fintype ι] in
theorem sel_mul {σ : Type} (i : σ → BIndex) (a : Mx BIndex ι) :
    sel i * a = a.submatrix i id := by
  ext j k
  change ((1 : Mx BIndex BIndex) * a) (i j) k = _
  rw [Matrix.one_mul]; rfl

omit [Fintype ι] in
theorem mul_put {σ : Type} (i : σ → BIndex) (a : Mx ι BIndex) :
    a * put i = a.submatrix id i := by
  ext k j
  change (a * (1 : Mx BIndex BIndex)) k (i j) = _
  rw [Matrix.mul_one]; rfl

end Frame

scoped macro "grab[" i:term "]" : term => `(Q.const _ (Frame.sel $i))
scoped macro "plant[" i:term "]" : term => `(Q.const _ (Frame.put $i))

namespace Frame
open scoped Pad.Q

-- Assemble row blocks.

def bundle :
    (Mx (Fin 4) ι × Mx (Fin 2) ι × Mx (Fin 4) ι) →L[ℝ] Mx BIndex ι :=
  LinearMap.toContinuousLinearMap {
    toFun v := Matrix.of (BIndex.build v.1 v.2.1 v.2.2)
    map_add' := by intros; ext (i|i|i) <;> rfl
    map_smul' := by intros; ext (i|i|i) <;> rfl
  }

variable {w : ℝ}

def pack (a : Pen S w (Mx (Fin 4) ι)) (b : Pen S w (Mx (Fin 2) ι))
    (d : Pen S w (Mx (Fin 4) ι)) : Pen S w (Mx BIndex ι) :=
  (a.pair (b.pair d)).clm bundle

open BIndex

variable (N : Node P) (d : Coin P)

theorem sel_pack (a : Pen S w (Mx (Fin 4) ι)) (b : Pen S w (Mx (Fin 2) ι))
    (e : Pen S w (Mx (Fin 4) ι)) :
    grab[c] ⋆[d] (pack a b e).q N d = a.q N d ∧
    grab[y] ⋆[d] (pack a b e).q N d = b.q N d ∧
    grab[x] ⋆[d] (pack a b e).q N d = e.q N d := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Coin.const_left] <;> leafwise <;> wipe_page <;> rw [sel_mul] <;> rfl

theorem partition : put c * sel c + put y * sel y + put x * sel x = 1 := by
  symm
  rw [← Matrix.one_mul (1 : Mx BIndex BIndex), add_assoc]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem part :
    plant[c] ⋅₀ grab[c] + plant[y] ⋅₀ grab[y] + plant[x] ⋅₀ grab[x] = unitMx P.pad BIndex := by
  leafwise; exact partition

theorem select {a b : P.pad.Q (Mx BIndex ι)}
    (hc : grab[c] ⋅₀ a = grab[c] ⋅₀ b)
    (hy : grab[y] ⋅₀ a = grab[y] ⋅₀ b)
    (hx : grab[x] ⋅₀ a = grab[x] ⋅₀ b) :
    a = b := by
  rw [← unit_point (a := a), ← unit_point (a := b), ← part]
  simp only [Pairing.add_left, point_assoc, hc, hy, hx]

/-! ## Constraint normalization -/

open Glass

-- Scalar principal symbol criterion (also used for gauge response).

def Scalar [DecidableEq ι] (a : Pen S w (Mx ι ι)) (f : Glass → Z4 → ℂ) : Prop :=
  ∀ ⦃P : Patch S⦄ (N : Node P), (a.q N 0).Has (fun z => f N.g z • 1)

theorem Scalar.pair [DecidableEq ι] {w' : ℝ}
    {a : Pen S w (Mx ι ι)} {b : Pen S w' (Mx ι ι)} {f g : Glass → Z4 → ℂ}
    (ha : Scalar a f) (hb : Scalar b g) (hw : w + w' = 0)
    (recip : ∀ {G : Glass} {z : Z4}, G.Good z → f G z * g G z = 1) : a.InversePair b where
  weight := hw
  right N := by
    plates N z h [ha N, hb N]
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, recip h.toGood, one_smul]
  left N := by
    plates N z h [ha N, hb N]
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm, recip h.toGood, one_smul]

private theorem recip {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (-Complex.I * ↑a * ↑(b⁻¹)) * (Complex.I * ↑(a⁻¹) * ↑b) = 1 := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  simp [Complex.I_sq]

theorem fluxInv : OfPoint (-(1 / 2)) (fun G z => (G.flux z)⁻¹) where
  raw := rfl
  reg hs := (flux_ofPoint.reg hs).inv hs.flux_pos.ne'
  dil h _ ht := by
    rw [flux_ofPoint.dil h ht, Real.rpow_neg ht.le,
        smul_eq_mul, mul_inv, smul_eq_mul]

def fluxFactor : Pen S (1 / 2) ℂ :=
  .point (flux_ofPoint.clm (-Complex.I • Complex.ofRealCLM))

def invFactor : Pen S (-(1 / 2)) ℂ :=
  .point (fluxInv.clm (Complex.I • Complex.ofRealCLM))

def length : Pen S 1 ℂ :=
  .point (n_ofPoint.clm Complex.ofRealCLM)

def normalizeC : Pen S (-(1 / 2)) (Mx (Fin 4) (Fin 4)) :=
  fluxFactor ◆[-(1/2)] Tester.ni ◆[-(1/2)] (.unit _)

def raw : Pen S (1 / 2) (Mx (Fin 4) (Fin 4)) :=
  invFactor ◆[1/2] length ◆[1/2] (.unit _)

theorem has_normal :
    Scalar (normalizeC (S := S)) (fun G z => -Complex.I * ↑(G.flux z) * ↑((n z)⁻¹)) := by
  intro P N
  simp only [normalizeC, Pen.prod_q, Pen.unit_q, Coin.zero_star]
  plates N z h; rfl

theorem has_raw :
    Scalar (raw (S := S)) (fun G z => Complex.I * ↑((G.flux z)⁻¹) * ↑(n z)) := by
  intro P N
  simp only [raw, Pen.prod_q, Pen.unit_q, Coin.zero_star]
  plates N z h; rfl

theorem normalPair : (normalizeC (S := S)).InversePair raw :=
  has_normal.pair has_raw (by norm_num) (fun h => recip h.flux_pos.ne' h.cone.ne')

/-! ## Reading -/

def vel : Pen S 1 (Mx IdS IdS) :=
  S.velocity .e

@[simp] theorem vel_q : vel.q N d = N.vel .e d := rfl

def polar : Pen S (1 / 2) (Mx (Fin 2) IdS) :=
  test0 + test1 ◆[1/2] vel

def axis : Pen S (1 / 2) (Mx (Fin 4) IdS) :=
  .point ((topB_ofPoint.clm (rows x)).clm cxL)

/-- Full branch reading on displacement. -/
def reading : Pen S (1 / 2) (Mx BIndex IdS) :=
  pack (normalizeC ◆[1/2] Body.C.onGraph .e) polar axis

theorem C_row :
    grab[c] ⋆[d] reading.q N d =
      normalizeC.q N d ⋆[d] (Body.C.onGraph .e).q N d := by
  rw [reading, (sel_pack ..).1, Pen.prod_q]

theorem Y_row :
    grab[y] ⋆[d] reading.q N d =
      test0.q N d + test1.q N d ⋆[d] (N.vel .e d) := by
  rw [reading, (sel_pack ..).2.1, polar, Pen.add_q, Pen.prod_q, vel_q]

theorem X_row :
    grab[x] ⋆[d] reading.q N d = axis.q N d :=
  (sel_pack ..).2.2

private theorem topC (G : Glass) (z : Z4) :
    (G.topB z).submatrix c id =
      (G.flux z * (n z)⁻¹) • Body.C.sym G z.1 (G.cov z) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.smul_mulVec, Body.C_sym]
  change ((G.topB z *ᵥ _) ∘ c) = _
  rw [topB, Matrix.smul_mulVec, split_mulVec, mul_smul]
  rfl

theorem has_reading :
    (reading.q N 0).Has (fun z => cx (N.g.topB z)) := by
  let I : Ink P.pad _ _ := ⟨_, N.fits.sym_ofPoint (topB_ofPoint.clm cxL)⟩
  suffices reading.q N 0 = I.q by rw [this]; exact I.has
  have hi : I.q.Has (fun z => cx (N.g.topB z)) := I.has
  apply select
  · rw [← Coin.zero_star, C_row, Coin.zero_star]
    plates N z h [has_normal N, Body.C.has_cov N .e]
    rw [sel_mul, Matrix.smul_mul, Matrix.one_mul]
    change _ = cx ((N.g.topB z).submatrix c id)
    rw [topC, cx_smul, smul_smul, Complex.ofReal_mul]
    congr 1
    linear_combination -(N.g.flux z : ℂ) * (↑((n z)⁻¹) : ℂ) * Complex.I_sq
  · rw [← Coin.zero_star, Y_row, test1_zero, Pairing.zero_left, add_zero]
    plates N z h [test0_zero N]
    rw [sel_mul]
    rfl
  · rw [← Coin.zero_star, X_row]
    plates N z h
    rw [sel_mul]
    rfl

def principalLift : Pen S (-(1 / 2)) (Mx IdS BIndex) :=
  .point (topLift_ofPoint.clm cxL)

theorem has_principalLift :
    (principalLift.q N d).Has (fun z => cx (N.g.topLift z)) := principalLift.has_q N d

attribute [local est high] has_principalLift has_reading

theorem pair : (reading (S := S)).InversePair principalLift where
  weight := by norm_num
  right N := by
    plates N z h
    rw [← cx_mul, h.topB_topLift, cx_one]
  left N := by
    plates N z h
    rw [← cx_mul, h.topLift_topB, cx_one]

def writing : Pen S (-(1 / 2)) (Mx IdS BIndex) := pair.inv

theorem has_writing :
    (writing.q N 0).Has (fun z => cx (N.g.topLift z)) := by
  rw [writing, pair.inv_zero]
  exact has_principalLift N _

theorem read_write :
    reading.q N d ⋆[d] writing.q N d = unitMx _ _ := pair.prod_inv N d

theorem write_read :
    writing.q N d ⋆[d] reading.q N d = unitMx _ _ := pair.inv_prod N d

/-! ## Response in x

The ellipticity for testing x-columns by pure gauges. Uses velocity
for the gauge parameter itself.
-/

/-- x-readout of the gauge wave. -/
def response : Pen S (3 / 2) (Mx (Fin 4) (Fin 4)) :=
  axis ◆[3/2] Body.J.onGraph .x

def factor : Pen S (-(1 / 2)) ℂ :=
  .point (fluxInv.clm (-Complex.I • Complex.ofRealCLM))

def responseParam : Pen S (-(3 / 2)) (Mx (Fin 4) (Fin 4)) :=
  factor ◆[-(3/2)] Tester.ni ◆[-(3/2)] (.unit _)

theorem response_symbol {G : Glass} {z : Z4} (h : G.Good z) :
    (G.topB z).submatrix BIndex.x id * Body.J.sym G z.1 (G.cov z) =
    (G.flux z * Glass.n z) • 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, Body.J_sym]
  change ((G.topB z *ᵥ _) ∘ BIndex.x) = _
  rw [topB, Matrix.smul_mulVec, h.split_symJ, Matrix.smul_mulVec,
    Matrix.one_mulVec, mul_smul]
  rfl

theorem has_response :
    Scalar (response (S := S)) (fun G z => Complex.I * ↑(G.flux z * n z)) := by
  intro P N
  rw [response, Pen.prod_q, Coin.zero_star]
  plates N z h [Body.J.has_cov N .x]
  change cx ((N.g.topB z).submatrix BIndex.x id) * (_ : Mx IdS (Fin 4)) = _
  rw [Matrix.mul_smul, ← cx_mul, response_symbol h.toGood,
    cx_smul, cx_one, smul_smul]

theorem has_responseParam :
    Scalar (responseParam (S := S)) (fun G z => -Complex.I * ↑((G.flux z)⁻¹) * ↑((n z)⁻¹)) := by
  intro P N
  simp only [responseParam, Pen.prod_q, Pen.unit_q, Coin.zero_star]
  plates N z h; rfl

theorem responsePair : (response (S := S)).InversePair responseParam := by
  refine has_response.pair has_responseParam (by norm_num) (fun h => ?_)
  rw [mul_comm, Complex.ofReal_mul, ← mul_assoc Complex.I]
  simpa only [inv_inv] using recip (inv_ne_zero h.flux_pos.ne') h.cone.ne'

/-! ## Generator -/

def gen : Pen S 1 (Mx BIndex BIndex) :=
  (reading.dt + reading ◆[1+1/2] vel) ◆[1] writing

theorem gen_eq :
    gen.q N d = (d.push (Q.D (.inl 0) (reading.q N d)) +
      reading.q N d ⋆[d] (N.vel .e d)) ⋆[d] writing.q N d := by
  simp [gen]

theorem evolution :
    d.push (Q.D (.inl 0) (reading.q N d)) + reading.q N d ⋆[d] (N.vel .e d) =
      gen.q N d ⋆[d] reading.q N d := by
  rw [gen_eq, star_assoc, write_read, star_unit]

theorem evolution' :
    d.push (Q.D (.inl 0) (writing.q N d)) + writing.q N d ⋆[d] gen.q N d =
      N.vel .e d ⋆[d] writing.q N d := by
  have he := congrArg (fun a => d.push (Q.D (.inl 0) a)) (write_read N d)
  rw [Coin.pd, D_unit, Arr.zero, Arr.add, Coin.push, ← Pairing.push_left,
      ← Pairing.push_right] at he

  -- Check after composing on right with reading.
  suffices (d.push (Q.D (.inl 0) (writing.q N d)) + writing.q N d ⋆[d] gen.q N d)
      ⋆[d] reading.q N d = N.vel .e d by
    rw [← this, star_assoc _ (b := reading.q N d), read_write, star_unit]
  rw [Pairing.add_left, star_assoc, ← evolution, Pairing.add_right, ← star_assoc,
    write_read, unit_star, ← add_assoc, Coin.push, Coin.push, he, zero_add]

theorem read_write_zero :
    reading.q N 0 ⋅₀ writing.q N 0 = unitMx _ _ := by rw [← Coin.zero_star, read_write]

theorem gen_zero : gen.q N 0 = N.root BIndex := by
  rw [gen_eq, Coin.push_zero, zero_add, Coin.zero_star, Coin.zero_star, N.vel_zero,
      Node.root, Node.root, point_scalarUnit, point_assoc, read_write_zero]

theorem gen_prime :
    gen.prime N =
      (Q.D (.inl 0) (reading.q N 0) +
        (leftTerm (reading.q N 0) N.rho.q - leftTerm N.rho.q (reading.q N 0)) +
        reading.q N 0 ⋅₀ (N.vel .e).prime) ⋅₀ writing.q N 0 := by
  rw [← point_unit (a := gen.prime N), ← read_write_zero N, ← point_assoc]
  congr 1
  have hd := (Track.eq (by est) (by est)
    (fun t => evolution N (Coin.down P t))).2
  rw [gen_zero, N.vel_zero, Node.root, Node.root, right_scalarUnit, left_scalarUnit,
      point_scalarUnit, scalarUnit_point] at hd
  -- the subprincipal part of the coordinate change cancels
  linear_combination (norm := abel) -hd

end Frame

/-! Match generator to phase transport: Poisson bracket from the
commutator at first order. -/

def poisson {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (phi : Z4 → ℝ) (f : Z4 → E) (z : Z4) :=
  (∑ i, pd (.inr i) phi z • pd (.inl i.succ) f z) -
  (∑ i, pd (.inl i.succ) phi z • pd (.inr i) f z)

theorem pd_cx {F : Z4 → Matrix ι κ ℝ} {z : Z4}
    (hf : DifferentiableAt ℝ F z) (i : Fin 4 ⊕ Fin 3) :
    pd i (fun z => cx (F z)) z = cx (pd i F z) := pd_clm _ cxL hf

theorem pd_skew {p : Z4 → ℝ} {z : Z4}
    (hp : DifferentiableAt ℝ p z) (i : Fin 4 ⊕ Fin 3) :
    pd i (fun z => -Complex.I * ↑(p z)) z = -Complex.I * ↑(pd i p z) :=
  pd_clm _ (-Complex.I • Complex.ofRealCLM) hp

theorem has_poisson
    {a : P.pad.Q ℂ} {b : P.pad.Q (Mx ι κ)} {phi : ℋ (Z4 → ℝ)}
    {f : ℋ (Z4 → Matrix ι κ ℝ)}
    (ha : a.Has (fun z => -Complex.I * ↑(phi z)))
    (hb : b.Has (fun z => cx (f z)))
    (hda : ∀ z : ℋ Z4, P.pad.cell z → Ev (DifferentiableAt ℝ phi z))
    (hdb : ∀ z : ℋ Z4, P.pad.cell z → Ev (DifferentiableAt ℝ f z)) :
    (leftTerm b a - leftTerm a b).Has (fun z => cx (poisson phi f z)) := by
  unfold leftTerm
  apply Q.Has.congr (by est)
  intro z hz
  evt [hda z hz, hdb z hz] with hp hf
  wipe_page
  simp only [poisson, pd_skew hp, pd_cx hf, Finset.smul_sum, smul_smul, ← mul_assoc,
    neg_mul_neg, Complex.I_mul_I, neg_one_mul, neg_smul, Finset.sum_neg_distrib,
    cx_sub, cx_sum, cx_smul]
  abel

theorem Glass.Reg.D_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Glass} {z : Z4} (h : G.Reg z) (f : Z4 → E) :
    G.D f z = pd (.inl 0) f z + poisson G.ham f z := by
  rw [D, fderiv_eq_sum, Fintype.sum_sum_type]
  change ∑ i, (G.path z).1 i • pd (.inl i) f z +
    ∑ i, (G.path z).2 i • pd (.inr i) f z = _
  rw [Fin.sum_univ_succ, show (G.path z).1 0 = 1 from rfl, one_smul]
  simp only [poisson, h.clear.path_pd, h.clear.path_snd_pd,
    neg_smul, Finset.sum_neg_distrib]
  abel

theorem Node.has_D (N : Node P) {a : P.pad.Q (Mx ι κ)} {f : ℋ (Z4 → Matrix ι κ ℝ)}
    (ha : a.Has (fun z => cx (f z)))
    (hf : ∀ z : ℋ Z4, P.pad.cell z → Ev (DifferentiableAt ℝ f z)) :
    (Q.D (.inl 0) a + (leftTerm a N.rho.q - leftTerm N.rho.q a)).Has
      (fun z => cx (N.g.D f z)) := by
  have hr : N.rho.q.Has (fun z => -Complex.I * ↑(N.g.ham z)) := N.rho.has
  have hh := fun z hz => (N.reg (z := z) hz).mono fun h => h.clear.ham_diff
  apply Q.Has.congr (by est [has_poisson hr ha hh hf])
  intro z hz
  evt [N.reg hz, hf z hz] with h hd
  wipe_page
  rw [h.D_eq, pd_cx hd, cx_add]

theorem Glass.Reg.turn_left {G : Glass} {z : Z4} (h : G.Reg z) :
    G.D G.topB z + G.topB z * Rule.e.sub G z = G.turnLeft z * G.topB z := by
  rw [Rule.sub, turnLeft, Matrix.sub_mul, h.turn_mul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, ← add_sub_assoc]
  rfl

namespace Frame

theorem has_gen_prime (N : Node P) :
    (gen.prime N).Has (fun z => cx (N.g.turnLeft z)) := by
  rw [gen_prime]
  have hr := has_reading N
  have hd := N.has_D hr (fun z hz => (N.reg hz).mono fun h =>
    (Glass.topB_ofPoint.cAt_one h).diff le_rfl)
  plates N z h [N.has_vel_prime .e, has_writing N]
  rw [← cx_mul, ← cx_add, ← cx_mul, h.turn_left, Matrix.mul_assoc, h.topB_topLift,
      Matrix.mul_one]

end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
