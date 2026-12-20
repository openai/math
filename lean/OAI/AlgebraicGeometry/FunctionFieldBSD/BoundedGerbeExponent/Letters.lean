module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.Veil
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MatrixMark
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Frame

/-!
# Matrix readout from framed letters

Divide the horizontal frame by a high power of y. By vanishing,
this respects the horizontal bound. In appropriate coordinates
the resulting matrix in the band is given directly by the letters,
and is even identity at W.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}


open Jet Scheme Matrix Carrier Panel

variable (P : Panel k d) {h l : ℕ} (w : ℕ)
variable {M : Type} [DecidableEq M]

section
omit [IsAlgClosed k]

/-- Shifted monomial for a letter. -/
def weight (p : Letters d h l) : Jet k (Mark d) h :=
  cn (fun s ↦ if s = (.Y,p.1) then 1 else 0) *
  Jet.x ^ p.2.1.val * t (p.2.2 - (h : ℤ))

variable (T : Letters d h l → Matrix M M k)

private def readEntry (i j : M) : Jet k (Mark d) h :=
  (if i = j then lamp .W else 0) + ∑ p, T p i j • weight p

/-- Band transition read off from the letters. -/
@[no_expose] def transMatrix : Matrix M M (Band k (Mark d) h w) :=
  of fun i j ↦ paint w (readEntry T i j)

lemma transMatrix_eq :
    transMatrix w T = (lamp .W : Band k (Mark d) h w) • (1 : Matrix M M (Band k (Mark d) h w)) +
      ∑ p, paint w (weight (k := k) p) • (T p).map (algebraMap k (Band k (Mark d) h w)) := by
  apply Matrix.ext; intro i j
  simp only [transMatrix, of_apply, readEntry, map_add, map_sum, map_smul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.sum_apply, Matrix.map_apply]
  simp [apply_ite (paint w), Algebra.smul_def, mul_comm]

private lemma spot_weight (s : Mark d) (p : Letters d h l) :
    spot s (weight (k := k) p) =
      if s = (.Y,p.1) then Jet.x ^ p.2.1.val * t (p.2.2 - (h : ℤ)) else 0 := by
  rw [weight, map_mul, map_mul, spot, reindex_cn, map_pow, reindex_x, reindex_t]
  split_ifs with e
  · rw [show (fun _ : Unit ↦ (1 : k)) = 1 from rfl, map_one, one_mul]
  · rw [show (fun _ : Unit ↦ (0 : k)) = 0 from rfl, map_zero, zero_mul, zero_mul]

private lemma readEntry_W (m : Fin d) (i j : M) :
    spot (Side.W,m) (readEntry T i j) = if i = j then 1 else 0 := by
  simp [readEntry, apply_ite (spot (Side.W,m)), spot_weight, spot_lamp]

lemma lamp_transMatrix :
    (lamp .W : Band k (Mark d) h w) • transMatrix w T =
      (lamp .W : Band k (Mark d) h w) • (1 : Matrix M M (Band k (Mark d) h w)) := by
  apply Matrix.ext; intro i j
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, lamp_mul_eq_iff]
  rintro ⟨_,m⟩ (rfl : _ = _)
  rw [transMatrix, of_apply, reindex_paint, readEntry_W, Matrix.one_apply]
  split_ifs <;> simp

end

variable [Fintype M]

omit [IsAlgClosed k] [Fintype M] in
private lemma readEntry_hor {T : Letters d h l → Matrix M M k}
    (hT : ∀ p : Letters d h l, p.2.1.val + p.2.2.val < h → T p = 0)
    (i j : M) : (readEntry T i j).Hor 0 := by
  rw [readEntry]
  refine Bound.add ?_ (Bound.sum fun p _ ↦ ?_)
  · split; exact bound_lamp _; exact Bound.zero
  · by_cases e : p.2.1.val + p.2.2.val < h
    · rw [hT p e, Matrix.zero_apply, zero_smul]; exact Bound.zero
    rw [weight]
    exact (((((hor_x.pow _).mul_left (bound_cn _)).mul hor_t).mono (by omega)).smul _)

variable [ExpansionLaw]
variable {T : Letters d h l → Matrix M M k} {E : (P.D h).TB M}
  {H V : Matrix M M (P.D h).R0} {hh : 0 < h}

omit [Fintype M] in
private lemma readEntry_Y (m : Fin d) (i j : M) :
    spot (.Y,m) (Jet.axis .Y ^ h * readEntry T i j) =
      spot (.Y,m) (P.expn h (transition P T m i j)) := by
  change _ = spot (.Y,m) (P.expn h ((∑ a : Fin h, ∑ b : Fin l,
    (P.xR0 h ^ a.val * P.axisR0 .Y h ^ b.val) •
      (T (m,a,b)).map (P.baseD h).spR0) i j))
  rw [map_mul, map_pow, spot_axis, readEntry, map_add, apply_ite (spot (Side.Y,m)), spot_lamp]
  simp [Fintype.sum_prod_type, spot_weight, Matrix.sum_apply, expn_spR0]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_smul_comm, t_pow_one, t_pow_one, mul_left_comm, t_mul, add_sub_cancel,
    Algebra.smul_def, mul_comm]

omit [ExpansionLaw] in
private lemma patch (g : Transition P hh E T H V) :
    ∃ A : Matrix M M (P.D h).R0, IsUnit A ∧
      (∀ m, ((A * V).map (P.ptD hh (.Y,m)).r0) = 1) ∧
      (∀ m, let p := P.ptD hh (.W,m)
        (A * H).map p.r0 = p.r0 (P.axisR0 .Y h ^ h) • (1 : Matrix M M p.O)) := by
  have loc (s : Mark d) :
      let p := P.ptD hh s
      ∃ C : Matrix M M p.O, IsUnit C ∧
        (s.1 = .Y → C * V.map p.r0 = 1) ∧
        (s.1 = .W → C * H.map p.r0 = p.r0 (P.axisR0 .Y h ^ h) • (1 : Matrix M M p.O)) := by
    rcases s with ⟨_ | _,m⟩
    · intro p
      obtain ⟨u,hu⟩ := g.vertical.unit m p (P.ptD_center ..)
      exact ⟨(u⁻¹).val, (u⁻¹).isUnit, fun _ ↦ by rw [← hu]; exact u.inv_mul, by simp⟩
    · intro p
      obtain ⟨u,hu⟩ := g.horizontal.unit m p (P.ptD_center ..)
      refine ⟨p.r0 (P.axisR0 .Y h ^ h) • (u⁻¹).val, ?_, by simp, fun _ ↦ ?_⟩
      · rw [map_pow, Algebra.smul_def]
        have hy : IsUnit (p.r0 (P.axisR0 .Y h)) := P.unit_ptD_axisR0 hh _ (by simp)
        exact ((hy.pow h).map _).mul (u⁻¹).isUnit
      · rw [← hu, smul_mul_assoc, Units.inv_mul]
  choose C hC hY hW using loc
  obtain ⟨A,hA,eq⟩ := P.patch_unit_matrix hh C hC
  refine ⟨A,hA, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [Matrix.map_mul,eq]; exact hY _ rfl
  · dsimp only; rw [Matrix.map_mul,eq]; exact hW _ rfl

private lemma patch_deep (g : Transition P hh E T H V) :
    ∃ A : Matrix M M (P.D h).R0, IsUnit A ∧ ∀ i j,
      (P.expn h ((A * H) i j) - Jet.axis .Y ^ h * readEntry T i j).Vert l := by
  obtain ⟨A,hA,hY,hW⟩ := patch P g
  refine ⟨A,hA, fun i j ↦ bound_iff_spot.mpr ?_⟩
  rintro ⟨_ | _,m⟩
  · rw [map_sub, readEntry_Y P, ← map_sub, ← map_sub]
    apply (P.vert_spot_expn_iff hh _ _ _).mpr
    let p := P.ptD hh (.Y,m)
    have e :
        p.r0 ((A * V * transition P T m) i j) = p.r0 (transition P T m i j) := by
      change ((A * V * _).map p.r0) i j = _
      rw [Matrix.map_mul, hY, Matrix.one_mul]
      rfl
    rw [map_sub, ← e, ← map_sub, ← Matrix.sub_apply, Matrix.mul_assoc, ← mul_sub,
      Matrix.mul_apply, map_sum]
    exact Finset.dvd_sum fun b _ ↦ by
      rw [map_mul]
      exact dvd_mul_of_dvd_right (g.expansion m p (P.ptD_center ..) b j) _
  · let r := P.axisR0 .Y h ^ h * (if i = j then 1 else 0)
    let p := P.ptD hh (.W,m)
    have e : p.r0 ((A * H) i j) = p.r0 r := by
      change ((A * H).map p.r0) i j = _
      rw [hW]
      simp [Matrix.one_apply, r, apply_ite p.r0]
      rfl
    rw [map_sub, map_mul, readEntry_W, P.spot_expn_congr hh _ e]
    simp only [r, map_mul, map_pow, expn_axisR0, apply_ite (P.expn h), apply_ite (spot (Side.W,m)), map_one, map_zero, sub_self]
    exact Bound.zero

lemma transpose_frame (g : Framed P hh E T) (le : w+h ≤ l) :
    ∃ F : (P.D h).TB M, E.Isomorphic F ∧
      ∀ j, (transMatrix w T).col j ∈ horiz P 0 w (P.more 6 F) := by
  obtain ⟨H,V,g⟩ := g
  obtain ⟨A,hA,hg⟩ := patch_deep P g
  obtain ⟨F,hF⟩ := E.exists_gauge (isEquiv_square.mpr hA)
  refine ⟨F, hF.isomorphic, fun j ↦ ?_⟩
  choose z ez using fun i ↦
    ((axis_isUnit .Y).pow h).dvd (a := P.expn h ((A * H) i j))
  have md (i) : (z i - readEntry T i j).Hor w := by
    have := (((hg i j).toHor).mul_left ((hor_axis .W).pow_zero h))
    rw [ez, ← mul_sub, ← mul_assoc, ← mul_pow, axis_mul_axis (by decide),
      ← Hor, hor_prodAxis_pow_mul] at this
    exact this.mono (by omega)
  refine (mem_horiz_zero P).mpr ⟨z, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · apply (P.axis_pow_smul_mer_iff .Y h).mp
    have : (Jet.axis .Y : Jet k (Mark d) h) ^ h • z = fun i ↦ P.expn h ((A * H) i j) :=
      (funext ez).symm
    rw [this, more, TB.twist_twist, ← pow_add, add_comm]
    exact P.expn_mem_mer ((hF.hom.twist _).mulVec (g.horizontal.reg j))
  · simpa using ((md i).mono (Int.natCast_nonneg _)).add
      (readEntry_hor (fun p ↦ g.vanishing p.1 p.2.1 p.2.2) i j)
  · change _ = paint w (readEntry T i j)
    rw [← sub_eq_zero, ← map_sub]
    exact (paint_eq_zero w ((md i).mono (Int.natCast_nonneg _))).mpr (md i)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
