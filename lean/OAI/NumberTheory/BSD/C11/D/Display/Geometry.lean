module

public import OAI.NumberTheory.BSD.AG.Rel.CurveRR
public import OAI.NumberTheory.BSD.AG.Rel.Deck
public import OAI.NumberTheory.BSD.C11.D.Display.Lines
import OAI.NumberTheory.BSD.C11.D.Display.Transport
import OAI.NumberTheory.BSD.AG.Rel.FormCalc

set_option autoImplicit false
noncomputable section

-- Save synthesis time; not using complex modules.
attribute [-instance]
  IntermediateField.instSMulSubtypeMem IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C11.D.Geometry
open HeckeWeil.AR ShaFiniteness AG AuxGeom
open Pic (cl)
open scoped AuxFast

abbrev ULine := Line M.sp
abbrev Twist := ℤ × Tors

/-! ### Twist algebra and dimensions -/

section Pic

variable [Curve.CubeAPI]

lemma cl_twist_add (A B : Twist) :
    cl (twist (A + B)) = cl (twist A) + cl (twist B) := by
  simp only [twist, Prod.fst_add, Prod.snd_add, map_add, add_smul, neg_add]
  rw [Map.const_add, cl_P_add_right]
  exact add_add_add_comm ..

lemma cl_twist_pull (m : ℕ+) (A : Twist) :
    cl ((twist A).pull ((m : ℕ) • Map.id).hom) = cl (twist (twistPull m A)) := by
  rw [twist, twist, twistPull, Line.add_pull, Line.zsmul_pull, θ_pull, P_pull,
    Map.id_comp, Map.const_comp, map_add, map_add, cl_P_nsmul_left,
    map_zsmul, map_zsmul, cl_θ_nsmul]
  dsimp only
  rw [mul_comm, mul_smul, ← Nat.cast_pow, natCast_zsmul, map_nsmul, ← smul_neg,
    Map.const_nsmul, cl_P_nsmul_right]

lemma cl_twist_translate (A : Twist) (b : Tors) :
    cl ((twist A).pull (Map.id + Map.const b.pt).hom) =
      cl (twist (A.1, A.2 - A.1 • b)) := by
  rw [twist, twist, Line.add_pull, Line.zsmul_pull, θ_pull, P_pull, Map.id_comp,
    Map.const_comp, map_add, map_add, cl_P_add_left, P_const, map_zero, add_zero,
    θ_add, θ_const, add_zero, smul_add, map_add]
  dsimp only
  rw [map_sub, map_zsmul Tors.pt, neg_sub, sub_eq_add_neg, Map.const_add, cl_P_add_right,
    Map.const_zsmul, cl_P_zsmul_right, ← add_assoc, ← map_zsmul]

end Pic

lemma twist_zero_fst (z : Tors) :
    twist (0,z) = P .id (.const (-z).pt) := by simp [twist]

lemma cl_twist_zero_iff [CurveRR] [Basic] (z : Tors) :
    cl (twist (0,z)) = 0 ↔ z = 0 := by
  rw [twist_zero_fst, CurveRR.poincare_zero]
  change M.pt (-z) = 0 ↔ _
  rw [← M.pt.map_zero, M.pt_injective.eq_iff, neg_eq_zero]

variable {ι S : Type} {L : Lines ι S}

lemma rank_regular [CurveRR] [Basic] {N : ULine} {d : ℤ}
    (h : Deg N d) (hd : d ≠ 0) :
    Module.finrank Kalg (Γ N) = d.toNat := by
  rcases hd.lt_or_gt with hd|hd
  · have e : Γ N = ⊥ :=
      le_bot_iff.mp fun _ hs => (Submodule.mem_bot Kalg).mpr
        (CurveRR.negative h.deg' hd hs)
    simp [e, Int.toNat_of_nonpos hd.le]
  · have := CurveRR.finrank h.deg' hd
    omega

def PathDeg [Fintype ι] (L : Lines ι S) : Prop :=
  ∀ x i H, Deg (L.path x i + twist H) (L.q i.1 x + H.1)

lemma fiber [Fintype ι] [Finite S] [CurveRR] [Basic] (h : PathDeg L) (x H i) :
    L.code x H i = Γ (L.path x i + twist H) := by
  unfold Lines.code
  rw [Code.fiber_ofFibers]
  obtain ⟨d,hd⟩ := (Set.finite_range (fun s => L.q s x + H.1)).bddAbove
  obtain ⟨A,-,hA⟩ := Infinite.exists_superset_card_eq (∅ : Finset Tors) (d.toNat + 1) (by simp)
  refine ⟨A, fun p _ hs => CurveRR.detect (h x p H).deg' _ ?_ hs⟩
  exact lt_of_le_of_lt (hd (Set.mem_range_self p.1)) (by omega)

abbrev coeff {A B : ULine} (e : A.Iso B) : Tors → Kalg :=
  values M.pt e.val

lemma coeff_ne {A B : ULine} (e : A.Iso B) (t) : coeff e t ≠ 0 :=
  atK_unit e.isUnit _

lemma transport {A B N : ULine} (e : A.Iso B) {s}
    (hs : s ∈ Γ (N + A)) :
    coeff e * s ∈ Γ (N + B) := by
  rw [show N + B = B - A + (N + A) by abel]
  exact ΓOn.mul (ΓOn.mem e.isSection _) hs

variable {C : Stage} {V : C.Obj} (g : Display V ι S)

/-! ### Inserting a pole and moving the origin -/

section Pole
variable [Fintype ι] [Finite S] [Basic] [CurveRR]
  [Curve.CubeAPI] [Curve.ThetaAPI] [Curve.CoordAPI]

lemma pole (h : PathDeg L) (x) (H : ℤ × Tors) (t : Tors) :
    ∃ f, Row.IsEmbedding (g.row L x H) (g.row L x (H + (1,t))) id {t}ᶜ f ∧
      f.range = ((g.row L x (H + (1,t))).eval t).ker := by
  obtain ⟨e⟩ : Nonempty ((twist H + pointD t.pt).Iso (twist (H + (1,t)))) :=
    Pic.cl_eq.mp (by rw [cl_twist_add, map_add, ← show twist (1,t) = pointD t.pt by simp [pointD_eq, twist]])
  let c := coeff e * torsS t
  let c' := coeff e.symm
  have ce : c' * coeff e = 1 := by
    unfold c' coeff; rw [← map_mul, Line.Iso.val_symm_mul, map_one]

  refine g.pole t c ?_ ?_ ?_ ?_
  · intro u
    unfold c
    rw [Pi.mul_apply, mul_eq_zero,
      or_iff_right (coeff_ne e u), torsS_eq_zero]
  · intro i s
    rw [fiber h, fiber h]
    intro hs
    rw [show c * s = coeff e * (torsS t * s) from mul_assoc ..]
    apply transport
    rw [← add_assoc, add_comm _ (pointD _)]
    exact ΓOn.mul (torsS_mem _) hs
  · intro i s
    rw [fiber h]
    intro hs zero
    have nz : torsS t ≠ 0 := by
      obtain ⟨u,hu⟩ := exists_ne t
      exact fun ez => hu (torsS_eq_zero.mp (congrFun ez u))
    apply (Basic.domain (torsS_mem _) hs _).resolve_left nz
    simpa only [c, ← mul_assoc, ce, one_mul, mul_zero] using congrArg (c' * ·) zero
  · intro i s
    rw [fiber h, fiber h]
    intro hs zero
    obtain ⟨r,hr,eq⟩ := CurveRR.divide (transport e.symm hs) (x := t) (by simp [zero])
    rw [← add_assoc, add_sub_cancel_right] at hr
    refine ⟨r,hr,?_⟩
    unfold c
    rw [mul_assoc, ← eq, ← mul_assoc, mul_comm (coeff e), ce, one_mul]

end Pole

lemma pull_path [Basic] [Fintype ι] {f : Map M M} {r}
    (hr : f.Acts r) (i j : Site ι S) (x y : ι → ℤ)
    (hij : i.1 = j.1) (hp : ∀ t, i.2 + stepBy x (r t) = j.2 + stepBy y t) :
    (L.path x i).pull f.hom = L.path y j := by
  have e : (pathMap x i.2).comp f = pathMap y j.2 :=
    Basic.map_ext fun t => ((pathMap_acts x i.2).comp hr t).trans
      ((congrArg (pow ι).pt (hp t)).trans (pathMap_acts y j.2 t).symm)
  rw [Lines.path, Lines.path, hij, ← Line.pull_comp, ← Map.comp_hom, e]

lemma move [Fintype ι] [Finite S] [Basic] [CurveRR] [Curve.CubeAPI]
    (h : PathDeg L) (x) (H : ℤ × Tors) (b : Tors) :
    ∃ K : ℤ × Tors, K.1 = H.1 ∧ ∃ f,
      Row.IsEmbedding (g.row L x H) (g.row L x K) (· + b) Set.univ f := by
  obtain ⟨e⟩ := Pic.cl_eq.mp (cl_twist_translate H b)
  let z := -stepBy x b
  have hz (t) : stepBy x t = z + stepBy x (t + b) := by
    funext i
    change x i • t = -(x i • b) + x i • (t + b)
    rw [add_comm t, smul_add, neg_add_cancel_left]

  refine ⟨(H.1,H.2 - H.1 • b), rfl, g.move_embed z _ (Equiv.addRight b).surjective (coeff e) (coeff_ne e) hz ?_⟩
  have hr : (Map.id + Map.const b.pt : Map M M).Acts (· + b) :=
    .add .id (.const (Y := M) b)
  intro i s
  rw [fiber h, fiber h]
  intro hs
  have h' := Γ.pull hs hr
  rw [Line.add_pull, pull_path hr (Site.move z i) i x x rfl (fun t => (add_assoc i.2 z _).trans
    (congrArg (i.2 + ·) (hz t).symm))] at h'
  exact transport e h'

/-! ### Cover -/

lemma matrix_scale {J : Type} [Fintype J] [DecidableEq J]
    {D : Matrix J J Kalg} (hD : IsUnit D) (a b : J → Kalg)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    IsUnit (Matrix.of fun i j => a i * (D i j * b j)) := by
  have h (z : J → Kalg) (hz : ∀ i, z i ≠ 0) : IsUnit (Matrix.diagonal z) :=
    Matrix.isUnit_diagonal.mpr
      (isUnit_iff_exists_inv.mpr ⟨fun i => (z i)⁻¹, funext fun i => mul_inv_cancel₀ (hz i)⟩)
  have e : (Matrix.of fun i j => a i * (D i j * b j)) =
      Matrix.diagonal a * (D * Matrix.diagonal b) :=
    Matrix.ext fun _ _ => by rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  exact e.symm ▸ (h a ha).mul (hD.mul (h b hb))

lemma step_scale (m : ℕ) (x : ι → ℤ) (t) :
    stepBy (m • x) t = stepBy x (m • t) :=
  funext fun i => (smul_assoc m (x i) t).trans (smul_comm ..)

lemma path_scale [Fintype ι] [Basic] (m : ℕ) (x) (i) :
    (L.path x i).pull (m • Map.id).hom = L.path (m • x) i :=
  pull_path (Map.Acts.id.nsmul m) i i _ _ rfl (fun t => by simp only [id_eq, step_scale])

section Cover

variable [Basic] [Curve.CubeAPI]

omit [Basic] in
/-- Pulling sections, with coefficients yielding an invertible matrix on
each fiber. In deck coordinates, besides the Poincaré multipliers themselves,
only a row and column scaling are needed (twist isomorphisms). -/
lemma split [Deck] (m : ℕ+) (H : Twist) [DecidableEq (Tors.grid m)] :
    ∃ a : Tors.grid m → Tors → Kalg,
      (∀ (p : Tors.grid m) (N : ULine) s, s ∈ Γ (N + twist (H + (0,p.val))) →
        (fun t => a p t * s ((m : ℕ) • t)) ∈
          Γ (N.pull ((m : ℕ) • Map.id).hom + twist (twistPull m H))) ∧
      ∀ t, ∃ f : Tors.grid m → Tors, (∀ j, (m : ℕ) • f j = t) ∧
        IsUnit (Matrix.of fun j p => a p (f j)) := by
  obtain ⟨e,he⟩ := Deck.curve m
  obtain ⟨r⟩ := Pic.cl_eq.mp (cl_twist_pull m H)
  let d (p : Tors.grid m) :
      (twist (H + (0,p.val))).Iso (twist H + twist (0,p.val)) :=
    Classical.choice (Pic.cl_eq.mp (by rw [cl_twist_add, map_add]))
  refine ⟨fun p t => coeff r t * (coeff (e p) t * coeff (d p) ((m : ℕ) • t)), ?_, ?_⟩
  · intro p N s hs
    simp only [mul_assoc]
    apply transport r
    rw [← add_zero (_ + (twist H).pull _)]
    apply transport (e p)
    have := Γ.pull (transport (d p) hs) (Map.Acts.id.nsmul m)
    have eq : (twist (0,p.val)).pull ((m : ℕ) • Map.id).hom =
        P ((m : ℕ) • Map.id) (.const (-p.val).pt) := by
      rw [twist_zero_fst, P_pull, Map.id_comp, Map.const_comp]
    rw [Line.add_pull, Line.add_pull, ← add_assoc, eq] at this
    exact this
  · intro t
    obtain ⟨z,hz⟩ := Tors.surjective_nsmul m.ne_zero t
    dsimp only at hz
    have h (j : Tors.grid m) : (m : ℕ) • (z + j.val) = t := by
      rw [smul_add, hz, Tors.mem_grid.mp j.property, add_zero]
    refine ⟨fun j => z + j.val,h,?_⟩
    simp only [h, coeff, values_apply, map_add]
    exact matrix_scale (he z.pt)
      (fun j => atK (z.pt + j.val.pt) r.val)
      (fun p => coeff (d p) t)
      (fun _ => atK_unit r.isUnit _)
      (fun _ => coeff_ne _ _)

variable [CurveRR]

lemma cover_rank (m : ℕ+) (A B : ULine) (H : Twist) (d : ℤ)
    (ha : ∀ p : Tors, Deg (A + twist (H + (0,p))) d)
    (hb : Deg B (((m : ℕ) : ℤ)^2 * d))
    (he : cl ((A + twist H).pull ((m : ℕ) • Map.id).hom) = cl B) :
    Module.finrank Kalg (Γ B) ≤ ∑ p : Tors.grid m,
      Module.finrank Kalg (Γ (A + twist (H + (0,p.val)))) := by
  rcases lt_trichotomy d 0 with hd|hd|hd
  · have hd' : ((m : ℕ) : ℤ)^2 * d < 0 := mul_neg_of_pos_of_neg (by positivity) hd
    rw [rank_regular hb hd'.ne, Int.toNat_of_nonpos hd'.le]
    exact Nat.zero_le _
  swap
  · rw [rank_regular hb (by positivity)]
    simp only [fun p => rank_regular (ha p) hd.ne', Finset.sum_const, Finset.card_univ,
      Tors.card_grid]
    rw [Int.toNat_mul (sq_nonneg _) hd.le, ← Nat.cast_pow, Int.toNat_natCast,
      smul_eq_mul]
  subst d
  -- At degree zero, if B has sections its class vanishes. Hence downstairs
  -- before character twist the offset z is m-torsion. Use the -z column.
  rw [mul_zero] at hb
  by_cases hv : Γ B = ⊥
  · rw [hv]; simp
  have hc : cl B = 0 := by
    obtain ⟨_,hs,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
    obtain ⟨e,_⟩ := CurveRR.unit hb.deg' hs nz
    exact Pic.cl_zero.mpr ⟨e.symm⟩
  have ha0 : Deg (A + twist H) 0 := by simpa only [show H + (0,0) = H from add_zero H] using ha 0
  obtain ⟨z,hz⟩ := exists_twist_iso ha0
  replace hz := Pic.cl_eq.mpr hz
  rw [hc, ← Pic.pull_cl, hz, Pic.pull_cl, cl_twist_pull, twistPull, mul_zero,
    cl_twist_zero_iff] at he
  let p : Tors.grid m := ⟨-z, (Tors.grid m).neg_mem he⟩
  have heq : cl B = cl (A + twist (H + (0,p.val))) := by
    rw [hc, map_add, cl_twist_add, ← add_assoc, ← map_add, hz, ← cl_twist_add]
    change 0 = cl (twist ((0,z) + (0,-z)))
    simp [Prod.mk_add_mk]
  obtain ⟨e⟩ := Pic.cl_eq.mp heq
  rw [(ΓOn.equiv M.pt e).finrank_eq]
  exact Finset.single_le_sum
    (f := fun p : Tors.grid m => Module.finrank Kalg (Γ (A + twist (H + (0,p.val)))))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)

lemma cover [C.Full] [Fintype ι] [Finite S] [Deck] (h : PathDeg L)
    (x) (m : ℕ+) (H : ℤ × Tors) (U : Tors → V.Cut) :
    len ((g.row L ((m : ℕ) • x) (twistPull m H)).sec fun t => U ((m : ℕ) • t)) =
      ∑ p : Tors.grid m, len ((g.row L x (H + (0, (p : Tors)))).sec U) := by
  classical
  obtain ⟨a,ha,hu⟩ := split m H
  refine g.len_cover (fun p : Tors.grid m => L.code x (H + (0,p.val)))
    _ (fun t => (m : ℕ) • t) a (step_scale m x) ?_ hu ?_ U
  · intro p i s
    rw [fiber h, fiber h, ← path_scale]
    exact ha _ _ _
  · intro i
    rw [fiber h, Finset.sum_congr rfl (g := fun p : Tors.grid m =>
      Module.finrank Kalg (Γ (L.path x i + twist (H + (0,p.val)))))
      (fun p _ => by rw [fiber h])]
    apply cover_rank _ _ _ _ (L.q i.1 x + H.1)
    · intro p
      have := h x i (H + (0,p))
      rwa [Prod.fst_add, add_zero] at this
    · simpa only [L.q_nsmul, twistPull, mul_add] using h ((m : ℕ) • x) i (twistPull m H)
    · rw [Line.add_pull, path_scale, map_add, map_add, cl_twist_pull]

end Cover

variable [Basic] [CurveRR] [Curve.CubeAPI] [Curve.CoordAPI] [Curve.ThetaAPI] [Deck]

omit [Basic] [CurveRR] [Curve.CoordAPI] [Curve.ThetaAPI] [Deck] in
lemma hpd [Fintype ι] (h : L.Good) : PathDeg L :=
  fun x i H =>
    ((h i.1).col (s := (pow ι).pt i.2) (fun j => ⟨i.2 j,rfl⟩) x).add (deg_twist H)

public theorem atlasGap : AtlasGap where
  codes h := {
    fiber := fiber (hpd h)
    rank := fun x H p hp => by
      rw [fiber (hpd h)]
      exact rank_regular (hpd h x p H) hp }
  rows g h := {
    pole := pole g (hpd h)
    move := move g (hpd h)
    cover := cover g (hpd h) }

end OAI.NumberTheory.BSD.C11.D.Geometry
