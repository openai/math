module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag.Crystal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.D
public import Mathlib.LinearAlgebra.Matrix.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.JetGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.DRConstant

/-!
# Integral crystalline comparison
-/

@[expose] public noncomputable section

/-!
## The crystalline tube with its mark
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

open BSD.Common BSD.Common.Hodge _root_.Matrix Matrix

namespace BSD.P4.Disk.Zigzag

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Ac (p : Nat.Primes) := coldTube (ACris.regular_p p)

lemma ac_cold : (Ac p).Cold := Associated.refl _

private lemma ac_assoc : Associated
    (algebraMap _ (ACris p) (AInf.z p) ^ p.val - p) p := by
  obtain ⟨u, hu, j⟩ := ACris.pd (x := algebraMap _ (ACris p) (AInf.z p))
    (by rw [ACris.θ_ainf, AInf.θ_z])
  have e := (Ideal.mem_jacobson_bot.mp (ACris.mem_jacobson j) (-1)).neg
  rw [mul_neg_one, neg_add_rev, neg_neg, neg_add_eq_sub] at e
  exact Associated.symm ⟨e.unit, by rw [IsUnit.unit_spec, hu, mul_sub, mul_one]⟩

def enter (p : Nat.Primes) : Mark (Ac p) where
  r := algebraMap _ _
  assoc := by
    obtain ⟨F, hF⟩ := ACris.exists_phi p
    obtain ⟨f, hf⟩ := ghost_lift (ACris.regular_p p) F hF.mod
    let z := algebraMap _ (ACris p) (AInf.z p)
    have e : f z = te p z := by
      have : F z = z ^ p.val := by rw [hF, AInf.phi_z, map_pow]
      apply gh_ext (ACris.regular_p p)
      intro n
      rw [hf, gh_te]
      induction n with
      | zero => rw [pow_zero, pow_zero, pow_one]; rfl
      | succ n ih =>
        rw [pow_succ']
        change F _ = _
        rw [ih, map_pow, this, pow_succ', pow_mul]
    have h := (ac_assoc (p := p)).map f
    rw [map_sub, map_pow, map_natCast, e, ← map_pow] at h
    change Associated (WittVector.map (algebraMap _ (ACris p)) (eqn p)) p
    rw [eqn, map_sub, map_natCast, te, WittVector.map_teichmuller, map_pow]
    exact h

local instance : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance
abbrev Point (p : Nat.Primes) := coldTube (IsRegular.of_ne_zero
  (Nat.cast_ne_zero.mpr p.2.ne_zero : (p : ℤ_[p]) ≠ 0))

lemma point_cold : (Point p).Cold := Associated.refl _

variable {X Y : Tube p}

/-- Canonical right leg to any cold object. -/
def arrive (h : X.Cold) : Hom (Point p) X :=
  coldHom point_cold h (padicHom p X.R)

lemma comp_arrive (g : Hom X Y) (h : X.Cold) :
    g.r.comp (arrive h).r = (arrive (g.cold h)).r := padicHom_ext ..

lemma ac_arrive : (arrive (ac_cold (p := p))).r = algebraMap _ _ := padicHom_ext ..

namespace Crystal

variable {T : Transport p ι} (c : Crystal T)

def eval : Matrix ι ι (ACris p) := c.m ac_cold (enter p)

lemma eval_unit : IsUnit c.eval := c.unit ..

variable {r : Matrix ι ι ℤ_[p]} (u : IsUnit r)

def reframe (u : IsUnit r) : Crystal T where
  m h x := c.m h x * r.map (arrive h).r
  natural := by
    constructor
    · intros; rw [← mul_assoc, c.natural.trans]
    · intro X Y h g x
      rw [Matrix.map_mul, c.natural.map, ← comp_arrive g h]; rfl
  unit h x := (c.unit h x).mul (u.map (arrive h).r.mapMatrix)

lemma eval_reframe :
    (c.reframe u).eval = c.eval * r.map (algebraMap _ _) := by
  rw [← ac_arrive]; rfl

lemma fixed (g : Gp p) :
    (T.t (Hom.id _) (spin g)).map (algebraMap _ _) *
      c.eval.map (MulSemiringAction.toRingHom _ _ g) = c.eval := by
  let f : Hom (Ac p) (Ac p) :=
    coldHom ac_cold ac_cold (MulSemiringAction.toRingHom _ _ g)
  have square : (enter p).comp (spin g) = f.comp (enter p) :=
    Hom.ext (RingHom.ext fun a => algebraMap.smul' g a (ACris p))
  have s := T.map (enter p) (Hom.id _) (spin g)
  rw [Hom.comp_id, square] at s
  change (T.t _ _).map (enter p).r * (c.m _ _).map f.r = _
  rw [s, c.natural.map, c.natural.trans]
  rfl

end Crystal

theorem crystallize (T : Transport p ι) : Nonempty (Crystal T) :=
  descend T ac_cold (enter p)

end BSD.P4.Disk.Zigzag

end

/-!
## A filtered change of basis
-/

section

open _root_.Matrix Matrix BSD.Common BSD.Common.Hodge Module

namespace BSD.P4.Disk.Zigzag

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

private abbrev q (p : Nat.Primes) := algebraMap ℤ_[p] ℚ_[p]

private lemma elim (x y : ℚ_[p]) : ∃ a b, y + q p b * (x + q p a * y) = 0 := by
  have ratio (x y : ℚ_[p]) (h : ‖y‖ ≤ ‖x‖) : ∃ r, q p r * x = y := by
    rcases eq_or_ne x 0 with rfl|hx
    · rw [norm_zero, norm_le_zero_iff] at h
      exact ⟨0, by simp [h]⟩
    exact ⟨⟨y/x, by rwa [norm_div, div_le_one (norm_pos_iff.mpr hx)]⟩,
      div_mul_cancel₀ _ hx⟩
  rcases le_total ‖y‖ ‖x‖ with h|h
  · obtain ⟨r, hr⟩ := ratio _ _ h
    exact ⟨0, -r, by rw [map_zero, zero_mul, add_zero, map_neg, neg_mul, hr, add_neg_cancel]⟩
  · obtain ⟨r, hr⟩ := ratio _ _ h
    refine ⟨1-r, -1, ?_⟩
    rw [← hr, map_sub, map_neg, _root_.map_one]
    ring

/-- Triangularize by integral column operations. -/
lemma triangular (M : Matrix ι ι ℚ_[p]) (w : ι → ℤ) :
    ∃ A : Matrix ι ι ℤ_[p], IsUnit A ∧
      (M * A.map (algebraMap _ _)).BlockTriangular w := by
  let r (A : Matrix ι ι ℤ_[p]) := M * A.map (q p)
  let done (s : Finset ι) (A) :=
    IsUnit A ∧ ∀ k ∈ s, ∀ t, t ∉ s ∨ w t < w k → r A k t = 0
  suffices ∀ s, ∃ A, done s A by
    obtain ⟨A, u, h⟩ := this Finset.univ
    exact ⟨A, u, fun _ _ h' => h _ (Finset.mem_univ _) _ (.inr h')⟩
  have tr (A) (i j : ι) (a) :
      r (A * transvection i j a) = r A * transvection i j (q p a) := by
    unfold r transvection
    rw [Matrix.map_mul, Matrix.map_add _ (_root_.map_add _),
      Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _), map_single, mul_assoc]
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨1, isUnit_one, by simp⟩
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image w hs
    let v := s.erase i
    have iv : i ∉ v := Finset.notMem_erase _ _
    obtain ⟨A₀, h₀⟩ := ih v (Finset.erase_ssubset hi)
    have step {A} (h : done v A) {k t : ι} (hk : k ∉ v) (ne : k ≠ t) (a) :
        done v (A * transvection k t a) := by
      refine ⟨h.1.mul ?_, fun n hn l hl => ?_⟩
      · rw [isUnit_iff_isUnit_det, det_transvection_of_ne _ _ ne]; exact isUnit_one
      · rw [tr]
        rcases eq_or_ne l t with rfl|e
        · rw [mul_transvection_apply_same, h.2 _ hn _ hl, h.2 _ hn _ (.inl hk), mul_zero, add_zero]
        · simp [e, h.2 _ hn _ hl]
    let row (A) := { j | j ∉ s → r A i j = 0 }
    let U := row '' {A | done v A}
    obtain ⟨_, ⟨A, h, rfl⟩, mx⟩ := U.toFinite.exists_maximal ⟨_, A₀, h₀, rfl⟩
    refine ⟨A, h.1, fun k hk j hj => ?_⟩
    by_cases e : k ≠ i
    · exact h.2 k (Finset.mem_erase.mpr ⟨e, hk⟩) j
        (hj.imp_left fun n m => n (Finset.mem_of_mem_erase m))
    rw [not_ne_iff.mp e] at hj ⊢
    have js : j ∉ s := hj.elim id fun lt m => lt.not_ge (hmin j m)
    have jv : j ∉ v := fun m => js (Finset.mem_of_mem_erase m)
    have ji : j ≠ i := ne_of_mem_of_not_mem hi js |>.symm
    obtain ⟨a, b, eq⟩ := elim (r A i i) (r A i j)
    let B := A * transvection j i a * transvection i j b
    have jr : j ∈ row B := fun _ => by simpa [B, tr, ji] using eq
    refine mx ⟨B, step (step h jv ji a) iv ji.symm b, rfl⟩ ?_ jr js
    intro l hl n
    rcases eq_or_ne l j with rfl|lj
    · exact jr js
    · have li : l ≠ i := (ne_of_mem_of_not_mem hi n).symm
      simpa [B, tr, lj, li] using hl n

lemma adapted_change {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}
    {b : Basis ι K (DR K V)} {w : ι → ℤ} (hb : DR.Adapted b w)
    {M : Matrix ι ι K} (u : IsUnit M) (t : M.BlockTriangular w) :
    ∃ c : Basis ι K (DR K V), DR.Adapted c w ∧ ∀ i j, b.repr (c j) i = M i j := by
  let := u.invertible
  let e := M.toLinearEquiv' u.invertible
  let c := Basis.ofEquivFun (b.equivFun.trans e.symm)
  have ex (x) : (b.repr x : ι → K) = M *ᵥ c.repr x := by
    change _ = e _
    rw [← c.equivFun_apply, Basis.equivFun_ofEquivFun, LinearEquiv.trans_apply,
      e.apply_symm_apply, b.equivFun_apply]
  have support {N : Matrix ι ι K} (h : N.BlockTriangular w) {x : ι → K} {a : ℤ}
      (hx : ∀ i, a < w i → x i = 0) (i) (hi : a < w i) :
      (N *ᵥ x) i = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    change N i j * x j = 0
    rcases lt_or_ge a (w j) with h'|h'
    · rw [hx _ h', mul_zero]
    · rw [h (h'.trans_lt hi), zero_mul]
  refine ⟨c, ?_, ?_⟩
  · intro a x
    rw [hb a x]
    constructor
    · intro h
      have := support (blockTriangular_inv_of_blockTriangular t) h
      rwa [ex, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp u),
        one_mulVec] at this
    · rw [ex]
      exact support t
  · intro i j
    rw [ex, c.repr_self, Finsupp.single_eq_pi_single, mulVec_single]
    simp

end BSD.P4.Disk.Zigzag

end

/-!
## The integral crystalline coordinates

Compare through A_cris, get a basis of D_dR, project to integral jets.
-/

section

open BSD.Common BSD.Common.Hodge _root_.Matrix Matrix Module

namespace BSD.P4.Disk.Zigzag

open MatRep

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The semilinear action in the marked basis is exactly that in frame B. -/
def Graph (T : Transport p ι) (X : LocalRep p ι) (B : MIso ι ι (Mer p)) : Prop :=
  ∀ g : Gp p,
    (T.t (Hom.id _) (spin g)).map (Mer.of p) = B.inv * (X.galFrame g B).val

variable {T : Transport p ι} {X : LocalRep p ι} {B : MIso ι ι (Mer p)}

namespace Crystal

def plus (c : Crystal T) : Matrix ι ι (BDRPlus p) :=
  c.eval.map (algebraMap _ _)

lemma plus_unit (c : Crystal T) : IsUnit c.plus :=
  c.eval_unit.map (algebraMap _ (BDRPlus p)).mapMatrix

lemma plus_fixed (c : Crystal T) (g : Gp p) :
    (T.t (Hom.id _) (spin g)).map (legPlus p 0) * c.plus.map (galtPlus g) = c.plus := by
  let f := MulSemiringAction.toRingHom _ (ACris p) g
  let a := algebraMap (ACris p) (BDRPlus p)
  let t : Matrix ι ι (AInf p) := T.t (Hom.id _) (spin g)
  have et : t.map (legPlus p 0) = (t.map (algebraMap _ _)).map a := by
    rw [legPlus_zero]
    exact Matrix.ext fun _ _ => IsScalarTower.algebraMap_apply _ (ACris p) _ _
  have ec : c.plus.map (galtPlus g) = (c.eval.map f).map a :=
    Matrix.ext fun _ _ => (algebraMap.smul' g _ (BDRPlus p)).symm
  rw [et, ec, ← Matrix.map_mul, c.fixed]
  rfl

lemma plus_reframe (c : Crystal T) {A : Matrix ι ι ℤ_[p]} (u : IsUnit A) :
    (c.reframe u).plus = c.plus *
      (A.map (algebraMap _ ℚ_[p])).map (algebraMap _ _) := by
  rw [plus, eval_reframe, Matrix.map_mul]
  refine congrArg (c.plus * ·) (Matrix.ext fun i j => ?_)
  rw [map_apply, map_apply, map_apply, map_apply, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

end Crystal

private lemma fixed_plus (x : BDRPlus p) (h : ∀ g, galtPlus g x = x) :
    ∃ a : ℚ_[p], algebraMap _ _ a = x := by
  obtain ⟨a, e⟩ := BDR.fixed (x := algebraMap _ _ x) (base p) fun g => by
    rw [← algebraMap.smul']
    exact congrArg _ (h _)
  refine ⟨a, BDRPlus.inj p ?_⟩
  rw [← IsScalarTower.algebraMap_apply]
  exact e

/-- The crystalline basis becomes a de Rham basis, expressed through its change
matrix from any starting de Rham basis, in frame coordinates. -/
lemma comparison (hg : Graph T X B) (hB : X.IsFrame 1 B)
    (c : Crystal T) (b : Basis ι ℚ_[p] (DR (base p) X.V)) :
    ∃ M : Matrix ι ι ℚ_[p], IsUnit M ∧
      X.jets 0 B b * M.map (algebraMap _ _) = c.plus := by
  let J := X.jets 0 B b
  have lt : (0 : ℤ) < 1 := by decide
  have u : IsUnit J := hB.isUnit_jets lt b
  obtain ⟨H, e⟩ := u.dvd (a := c.plus)
  have fixed (g) : H.map (galtPlus g) = H := by
    have ej := hB.mul_jets_gal lt g (hg g) b
    have ec := c.plus_fixed g
    rw [e, Matrix.map_mul, ← mul_assoc, ej] at ec
    exact u.mul_left_cancel ec
  choose m hm using fun i j => fixed_plus (H i j) fun g => congrFun (congrFun (fixed g) i) j
  have eh : (of m).map (algebraMap _ _) = H := Matrix.ext hm
  refine ⟨of m, ?_, by rw [eh]; exact e.symm⟩
  have h : IsUnit H := isUnit_of_mul_isUnit_right (show IsUnit (J * H) from
    e ▸ c.plus_unit)
  rw [isUnit_iff_isUnit_det, ← isUnit_map_iff (algebraMap _ (BDRPlus p)), RingHom.map_det,
    ← isUnit_iff_isUnit_det]
  rw [← eh] at h; exact h

/-- Choose the basis at the cold point so it is also adapted in D_dR. -/
lemma choose_crystal (hg : Graph T X B) (hB : X.IsFrame 1 B) :
    ∃ (c : Crystal T) (b : Basis ι ℚ_[p] (DR (base p) X.V)) (w : ι → ℤ),
      DR.Adapted (K := base p) b w ∧ X.jets 0 B b = c.plus := by
  obtain ⟨b, w, hb⟩ := hB.isDR.exists_adapted
  obtain ⟨c⟩ := crystallize T
  obtain ⟨M, u, e⟩ := comparison hg hB c b
  obtain ⟨A, uA, t⟩ := triangular M w
  let N := M * A.map (algebraMap _ _)
  have uN : IsUnit N := u.mul (uA.map (algebraMap _ ℚ_[p]).mapMatrix)
  obtain ⟨d, hd, ed⟩ := adapted_change hb uN t
  refine ⟨c.reframe uA, d, w, hd, ?_⟩
  rw [Crystal.plus_reframe, ← e, mul_assoc, ← Matrix.map_mul]
  refine Matrix.ext_col fun j => ?_
  rw [jets_col, X.jet_repr 0 B b]
  change _ = X.jets 0 B b *ᵥ (N.map (algebraMap _ _)).col j
  exact congrArg _ (funext fun i => congrArg (algebraMap _ _) (ed i j))

-- Final lifting step follows an earlier proof in IntegralJet.
/-- The integral crystalline coordinates give integral p-jets. -/
lemma Crystal.integral (c : Crystal T) :
    ∃ A : MIso ι ι (AInf p),
      A.val.map (legCp p 0) = c.plus.map (θCp p) ∧
      ∀ n : ℕ, n ≤ (p : ℕ) →
        A.val.map ((algebraMap _ (Jet p n)).comp (legPlus p 0)) =
          c.plus.map (algebraMap _ (Jet p n)) := by
  rw [legCp, legPlus_zero]
  have eps (i j) : ∃ a : AInf p,
      algebraMap _ (Jet p p) (algebraMap _ (BDRPlus p) a) =
        algebraMap _ _ (c.plus i j) := by
    obtain ⟨a, ha⟩ := (Jet.unitBall _).mp (ACris.norm_jet_le_one le_rfl (c.eval i j))
    exact ⟨a, by rw [plus, map_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ha]⟩
  choose f hf using eps
  have e (i j) := congrArg Jet.θ (hf i j)
  simp only [Jet.θ_algebraMap] at e
  have em : AInf.θ.mapMatrix (of f) = ACris.θ.mapMatrix c.eval := by
    refine Matrix.ext fun i j => Subtype.ext ?_
    change (AInf.θ (f i j)).val = (ACris.θ (c.eval i j)).val
    rw [ACris.θ_val, ← BDRPlus.θ_ainf]
    exact e i j
  have u : IsUnit (of f) := by
    rw [isUnit_iff_isUnit_det, ← isUnit_map_iff AInf.θ, RingHom.map_det,
      ← isUnit_iff_isUnit_det, em]
    exact c.eval_unit.map _
  refine ⟨MIso.ofIsUnit _ u, ?_⟩
  rw [MIso.val_ofIsUnit]
  refine ⟨Matrix.ext e, fun n hn => Matrix.ext fun i j => ?_⟩
  have := congrArg (Jet.trunc hn) (hf i j)
  rw [AlgHom.commutes, AlgHom.commutes] at this
  exact this

end BSD.P4.Disk.Zigzag

end

end OAI.NumberTheory.BirchSwinnertonDyer
