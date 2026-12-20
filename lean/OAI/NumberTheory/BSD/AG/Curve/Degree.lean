module
public import OAI.NumberTheory.BSD.AG.Curve.Divisor

/-!
# Line bundles on the curve over a field

* `degree`: degree. Over a field we take the difference of the dimensions
  of sections of the line and its negative.
* `center`: the curve point corresponding to the degree-zero part.
* `RRAPI`: unary degree, Picard and Riemann-Roch results over fields.
* `HasDegree`: constant degree over a base (tested over algebraically closed fields).

No assumptions of finiteness or characteristic zero, only good model
(`Smooth E K`, requiring 6 invertible).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve
open RankCircuits.EC (Geo)
open Module (finrank)

variable {E : Geo} {K : Type} [Field K]

def degree (L : Line (Curve.over E (Spec K))) : ℤ :=
  (finrank K L.Γ : ℤ) - (finrank K (-L).Γ : ℤ)

@[simp] theorem degree_zero :
    degree (0 : Line (Curve.over E (Spec K))) = 0 := by rw [degree, neg_zero, sub_self]

@[simp] theorem degree_neg (L : Line (Curve.over E (Spec K))) :
    degree (-L) = -degree L := by rw [degree, degree, neg_neg, neg_sub]

/-- Center: the sum with multiplicity of points of a divisor representing
the line. -/
@[irreducible]
def center (L : Line (Curve.over E (Spec K))) : Curve E (LR.of K) :=
  Classical.epsilon (fun p =>
    Nonempty (Line.Iso L (pointLine (test p) + (degree L - 1) • θOver E (Spec K))))

class RRAPI : Prop where
  degree_add {E : Geo} {K : Type} [Field K] [Smooth E K]
      (L M : Line (Curve.over E (Spec K))) :
    degree (L+M) = degree L + degree M
  degree_point {E : Geo} {K : Type} [Field K] [Smooth E K]
      (f : Hom (Spec K) (Curve E)) :
    degree (pointLine f) = 1
  degree_bc {E : Geo} {K : Type} [Field K] [Smooth E K]
      (L : Line (Curve.over E (Spec K)))
      {K' : Type} [Field K'] (g : Hom (Spec K') (Spec K)) :
    degree (L.pull (bc E g)) = degree L
  degree_pull {E F : Geo} {K : Type} [Field K] [Smooth E K] [Smooth F K]
      (L : Line (Curve.over F (Spec K)))
      (g : Hom (Curve.over E (Spec K)) (Curve F)) :
    degree (L.pull ((Hom.fst _ _).pair g)) = degree ((θ F).pull g) * degree L
  degree_theta_mul (E : Geo) (K : Type) [Field K] [Smooth E K] (n : ℤ) :
    degree ((θ E).pull (n • Hom.snd (Spec K) (Curve E))) = n^2
  iso_iff {E : Geo} {K : Type} [Field K] [Smooth E K]
      (L M : Line (Curve.over E (Spec K))) :
    Nonempty (Line.Iso L M) ↔ degree L = degree M ∧ center L = center M
  center_add {E : Geo} {K : Type} [Field K] [Smooth E K]
      (L M : Line (Curve.over E (Spec K))) :
    center (L+M) = center L + center M
  center_point {E : Geo} {K : Type} [Field K] [Smooth E K]
      (f : Hom (Spec K) (Curve E)) :
    center (pointLine f) = f (RingHom.id K)
  finite {E : Geo} {K : Type} [Field K] [Smooth E K]
      (L : Line (Curve.over E (Spec K))) :
    Module.Finite K L.Γ
  rank {E : Geo} {K : Type} [Field K] [Smooth E K]
      {L : Line (Curve.over E (Spec K))} (h : 0 < degree L) :
    (finrank K L.Γ : ℤ) = degree L
  nonneg {E : Geo} {K : Type} [Field K] [Smooth E K]
      {L : Line (Curve.over E (Spec K))} {s : Val (Curve.over E (Spec K))}
      (hs : L.Section s) (hne : s ≠ 0) :
    0 ≤ degree L
  unit {E : Geo} {K : Type} [Field K] [Smooth E K]
      {L : Line (Curve.over E (Spec K))} {s : Val (Curve.over E (Spec K))}
      (hs : L.Section s) (hne : s ≠ 0) (h : degree L = 0) :
    IsUnit s
  generate {E : Geo} {K : Type} [Field K] [Smooth E K]
      {L : Line (Curve.over E (Spec K))} (h : 2 ≤ degree L)
      {R : LR} (p : Curve.over E (Spec K) R) :
    ∃ s, L.Section s ∧ IsUnit (s p)
  mul_ne {E : Geo} {K : Type} [Field K] [Smooth E K]
      {L M : Line (Curve.over E (Spec K))} {s t : Val (Curve.over E (Spec K))}
      (hs : L.Section s) (ht : M.Section t) (hs' : s ≠ 0) (ht' : t ≠ 0) :
    s*t ≠ 0

section Field

variable [RRAPI] [Smooth E K]

theorem degree_iso {L M : Line (Curve.over E (Spec K))} (e : L.Iso M) :
    degree L = degree M := ((RRAPI.iso_iff ..).mp ⟨e⟩).1

theorem center_iso {L M : Line (Curve.over E (Spec K))} (e : L.Iso M) :
    center L = center M := ((RRAPI.iso_iff ..).mp ⟨e⟩).2

attribute [simp] RRAPI.degree_add RRAPI.degree_point RRAPI.degree_bc RRAPI.center_add RRAPI.center_point

@[simp] theorem center_zero : center (0 : Line (Curve.over E (Spec K))) = 0 := by
  simpa using (RRAPI.center_add (0 : Line (Curve.over E (Spec K))) 0).symm

@[simp] theorem degree_theta :
    degree (θOver E (Spec K)) = 1 :=
  pointLine_zero (E := E) ▸ RRAPI.degree_point 0

@[simp] theorem center_theta :
    center (θOver E (Spec K)) = 0 := by
  rw [← pointLine_zero, RRAPI.center_point, Hom.zero_apply]

def degreeHom (E : Geo) (K : Type) [Field K] [Smooth E K] :
    Line (Curve.over E (Spec K)) →+ ℤ where
  toFun := degree
  map_zero' := degree_zero
  map_add' := RRAPI.degree_add

def centerHom (E : Geo) (K : Type) [Field K] [Smooth E K] :
    Line (Curve.over E (Spec K)) →+ Curve E (LR.of K) where
  toFun := center
  map_zero' := center_zero
  map_add' := RRAPI.center_add

variable (L M : Line (Curve.over E (Spec K)))

@[simp] theorem degreeHom_apply : degreeHom E K L = degree L := rfl
@[simp] theorem centerHom_apply : centerHom E K L = center L := rfl

@[simp] theorem degree_sub :
    degree (L-M) = degree L - degree M := map_sub (degreeHom E K) _ _

@[simp] theorem center_neg : center (-L) = -center L := map_neg (centerHom E K) _

@[simp] theorem center_sub :
    center (L-M) = center L - center M := map_sub (centerHom E K) _ _

@[simp] theorem degree_nsmul (n : ℕ) : degree (n • L) = n * degree L := by
  simpa using map_nsmul (degreeHom E K) n L

@[simp] theorem degree_zsmul (n : ℤ) : degree (n • L) = n * degree L := by
  simpa using map_zsmul (degreeHom E K) n L

@[simp] theorem center_nsmul (n : ℕ) : center (n • L) = n • center L :=
  map_nsmul (centerHom E K) _ _

@[simp] theorem center_zsmul (n : ℤ) : center (n • L) = n • center L :=
  map_zsmul (centerHom E K) _ _

@[simp] theorem degree_sum {ι : Type*} (s : Finset ι) (L : ι → Line (Curve.over E (Spec K))) :
    degree (∑ i ∈ s, L i) = ∑ i ∈ s, degree (L i) :=
  map_sum (degreeHom E K) _ _

@[simp] theorem center_sum {ι : Type*} (s : Finset ι) (L : ι → Line (Curve.over E (Spec K))) :
    center (∑ i ∈ s, L i) = ∑ i ∈ s, center (L i) :=
  map_sum (centerHom E K) _ _

theorem iso_point_center :
    Nonempty (Line.Iso L (pointLine (test (center L)) + (degree L - 1) • θOver E (Spec K))) := by
  rw [RRAPI.iso_iff]
  simp
  exact (test_id _).symm

theorem degree_theta_sub_const {F : Geo} [Smooth F K]
    (g : Hom (Curve.over E (Spec K)) (Curve F)) (f : Hom (Spec K) (Curve F)) :
    degree ((θ F).pull (g - f.comp (Hom.fst _ _))) =
      degree ((θ F).pull g) :=
  (RRAPI.degree_pull (pointLine f) g).trans (by simp)

theorem degree_theta_add_const {F : Geo} [Smooth F K]
    (g : Hom (Curve.over E (Spec K)) (Curve F)) (f : Hom (Spec K) (Curve F)) :
    degree ((θ F).pull (g + f.comp (Hom.fst _ _))) =
      degree ((θ F).pull g) := by
  rw [← sub_neg_eq_add]
  exact degree_theta_sub_const g (-f)

@[simp] theorem degree_shift (f : Hom (Spec K) (Curve E)) :
    degree (L.pull (shift f)) = degree L := by
  rw [shift, RRAPI.degree_pull, degree_theta_add_const]
  exact show degree (θOver E (Spec K)) * degree L = _ by simp

end Field

section RiemannRoch

variable [RRAPI] [Smooth E K]
variable {L M : Line (Curve.over E (Spec K))}
variable {s : Val (Curve.over E (Spec K))}

theorem vanish (h : degree L < 0) (hs : L.Section s) : s = 0 :=
  Classical.byContradiction (fun hne => (RRAPI.nonneg hs hne).not_gt h)

theorem degree_pos_of_zero (hs : L.Section s) (hne : s ≠ 0)
    {R : LR} (p : Curve.over E (Spec K) R) (hp : ¬IsUnit (s p)) :
    0 < degree L :=
  (RRAPI.nonneg hs hne).lt_of_ne (fun e => hp ((RRAPI.unit hs hne e.symm).map (Val.eval p)))

theorem mul_cancel {t u : Val (Curve.over E (Spec K))}
    (hs : L.Section s) (hne : s ≠ 0)
    (ht : M.Section t) (hu : M.Section u) (e : s*t = s*u) : t = u := by
  by_contra h
  exact RRAPI.mul_ne hs (ht.sub hu) hne (sub_ne_zero.mpr h) (by rw [mul_sub, e, sub_self])

variable [CoordAPI]

omit [RRAPI] [Smooth E K] in
theorem pointZ_atPt (p q : Curve E (LR.of K)) :
    pointZ (test p) (atPt q) = 0 ↔ q = p := by
  rw [pointZ_zero_iff]
  change q = test p (RingHom.id _) ↔ _
  rw [test_id]

section
variable [DivisorAPI]

/-- A nonzero section has at most `degree L` rational zeros (no multiplicities
needed). -/
theorem zeros_bound (hs : L.Section s) (hne : s ≠ 0)
    (t : Finset (Curve E (LR.of K))) (hz : ∀ p ∈ t, s (atPt p) = 0) :
    (t.card : ℤ) ≤ degree L := by
  classical
  induction t using Finset.induction_on generalizing L s with
  | empty => simpa using RRAPI.nonneg hs hne
  | @insert p t hp ih =>
    obtain ⟨u,hu,rfl⟩ := divide_atPt p hs (hz p (by simp))
    have un : u ≠ 0 := by rintro rfl; exact hne (mul_zero _)
    have uz (q) (hq : q ∈ t) : u (atPt q) = 0 := by
      have e := hz q (Finset.mem_insert_of_mem hq)
      rw [Val.mul_apply] at e
      have ne : q ≠ p := fun eq => hp (eq ▸ hq)
      exact (mul_eq_zero (M₀ := K)).mp e |>.resolve_left (mt (pointZ_atPt ..).mp ne)
    rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, ← le_sub_iff_add_le]
    simpa using ih hu un uz

theorem zeros_finite (hs : L.Section s) (hne : s ≠ 0) :
    {p : Curve E (LR.of K) | s (atPt p) = 0}.Finite := by
  by_contra h
  obtain ⟨t,ht,hc⟩ := Set.Infinite.exists_subset_card_eq h ((degree L).toNat + 1)
  have := zeros_bound hs hne t (fun _ hp => ht hp)
  omega

end

variable [ThetaAPI]

theorem interpolation (t : Finset (Curve E (LR.of K))) (h : (t.card : ℤ) < degree L)
    (v : Curve E (LR.of K) → K) :
    ∃ s, L.Section s ∧ ∀ p ∈ t, s (atPt p) = v p := by
  classical
  induction t using Finset.induction_on generalizing L v with
  | empty => exact ⟨0, L.section_zero, by simp⟩
  | @insert p t hp ih =>
    rw [Finset.card_insert_of_notMem hp] at h
    obtain ⟨s,hs,sp⟩ := RRAPI.generate (L := L) (by omega) (atPt p)
    let s' := (v p / s (atPt p) : K) • s
    have hs' : L.Section s' := hs.smul _
    have ep : s' (atPt p) = v p :=
      div_mul_cancel₀ _ (show IsUnit (s (atPt p) : K) from sp).ne_zero
    obtain ⟨u,hu,eu⟩ := ih (L := L - pointLine (test p))
      (by rw [degree_sub, RRAPI.degree_point]; omega)
      (fun q => (v q - s' (atPt q)) / pointZ (test p) (atPt q))
    have sec := hu.mul (section_pointZ (test p))
    rw [sub_add_cancel] at sec
    refine ⟨_,hs'.add sec,fun q hq => ?_⟩
    rw [Val.add_apply, Val.mul_apply]
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rw [(pointZ_atPt ..).mpr rfl, mul_zero, add_zero, ep]
    · have ne : q ≠ p := fun eq => hp (eq ▸ hq)
      rw [eu q hq]
      exact (congrArg (_ + ·) (div_mul_cancel₀ _ (mt (pointZ_atPt ..).mp ne))).trans (add_sub_cancel _ _)

end RiemannRoch

variable {S T : Space} {d e : ℤ}

/-- Fiberwise degree, testing on algebraically closed fields with good base.
Use over base S with `GoodOn E S`. -/
def HasDegree (L : Line (Curve.over E S)) (d : ℤ) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] [IsAlgClosed K] [Smooth E K] (g : Hom (Spec K) S),
    degree (L.pull (bc E g)) = d

namespace HasDegree

variable {L M : Line (Curve.over E S)}

theorem pull (h : HasDegree L d) (g : Hom T S) :
    HasDegree (L.pull (bc E g)) d :=
  fun _ _ _ _ f => h (g.comp f)

theorem zero : HasDegree (0 : Line (Curve.over E S)) 0 := by
  intro K _ _ _ g; simp

theorem neg (h : HasDegree L d) : HasDegree (-L) (-d) := by
  intro K _ _ _ g
  rw [Line.neg_pull, degree_neg, h g]

variable [RRAPI]

theorem field [Smooth E K] (N : Line (Curve.over E (Spec K))) :
    HasDegree N (degree N) :=
  fun _ _ _ _ => RRAPI.degree_bc _

theorem degree_field [Smooth E K] {N : Line (Curve.over E (Spec K))}
    (h : HasDegree N d) : degree N = d := by
  let g := Spec.map (algebraMap K (AlgebraicClosure K))
  have := Smooth.baseChange E K (AlgebraicClosure K)
  simpa using h g

theorem eval [Smooth E K] (h : HasDegree L d) (g : Hom (Spec K) S) :
    degree (L.pull (bc E g)) = d :=
  (h.pull g).degree_field

theorem iso (h : HasDegree L d) (i : L.Iso M) : HasDegree M d :=
  fun _ _ _ _ g => (degree_iso (i.pull (bc E g))).symm.trans (h g)

theorem add (h : HasDegree L d) (k : HasDegree M e) :
    HasDegree (L+M) (d+e) := by
  intro K _ _ _ g
  rw [Line.add_pull, RRAPI.degree_add, h g, k g]

theorem sub (h : HasDegree L d) (k : HasDegree M e) :
    HasDegree (L-M) (d-e) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

theorem nsmul (h : HasDegree L d) (n : ℕ) :
    HasDegree (n • L) (n*d) := by
  intro K _ _ _ g
  rw [Line.nsmul_pull, degree_nsmul, h g]

theorem zsmul (h : HasDegree L d) (n : ℤ) :
    HasDegree (n • L) (n*d) := by
  intro K _ _ _ g
  rw [Line.zsmul_pull, degree_zsmul, h g]

theorem theta (E : Geo) (S : Space) : HasDegree (θOver E S) 1 := by
  intro K _ _ _ g; simp

theorem point (f : Hom S (Curve E)) : HasDegree (pointLine f) 1 := by
  intro K _ _ _ g; simp

theorem theta_mul (E : Geo) (S : Space) (n : ℤ) :
    HasDegree ((θ E).pull (n • Hom.snd S (Curve E))) (n^2) :=
  fun _ _ _ _ _ => RRAPI.degree_theta_mul E _ n

theorem theta_sub_const {F : Geo} {g : Hom (Curve.over E S) (Curve F)}
    (h : HasDegree ((θ F).pull g) d) (hs : GoodOn F S)
    (f : Hom S (Curve F)) :
    HasDegree ((θ F).pull (g - f.comp (Hom.fst _ _))) d := by
  intro K _ _ _ i
  have := hs.smooth i
  exact (degree_theta_sub_const (g.comp (bc E i)) (f.comp i)).trans (h i)

theorem pull_curve {F : Geo} {N : Line (Curve.over F S)}
    {g : Hom (Curve.over E S) (Curve F)}
    (h : HasDegree N d) (k : HasDegree ((θ F).pull g) e) (hs : GoodOn F S) :
    HasDegree (N.pull ((Hom.fst _ _).pair g)) (e*d) := by
  intro K _ _ _ i
  have := hs.smooth i
  exact (RRAPI.degree_pull (N.pull (bc F i)) (g.comp (bc E i))).trans
    (congrArg₂ (· * ·) (k i) (h i))

theorem pull_shift (h : HasDegree L d) (f : Hom S (Curve E)) :
    HasDegree (L.pull (shift f)) d := by
  intro K _ _ _ i
  rw [← Line.pull_comp, ← bc_shift, Line.pull_comp, degree_shift, h i]

end HasDegree
end OAI.NumberTheory.BSD.AG.Curve
