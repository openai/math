module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair

/-!
# Changes of differential and grading

* `setD`, `asGraded`, `twist`.
* `raise`: shift degrees up by i. `raiser` the identity as a closed
  degree i map; `lower` of degree -i. `Hom.raise` with Koszul sign.
* `single`: an abelian group placed in one degree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG

variable {A B C : DG} {i j k : ℤ} {R S : Type} [CommRing R] [CommRing S]

section Differential

/-- Change differential on same graded group. -/
@[instance_reducible]
def setD (A : DG) (d : A →+ A) (deg : OfDeg A A 1 d) (dd : ∀ x, d (d x) = 0) :
    DG :=
  { A with d, d_d := dd, part_d := deg.part }

instance [Module R A] (d : A →+ A) (deg dd) : Module R (A.setD d deg dd) :=
  (inferInstance : Module R A)

theorem setD_odd (d : A →+ A) (deg dd) (x : A) :
    ((A.setD d deg dd).odd x : A) = A.odd x :=
  (Graded.odd (A:=A) (B:=A.setD d deg dd) (f:=AddMonoidHom.id A)
    (.of_part (by intros; rfl)) x)

/-- Underlying graded group, set differential to zero. -/
@[instance_reducible]
def asGraded (A : DG) : DG :=
  A.setD 0 (fun _ _ _ => deg_zero ..) (by intros; rfl)

instance [Module R A] : Module R A.asGraded := (inferInstance : Module R A)

@[simp] theorem asGraded_d (A : DG) (x) : A.asGraded.d x = 0 := rfl

theorem asGraded_part (A : DG) (i x) : A.asGraded.part i x = A.part i x := rfl

instance [Module R A] [A.Linear R] : A.asGraded.Linear R :=
  ⟨by simp,A.part_smul⟩

def Hom.asGraded (f : A.Hom B i) : A.asGraded.Hom B.asGraded i :=
  ⟨f.toAddMonoidHom,f.map_deg,by simp⟩

theorem Hom.asGraded_apply (f : A.Hom B i) (x) : f.asGraded x = f x := rfl

theorem Hom.Semilinear.asGraded [Module R A] [Module S B] {σ : R →+* S}
    {f : A.Hom B i} (hf : f.Semilinear σ) : f.asGraded.Semilinear σ := hf

def Pair.asGraded (p : A.Pair B C) : A.asGraded.Pair B.asGraded C.asGraded :=
  ⟨p.toAddMonoidHom,p.map_deg,by simp⟩

theorem Pair.asGraded_apply (p : A.Pair B C) (x y) : p.asGraded x y = p x y := rfl

/-- Add a second differential. -/
@[instance_reducible]
def twist (A : DG) (δ : A.Hom A 1) (h : ∀ x, δ (δ x) = 0) : DG :=
  A.setD (A.d + δ.toAddMonoidHom)
    (fun _ _ hx => hx.d.add (δ.deg hx)) (by simp [h])

instance [Module R A] (δ : A.Hom A 1) (h) : Module R (A.twist δ h) := (inferInstance : Module R A)

theorem twist_d (δ : A.Hom A 1) (h x) :
    (A.twist δ h).d x = (A.d x + δ x : A) := rfl

theorem twist_linear [Module R A] [A.Linear R] {δ : A.Hom A 1} (hd : δ.Linear R) (h) :
    (A.twist δ h).Linear R where
  d_smul r x := by
    change A.d (r • (x:A)) + δ (r • (x:A)) = r • (A.d x + δ x)
    rw [d_smul, hd.map_smul, smul_add]
  part_smul := A.part_smul

def Hom.twist (f : A.Hom B i) (δ : A.Hom A 1) (δ' : B.Hom B 1)
    (h h') (e : ∀ x, δ' (f x) = tw i (f (δ x))) :
    (A.twist δ h).Hom (B.twist δ' h') i :=
  ⟨f.toAddMonoidHom,f.map_deg,fun x => by
    change B.d (f x) + δ' (f x) = tw i (f (A.d x + δ x))
    simp [e]⟩

def Pair.twist (p : A.Pair B C) (δ : A.Hom A 1) (δ' : B.Hom B 1) (δ'' : C.Hom C 1)
    (h h' h'') (e : ∀ x y, δ'' (p x y) = p (δ x) y + p (A.odd x) (δ' y)) :
    (A.twist δ h).Pair (B.twist δ' h') (C.twist δ'' h'') :=
  ⟨p.toAddMonoidHom,p.map_deg,fun x y => by
    change C.d (p x y) + δ'' (p x y) =
      p (A.d x + δ x) y + p ((A.twist δ h).odd x) (B.d y + δ' y)
    simp [e,DG.twist,setD_odd]
    rw [add_add_add_comm]⟩

end Differential

section Raise

/-- Shift the degree up by `i`; differential multiplies by (-1)^i. -/
@[instance_reducible]
def raise (A : DG) (i : ℤ) : DG where
  carrier := A
  d := (twHom i).comp A.d
  part j := A.part (j-i)
  d_d := by simp
  part_d j x := by simp [sub_right_comm j i 1]
  part_part := by simp
  sum_part x := by
    obtain ⟨s,h⟩ := A.sum_part x
    exact ⟨s.image (· + i),by rw [Finset.sum_image (by intro; simp)]; simpa⟩

instance [Module R A] : Module R (A.raise i) := (inferInstance : Module R A)

theorem raise_d (A : DG) (i x) : (A.raise i).d x = tw i (A.d x) := rfl
theorem raise_part (A : DG) (i j x) : (A.raise i).part j x = A.part (j-i) x := rfl

instance [Module R A] [A.Linear R] : (A.raise i).Linear R where
  d_smul r x := by
    change tw i (A.d (r • (x:A))) = r • tw i (A.d x)
    rw [d_smul, smul_tw]
  part_smul _ := A.part_smul _

def raiser (A : DG) (i) : A.Hom (A.raise i) i :=
  ⟨.id _, .of_part (fun _ _ => rfl), fun _ => rfl⟩

def lower (A : DG) (i) : (A.raise i).Hom A (-i) :=
  ⟨.id _, fun _ _ h => by rw [← sub_eq_add_neg]; exact h, fun x => by
    change A.d x = tw (-i) (tw i (A.d x))
    simp⟩

theorem raiser_apply (A : DG) (i x) : A.raiser i x = x := rfl
theorem lower_apply (A : DG) (i x) : A.lower i x = x := rfl

@[simp] theorem lower_raiser (A : DG) (i x) : A.lower i (A.raiser i x) = x := rfl
@[simp] theorem raiser_lower (A : DG) (i x) : A.raiser i (A.lower i x) = x := rfl

theorem bijective_raiser (A : DG) (i) : Function.Bijective (A.raiser i) :=
  @Function.bijective_id A
theorem bijective_lower (A : DG) (i) : Function.Bijective (A.lower i) :=
  @Function.bijective_id A

theorem raiser_linear (A : DG) (R : Type) [CommRing R] [Module R A] (i) :
    (A.raiser i).Linear R := fun _ _ => rfl
theorem lower_linear (A : DG) (R : Type) [CommRing R] [Module R A] (i) :
    (A.lower i).Linear R := fun _ _ => rfl

theorem raise_odd (A : DG) (i x) : (A.raise i).odd x = tw i (A.odd x) :=
  (A.raiser i).odd_apply x

theorem raise_par (A : DG) (i j x) :
    (A.raise i).par j x = tw (j*i) (A.par j x) :=
  (A.raiser i).par_apply j x

theorem raise_deg {x} : (A.raise i).Deg j x ↔ A.Deg (j-i) x := Iff.rfl
theorem raise_cycle {x} : (A.raise i).Cycle x ↔ A.Cycle x := tw_eq_zero i (A.d x)
theorem raise_boundary {x} : (A.raise i).Boundary x ↔ A.Boundary x :=
  ⟨(A.lower i).boundary,(A.raiser i).boundary⟩

theorem raise_vanishes : (A.raise i).Vanishes j ↔ A.Vanishes (j-i) := Iff.rfl
theorem GE.raise (h : A.GE i) (j) : (A.raise j).GE (i+j) :=
  fun _ he => raise_vanishes.mpr (h (by omega))
theorem LE.raise (h : A.LE i) (j) : (A.raise j).LE (i+j) :=
  fun _ he => raise_vanishes.mpr (h (by omega))

namespace Hom

def raiseUnsigned (f : A.Hom B k) (i) : (A.raise i).Hom (B.raise i) k :=
  (((B.raiser i).compose f).compose (A.lower i)).cast (by omega)

theorem raiseUnsigned_apply (f : A.Hom B k) (i x) :
    f.raiseUnsigned i x = f x := rfl

/-- Apply with Koszul sign `(-1)^(ki)` in degree `k` when raising by `i`.
Optimized definition to have no sign definitionally for degree-zero maps. -/
def raise (f : A.Hom B k) (i) : (A.raise i).Hom (B.raise i) k :=
  if Even k then f.raiseUnsigned i else tw i (f.raiseUnsigned i)

theorem raise_eq (f : A.Hom B k) (i) :
    f.raise i = tw (k*i) (f.raiseUnsigned i) := by
  by_cases h : Even k <;> simp [raise,tw,Int.even_mul,h]

theorem raise_apply (f : A.Hom B k) (i x) :
    f.raise i x = tw (k*i) (f x) := by rw [raise_eq,tw_apply]; rfl

theorem raise_apply₀ (f : A.Hom B) (i x) :
    f.raise i x = f x := rfl

@[simp] theorem raise_raiser (f : A.Hom B k) (i x) :
    f.raise i (A.raiser i x) = tw (k*i) (B.raiser i (f x)) :=
  f.raise_apply i x

@[simp] theorem lower_raise (f : A.Hom B k) (i x) :
    B.lower i (f.raise i x) = tw (k*i) (f (A.lower i x)) :=
  f.raise_apply i x

theorem Semilinear.raise [Module R A] [Module S B] {σ : R →+* S}
    {f : A.Hom B k} (hf : f.Semilinear σ) (i) :
    (f.raise i).Semilinear σ := by
  intro r x
  rw [raise_apply,raise_apply]
  change tw _ (f (r • (x:A))) = σ r • tw _ (f x)
  rw [hf.map_smul, smul_tw]

/-- View a degree-`k` map as a degree-zero map out of the shift. -/
def fromRaise (f : A.Hom B k) : (A.raise k).Hom B :=
  (f.compose (A.lower k)).cast (neg_add_cancel k)

def toRaise (f : A.Hom B k) : A.Hom (B.raise (-k)) :=
  ((B.raiser (-k)).compose f).cast (add_neg_cancel k)

theorem fromRaise_apply (f : A.Hom B k) (x) : f.fromRaise x = f x := rfl
theorem toRaise_apply (f : A.Hom B k) (x) : f.toRaise x = f x := rfl

end Hom

namespace Pair

def raise (p : A.Pair B C) (i j k : ℤ) (e : i+j = k) :
    (A.raise i).Pair (B.raise j) (C.raise k) :=
  tw (j*i) (p.compose (A.lower i) (B.lower j) (C.raiser k) (by omega))

theorem lower_raise (p : A.Pair B C) (i j k e x y) :
    C.lower k (p.raise i j k e x y) =
      p (A.par j (A.lower i x)) (B.lower j y) := by
  rw [raise,tw_apply,map_tw,compose_apply,lower_raiser,par_neg]
  have h := (A.lower i).par_apply j x
  rw [mul_neg,tw_neg_apply] at h
  rw [h,map_tw,tw_hom_apply]

theorem raise_apply (p : A.Pair B C) (i j k e x y) :
    p.raise i j k e x y = p (A.par j x) y :=
  p.lower_raise i j k e x y

theorem Bilinear.raise [Module R A] [Module R B] [Module R C] [A.Linear R]
    {p : A.Pair B C} (hp : p.Bilinear R) (i j k e) :
    (p.raise i j k e).Bilinear R where
  smul_left r x y := by
    rw [raise_apply,raise_apply]
    change p (A.par j (r • (x:A))) y = r • p _ _
    rw [par_smul, hp.smul_left]
  smul_right r x y := by
    rw [raise_apply,raise_apply]
    exact hp.smul_right _ _ _

end Pair
end Raise

section Single

/-- One object in degree `i` (default zero). -/
@[instance_reducible]
def single (M : Type) [AddCommGroup M] (i : ℤ := 0) : DG where
  carrier := M
  d := 0
  part j := if j = i then .id _ else 0
  d_d := by simp
  part_d := by simp
  part_part j k x := by
    by_cases h : j = k
    · subst k
      by_cases e : j = i <;> simp [e]
    · by_cases e : k = i
      · subst k; simp [h]
      · simp [e,h]
  sum_part x := ⟨{i},by simp⟩

variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

@[simp] theorem single_d (x) : (single M i).d x = 0 := rfl

@[simp] theorem single_part (j x) :
    (single M i).part j x = if j = i then x else 0 := by
  change ((if j = i then .id _ else 0) : M →+ M) x = _
  split <;> rfl

@[simp] theorem single_deg (x) : (single M i).Deg i x := by simp [Deg]
@[simp] theorem single_cycle (x) : (single M i).Cycle x := rfl

theorem single_single (M : Type) [AddCommGroup M] (i) : (single M i).Single i :=
  single_deg

@[simp] theorem single_odd (x) : (single M i).odd x = tw i x := (single_deg ..).odd
@[simp] theorem single_par (j x) : (single M i).par j x = tw (j*i) x := (single_deg ..).par _

instance [Module R M] : Module R (single M i) := (inferInstance : Module R M)

instance [Module R M] : (single M i).Linear R where
  d_smul := by simp
  part_smul j r x := by by_cases j = i <;> simp_all

theorem Single.deg_eq_or_zero (h : A.Single i) {x} (hx : A.Deg j x) :
    j = i ∨ x = 0 :=
  or_iff_not_imp_left.mpr fun ne => h.vanishes ne hx

def homOfSingle (B : DG) (i k) (f : M →+ B) (deg : ∀ x, B.Deg (i+k) (f x))
    (cy : ∀ x, B.Cycle (f x)) :
    (single M i).Hom B k where
  toAddMonoidHom := f
  map_deg j x hx := by
    rcases (single_single M i).deg_eq_or_zero hx with rfl | rfl
    · exact deg x
    · simp
  d_map x := by
    change B.d (f x) = tw k (f (0 : M))
    simp [(cy x).eq]

def ofSingle (B : DG) (i) (f : M →+ B) (deg : ∀ x, B.Deg i (f x))
    (cy : ∀ x, B.Cycle (f x)) :
    (single M i).Hom B :=
  B.homOfSingle i 0 f (by simpa) cy

@[simp] theorem homOfSingle_apply (B : DG) (i k) (f : M →+ B) (deg cy x) :
    B.homOfSingle i k f deg cy x = f x := rfl

@[simp] theorem ofSingle_apply (B : DG) (i) (f : M →+ B) (deg cy x) :
    B.ofSingle i f deg cy x = f x := rfl

def singleMap (i) (f : M →+ N) : (single M i).Hom (single N i) :=
  ofSingle _ i f (fun _ => single_deg _) (fun _ => single_cycle _)

@[simp] theorem singleMap_apply (i) (f : M →+ N) (x) : singleMap i f x = f x := rfl

def homToSingle (A : DG) (i k) (f : A →+ M)
    (deg : ∀ x, f (A.part (i-k) x) = f x)
    (closed : ∀ x, f (A.d x) = 0) :
    A.Hom (single M i) k where
  toAddMonoidHom := f
  map_deg j x hx := by
    by_cases h : j+k = i
    · rw [h]; exact single_deg _
    · have e : f x = 0 := by rw [← deg,hx.eq_zero (by omega),map_zero]
      exact (congrArg ((single M i).Deg (j+k)) e).mpr (deg_zero ..)
  d_map x := by
    change (0 : M) = tw k (f (A.d x))
    simp [closed]

def toSingle (A : DG) (i) (f : A →+ M)
    (deg : ∀ x, f (A.part i x) = f x)
    (closed : ∀ x, f (A.d x) = 0) :
    A.Hom (single M i) :=
  A.homToSingle i 0 f (by simpa) closed

@[simp] theorem homToSingle_apply (A : DG) (i k) (f : A →+ M) (deg closed x) :
    A.homToSingle i k f deg closed x = f x := rfl

@[simp] theorem toSingle_apply (A : DG) (i) (f : A →+ M) (deg closed x) :
    A.toSingle i f deg closed x = f x := rfl

def singlePair (i j k) (e : i+j = k) (p : M →+ N →+ P) :
    (single M i).Pair (single N j) (single P k) where
  toAddMonoidHom := p
  map_deg _ _ _ _ hx hy := by
    rcases (single_single M i).deg_eq_or_zero hx with rfl | rfl
    · rcases (single_single N j).deg_eq_or_zero hy with rfl | rfl
      · rw [e]; exact single_deg _
      · simp
    · simp
  d_map := by simp

@[simp] theorem singlePair_apply (i j k e) (p : M →+ N →+ P) (x y) :
    singlePair i j k e p x y = p x y := rfl

section

variable (A : DG) (R : Type) [CommRing R] [Module R A] [A.Linear R]

def smulPair : (single R).Pair A A :=
  Pair.mk' (fun r x => (r:R) • x) (fun _ _ _ => add_smul ..) (fun _ _ _ => smul_add ..)
    (by
      intro i j r x hr hx
      rcases (single_single R 0).deg_eq_or_zero hr with rfl | rfl
      · rw [zero_add]; exact hx.smul (r:R)
      · exact (zero_smul R x).symm ▸ deg_zero ..)
    (by
      intro r x
      rw [A.d_smul,single_d,single_odd,tw_zero_apply,zero_smul,zero_add])

@[simp] theorem smulPair_apply (r x) : A.smulPair R r x = (r:R) • x := rfl

theorem smulPair_bilinear : (A.smulPair R).Bilinear R where
  smul_left r s x := mul_smul r (s : R) x
  smul_right r s x := smul_comm (s:R) r x

/-- Extend a homogeneous cycle to a map from the unit in degree 0. -/
def point {i : ℤ} (x) (dx : A.Deg i x) (hx : A.Cycle x) :
    (single R).Hom A i :=
  (A.smulPair R).right x dx hx

@[simp] theorem point_apply (x) (dx : A.Deg i x) (hx r) :
    A.point R x dx hx r = (r:R) • x := by
  simp [point]

theorem point_linear (x) (dx : A.Deg i x) (hx) : (A.point R x dx hx).Linear R :=
  (A.smulPair_bilinear R).right x dx hx

end

def mulPair (R : Type) [CommRing R] : (single R).Pair (single R) (single R) :=
  smulPair _ R

@[simp] theorem mulPair_apply (x y) : mulPair R x y = (x : R) * (y : R) := rfl

end Single
end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
