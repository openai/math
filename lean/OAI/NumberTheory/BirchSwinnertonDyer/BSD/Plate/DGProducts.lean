module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Trim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair

/-!
# Graded products

Finite products (`pi`) and arbitrary products (`prodAll`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

section

variable {I : Type*} {M : I → Type*} [∀ i, AddCommGroup (M i)]

@[simp] theorem tw_pi (n) (x : ∀ i, M i) (i) : tw n x i = tw n (x i) :=
  map_tw (Pi.evalAddMonoidHom M i) _ _

end

namespace DG

variable {I J : Type} {A B C : I → DG} {D : J → DG}
  {X Y : DG} {R S : Type} [CommRing R] [CommRing S] {k : ℤ}

def weakPi (A : I → DG) : Weak (∀ i, A i) where
  d := .pi fun i => (A i).d.comp (Pi.evalAddMonoidHom _ i)
  part k := .pi fun i => ((A i).part k).comp (Pi.evalAddMonoidHom _ i)
  d_d x := funext fun i => (A i).d_d _
  part_d k x := funext fun i => (A i).part_d ..
  part_part k l x := by funext i; by_cases h : k = l <;> simp [h]
  part_ext h := funext fun i => part_ext (fun k => congrFun (h k) i)

instance [∀ i, Module R (A i)] [∀ i, (A i).Linear R] : (weakPi A).Linear R where
  d_smul r x := funext fun i => (A i).d_smul r (x i)
  part_smul k r x := funext fun i => (A i).part_smul k r (x i)

/-- Family supported on a common finite set of degrees. -/
abbrev Joint (A : I → DG) (x : ∀ i, A i) : Prop := (weakPi A).Small x

theorem joint_iff {x : ∀ i, A i} :
    Joint A x ↔ ∃ s : Finset ℤ, ∀ k ∉ s, ∀ i, (A i).part k (x i) = 0 :=
  ⟨fun ⟨s,h⟩ => ⟨s,fun k hk i => congrFun (h k hk) i⟩,
   fun ⟨s,h⟩ => ⟨s,fun k hk => funext (h k hk)⟩⟩

theorem joint_zero (A : I → DG) : Joint A 0 := (weakPi A).small_zero

theorem joint_of_deg (k) {x : ∀ i, A i} (h : ∀ i, (A i).Deg k (x i)) : Joint A x :=
  (weakPi A).small_of_deg k (funext h)

theorem joint_part (k) (x : ∀ i, A i) : Joint A (fun i => (A i).part k (x i)) :=
  (weakPi A).small_part ..

theorem joint_finite [Finite I] (x : ∀ i, A i) : Joint A x := by
  let := Fintype.ofFinite I
  refine joint_iff.mpr ⟨Finset.univ.biUnion (fun i => (A i).supp (x i)),fun k hk i => ?_⟩
  exact part_not_mem Finset.Subset.rfl (fun hm =>
    hk (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hm⟩))

theorem Joint.diff {x : ∀ i, A i} (hx : Joint A x) :
    Joint A (fun i => (A i).d (x i)) := hx.d

theorem Joint.comp {x : ∀ i, A i} (hx : Joint A x) (f : J → I) :
    Joint (fun j => A (f j)) (fun j => x (f j)) := by
  obtain ⟨s,h⟩ := joint_iff.mp hx
  exact joint_iff.mpr ⟨s,fun k hk j => h k hk (f j)⟩

namespace Joint

variable {x y : ∀ i, A i}

theorem add (hx : Joint A x) (hy : Joint A y) : Joint A (x+y) := Weak.Small.add hx hy
theorem neg (hx : Joint A x) : Joint A (-x) := Weak.Small.neg hx
theorem sub (hx : Joint A x) (hy : Joint A y) : Joint A (x-y) := Weak.Small.sub hx hy

theorem smul [∀ i, Module R (A i)] [∀ i, (A i).Linear R] (hx : Joint A x) (r : R) :
    Joint A (r • x) := Weak.Small.smul hx r

theorem of_deg (hx : Joint A x) (P : (∀ i, A i) → Prop)
    (deg : ∀ k x, (∀ i, (A i).Deg k (x i)) → P x)
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  obtain ⟨s,h⟩ := (weakPi A).small_iff.mp hx
  rw [← h]
  exact Finset.sum_induction _ P add (deg 0 0 (fun _ => deg_zero ..)) fun k _ =>
    deg k _ fun _ => deg_part ..

theorem map (hx : Joint A x) (f : ∀ i, (A i).Hom (B i) k) :
    Joint B (fun i => f i (x i)) := by
  apply hx.of_deg (fun x => Joint B (fun i => f i (x i)))
  · intro n x hx
    exact joint_of_deg _ fun i => (f i).deg (hx i)
  · intro x y hx hy
    simp only [Pi.add_apply,map_add]
    exact hx.add hy

theorem pair {y : ∀ i, B i} (hx : Joint A x) (hy : Joint B y) (p : ∀ i, Pair (A i) (B i) (C i)) :
    Joint C (fun i => p i (x i) (y i)) := by
  apply hx.of_deg (fun x => Joint C (fun i => p i (x i) (y i)))
  · intro k x hx
    apply hy.of_deg (fun y => Joint C (fun i => p i (x i) (y i)))
    · intro l y hy
      exact joint_of_deg _ fun i => (p i).deg (hx i) (hy i)
    · intro y y' hy hy'
      simp only [Pi.add_apply,map_add]
      exact hy.add hy'
  · intro x x' hx hx'
    simp only [Pi.add_apply,map_add,AddMonoidHom.add_apply]
    exact hx.add hx'

theorem mono (hx : Joint A x) (h : ∀ i, y i = x i ∨ y i = 0) : Joint A y := by
  obtain ⟨s,hx⟩ := joint_iff.mp hx
  refine joint_iff.mpr ⟨s,fun k hk i => ?_⟩
  rcases h i with e|e <;> simp [e,hx k hk]

end Joint

theorem joint_const (I : Type) (x : X) : Joint (fun _ : I => X) (fun _ => x) :=
  joint_iff.mpr ⟨X.supp x,fun _ hk _ => part_not_mem Finset.Subset.rfl hk⟩

/-- Graded product, including infinite. -/
@[instance_reducible]
def prodAll (A : I → DG) : DG := (weakPi A).trim

instance [∀ i, Module R (A i)] [∀ i, (A i).Linear R] : Module R (prodAll A) :=
  (inferInstance : Module R (weakPi A).trim)

instance [∀ i, Module R (A i)] [∀ i, (A i).Linear R] : (prodAll A).Linear R :=
  (inferInstance : (weakPi A).trim.Linear R)

instance : DFunLike (prodAll A) I (fun i => (A i).carrier) where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

namespace prodAll

@[ext] theorem ext {x y : prodAll A} (h : ∀ i, x i = y i) : x = y := DFunLike.ext _ _ h

def mk (x : ∀ i, A i) (h : Joint A x) : prodAll A := ⟨x,h⟩

@[simp] theorem mk_apply (x : ∀ i, A i) (h i) : mk x h i = x i := rfl

theorem joint (x : prodAll A) : Joint A x := x.property

end prodAll

/-- Finite product. Carrier is literally the Pi type, unlike prodAll. -/
@[instance_reducible]
def pi (A : I → DG) [Finite I] : DG := (weakPi A).dg joint_finite

instance [Finite I] [∀ i, Module R (A i)] : Module R (pi A) :=
  (inferInstance : Module R (∀ i, A i))

instance [Finite I] [∀ i, Module R (A i)] [∀ i, (A i).Linear R] : (pi A).Linear R :=
  (inferInstance : ((weakPi A).dg joint_finite).Linear R)

namespace prodAll

section
variable (x y : prodAll A)

@[simp] theorem zero_apply (i) : (0 : prodAll A) i = 0 := rfl
@[simp] theorem add_apply (i) : (x+y) i = x i + y i := rfl
@[simp] theorem neg_apply (i) : (-x) i = -x i := rfl
@[simp] theorem sub_apply (i) : (x-y) i = x i - y i := rfl
@[simp] theorem nsmul_apply (n : ℕ) (i) : (n • x) i = n • x i := rfl
@[simp] theorem smul_apply [∀ i, Module R (A i)] [∀ i, (A i).Linear R] (r : R) (i) :
    (r • x) i = r • x i := rfl

@[simp] theorem d_apply (i) : (prodAll A).d x i = (A i).d (x i) := rfl
@[simp] theorem part_apply (k i) : (prodAll A).part k x i = (A i).part k (x i) := rfl

theorem deg_iff : (prodAll A).Deg k x ↔ ∀ i, (A i).Deg k (x i) :=
  DFunLike.ext_iff

theorem cycle_iff : (prodAll A).Cycle x ↔ ∀ i, (A i).Cycle (x i) :=
  DFunLike.ext_iff

end

def eval (A : I → DG) (i : I) : (prodAll A).Hom (A i) where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_deg := ofDeg_zero.mpr (Graded.of_part fun _ _ => rfl)
  d_map _ := rfl

@[simp] theorem eval_apply (i) (x) : eval A i x = x i := rfl

theorem eval_linear [∀ i, Module R (A i)] [∀ i, (A i).Linear R] (i) :
    (eval A i).Linear R := fun _ _ => rfl

@[simp] theorem tw_apply (n) (x : prodAll A) (i) : tw n x i = tw n (x i) :=
  map_tw (eval A i) _ _

theorem sum_apply {J : Type*} (s : Finset J) (u : J → prodAll A) (i) :
    (∑ j ∈ s, u j) i = ∑ j ∈ s, u j i :=
  map_sum (eval A i) _ _

@[simp] theorem par_apply (n) (x : prodAll A) (i) :
    (prodAll A).par n x i = (A i).par n (x i) :=
  ((eval A i).graded.par n x).symm

@[simp] theorem odd_apply (x : prodAll A) (i) :
    (prodAll A).odd x i = (A i).odd (x i) :=
  par_apply 1 x i

def lift (f : ∀ i, X.Hom (A i) k) : X.Hom (prodAll A) k where
  toFun x := mk _ ((joint_const I x).map f)
  map_zero' := ext fun i => map_zero (f i)
  map_add' _ _ := ext fun i => map_add (f i) _ _
  map_deg _ _ hx := (deg_iff _).mpr fun i => (f i).deg hx
  d_map x := by ext i; simp

@[simp] theorem lift_apply (f : ∀ i, X.Hom (A i) k) (x i) : lift f x i = f i x := rfl

theorem lift_semilinear [Module R X] [∀ i, Module S (A i)] [∀ i, (A i).Linear S]
    {σ : R →+* S} {f : ∀ i, X.Hom (A i) k} (h : ∀ i, (f i).Semilinear σ) :
    (lift f).Semilinear σ :=
  fun r x => ext fun i => h i r x

def map (f : ∀ i, (A i).Hom (B i) k) : (prodAll A).Hom (prodAll B) k :=
  lift fun i => (f i).composeRight (eval _ i)

@[simp] theorem map_apply (f : ∀ i, (A i).Hom (B i) k) (x i) :
    map f x i = f i (x i) := rfl

theorem map_semilinear [∀ i, Module R (A i)] [∀ i, (A i).Linear R]
    [∀ i, Module S (B i)] [∀ i, (B i).Linear S]
    {σ : R →+* S} {f : ∀ i, (A i).Hom (B i) k} (h : ∀ i, (f i).Semilinear σ) :
    (map f).Semilinear σ :=
  fun r x => ext fun i => h i r (x i)

theorem map_injective {f : ∀ i, (A i).Hom (B i) k} (h : ∀ i, Function.Injective (f i)) :
    Function.Injective (map f) :=
  fun _ _ e => ext fun i => h i (congrArg (eval B i) e)

theorem map_surjective {f : ∀ i, (A i).Hom (B i) k} (h : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (map f) := by
  refine (map f).surjective_of_deg ?_
  intro n y hy
  choose x dx e using fun i => (f i).lift_deg ((deg_iff _).mp hy i) (h i _)
  exact ⟨mk x (joint_of_deg _ dx),ext e⟩

def liftPair (p : ∀ i, Pair X Y (A i)) : Pair X Y (prodAll A) :=
  .mk'
    (fun x y => mk _ ((joint_const I x).pair (joint_const I y) p))
    (by intros; ext; simp)
    (by intros; ext; simp)
    (fun _ _ _ _ hx hy => (deg_iff _).mpr fun i => (p i).deg hx hy)
    (by intros; ext; simp)

@[simp] theorem liftPair_apply (p : ∀ i, Pair X Y (A i)) (x y i) :
    liftPair p x y i = p i x y := rfl

open Classical in
def single (A : I → DG) (i : I) : (A i).Hom (prodAll A) :=
  lift fun j => if e : i = j then e ▸ (A i).id else 0

@[simp] theorem single_same (i) (x) : single A i x i = x := by simp [single]

theorem single_ne {i j} (h : j ≠ i) (x) : single A i x j = 0 := by simp [single,h.symm]

theorem single_apply [DecidableEq I] (i x j) :
    single A i x j = Pi.single (M:=fun i => (A i).carrier) i x j := by
  by_cases h : j = i
  · subst j; simp
  · rw [single_ne h, Pi.single_eq_of_ne h]

theorem single_linear [∀ i, Module R (A i)] [∀ i, (A i).Linear R] (i) :
    (single A i).Linear R := by
  intro r x
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [single_ne h]

theorem single_injective (i) : Function.Injective (single A i) :=
  (show Function.LeftInverse (eval A i) (single A i) from single_same i).injective

theorem eval_surjective (i) : Function.Surjective (eval A i) :=
  fun x => ⟨single A i x,single_same ..⟩

theorem vanishes (h : ∀ i, (A i).Vanishes k) : (prodAll A).Vanishes k :=
  fun _ hx => ext fun i => h i ((deg_iff _).mp hx i)

theorem ge (h : ∀ i, (A i).GE k) : (prodAll A).GE k :=
  fun _ hk => vanishes (fun i => h i hk)

theorem le (h : ∀ i, (A i).LE k) : (prodAll A).LE k :=
  fun _ hk => vanishes (fun i => h i hk)

theorem single_deg (h : ∀ i, (A i).Single k) : (prodAll A).Single k :=
  fun _ => (deg_iff _).mpr fun i => h i _

end prodAll

namespace pi

variable [Finite I]

@[ext] theorem ext {x y : pi A} (h : ∀ i, x i = y i) : x = y := funext h

section
variable (x y : pi A)

@[simp] theorem zero_apply (i) : (0 : pi A) i = 0 := rfl
@[simp] theorem add_apply (i) : (x+y) i = x i + y i := rfl
@[simp] theorem neg_apply (i) : (-x) i = -x i := rfl
@[simp] theorem sub_apply (i) : (x-y) i = x i - y i := rfl
@[simp] theorem nsmul_apply (n : ℕ) (i) : (n • x) i = n • x i := rfl
@[simp] theorem smul_apply [∀ i, Module R (A i)] (r : R) (i) :
    (r • x) i = r • x i := rfl

@[simp] theorem d_apply (i) : (pi A).d x i = (A i).d (x i) := rfl
@[simp] theorem part_apply (k i) : (pi A).part k x i = (A i).part k (x i) := rfl

theorem deg_iff : (pi A).Deg k x ↔ ∀ i, (A i).Deg k (x i) :=
  funext_iff

theorem cycle_iff : (pi A).Cycle x ↔ ∀ i, (A i).Cycle (x i) :=
  funext_iff

end

def eval (A : I → DG) (i : I) : (pi A).Hom (A i) where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_deg := ofDeg_zero.mpr (Graded.of_part fun _ _ => rfl)
  d_map _ := rfl

@[simp] theorem eval_apply (i) (x) : eval A i x = x i := rfl

theorem eval_linear [∀ i, Module R (A i)] (i) :
    (eval A i).Linear R := fun _ _ => rfl

@[simp] theorem tw_apply (n) (x : pi A) (i) : tw n x i = tw n (x i) :=
  map_tw (eval A i) _ _

theorem sum_apply {J : Type*} (s : Finset J) (u : J → pi A) (i) :
    (∑ j ∈ s, u j) i = ∑ j ∈ s, u j i :=
  map_sum (eval A i) _ _

@[simp] theorem par_apply (n) (x : pi A) (i) :
    (pi A).par n x i = (A i).par n (x i) :=
  ((eval A i).graded.par n x).symm

@[simp] theorem odd_apply (x : pi A) (i) :
    (pi A).odd x i = (A i).odd (x i) :=
  par_apply 1 x i

def lift (f : ∀ i, X.Hom (A i) k) : X.Hom (pi A) k where
  toFun x i := f i x
  map_zero' := ext fun i => map_zero (f i)
  map_add' _ _ := ext fun i => map_add (f i) _ _
  map_deg _ _ hx := (deg_iff _).mpr fun i => (f i).deg hx
  d_map x := by ext i; simp

@[simp] theorem lift_apply (f : ∀ i, X.Hom (A i) k) (x i) : lift f x i = f i x := rfl

theorem lift_semilinear [Module R X] [∀ i, Module S (A i)]
    {σ : R →+* S} {f : ∀ i, X.Hom (A i) k} (h : ∀ i, (f i).Semilinear σ) :
    (lift f).Semilinear σ :=
  fun r x => ext fun i => h i r x

def map (f : ∀ i, (A i).Hom (B i) k) : (pi A).Hom (pi B) k :=
  lift fun i => (f i).composeRight (eval _ i)

@[simp] theorem map_apply (f : ∀ i, (A i).Hom (B i) k) (x i) :
    map f x i = f i (x i) := rfl

theorem map_semilinear [∀ i, Module R (A i)]
    [∀ i, Module S (B i)]
    {σ : R →+* S} {f : ∀ i, (A i).Hom (B i) k} (h : ∀ i, (f i).Semilinear σ) :
    (map f).Semilinear σ :=
  fun r x => ext fun i => h i r (x i)

theorem map_injective {f : ∀ i, (A i).Hom (B i) k} (h : ∀ i, Function.Injective (f i)) :
    Function.Injective (map f) :=
  fun _ _ e => ext fun i => h i (congrArg (eval B i) e)

theorem map_surjective {f : ∀ i, (A i).Hom (B i) k} (h : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (map f) := by
  refine (map f).surjective_of_deg ?_
  intro n y hy
  choose x dx e using fun i => (f i).lift_deg ((deg_iff _).mp hy i) (h i _)
  exact ⟨x,ext e⟩

def liftPair (p : ∀ i, Pair X Y (A i)) : Pair X Y (pi A) :=
  .mk'
    (fun x y i => p i x y)
    (by intros; ext; simp)
    (by intros; ext; simp)
    (fun _ _ _ _ hx hy => (deg_iff _).mpr fun i => (p i).deg hx hy)
    (by intros; ext; simp)

@[simp] theorem liftPair_apply (p : ∀ i, Pair X Y (A i)) (x y i) :
    liftPair p x y i = p i x y := rfl

open Classical in
def single (A : I → DG) (i : I) : (A i).Hom (pi A) :=
  lift fun j => if e : i = j then e ▸ (A i).id else 0

@[simp] theorem single_same (i) (x) : single A i x i = x := by simp [single]

theorem single_ne {i j} (h : j ≠ i) (x) : single A i x j = 0 := by simp [single,h.symm]

theorem single_apply [DecidableEq I] (i x j) :
    single A i x j = Pi.single (M:=fun i => (A i).carrier) i x j := by
  by_cases h : j = i
  · subst j; simp
  · rw [single_ne h, Pi.single_eq_of_ne h]

theorem single_linear [∀ i, Module R (A i)] (i) :
    (single A i).Linear R := by
  intro r x
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [single_ne h]

theorem single_injective (i) : Function.Injective (single A i) :=
  (show Function.LeftInverse (eval A i) (single A i) from single_same i).injective

theorem eval_surjective (i) : Function.Surjective (eval A i) :=
  fun x => ⟨single A i x,single_same ..⟩

theorem vanishes (h : ∀ i, (A i).Vanishes k) : (pi A).Vanishes k :=
  fun _ hx => ext fun i => h i ((deg_iff _).mp hx i)

theorem ge (h : ∀ i, (A i).GE k) : (pi A).GE k :=
  fun _ hk => vanishes (fun i => h i hk)

theorem le (h : ∀ i, (A i).LE k) : (pi A).LE k :=
  fun _ hk => vanishes (fun i => h i hk)

theorem single_deg (h : ∀ i, (A i).Single k) : (pi A).Single k :=
  fun _ => (deg_iff _).mpr fun i => h i _

end pi

namespace pi

theorem sum_single [Fintype I] (x : pi A) :
    ∑ i, single A i (x i) = x := by
  ext i
  rw [sum_apply, Finset.sum_eq_single i]
  · exact single_same ..
  · exact fun j _ h => single_ne h.symm _
  · simp

variable [Finite I]

@[elab_as_elim]
theorem induction {motive : pi A → Prop} (x : pi A)
    (zero : motive 0)
    (single : ∀ i x, motive (single A i x))
    (add : ∀ x y, motive x → motive y → motive (x+y)) :
    motive x := by
  let := Fintype.ofFinite I
  rw [← sum_single x]
  exact Finset.sum_induction _ motive add zero fun i _ => single i _

def desc (f : ∀ i, (A i).Hom X k) : (pi A).Hom X k :=
  letI := Fintype.ofFinite I
  ∑ i, (f i).composeRight (eval A i)

@[simp] theorem desc_single (f : ∀ i, (A i).Hom X k) (i x) :
    desc f (single A i x) = f i x := by
  let := Fintype.ofFinite I
  unfold desc
  rw [Hom.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [single_ne h]
  · simp

theorem desc_semilinear [∀ i, Module R (A i)] [Module S X]
    {σ : R →+* S} {f : ∀ i, (A i).Hom X k} (h : ∀ i, (f i).Semilinear σ) :
    (desc f).Semilinear σ := by
  unfold desc
  apply Hom.Semilinear.sum
  exact fun i _ r x => h i r (x i)

end pi

theorem pi.desc_apply [Fintype I] (f : ∀ i, (A i).Hom X k) (x) :
    pi.desc f x = ∑ i, f i (x i) := by
  conv_lhs => rw [← pi.sum_single x]
  simp [map_sum]

def prodAll.toPi (A : I → DG) [Finite I] : (prodAll A).Hom (pi A) :=
  pi.lift (prodAll.eval A)

@[simp] theorem prodAll.toPi_apply [Finite I] (x i) : prodAll.toPi A x i = x i := rfl

theorem prodAll.toPi_bijective [Finite I] : Function.Bijective (prodAll.toPi A) :=
  ⟨Subtype.val_injective,fun x => ⟨prodAll.mk x (joint_finite x),rfl⟩⟩

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
