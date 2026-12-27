module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.BundleBasic

/-! # Additive structure and exactness -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology Function
namespace BSD.P6.PathMark

namespace VB
open CategoryTheory Limits
variable {X Y Z : QP ℚ} {E F G : VB X}


instance : Zero (E ⟶ F) := ⟨⟨fun _ => 0, fun _ => F.fabric.zero _⟩⟩
instance : Add (E ⟶ F) := ⟨fun f g => ⟨fun x => f.atPt x + g.atPt x,
  fun h => F.fabric.add (f.valid h) (g.valid h)⟩⟩
instance : Neg (E ⟶ F) := ⟨fun f => ⟨fun x => -f.atPt x,
  fun h => F.fabric.neg (f.valid h)⟩⟩
theorem algAt_rat (r : ℚ) (x : X.space.All) : AlgAt (fun _ => (r : ℂ)) x :=
  (AlgAt.scalar x r).congr (.of_forall fun _ => by simp)

instance : SMul ℚ (E ⟶ F) := ⟨fun r f => ⟨fun x => (r:ℂ) • f.atPt x,
  fun h => F.fabric.smul (algAt_rat r _) (f.valid h)⟩⟩

@[simp] theorem zero_atPt (x) : (0 : E ⟶ F).atPt x = 0 := rfl
@[simp] theorem add_atPt (f g : E ⟶ F) (x) : (f+g).atPt x = f.atPt x + g.atPt x := rfl
@[simp] theorem neg_atPt (f : E ⟶ F) (x) : (-f).atPt x = -f.atPt x := rfl
@[simp] theorem smul_atPt (r : ℚ) (f : E ⟶ F) (x) :
    (r • f).atPt x = (r:ℂ) • f.atPt x := rfl

instance : Preadditive (VB X) where
  homGroup _ _ := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc _ _ _ := hom_ext fun _ _ => add_assoc ..
    add_zero _ := hom_ext fun _ _ => add_zero ..
    zero_add _ := hom_ext fun _ _ => zero_add ..
    add_comm _ _ := hom_ext fun _ _ => add_comm ..
    neg_add_cancel _ := hom_ext fun _ _ => neg_add_cancel ..
  }
  add_comp _ _ _ _ _ h := hom_ext fun x _ => map_add (h.atPt x) _ _
  comp_add _ _ _ _ _ _ := rfl

instance : CategoryTheory.Linear ℚ (VB X) where
  homModule _ _ := {
    smul_add _ _ _ := hom_ext fun _ _ => smul_add ..
    smul_zero _ := hom_ext fun _ _ => smul_zero ..
    mul_smul r s f := hom_ext fun _ _ => by simp [mul_smul]
    one_smul _ := hom_ext fun _ _ => by simp
    add_smul _ _ _ := hom_ext fun _ _ => by simp [add_smul]
    zero_smul _ := hom_ext fun _ _ => by simp
  }
  smul_comp _ _ _ _ _ g := hom_ext fun x _ => map_smul (g.atPt x) _ _
  comp_smul _ _ _ _ _ _ := rfl

def evalMap (E F : VB X) (x : X.space.All) : (E ⟶ F) →+ (E.fiber x →ₗ[ℂ] F.fiber x) where
  toFun f := f.atPt x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem sub_atPt (f g : E ⟶ F) (x) : (f-g).atPt x = f.atPt x - g.atPt x :=
  map_sub (evalMap E F x) ..

@[simp] theorem sum_atPt {ι : Type*} (s : Finset ι) (f : ι → (E ⟶ F)) (x) :
    (∑ i ∈ s, f i).atPt x = ∑ i ∈ s, (f i).atPt x :=
  map_sum (evalMap E F x) ..

instance (x : X.space.All) : (eval x).Additive := ⟨rfl⟩

instance (u : Y ⟶ X) : (pulling u).Additive := ⟨rfl⟩

theorem isZero_iff : IsZero E ↔ E.Rank 0 := by
  rw [IsZero.iff_id_eq_zero]
  constructor
  · intro h x
    rw [rank, Module.finrank_zero_iff]
    refine (subsingleton_iff_forall_eq (0 : E.fiber x)).mpr fun v => ?_
    exact congrArg (fun p => Hom.atPt p x v) h
  · intro h
    refine hom_ext fun x v => ?_
    have := Module.finrank_zero_iff.mp (h x)
    apply Subsingleton.elim

variable {i : E ⟶ F} {p : F ⟶ G}

theorem Short.zero (h : Short i p) : i ≫ p = 0 :=
  hom_ext fun x v => (h.exact x _).mpr ⟨v,rfl⟩

theorem short_split (hi : i ≫ p = 0)
    (f : F ⟶ E) (g : G ⟶ F)
    (h₁ : i ≫ f = 𝟙 _) (h₂ : g ≫ p = 𝟙 _)
    (h : (f ≫ i) + (p ≫ g) = 𝟙 _) : Short i p where
  inj x := (show LeftInverse (f.atPt x) (i.atPt x) from
    fun v => congrArg (fun u => Hom.atPt u x v) h₁).injective
  surj x w := ⟨g.atPt x w, congrArg (fun u => Hom.atPt u x w) h₂⟩
  exact x v := by
    constructor
    · intro hv
      refine ⟨f.atPt x v, ?_⟩
      simpa [hv] using congrArg (fun u => Hom.atPt u x v) h
    · rintro ⟨w,rfl⟩
      exact congrArg (fun u => Hom.atPt u x w) hi

theorem short_zero_left (h : IsZero E) [IsIso p] : Short i p :=
  short_split (h.eq_of_src _ _) 0 (inv p) (h.eq_of_src _ _) (by simp) (by simp)

theorem short_zero_right (h : IsZero G) [IsIso i] : Short i p :=
  short_split (h.eq_of_tgt _ _) (inv i) 0 (by simp) (h.eq_of_tgt _ _) (by simp)

theorem Short.rank (h : Short i p) (x) : F.rank x = E.rank x + G.rank x := by
  unfold VB.rank
  rw [← (p.atPt x).finrank_range_add_finrank_ker, add_comm,
    LinearMap.range_eq_top.mpr (h.surj x), finrank_top, (h.exact x).linearMap_ker_eq,
    ← (LinearEquiv.ofInjective (i.atPt x) (h.inj x)).finrank_eq]

theorem Short.transport (h : Short i p) {E' F' G' : VB X} {i' : E' ⟶ F'} {p' : F' ⟶ G'}
    (e : E ⟶ E') (f : F ⟶ F') (g : G ⟶ G') [IsIso e] [IsIso f] [IsIso g]
    (hi : i ≫ f = e ≫ i') (hp : p ≫ g = f ≫ p') : Short i' p' := by
  have li (x v) : i'.atPt x (e.atPt x v) = f.atPt x (i.atPt x v) :=
    congrArg (fun u => Hom.atPt u x v) hi.symm
  have lp (x v) : p'.atPt x (f.atPt x v) = g.atPt x (p.atPt x v) :=
    congrArg (fun u => Hom.atPt u x v) hp.symm
  constructor
  · intro x a b
    obtain ⟨a,rfl⟩ := VB.surj e x a
    obtain ⟨b,rfl⟩ := VB.surj e x b
    rw [li, li]
    exact fun eq => congrArg _ (h.inj x (VB.inj f x eq))
  · intro x v
    obtain ⟨v,rfl⟩ := VB.surj g x v
    obtain ⟨w,rfl⟩ := h.surj x v
    exact ⟨_, lp x w⟩
  · intro x v
    obtain ⟨v,rfl⟩ := VB.surj f x v
    rw [lp, ← map_zero (g.atPt x), (VB.inj g x).eq_iff, h.exact x v]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨_, li x w⟩
    · rintro ⟨w,hw⟩
      obtain ⟨w,rfl⟩ := VB.surj e x w
      rw [li] at hw
      exact ⟨w, VB.inj f x hw⟩

/-! ### Trivial bundle -/

@[instance_reducible] def one (X : QP ℚ) : VB X where
  fiber _ := ℂ
  rule {Y} _ := Rule.of (Fabric.plain Y)
  ribbon_rule _ := Fabric.ribbon_plain
  change_rule _ v := fun h => AlgAt.comp v.hom h

theorem pull_one (u : Y ⟶ X) : (one X).pull u = one Y := rfl

theorem valid_one {s : (one X).Raw} {x} : (one X).Valid s x ↔ AlgAt s x := Iff.rfl

@[simp] theorem rank_one (x : X.space.All) : (one X).rank x = 1 :=
  Module.finrank_self _

theorem one_rank (X) : (one X).Rank 1 := rank_one

/-- Sections are simply arrows from one. -/
abbrev Sect (E : VB X) := one X ⟶ E

def Hom.value (s : one X ⟶ E) (x : X.space.All) : E.fiber x :=
  s.atPt x (1:ℂ)

theorem Hom.valid_value (s : one X ⟶ E) (x) : E.Valid s.value x :=
  s.valid' AlgAt.one

theorem atPt_eq (s : one X ⟶ E) (x) (z : ℂ) : s.atPt x z = z • s.value x := by
  exact (congrArg (s.atPt x) (mul_one z).symm).trans ((s.atPt x).map_smul z (1:ℂ))

@[simp] theorem comp_value (s : one X ⟶ E) (f : E ⟶ F) (x) :
    (s ≫ f).value x = f.atPt x (s.value x) := rfl

theorem pull_value (s : one X ⟶ E) (u : Y ⟶ X) (y) :
    (s.pull u).value y = s.value (u.hom.allApp y) := rfl

theorem sect_ext {s t : E.Sect} (h : ∀ x, s.value x = t.value x) : s = t :=
  hom_ext fun x z => (atPt_eq s x z).trans <|
    (congrArg ((show ℂ from z) • ·) (h x)).trans (atPt_eq t x z).symm

def sectionOf (s : E.Raw) (h : ∀ x, E.Valid s x) : E.Sect :=
  ⟨fun x => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (s x),
    fun hy => E.fabric.smul hy (h _)⟩

@[simp] theorem value_sectionOf (s : E.Raw) (h) (x) :
    (sectionOf s h).value x = s x :=
  one_smul ℂ _

/-- Standard trivial bundle on a finite index type. -/
@[instance_reducible]
def free (X : QP ℚ) (I : Type) [Finite I] : VB X where
  fiber _ := I → ℂ
  rule {Y} _ := {
    Valid v x := ∀ i, AlgAt (fun y => v y i) x
    event h := eventually_all.mpr fun i => (h i).eventually
    cong h e i := (h i).congr (e.mono fun _ h => congrFun h.symm i)
    zero _ _ := AlgAt.zero
    add hv hw i := (hv i).add (hw i)
    smul hr hv i := hr.mul (hv i)
  }
  change_rule _ v := fun h i => (h i).comp v.hom
  ribbon_rule _ _ := by
    classical
    cases nonempty_fintype I
    refine ⟨I, inferInstance, fun i _ => Pi.single i 1, .of_forall fun y => ?_⟩
    refine Fabric.ribbonBasis ⟨?_,?_⟩ (Pi.basisFun ℂ I) (fun i => Pi.basisFun_apply ..)
    · intro i j
      by_cases hj : j = i
      · exact AlgAt.one.congr (.of_forall fun _ => by simp [hj])
      · exact AlgAt.zero.congr (.of_forall fun _ => by simp [hj])
    · intro v h
      refine ⟨_,h,.of_forall fun z => ?_⟩
      let w : I → ℂ := v z
      change ∑ i, w i • Pi.single i 1 = w
      ext j
      simp [Finset.sum_apply, Pi.single_apply]

variable {I : Type} [Finite I]

theorem valid_free {s : (free X I).Raw} {x} :
    (free X I).Valid s x ↔ ∀ i, AlgAt (fun y => s y i) x := Iff.rfl

theorem pull_free (u : Y ⟶ X) : (free X I).pull u = free Y I := rfl

@[simp] theorem rank_free (x : X.space.All) : (free X I).rank x = Nat.card I := by
  cases nonempty_fintype I
  change Module.finrank ℂ (I → ℂ) = _
  simp [Nat.card_eq_fintype_card]

theorem free_rank (X : QP ℚ) (I : Type) [Finite I] : (free X I).Rank (Nat.card I) :=
  rank_free

theorem free_fin_rank (X : QP ℚ) (n : ℕ) : (free X (Fin n)).Rank n := by
  simpa using free_rank X (Fin n)

def pick (X : QP ℚ) (i : I) : free X I ⟶ one X :=
  ⟨fun _ => LinearMap.proj i, fun h => h i⟩

open scoped Classical in
def gen (X : QP ℚ) (i : I) : one X ⟶ free X I :=
  ⟨fun _ => LinearMap.single ℂ (fun _ => ℂ) i, fun h j => by
    by_cases hj : j = i
    · subst j
      exact AlgAt.congr h (.of_forall fun _ => Pi.single_eq_same (M := fun _ => ℂ) i _)
    · exact AlgAt.zero.congr (.of_forall fun _ => Pi.single_eq_of_ne hj _)⟩

open scoped Classical in
theorem value_gen (i : I) (x : X.space.All) :
    (gen X i).value x = (Pi.single i (1:ℂ) : I → ℂ) := rfl

def read (w : I → (E ⟶ one X)) : E ⟶ free X I :=
  ⟨fun _ => LinearMap.pi fun i => (w i).atPt _, fun h i => (w i).valid' h⟩

@[simp] theorem read_pick (w : I → (E ⟶ one X)) (i) :
    read w ≫ pick X i = w i := rfl

theorem pick_ext {f g : E ⟶ free X I} (h : ∀ i, f ≫ pick X i = g ≫ pick X i) : f = g :=
  hom_ext fun x v => funext fun i => congrArg (fun u => Hom.atPt u x v) (h i)

/-- Like ordinary sum, but strict under pullback. -/
def fiberSum {ι : Type*} (s : Finset ι) (f : ι → (E ⟶ F)) : E ⟶ F where
  atPt x := ∑ i ∈ s, (f i).atPt x
  valid' := fun h =>
    F.fabric.cong ((∑ i ∈ s, f i).valid' h) (.of_forall fun _ => by rw [sum_atPt])

theorem fiberSum_eq {ι : Type*} (s : Finset ι) (f : ι → (E ⟶ F)) :
    fiberSum s f = ∑ i ∈ s, f i :=
  hom_ext fun x _ => by rw [sum_atPt]; rfl

def write (w : I → E.Sect) : free X I ⟶ E :=
  letI := Fintype.ofFinite I
  fiberSum Finset.univ fun i => pick X i ≫ w i

theorem write_pull (w : I → E.Sect) (u : Y ⟶ X) :
    (write w).pull u = write (E := E.pull u) (fun i => (w i).pull u) := rfl

theorem write_atPt [Fintype I] (w : I → E.Sect) (x) (v : I → ℂ) :
    (write w).atPt x v = ∑ i, v i • (w i).value x := by
  unfold write
  rw [show Fintype.ofFinite I = ‹Fintype I› from Subsingleton.elim ..]
  rw [fiberSum_eq, sum_atPt, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => atPt_eq (w i) x (v i)

@[simp] theorem gen_write (w : I → E.Sect) (i) :
    gen X i ≫ write w = w i := by
  classical
  cases nonempty_fintype I
  apply sect_ext
  intro x
  rw [comp_value, value_gen, write_atPt]
  simp [Pi.single_apply]

theorem gen_ext {f g : free X I ⟶ E} (h : ∀ i, gen X i ≫ f = gen X i ≫ g) : f = g := by
  classical
  cases nonempty_fintype I
  apply hom_ext
  intro x v
  have e : (show I → ℂ from v) = ∑ i, v i • (gen X i).value x := by
    simp_rw [value_gen]
    ext j
    let z : I → ℂ := v
    change z j = (∑ i, z i • (Pi.single i (1:ℂ) : I → ℂ)) j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [show v = _ from e, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, ← comp_value, h, comp_value]

abbrev nil (X : QP ℚ) := free X (Fin 0)
theorem isZero_nil (X) : IsZero (nil X) := isZero_iff.mpr (free_fin_rank _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
