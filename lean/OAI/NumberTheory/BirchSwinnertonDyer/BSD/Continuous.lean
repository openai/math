module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TiltExtra
public import OAI.NumberTheory.BirchSwinnertonDyer.SimpleFunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adjust
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Period

/-!
# Phase scalars simple at every finite precision
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3

open _root_.MeasureTheory MeasureTheory Common.Hodge
open scoped nonZeroDivisors

variable {p : Nat.Primes} {m n : ℕ}

private def Near (f : Phase p → WInt p n) : Prop :=
  ∀ k : ℕ, ∃ b : SimpleFunc (Phase p) (WInt p n), ∀ q, WInt.z p n ^ k ∣ f q - b q

private theorem near_simple (b : SimpleFunc (Phase p) (WInt p n)) : Near b :=
  fun _ => ⟨b, by simp⟩

private def nearRing (p : Nat.Primes) (n : ℕ) : Subring (Phase p → WInt p n) where
  carrier := {f | Near f}
  zero_mem' := near_simple 0
  one_mem' := near_simple 1
  add_mem' {f g} hf hg k := by
    obtain ⟨b,hb⟩ := hf k
    obtain ⟨c,hc⟩ := hg k
    refine ⟨b+c, fun q => ?_⟩
    rw [Pi.add_apply, SimpleFunc.add_apply, add_sub_add_comm]
    exact dvd_add (hb q) (hc q)
  neg_mem' {f} hf k := by
    obtain ⟨b,hb⟩ := hf k
    exact ⟨-b, fun q => by simpa [sub_eq_add_neg, add_comm] using dvd_neg.mpr (hb q)⟩
  mul_mem' {f g} hf hg k := by
    obtain ⟨b,hb⟩ := hf k
    obtain ⟨c,hc⟩ := hg k
    refine ⟨b*c, fun q => ?_⟩
    rw [Pi.mul_apply, SimpleFunc.mul_apply]
    exact dvd_mul_sub_mul (hb q) (hc q)

@[no_expose] def CA (p : Nat.Primes) (n : ℕ) : Type :=
  nearRing p n


namespace CA

@[no_expose] instance : CommRing (CA p n) := inferInstanceAs (CommRing (nearRing p n))
@[no_expose] def eval (q : Phase p) : CA p n →+* WInt p n :=
  (Pi.evalRingHom _ q).comp (nearRing p n).subtype

theorem eval_injective {f g : CA p n} (h : ∀ q, eval q f = eval q g) : f = g :=
  Subtype.ext (funext h)

instance : FunLike (CA p n) (Phase p) (WInt p n) where
  coe f q := eval q f
  coe_injective := fun _ _ h => eval_injective (congrFun h)
@[ext] theorem ext {f g : CA p n} (h : ∀ q, f q = g q) : f = g := DFunLike.ext _ _ h

@[simp] theorem eval_apply (q : Phase p) (f : CA p n) : eval q f = f q := rfl
@[simp] theorem zero_apply (q : Phase p) : (0 : CA p n) q = 0 := map_zero (eval q)
@[simp] theorem one_apply (q : Phase p) : (1 : CA p n) q = 1 := map_one (eval q)
@[simp] theorem add_apply (f g : CA p n) (q) : (f+g) q = f q + g q := map_add (eval q) f g
@[simp] theorem mul_apply (f g : CA p n) (q) : (f*g) q = f q * g q := map_mul (eval q) f g
@[simp] theorem sub_apply (f g : CA p n) (q) : (f-g) q = f q - g q := map_sub (eval q) f g
@[simp] theorem neg_apply (f : CA p n) (q) : (-f) q = - f q := map_neg (eval q) f
@[simp] theorem pow_apply (f : CA p n) (k : ℕ) (q) : (f^k) q = f q ^ k := map_pow (eval q) f k

theorem near (f : CA p n) (k : ℕ) :
    ∃ b : SimpleFunc (Phase p) (WInt p n), ∀ q, WInt.z p n ^ k ∣ f q - b q :=
  f.2 k

@[no_expose]
def mk (f : Phase p → WInt p n)
    (h : ∀ k : ℕ, ∃ b : SimpleFunc (Phase p) (WInt p n), ∀ q, WInt.z p n ^ k ∣ f q - b q) :
    CA p n := ⟨f, h⟩

@[simp] theorem mk_apply (f : Phase p → WInt p n) (h) (q) : mk f h q = f q := by rfl

def simple : SimpleFunc (Phase p) (WInt p n) →+* CA p n where
  toFun b := mk b (fun _ => ⟨b, by simp⟩)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp
  map_add' := by intros; ext; simp

@[simp] theorem simple_apply (b : SimpleFunc (Phase p) (WInt p n)) (q) :
    simple b q = b q := mk_apply ..

def const : WInt p n →+* CA p n := simple.comp (SimpleFunc.constRingHom _)

@[simp] theorem const_apply (x : WInt p n) (q) : const x q = x := simple_apply (SimpleFunc.const _ x) _

def z (p : Nat.Primes) (n : ℕ) := const (WInt.z p n)

@[simp] theorem z_apply (q : Phase p) : z p n q = WInt.z p n := const_apply ..

theorem z_mem_nonZeroDivisors : z p n ∈ (CA p n)⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro f h
  ext q
  simpa using mem_nonZeroDivisors_iff_left.mp WInt.z_mem_nonZeroDivisors (f q)
    (by simpa using DFunLike.congr_fun h q)

/-- Division when the divisor has uniformly bounded denominator. -/
theorem dvd_iff {f : CA p n} (k : ℕ) (hf : ∀ q, f q ∣ WInt.z p n ^ k)
    (g : CA p n) : f ∣ g ↔ ∀ q, f q ∣ g q := by
  refine ⟨fun h q => map_dvd (eval q) h, fun h => ?_⟩
  choose a ha using h
  suffices Near a from ⟨mk a this, by ext q; rw [mul_apply, mk_apply]; exact ha q⟩
  intro l
  obtain ⟨b,hb⟩ := f.near (k+l)
  obtain ⟨c,hc⟩ := g.near (k+l)
  obtain ⟨d,hd⟩ := SimpleFunc.pointwise_choice₂
    (fun x y z => WInt.z p n ^ (k+l) ∣ y - x * z) b c (fun q => ⟨a q, by
      rw [show c q - b q * a q = (f q - b q) * a q - (g q - c q) by rw [ha]; ring]
      exact dvd_sub (dvd_mul_of_dvd_left (hb q) _) (hc q)⟩)
  refine ⟨d, fun q => ?_⟩

  have reg := (isRegular_iff_mem_nonZeroDivisors.mpr
    (pow_mem (WInt.z_mem_nonZeroDivisors (p := p) (n := n)) k)).left
  apply reg.dvd_cancel_left.mp
  rw [← pow_add]
  apply dvd_trans (b := f q * (a q - d q)) _ (mul_dvd_mul (hf q) dvd_rfl)
  rw [mul_sub, ← ha, show _ - f q * d q =
      (g q - c q) + (c q - b q * d q) - (f q - b q) * d q by ring]
  exact dvd_sub (dvd_add (hc q) (hd q)) (dvd_mul_of_dvd_left (hb q) _)

theorem z_pow_dvd_iff (k : ℕ) (g : CA p n) :
    z p n ^ k ∣ g ↔ ∀ q, WInt.z p n ^ k ∣ g q := by
  rw [dvd_iff k (by simp)]
  simp

theorem isUnit_iff (g : CA p n) : IsUnit g ↔ ∀ q, IsUnit (g q) := by
  refine ⟨fun h q => h.map (eval q), fun h => ?_⟩
  rw [isUnit_iff_dvd_one, dvd_iff 0 (fun q => (h q).dvd)]
  exact fun q => (h q).dvd

theorem exists_near (f : CA p n) (k : ℕ) :
    ∃ b : SimpleFunc (Phase p) (WInt p n), z p n ^ k ∣ f - simple b := by
  simpa [z_pow_dvd_iff] using f.near k

/-- Embedding of place-motion coordinates into phase coordinates. -/
def atPlace : WInt p n →+* CA p n where
  toFun x := mk (fun q => q.adjust⁻¹ • x) fun k =>
    WInt.exists_simple_smul Phase.measurable_adjust.inv k (SimpleFunc.const _ x)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp [smul_mul']
  map_add' := by intros; ext; simp [smul_add]

@[simp] theorem atPlace_apply (x : WInt p n) (q) :
    atPlace x q = q.adjust⁻¹ • x := mk_apply ..

theorem associated_atPlace_z : Associated (atPlace (WInt.z p n)) (z p n) := by
  have hz : z p n ∣ atPlace (WInt.z p n) := by
    rw [dvd_iff 1 (by simp)]
    simpa using (fun q : Phase p => WInt.z_dvd_smul_z (n := n) q.adjust⁻¹)
  have hd (q : Phase p) : atPlace (WInt.z p n) q ∣ WInt.z p n := by
    rw [atPlace_apply, ← map_dvd_iff (MulSemiringAction.toRingEquiv _ (WInt p n) q.adjust)]
    change q.adjust • q.adjust⁻¹ • WInt.z p n ∣ q.adjust • WInt.z p n
    rw [smul_inv_smul]
    exact WInt.z_dvd_smul_z _
  have ha : atPlace (WInt.z p n) ∣ z p n := by
    rw [dvd_iff 1 (by simpa using hd)]
    simpa using hd
  apply Associated.symm
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hz
  have he : b*a = 1 := (isRegular_iff_mem_nonZeroDivisors.mpr z_mem_nonZeroDivisors).left
    (show z p n * (b*a) = z p n * 1 by rw [← mul_assoc, ← hb, ← ha, mul_one])
  exact ⟨⟨b,a,he,(mul_comm _ _).trans he⟩, hb.symm⟩

def reduce (h : m ≤ n) : CA p n →+* CA p m where
  toFun f := mk (fun q => WInt.reduce h (f q)) (fun k => by
    obtain ⟨b,hb⟩ := f.near k
    refine ⟨b.map (WInt.reduce h), fun q => ?_⟩
    simpa using map_dvd (WInt.reduce h) (hb q))
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp
  map_add' := by intros; ext; simp

@[simp] theorem reduce_apply (h : m ≤ n) (f : CA p n) (q) :
    reduce h f q = WInt.reduce h (f q) := mk_apply ..

@[simp] theorem reduce_z (h : m ≤ n) :
    reduce h (z p n) = z p m := by ext; simp

end CA


@[no_expose] def CL (p : Nat.Primes) (n : ℕ) := Localization.Away (CA.z p n)

namespace CL

@[no_expose] instance : CommRing (CL p n) :=
  inferInstanceAs (CommRing (Localization.Away (CA.z p n)))

@[no_expose] instance : Algebra (CA p n) (CL p n) :=
  inferInstanceAs (Algebra (CA p n) (Localization.Away (CA.z p n)))

instance : IsLocalization.Away (CA.z p n) (CL p n) :=
  inferInstanceAs (IsLocalization.Away (CA.z p n) (Localization.Away (CA.z p n)))

abbrev ι : CA p n →+* CL p n := algebraMap _ _
def z (p : Nat.Primes) (n : ℕ) := ι (CA.z p n)

theorem z_unit : IsUnit (z p n) := IsLocalization.Away.algebraMap_isUnit _

theorem surj (f : CL p n) : ∃ k : ℕ, ∃ g, f * z p n ^ k = ι g :=
  IsLocalization.Away.surj _ _

def eval (q : Phase p) : CL p n →+* WLoc p n :=
  IsLocalization.Away.lift (CA.z p n) (g := WLoc.ι.comp (CA.eval q)) (by
    simpa [WLoc.ι_z] using WLoc.z_isUnit)

theorem eval_ι (q : Phase p) (f : CA p n) : eval q (ι f) = WLoc.ι (f q) :=
  IsLocalization.Away.lift_eq _ _ _


instance : FunLike (CL p n) (Phase p) (WLoc p n) where
  coe f q := eval q f
  coe_injective := by
    intro f g h
    obtain ⟨k,b,hb⟩ := surj (f-g)
    apply sub_eq_zero.mp
    apply (z_unit.pow k).mul_left_eq_zero.mp
    rw [hb]
    suffices b = 0 by rw [this, map_zero]
    ext q
    apply WLoc.ι_injective
    rw [← eval_ι, ← hb, map_mul, map_sub, show eval q f = eval q g from congrFun h q]
    simp

@[ext] theorem ext {f g : CL p n} (h : ∀ q, f q = g q) : f = g := DFunLike.ext _ _ h

@[simp] theorem eval_apply (q : Phase p) (f : CL p n) : eval q f = f q := rfl
@[simp] theorem zero_apply (q : Phase p) : (0 : CL p n) q = 0 := map_zero (eval q)
@[simp] theorem one_apply (q : Phase p) : (1 : CL p n) q = 1 := map_one (eval q)
@[simp] theorem add_apply (f g : CL p n) (q) : (f+g) q = f q + g q := map_add (eval q) f g
@[simp] theorem mul_apply (f g : CL p n) (q) : (f*g) q = f q * g q := map_mul (eval q) f g
@[simp] theorem sub_apply (f g : CL p n) (q) : (f-g) q = f q - g q := map_sub (eval q) f g
@[simp] theorem neg_apply (f : CL p n) (q) : (-f) q = - f q := map_neg (eval q) f
@[simp] theorem pow_apply (f : CL p n) (k : ℕ) (q) : (f^k) q = f q ^ k := map_pow (eval q) f k

@[simp] theorem ι_apply (f : CA p n) (q) : ι f q = WLoc.ι (f q) := eval_ι q _

@[simp] theorem z_apply (q : Phase p) : z p n q = WLoc.z p n := by simp [z,WLoc.ι_z]

theorem mem_range_ι (f : CL p n) : f ∈ Set.range ι ↔ ∀ q, f q ∈ Set.range WLoc.ι := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨g,rfl⟩ q
    exact ⟨_, (ι_apply g q).symm⟩
  obtain ⟨k,g,hg⟩ := surj f
  have hd : CA.z p n ^ k ∣ g := by
    rw [CA.z_pow_dvd_iff]
    intro q
    obtain ⟨a,ha⟩ := h q
    refine ⟨a, WLoc.ι_injective ?_⟩
    simpa [ha,WLoc.ι_z,mul_comm] using (DFunLike.congr_fun hg q).symm
  obtain ⟨b,rfl⟩ := hd
  exact ⟨b,(z_unit.pow k).mul_right_cancel (by rw [hg,map_mul,map_pow,mul_comm];rfl)⟩

theorem ι_injective : Function.Injective (ι (p := p) (n := n)) :=
  IsLocalization.injective _ (Submonoid.powers_le.mpr CA.z_mem_nonZeroDivisors)

def simple : SimpleFunc (Phase p) (WLoc p n) →+* CL p n :=
  IsLocalization.Away.lift (SimpleFunc.const _ (WInt.z p n)) (g := ι.comp CA.simple)
    z_unit

@[simp] theorem simple_apply (b : SimpleFunc (Phase p) (WLoc p n)) (q) :
    simple b q = b q :=
  DFunLike.congr_fun (show (eval q).comp simple = SimpleFunc.evalRingHom q from
    IsLocalization.ringHom_ext (Submonoid.powers (SimpleFunc.const _ (WInt.z p n))) (by
      apply RingHom.ext
      intro x
      rw [RingHom.comp_apply, RingHom.comp_apply, simple, IsLocalization.Away.lift_eq]
      simp [WLoc.simple_algebraMap_apply])) b

def const : WLoc p n →+* CL p n := simple.comp (SimpleFunc.constRingHom _)

@[simp] theorem const_apply (x : WLoc p n) (q) : const x q = x :=
  simple_apply (SimpleFunc.const _ x) q

def atPlace : WLoc p n →+* CL p n :=
  IsLocalization.Away.lift (WInt.z p n) (g := ι.comp CA.atPlace)
    ((CA.associated_atPlace_z.map ι).isUnit_iff.mpr z_unit)

@[simp] theorem atPlace_apply (x : WLoc p n) (q) :
    atPlace x q = q.adjust⁻¹ • x :=
  DFunLike.congr_fun (show (eval q).comp atPlace = MulSemiringAction.toRingHom _ _ q.adjust⁻¹ from
    IsLocalization.ringHom_ext (Submonoid.powers (WInt.z p n)) (by
      apply RingHom.ext; intro y
      rw [RingHom.comp_apply, RingHom.comp_apply, atPlace, IsLocalization.Away.lift_eq]
      simp [WLoc.smul_ι])) x

def reduce (h : m ≤ n) : CL p n →+* CL p m :=
  IsLocalization.Away.lift (CA.z p n) (g := ι.comp (CA.reduce h))
    (by rw [RingHom.comp_apply, CA.reduce_z]; exact z_unit)

@[simp] theorem reduce_apply (h : m ≤ n) (f : CL p n) (q) :
    reduce h f q = WLoc.reduce h (f q) :=
  DFunLike.congr_fun (show (eval q).comp (reduce h) = (WLoc.reduce h).comp (eval q) from
    IsLocalization.ringHom_ext (Submonoid.powers (CA.z p n)) (by
      apply RingHom.ext; intro y
      rw [RingHom.comp_apply, RingHom.comp_apply, reduce, IsLocalization.Away.lift_eq]
      simp [WLoc.reduce_ι])) f

end CL

/-- Phase function period (allowing nonsimple values). -/
@[instance_reducible] def Patch.cPeriod (p : Nat.Primes) (n : ℕ) : Patch.Period where
  A := CA p n
  L := CL p n
  z := CA.z p n

end BSD.P3

namespace BSD.SharedCat.TowerEnd
open CategoryTheory Limits QSlot
variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
  [Preadditive C] [HasCokernels C]
variable {F : T ⥤ C} {ps qs : List (Cut T)} {d : Cut T} {a : TowerEnd F ps}

theorem Duration.slot_eq_zero (h : Duration a d) (l : Live F ps qs)
    (hk : Killed (QSlot F qs) d) : slot qs l a = 0 := by
  obtain ⟨k,hr⟩ := l.exists_level
  change slot qs l a = (0 : QSlot F qs ⟶ QSlot F qs)
  obtain ⟨f,-,e⟩ := h k
  apply (cancel_epi (QSlot.res F _ _ hr)).mp
  rw [res_slot _ _ _ (Live.level F ps k)]
  change atLevel k a ≫ _ = _
  rw [← e, comp_zero]
  apply NatTrans.ext; funext x
  let g : x - d.val ⟶ x := homOfLE (sub_le_self _ d.2)
  change f.app x x (by simpa using leOfHom g) ≫ _ = 0
  rw [← f.post (by simp [sub_eq_add_neg]) g, Category.assoc, NatTrans.naturality,
    show (QSlot F qs).map g = 0 from hk x, comp_zero, comp_zero]

end BSD.SharedCat.TowerEnd

namespace BSD.P3.PhaseActions

open CategoryTheory Limits SharedCat SharedCat.QSlot P2 _root_.MeasureTheory MeasureTheory Filter Common.Hodge

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} {S C : Type*} [Category* C] [Preadditive C] [HasCokernels C]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
variable {X : Twist I (RefinedPole p) S ⥤ C}
variable (A : PhaseActions p n X) (i : I)

theorem duration_z_pow (k : ℕ) :
    (A.act i (SimpleFunc.const _ (WInt.z p n)) ^ k).Duration (expPin p i k) := by
  have hz : (pFlat p).val ≠ 0 := fun h => by simpa [h] using v_pFlat p
  have hx : pFlat p ^ k ≠ 0 := pow_ne_zero k (fun h => hz (congrArg Subtype.val h))
  have h := A.duration i (SimpleFunc.const _ (pFlat p ^ k)) (Eventually.of_forall fun _ => hx)
  have he : Duration.exponentOf (pFlat p ^ k).val = k := by
    apply WithTop.coe_injective
    rw [show (pFlat p ^ k).val = (pFlat p).val ^ k from rfl,
      Duration.coe_exponentOf (pow_ne_zero k hz), AddValuation.map_pow, v_pFlat]
    simp
  rw [durationPin_valuationCut_const,
    show (⟨Duration.exponentOf (pFlat p ^ k).val, _⟩ : NNReal) = k from
      NNReal.eq (he.trans (NNReal.coe_natCast _).symm)] at h
  rw [← map_pow, show _ ^ k =
    (SimpleFunc.const _ (pFlat p ^ k)).map (WInt.teich p n) by ext; simp]
  exact h


theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CA.exists_extend {R : Type*} [Ring R]
    (f : SimpleFunc (Phase p) (WInt p n) →+* R)
    (hf : IsNilpotent (f (SimpleFunc.const _ (WInt.z p n)))) :
    ∃ g : CA p n →+* R, ∀ b, g (CA.simple b) = f b := by
  obtain ⟨k,hk⟩ := hf
  rw [← map_pow] at hk
  choose b hb using fun x : CA p n => x.exists_near k
  have eq (x) (a) (ha : CA.z p n ^ k ∣ x - CA.simple a) : f (b x) = f a := by
    have h := dvd_sub ha (hb x)
    rw [sub_sub_sub_cancel_left, ← map_sub, CA.z_pow_dvd_iff] at h
    have hd : SimpleFunc.const _ (WInt.z p n) ^ k ∣ b x - a := by
      rw [SimpleFunc.dvd_iff]
      simpa using h
    simpa [hk, sub_eq_zero] using map_dvd f hd
  refine ⟨{
    toFun x := f (b x)
    map_zero' := (eq _ 0 (by simp)).trans (_root_.map_zero f)
    map_one' := (eq _ 1 (by simp)).trans (map_one f)
    map_add' := fun x y => by rw [← map_add]; apply eq; rw [map_add, add_sub_add_comm]; exact dvd_add (hb x) (hb y)
    map_mul' := fun x y => by rw [← map_mul]; apply eq; rw [map_mul]; exact dvd_mul_sub_mul (hb x) (hb y)
  },fun a => eq _ _ (by simp)⟩

theorem exists_exp (qs) (l : Live X [expPin p i 1] qs) :
    ∃ k : ℕ, Killed (QSlot X qs) (expPin p i k) := by
  simpa [QSlot.Nil, ← map_nsmul] using l _ List.mem_cons_self

private theorem agree_of_near {qs} (l : Live X [expPin p i 1] qs)
    (g : CA p n →+* End (QSlot X qs))
    (hg : ∀ b, g (CA.simple b) = TowerEnd.slot qs l (A.act i b))
    (k : ℕ) (hk : Killed (QSlot X qs) (expPin p i k))
    (x : CA p n) (b) (hb : CA.z p n ^ k ∣ x - CA.simple b) :
    g x = TowerEnd.slot qs l (A.act i b) := by
  have hz : g (CA.z p n ^ k) = 0 := by
    rw [map_pow]
    change g (CA.simple (SimpleFunc.const _ (WInt.z p n))) ^ k = 0
    rw [hg, ← map_pow]
    exact (A.duration_z_pow i k).slot_eq_zero l hk
  have h := map_dvd g hb
  rw [hz, map_sub, zero_dvd_iff, sub_eq_zero, hg] at h
  exact h

theorem exists_actC :
    ∃ f : CA p n →+* TowerEnd X [expPin p i 1], ∀ b, f (CA.simple b) = A.act i b := by
  have ex (qs) (l : Live X [expPin p i 1] qs) :
      ∃ g : CA p n →+* End (QSlot X qs),
        ∀ b, g (CA.simple b) = TowerEnd.slot qs l (A.act i b) := by
    obtain ⟨k,hk⟩ := exists_exp i qs l
    apply CA.exists_extend ((TowerEnd.slot qs l).comp (A.act i))
    exact ⟨k, by rw [RingHom.comp_apply, ← map_pow]; exact (A.duration_z_pow i k).slot_eq_zero l hk⟩
  choose g hg using ex

  refine ⟨{
    toFun x := TowerEnd.mk (fun qs l => g qs l x) (by
      intro qs rs l l' h
      obtain ⟨k,hk⟩ := exists_exp i qs l
      obtain ⟨b,hb⟩ := x.exists_near k
      rw [agree_of_near A i l _ (hg qs l) k hk _ _ hb,
          agree_of_near A i l' _ (hg rs l') k (hk.res h) _ _ hb]
      exact (TowerEnd.res_slot _ _ _ l h).symm)
    map_zero' := TowerEnd.slot_ext (by simp)
    map_one' := TowerEnd.slot_ext (by simp)
    map_add' := fun _ _ => TowerEnd.slot_ext (by simp)
    map_mul' := fun _ _ => TowerEnd.slot_ext (by simp)
  }, fun b => TowerEnd.slot_ext fun qs l => hg qs l b⟩

/-- Scalar action extended to functions simple at every precision. -/
def actC : CA p n →+* TowerEnd X [expPin p i 1] := (A.exists_actC i).choose

@[simp] theorem actC_simple (b) : A.actC i (CA.simple b) = A.act i b :=
  (A.exists_actC i).choose_spec b

theorem actC_of_near {qs} (l : Live X [expPin p i 1] qs)
    (k : ℕ) (hk : Killed (QSlot X qs) (expPin p i k))
    {x : CA p n} {b} (hb : CA.z p n ^ k ∣ x - CA.simple b) :
    TowerEnd.slot qs l (A.actC i x) = TowerEnd.slot qs l (A.act i b) :=
  agree_of_near A i l ((TowerEnd.slot qs l).comp (A.actC i)) (by simp) k hk _ _ hb


variable {A}

theorem Rephased.actC_atPlace
    {W : (i : I) → WindowActions p (TowerEnd X [window p i 1])}
    (h : A.Rephased W) (x : AInf p)
    (qs) (l : Live X [expPin p i 1] qs) :
    TowerEnd.slot qs l (A.actC i (CA.atPlace (WInt.map p n x))) =
      TowerEnd.slot qs (live_expPin_iff.mp l) ((W i).t x) := by
  obtain ⟨k,hk⟩ := exists_exp i qs l
  obtain ⟨b,hb⟩ := (CA.atPlace (WInt.map p n x)).exists_near k
  rw [actC_of_near _ _ _ _ hk hb]
  have hr := h i qs l k hk b x Set.univ (Eventually.of_forall fun q _ => by
    rw [CA.z_pow_dvd_iff] at hb
    rw [← WInt.z_pow_dvd_smul _ q.adjust⁻¹, smul_sub, inv_smul_smul]
    apply dvd_sub_comm.mp
    simpa using hb q)
  simpa using hr

end BSD.P3.PhaseActions

end OAI.NumberTheory.BirchSwinnertonDyer
