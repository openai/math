module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafBasic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Sheaves by local presentations

`Pre X A`: raw data group with neighborhoods of validity and vanishing.
Build the sheaf via germs. Example: forms (data on all space; validity is
smoothness; vanishing means vanishing on a neighborhood).

The raw operations are global (for ease of manipulation); they need satisfy
`d²=0`, finite degree decomposition with lower bound only *locally*.

The stalk of
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre.sheaf`
at x is the group of data valid at x modulo those null at x.
A family of germs is good at x exactly when a single valid datum
represents it on a neighborhood of x. This local criterion is
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre.sheaf_good`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Filter Topology

/-- Local presentation of a bounded-below complex of sheaves. -/
structure Pre (X A : Type) [TopologicalSpace X] [AddCommGroup A] where
  Good : A → X → Prop
  Null : A → X → Prop
  part : ℤ → A →+ A
  d : A →+ A
  good_eventually {a x} : Good a x → ∀ᶠ y in 𝓝 x, Good a y
  good_add {a b x} : Good a x → Good b x → Good (a+b) x
  good_neg {a x} : Good a x → Good (-a) x
  good_part {a x} : Good a x → ∀ i, Good (part i a) x
  good_d {a x} : Good a x → Good (d a) x
  null_zero (x) : Null 0 x
  null_eventually {a x} : Null a x → ∀ᶠ y in 𝓝 x, Null a y
  null_add {a b x} : Null a x → Null b x → Null (a+b) x
  null_neg {a x} : Null a x → Null (-a) x
  null_part {a x} : Null a x → ∀ i, Null (part i a) x
  null_d {a x} : Null a x → Null (d a) x
  good_of_null {a x} : Null a x → Good a x
  part_part (i j a) : part i (part j a) = if i = j then part i a else 0
  d_part (i a) : d (part i a) = part (i+1) (d a)
  d_d {a x} : Good a x → Null (d (d a)) x
  sum_part {a x} : Good a x → ∃ s : Finset ℤ, Null ((∑ i ∈ s, part i a) - a) x
  bdd : ∃ i, ∀ j < i, ∀ {a x}, Good a x → Null (part j a) x

namespace Pre

attribute [simp] null_zero

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]
variable {P : Pre X A} {a b c : A} {x : X} {i j : ℤ}

lemma Null.good (h : P.Null a x) : P.Good a x := P.good_of_null h

@[simp] lemma good_zero (P : Pre X A) (x : X) : P.Good 0 x := (P.null_zero x).good

namespace Good

lemma eventually (h : P.Good a x) : ∀ᶠ y in 𝓝 x, P.Good a y := P.good_eventually h
lemma add (h : P.Good a x) (k : P.Good b x) : P.Good (a+b) x := P.good_add h k
lemma neg (h : P.Good a x) : P.Good (-a) x := P.good_neg h
lemma sub (h : P.Good a x) (k : P.Good b x) : P.Good (a-b) x := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma part (h : P.Good a x) (i) : P.Good (P.part i a) x := P.good_part h i
lemma d (h : P.Good a x) : P.Good (P.d a) x := P.good_d h
lemma tw (h : P.Good a x) (i) : P.Good (tw i a) x := by
  unfold Plate.tw
  split
  · exact h
  · exact h.neg

end Good

lemma good_sum {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, P.Good (f i) x) :
    P.Good (∑ i ∈ s, f i) x :=
  Finset.sum_induction _ (fun a => P.Good a x) (fun _ _ => Good.add) (P.good_zero x) h

@[instance_reducible]
def goodGroup (P : Pre X A) (x : X) : AddSubgroup A where
  carrier := {a | P.Good a x}
  zero_mem' := P.good_zero x
  add_mem' := Good.add
  neg_mem' := Good.neg

@[simp] lemma mem_goodGroup : a ∈ P.goodGroup x ↔ P.Good a x := Iff.rfl

lemma Good.zsmul (h : P.Good a x) (n : ℤ) : P.Good (n • a) x :=
  (P.goodGroup x).zsmul_mem h n

namespace Null

lemma eventually (h : P.Null a x) : ∀ᶠ y in 𝓝 x, P.Null a y := P.null_eventually h
lemma add (h : P.Null a x) (k : P.Null b x) : P.Null (a+b) x := P.null_add h k
lemma neg (h : P.Null a x) : P.Null (-a) x := P.null_neg h
lemma sub (h : P.Null a x) (k : P.Null b x) : P.Null (a-b) x := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma part (h : P.Null a x) (i) : P.Null (P.part i a) x := P.null_part h i
lemma d (h : P.Null a x) : P.Null (P.d a) x := P.null_d h
lemma tw (h : P.Null a x) (i) : P.Null (tw i a) x := by
  unfold Plate.tw
  split
  · exact h
  · exact h.neg

end Null

lemma null_sum {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, P.Null (f i) x) :
    P.Null (∑ i ∈ s, f i) x :=
  Finset.sum_induction _ (fun a => P.Null a x) (fun _ _ => Null.add) (P.null_zero x) h

@[instance_reducible]
def nullGroup (P : Pre X A) (x : X) : AddSubgroup A where
  carrier := {a | P.Null a x}
  zero_mem' := P.null_zero x
  add_mem' := Null.add
  neg_mem' := Null.neg

@[simp] lemma mem_nullGroup : a ∈ P.nullGroup x ↔ P.Null a x := Iff.rfl

lemma Null.zsmul (h : P.Null a x) (n : ℤ) : P.Null (n • a) x :=
  (P.nullGroup x).zsmul_mem h n

/-- Two raw data agree modulo vanishing. (Need not be valid.) -/
def Rel (P : Pre X A) (x : X) (a b : A) : Prop := P.Null (a-b) x

lemma rel_iff : P.Rel x a b ↔ P.Null (a-b) x := Iff.rfl
@[simp] lemma rel_zero : P.Rel x a 0 ↔ P.Null a x := by simp [rel_iff]

lemma Null.rel (h : P.Null a x) : P.Rel x a 0 := rel_zero.mpr h

namespace Rel

@[simp, refl] lemma refl (a) : P.Rel x a a := by simp [rel_iff]

lemma sub_null (e : P.Rel x a b) : P.Null (a-b) x := e

@[symm] lemma symm (e : P.Rel x a b) : P.Rel x b a := by
  rw [rel_iff, ← neg_sub a b]; exact e.sub_null.neg

lemma trans (e : P.Rel x a b) (e' : P.Rel x b c) : P.Rel x a c := by
  rw [rel_iff, ← sub_add_sub_cancel a b c]; exact e.sub_null.add e'.sub_null

instance : Trans (P.Rel x) (P.Rel x) (P.Rel x) := ⟨trans⟩

lemma eventually (e : P.Rel x a b) : ∀ᶠ y in 𝓝 x, P.Rel y a b := e.sub_null.eventually

lemma add {a' b'} (e : P.Rel x a b) (e' : P.Rel x a' b') :
    P.Rel x (a+a') (b+b') := by
  rw [rel_iff, add_sub_add_comm]; exact e.sub_null.add e'.sub_null

lemma neg (e : P.Rel x a b) : P.Rel x (-a) (-b) := by
  simpa [rel_iff, sub_eq_add_neg, add_comm] using e.symm

lemma sub {a' b'} (e : P.Rel x a b) (e' : P.Rel x a' b') :
    P.Rel x (a-a') (b-b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact e.add e'.neg

lemma part (e : P.Rel x a b) (i) : P.Rel x (P.part i a) (P.part i b) := by
  rw [rel_iff, ← map_sub]; exact e.sub_null.part _

lemma d (e : P.Rel x a b) : P.Rel x (P.d a) (P.d b) := by
  rw [rel_iff, ← map_sub]; exact e.sub_null.d

lemma tw (e : P.Rel x a b) (i) : P.Rel x (tw i a) (tw i b) := by
  unfold Plate.tw
  split
  · exact e
  · exact e.neg

end Rel

lemma rel_sum {ι : Type*} {s : Finset ι} {f g : ι → A} (h : ∀ i ∈ s, P.Rel x (f i) (g i)) :
    P.Rel x (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [rel_iff, ← Finset.sum_sub_distrib]; exact null_sum h

lemma Good.congr (h : P.Good a x) (e : P.Rel x a b) : P.Good b x := by
  simpa using h.sub e.sub_null.good

lemma Null.congr (h : P.Null a x) (e : P.Rel x a b) : P.Null b x :=
  rel_zero.mp (e.symm.trans h.rel)

lemma Rel.good (e : P.Rel x a b) : P.Good a x ↔ P.Good b x :=
  ⟨fun h => h.congr e, fun h => h.congr e.symm⟩

lemma part_d (P : Pre X A) (i a) :
    P.part i (P.d a) = P.d (P.part (i-1) a) := by rw [d_part, sub_add_cancel]

/-- Raw datum homogeneous of a given degree. -/
def Deg (P : Pre X A) (i : ℤ) (a : A) : Prop := P.part i a = a

lemma deg_iff : P.Deg i a ↔ P.part i a = a := Iff.rfl

@[simp] lemma deg_part (P : Pre X A) (i a) : P.Deg i (P.part i a) := by simp [deg_iff, part_part]

namespace Deg

lemma eq (h : P.Deg i a) : P.part i a = a := h

lemma part_eq_zero (h : P.Deg i a) (e : j ≠ i) : P.part j a = 0 := by
  rw [← h.eq, part_part, _root_.ite_eq_right e]

lemma add (h : P.Deg i a) (k : P.Deg i b) : P.Deg i (a+b) := by
  rw [deg_iff, map_add, h.eq, k.eq]

lemma neg (h : P.Deg i a) : P.Deg i (-a) := by rw [deg_iff, map_neg, h.eq]
lemma sub (h : P.Deg i a) (k : P.Deg i b) : P.Deg i (a-b) := by
  rw [deg_iff, map_sub, h.eq, k.eq]

lemma tw (h : P.Deg i a) (n) : P.Deg i (tw n a) := by rw [deg_iff, map_tw, h.eq]
lemma d (h : P.Deg i a) : P.Deg (i+1) (P.d a) := by rw [deg_iff, ← d_part, h.eq]

end Deg

@[simp] lemma deg_zero (P : Pre X A) (i) : P.Deg i 0 := map_zero _

lemma Good.of_deg (h : P.Good a x) (T : A → Prop)
    (congr : ∀ b c, P.Good b x → P.Rel x b c → T b → T c)
    (add : ∀ b c, P.Good b x → P.Good c x → T b → T c → T (b+c))
    (deg : ∀ i b, P.Good b x → P.Deg i b → T b) :
    T a := by
  obtain ⟨s,e⟩ := P.sum_part h
  have ht := Finset.sum_induction (fun i => P.part i a) (fun b => P.Good b x ∧ T b)
    (fun b c hb hc => ⟨hb.1.add hc.1, add b c hb.1 hc.1 hb.2 hc.2⟩)
    ⟨P.good_zero x, deg 0 _ (P.good_zero _) (P.deg_zero _)⟩
    (fun i (_ : i ∈ s) => ⟨h.part i, deg i _ (h.part i) (P.deg_part ..)⟩)
  exact congr _ _ ht.1 e ht.2

/-- A linear structure on a local presentation extends one on raw data. -/
class Linear (P : Pre X A) (R : Type) [CommRing R] [Module R A] : Prop where
  good_smul {a : A} {x : X} : P.Good a x → ∀ r : R, P.Good (r • a) x
  null_smul {a : A} {x : X} : P.Null a x → ∀ r : R, P.Null (r • a) x
  part_smul (r : R) (i : ℤ) (a : A) : P.part i (r • a) = r • P.part i a
  d_smul {a : A} {x : X} : P.Good a x → ∀ r : R, P.Rel x (P.d (r • a)) (r • P.d a)

instance : P.Linear ℤ where
  good_smul h := h.zsmul
  null_smul h := h.zsmul
  part_smul _ _ _ := map_zsmul ..
  d_smul _ r := by rw [map_zsmul]

variable {R : Type} [CommRing R] [Module R A]

section
variable [P.Linear R]

lemma Good.smul (h : P.Good a x) (r : R) : P.Good (r • a) x := Linear.good_smul h r
lemma Null.smul (h : P.Null a x) (r : R) : P.Null (r • a) x := Linear.null_smul h r
lemma Rel.smul (h : P.Rel x a b) (r : R) : P.Rel x (r • a) (r • b) := by
  rw [rel_iff, ← smul_sub]; exact h.sub_null.smul r

lemma Deg.smul (h : P.Deg i a) (r : R) : P.Deg i (r • a) := by
  rw [deg_iff, Linear.part_smul, h.eq]

lemma Good.d_smul (h : P.Good a x) (r : R) : P.Rel x (P.d (r • a)) (r • P.d a) :=
  Linear.d_smul h r

@[instance_reducible]
def goodSubmodule (P : Pre X A) (R : Type) [CommRing R] [Module R A] [P.Linear R]
    (x : X) : Submodule R A where
  __ := P.goodGroup x
  smul_mem' r _ h := Good.smul h r

instance : Module R (P.goodGroup x) :=
  (inferInstance : Module R (P.goodSubmodule R x))

@[simp] lemma goodGroup_smul (r : R) (b : P.goodGroup x) :
    ((r • b : P.goodGroup x) : A) = r • (b : A) := rfl

end

/-! ### Stalk -/

structure Model (P : Pre X A) (x : X) where
  obj : DG
  q : P.goodGroup x →+ obj
  surj : Function.Surjective q
  ker (a : P.goodGroup x) : q a = 0 ↔ P.Null a x
  part (i : ℤ) (a : P.goodGroup x) : obj.part i (q a) = q ⟨_, Good.part a.2 i⟩
  d (a : P.goodGroup x) : obj.d (q a) = q ⟨_, Good.d a.2⟩

theorem exists_model (P : Pre X A) (x : X) : Nonempty (P.Model x) := by
  let G := P.goodGroup x
  let K := (P.nullGroup x).comap G.subtype
  let D := (P.d.comp G.subtype).codRestrict G (fun a => Good.d a.2)
  let p (i) := ((P.part i).comp G.subtype).codRestrict G (fun a => Good.part a.2 i)
  let d' := QuotientAddGroup.map K K D (fun _ h => Null.d h)
  let p' (i) := QuotientAddGroup.map K K (p i) (fun _ h => Null.part h i)
  let q := QuotientAddGroup.mk' K
  have surj : Function.Surjective q := QuotientAddGroup.mk'_surjective K
  have ker (a : P.goodGroup x) : q a = 0 ↔ P.Null a x := QuotientAddGroup.eq_zero_iff a
  let obj : DG := {
    carrier := G ⧸ K
    d := d'
    part := p'
    d_d z := by
      obtain ⟨a, rfl⟩ := surj z
      exact (ker (D (D a))).mpr (P.d_d a.2)
    part_d i z := by
      obtain ⟨a, rfl⟩ := surj z
      change q (p i (D a)) = q (D (p _ a))
      exact congrArg q (Subtype.ext (P.part_d i a))
    part_part i j z := by
      obtain ⟨a, rfl⟩ := surj z
      change q (p i (p j a)) = if i = j then q (p i a) else 0
      rw [← map_zero q, ← apply_ite q]
      congr 1
      apply Subtype.ext
      rw [apply_ite Subtype.val]
      exact P.part_part i j a
    sum_part z := by
      obtain ⟨a, rfl⟩ := surj z
      obtain ⟨s, h⟩ := P.sum_part a.2
      use s
      change ∑ i ∈ s, q (p i a) = q a
      rw [← map_sum, ← sub_eq_zero, ← map_sub, ker]
      change P.Null (G.subtype _ - a) _
      rw [map_sum]
      exact h
  }
  exact ⟨⟨obj,q,surj,ker,fun _ _ => rfl,fun _ => rfl⟩⟩

opaque model (P : Pre X A) (x : X) : P.Model x := Classical.choice (P.exists_model x)

namespace Model

open Classical
variable (m : P.Model x)

def germ' (a : A) : m.obj := if h : P.Good a x then m.q ⟨a,h⟩ else 0

theorem germ'_good (h : P.Good a x) : m.germ' a = m.q ⟨a,h⟩ := _root_.dite_eq_left h
theorem germ'_zero : m.germ' 0 = 0 := (m.germ'_good (P.good_zero x)).trans (map_zero m.q)
theorem germ'_null (h : P.Good a x) : m.germ' a = 0 ↔ P.Null a x := by
  rw [m.germ'_good h]; exact m.ker _

/-- Auxiliary descent of actions, used to define zsmul and general modules uniformly. -/
def act (f : A → A) (z : m.obj) : m.obj :=
  m.germ' (f (m.surj z).choose)

theorem act_smul [P.Linear R] (a : P.goodGroup x) (r : R) :
    m.act (r • ·) (m.q a) = m.q (r • a) := by
  let b := (m.surj (m.q a)).choose
  have h : m.q b = m.q a := (m.surj (m.q a)).choose_spec
  change m.germ' (r • (b:A)) = _
  rw [m.germ'_good (Good.smul b.2 r)]
  rw [← sub_eq_zero, ← map_sub, m.ker] at h ⊢
  change P.Null (r • (b:A) - r • (a:A)) x
  rw [← smul_sub]
  exact h.smul r

@[instance_reducible]
def obj' : DG :=
  m.obj.rez (fun n => m.act (n • ·)) (by
    intro n z
    obtain ⟨a,rfl⟩ := m.surj z
    exact (m.act_smul a n).trans (map_zsmul m.q n a))

end Model

/-! ### Sheaf -/

/-- Sheaf associated to a local presentation. Use with the `germ` API below. -/
@[instance_reducible]
def sheaf (P : Pre X A) : Sheaf X where
  stalk x := (P.model x).obj'
  Good x s := ∃ a, P.Good a x ∧ ∀ᶠ y in 𝓝 x, (P.model y).germ' a = s y
  good_congr := by
    rintro x s t ⟨a,h,e⟩ e'
    refine ⟨a,h,?_⟩
    filter_upwards [e,e'] with y hy hy' using hy.trans hy'
  good_eventually := by
    rintro x s ⟨a,h,e⟩
    filter_upwards [h.eventually,eventually_eventually_nhds.mpr e] with y hy hy'
    exact ⟨a,hy,hy'⟩
  good_zero x := ⟨0,P.good_zero x,Eventually.of_forall fun _ => Model.germ'_zero _⟩
  good_add := by
    rintro x s t ⟨a,h,e⟩ ⟨b,k,f⟩
    refine ⟨a+b,h.add k,?_⟩
    filter_upwards [h.eventually,k.eventually,e,f] with y hy ky ey fy
    rw [Pi.add_apply, ← ey, ← fy, Model.germ'_good _ (hy.add ky),
      Model.germ'_good _ hy, Model.germ'_good _ ky]
    exact map_add (P.model y).q ⟨a,hy⟩ ⟨b,ky⟩
  good_neg := by
    rintro x s ⟨a,h,e⟩
    refine ⟨-a,h.neg,?_⟩
    filter_upwards [h.eventually,e] with y hy ey
    rw [Pi.neg_apply, ← ey, Model.germ'_good _ hy.neg, Model.germ'_good _ hy]
    exact map_neg (P.model y).q ⟨a,hy⟩
  good_part := by
    rintro x s ⟨a,h,e⟩ i
    refine ⟨P.part i a,h.part i,?_⟩
    filter_upwards [h.eventually,e] with y hy ey
    rw [← ey, Model.germ'_good _ (hy.part i), Model.germ'_good _ hy]
    exact ((P.model y).part i ⟨a,hy⟩).symm
  good_d := by
    rintro x s ⟨a,h,e⟩
    refine ⟨P.d a,h.d,?_⟩
    filter_upwards [h.eventually,e] with y hy ey
    rw [← ey, Model.germ'_good _ hy.d, Model.germ'_good _ hy]
    exact ((P.model y).d ⟨a,hy⟩).symm
  separated := by
    rintro x s ⟨a,h,e⟩ hx
    have hn := ((P.model x).germ'_null h).mp (e.self_of_nhds.trans hx)
    filter_upwards [hn.eventually,e] with y hy ey using
      ey.symm.trans (((P.model y).germ'_null hy.good).mpr hy)
  realize := by
    intro x z
    obtain ⟨⟨a,h⟩,rfl⟩ := (P.model x).surj z
    exact ⟨fun y => (P.model y).germ' a, ⟨a,h,Eventually.of_forall fun _ => rfl⟩,
      (P.model x).germ'_good h⟩
  bdd := by
    obtain ⟨i,h⟩ := P.bdd
    refine ⟨i,fun x j hj => DG.vanishes_iff.mpr fun z => ?_⟩
    obtain ⟨a,rfl⟩ := (P.model x).surj z
    exact ((P.model x).part j a).trans (((P.model x).ker _).mpr (h j hj a.2))

/-- Germ of a datum. Normally use for `P.Good a x`; otherwise set to zero. -/
def germ (P : Pre X A) (x : X) (a : A) : P.sheaf.stalk x := (P.model x).germ' a

/-- Restricted to valid data, an additive map. -/
def germMap (P : Pre X A) (x : X) : P.goodGroup x →+ P.sheaf.stalk x :=
  (P.model x).q

lemma germMap_eq (P : Pre X A) (x : X) (a) : P.germMap x a = P.germ x a :=
  ((P.model x).germ'_good a.2).symm

lemma germMap_surjective (P : Pre X A) (x : X) : Function.Surjective (P.germMap x) :=
  (P.model x).surj

section
variable (P)

lemma germ_of_good (h : P.Good a x) : P.germ x a = P.germMap x ⟨a,h⟩ :=
  (P.model x).germ'_good h

lemma germ_of_bad (h : ¬P.Good a x) : P.germ x a = 0 := _root_.dite_eq_right h

@[simp] lemma germ_zero (x) : P.germ x 0 = 0 := (P.model x).germ'_zero

lemma germ_add (h : P.Good a x) (k : P.Good b x) :
    P.germ x (a+b) = P.germ x a + P.germ x b := by
  rw [P.germ_of_good (h.add k), P.germ_of_good h, P.germ_of_good k]
  exact map_add (P.germMap x) ⟨a,h⟩ ⟨b,k⟩

@[simp] lemma germ_neg (x a) : P.germ x (-a) = -P.germ x a := by
  by_cases h : P.Good a x
  · rw [P.germ_of_good h.neg, P.germ_of_good h]
    exact map_neg (P.germMap x) ⟨a,h⟩
  · rw [P.germ_of_bad h, neg_zero]
    exact P.germ_of_bad fun hn => h (by simpa using hn.neg)

lemma germ_sub (h : P.Good a x) (k : P.Good b x) :
    P.germ x (a-b) = P.germ x a - P.germ x b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, P.germ_add h k.neg, P.germ_neg]

@[simp] lemma germ_tw (x a i) : P.germ x (tw i a) = tw i (P.germ x a) := by
  unfold Plate.tw
  split
  · rfl
  · exact P.germ_neg x a

lemma part_germ (h : P.Good a x) (i) :
    (P.sheaf.stalk x).part i (P.germ x a) = P.germ x (P.part i a) := by
  rw [P.germ_of_good h, P.germ_of_good (h.part i)]
  exact (P.model x).part i ⟨a,h⟩

lemma d_germ (h : P.Good a x) : (P.sheaf.stalk x).d (P.germ x a) = P.germ x (P.d a) := by
  rw [P.germ_of_good h, P.germ_of_good h.d]
  exact (P.model x).d ⟨a,h⟩

lemma germ_eq_zero (h : P.Good a x) : P.germ x a = 0 ↔ P.Null a x :=
  (P.model x).germ'_null h

lemma germ_eq (h : P.Good a x) (k : P.Good b x) :
    P.germ x a = P.germ x b ↔ P.Rel x a b := by
  rw [← sub_eq_zero, ← P.germ_sub h k, P.germ_eq_zero (h.sub k), rel_iff]

lemma germ_sum {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, P.Good (f i) x) :
    P.germ x (∑ i ∈ s, f i) = ∑ i ∈ s, P.germ x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, P.Good (f j) x := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      P.germ_add (h i (Finset.mem_insert_self ..)) (good_sum hs), ih hs]

lemma exists_germ (z : P.sheaf.stalk x) : ∃ a, P.Good a x ∧ P.germ x a = z := by
  obtain ⟨⟨a,h⟩,rfl⟩ := P.germMap_surjective x z
  exact ⟨a,h,P.germ_of_good h⟩

lemma exists_germ_deg {z : P.sheaf.stalk x} (h : (P.sheaf.stalk x).Deg i z) :
    ∃ a, P.Good a x ∧ P.Deg i a ∧ P.germ x a = z := by
  obtain ⟨a,ha,rfl⟩ := P.exists_germ z
  exact ⟨_,ha.part i,P.deg_part i a, (P.part_germ ha i).symm.trans h.eq⟩

lemma sheaf_good {s} :
    P.sheaf.Good x s ↔ ∃ a, P.Good a x ∧ ∀ᶠ y in 𝓝 x, P.germ y a = s y := Iff.rfl

lemma good_germ (h : P.Good a x) : P.sheaf.Good x (fun y => P.germ y a) :=
  P.sheaf_good.mpr ⟨a,h,Eventually.of_forall fun _ => rfl⟩

@[simp] lemma move_germ {x'} (e : x = x') (a) :
    P.sheaf.move e (P.germ x a) = P.germ x' a := by subst x'; rfl

lemma deg_germ_iff (h : P.Good a x) :
    (P.sheaf.stalk x).Deg i (P.germ x a) ↔ P.Rel x (P.part i a) a := by
  rw [DG.deg_iff, P.part_germ h, P.germ_eq (h.part i) h]

lemma deg_germ (h : P.Deg i a) (x) : (P.sheaf.stalk x).Deg i (P.germ x a) := by
  by_cases k : P.Good a x
  · rw [P.deg_germ_iff k, h.eq]
  · rw [P.germ_of_bad k]; exact DG.deg_zero ..

lemma cycle_germ (h : P.Good a x) :
    (P.sheaf.stalk x).Cycle (P.germ x a) ↔ P.Null (P.d a) x := by
  rw [DG.cycle_iff, P.d_germ h, P.germ_eq_zero h.d]

lemma boundary_germ (h : P.Good a x) :
    (P.sheaf.stalk x).Boundary (P.germ x a) ↔ ∃ b, P.Good b x ∧ P.Rel x (P.d b) a := by
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨b,k,rfl⟩ := P.exists_germ z
    rw [P.d_germ k, P.germ_eq k.d h] at e
    exact ⟨b,k,e⟩
  · rintro ⟨b,k,e⟩
    exact ⟨P.germ x b, (P.d_germ k).trans ((P.germ_eq k.d h).mpr e)⟩

lemma vanishes_stalk :
    (P.sheaf.stalk x).Vanishes i ↔ ∀ a, P.Good a x → P.Null (P.part i a) x := by
  rw [DG.vanishes_iff]
  constructor
  · intro h a ha
    rw [← P.germ_eq_zero (ha.part i), ← P.part_germ ha, h]
  · intro h z
    obtain ⟨a,ha,rfl⟩ := P.exists_germ z
    rw [P.part_germ ha, P.germ_eq_zero (ha.part i)]
    exact h a ha

end

@[elab_as_elim]
lemma germ_induction {motive : P.sheaf.stalk x → Prop} (z : P.sheaf.stalk x)
    (germ : ∀ a, P.Good a x → motive (P.germ x a)) : motive z := by
  obtain ⟨a,h,rfl⟩ := P.exists_germ z
  exact germ a h

lemma Null.germ (h : P.Null a x) : P.germ x a = 0 := (P.germ_eq_zero h.good).mpr h
lemma Good.germ (h : P.Good a x) : P.sheaf.Good x (fun y => P.germ y a) := P.good_germ h
lemma Deg.germ (h : P.Deg i a) (x) : (P.sheaf.stalk x).Deg i (P.germ x a) := P.deg_germ h x

lemma Rel.germ (e : P.Rel x a b) : P.germ x a = P.germ x b := by
  by_cases h : P.Good a x
  · exact (P.germ_eq h (h.congr e)).mpr e
  · rw [P.germ_of_bad h, P.germ_of_bad (e.good.not.mp h)]

section
variable [P.Linear R]

instance : Module R (P.sheaf.stalk x) :=
  letI : SMul R (P.sheaf.stalk x) := ⟨fun r => (P.model x).act (r • ·)⟩
  Function.Surjective.module R (P.germMap x) (P.germMap_surjective x)
    (fun _ _ => ((P.model x).act_smul ..).symm)

lemma germMap_smul (r : R) (b : P.goodGroup x) :
    P.germMap x (r • b) = r • P.germMap x b := ((P.model x).act_smul ..).symm

lemma germ_smul (P : Pre X A) [P.Linear R] (h : P.Good a x) (r : R) :
    P.germ x (r • a) = r • P.germ x a := by
  rw [P.germ_of_good (h.smul r), P.germ_of_good h]
  exact germMap_smul r ⟨a,h⟩

instance : P.sheaf.Linear R where
  stalk x := {
    d_smul r z := by
      obtain ⟨a,h,rfl⟩ := P.exists_germ z
      rw [← P.germ_smul h, P.d_germ (h.smul r), P.d_germ h, ← P.germ_smul h.d]
      exact (h.d_smul r).germ
    part_smul i r z := by
      obtain ⟨a,h,rfl⟩ := P.exists_germ z
      rw [← P.germ_smul h, P.part_germ (h.smul r), P.part_germ h, Linear.part_smul,
          P.germ_smul (h.part i)]
  }
  smul {x s} h r := by
    obtain ⟨a,k,e⟩ := P.sheaf_good.mp h
    apply (k.smul r).germ.congr
    filter_upwards [k.eventually,e] with y hy ey
    rw [Pi.smul_apply, P.germ_smul hy, ey]

end

end Pre
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
