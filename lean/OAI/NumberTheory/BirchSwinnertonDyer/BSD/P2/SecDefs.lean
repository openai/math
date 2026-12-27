module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilDefs


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped PowerSeries

namespace BSD.P2

local notation "𝕂" => AlgebraicClosure ℚ

@[ext] lemma PencilMon.ext {G : Type} {m n : PencilMon G} (hg : m.gen = n.gen)
    (hx : m.x = n.x) (hy : m.y = n.y) : m = n := by
  cases m
  cases n
  congr

namespace PencilData

variable (P : PencilData)

instance : Nonempty P.Gen := ⟨P.unit⟩

lemma deg_pos : 0 < P.deg := Fintype.card_pos

@[expose] def mGen (g : P.Gen) : P.Mon := ⟨g, 0, 0⟩
@[expose] def mOne : P.Mon := P.mGen P.unit
@[expose] def mX : P.Mon := ⟨P.unit, 1, 0⟩
@[expose] def mY : P.Mon := ⟨P.unit, 0, 1⟩

instance : Nonempty P.Mon := ⟨P.mOne⟩

@[simp] lemma weight_mGen (g) : P.weight (P.mGen g) = P.start g := rfl

end PencilData

namespace Pencil

variable (P : Pencil)

@[simp] lemma start_unit : P.start P.unit = 0 := (P.good.start_eq_zero _).2 rfl

@[simp] lemma weight_mOne : P.weight P.mOne = 0 := P.start_unit

@[simp] lemma weight_mX : P.weight P.mX = 1 := by
  simp [PencilData.weight, PencilData.mX]
@[simp] lemma weight_mY : P.weight P.mY = 1 := by
  simp [PencilData.weight, PencilData.mY]

lemma weight_eq_zero (m) : P.weight m = 0 ↔ m = P.mOne := by
  rcases m with ⟨g, x, y⟩
  simp [PencilData.mOne, PencilData.mGen, PencilData.weight, P.good.start_eq_zero, and_assoc]

end Pencil

variable {ι : Type} (P : ι → Pencil)

abbrev MMon := (i : ι) → (P i).Mon

namespace MMon

@[expose] def one : MMon P := fun i => (P i).mOne

@[expose] def weight (m : MMon P) : ι → ℕ := fun i => (P i).weight (m i)

def put (m : MMon P) (i : ι) (u : (P i).Mon) : MMon P := by
  classical
  exact Function.update m i u

@[expose] def solo (i : ι) (u : (P i).Mon) : MMon P := put P (one P) i u

@[simp] lemma one_apply (i) : one P i = (P i).mOne := rfl
lemma weight_apply (m) (i) : weight P m i = (P i).weight (m i) := rfl
@[simp] lemma weight_one : weight P (one P) = 0 := funext fun _ => Pencil.weight_mOne _
lemma weight_eq_zero (m) : weight P m = 0 ↔ m = one P := by
  constructor
  · intro h
    funext i
    exact ((P i).weight_eq_zero _).1 (congrFun h i)
  · rintro rfl; exact weight_one _

lemma put_def [dec : DecidableEq ι] (m) (i) (u) : put P m i u = Function.update m i u := by
  unfold put
  congr 1
  exact Subsingleton.elim _ _

@[simp] lemma put_apply_self (m) (i) (u) : put P m i u i = u := by
  classical simp [put_def]

@[simp] lemma put_apply_of_ne (m) {i j} (h : j ≠ i) (u) : put P m i u j = m j := by
  classical simp [put_def, h]

@[simp] lemma put_self (m) (i) : put P m i (m i) = m := by
  classical simp [put_def]

@[simp] lemma put_put (m) (i) (u u') :
    put P (put P m i u) i u' = put P m i u' := by
  classical simp [put_def]

lemma put_injective (m) (i) : Function.Injective (put P m i) := by
  intro u v h; simpa using congrFun h i

@[simp] lemma solo_apply_self (i) (u) : solo P i u i = u := put_apply_self ..
@[simp] lemma solo_apply_of_ne {i j} (h : j ≠ i) (u) : solo P i u j = (P j).mOne :=
  put_apply_of_ne _ _ h _
@[simp] lemma solo_mOne (i) : solo P i (P i).mOne = one P := put_self _ (one P) i

lemma solo_injective (i) : Function.Injective (solo P i) := put_injective ..

end MMon

/-- Big section ring (ring structure when the factor set is finite). -/
def Sec := MMon P →₀ 𝕂

namespace Sec

-- Hide implementation (including the fields of instances) across module boundary.
@[instance_reducible] def groupCore : AddCommGroup (Sec P) :=
  (inferInstance : AddCommGroup (MMon P →₀ 𝕂))

instance : AddCommGroup (Sec P) := groupCore P

@[instance_reducible] def moduleCore : Module 𝕂 (Sec P) :=
  (inferInstance : Module 𝕂 (MMon P →₀ 𝕂))

instance : Module 𝕂 (Sec P) := moduleCore P

def coeffEquiv : Sec P ≃ₗ[𝕂] (MMon P →₀ 𝕂) := LinearEquiv.refl _ _

@[expose] section

def coeff {P} (s : Sec (ι := ι) P) : MMon P →₀ 𝕂 := coeffEquiv P s
def ofCoeff (c : MMon P →₀ 𝕂) : Sec P := (coeffEquiv P).symm c

def single (m : MMon P) (a : 𝕂) := ofCoeff P (Finsupp.single m a)
def ofMon (m : MMon P) := single P m 1
def gen (i : ι) (g : (P i).Gen) := ofMon P (MMon.solo P i ((P i).mGen g))
def X (i : ι) := ofMon P (MMon.solo P i (P i).mX)
def Y (i : ι) := ofMon P (MMon.solo P i (P i).mY)
instance : One (Sec P) := ⟨ofMon P (MMon.one P)⟩

variable {P} (s t : Sec P)

def support : Finset (MMon P) := s.coeff.support

def Pure (d : ι → ℕ) : Prop :=
  ∀ m, s.coeff m ≠ 0 → MMon.weight P m = d

def Entire : Prop :=
  ∀ m, IsIntegral ℤ (s.coeff m)

/-- Univariate slice in direction i with other coordinates fixed. -/
def slice (i : ι) (m : MMon P) : (P i).Mon →₀ 𝕂 :=
  s.coeff.comapDomain (MMon.put P m i) (MMon.put_injective P m i).injOn

/-- Vanishing order in one factor, in the chosen frame; typically used for pure sections.
The definition via slices equals the order of the jet as a formal series with values
in the big ring. -/
def order (i : ι) (p : (P i).Point) : ℕ∞ :=
  ⨅ m, ((P i).expansion p (s.slice i m)).order

end

section

variable {P} (s t : Sec P)

variable (P) in
@[simp] lemma coeff_ofCoeff (c) : (ofCoeff P c).coeff = c := (coeffEquiv P).apply_symm_apply c
@[simp] lemma ofCoeff_coeff : ofCoeff P s.coeff = s := (coeffEquiv P).symm_apply_apply s

@[simp] lemma coeffEquiv_apply : coeffEquiv P s = s.coeff := rfl
variable (P) in
@[simp] lemma coeffEquiv_symm_apply (c) : (coeffEquiv P).symm c = ofCoeff P c := rfl

variable (P) in
lemma coeff_injective : Function.Injective (coeff (P := P)) := (coeffEquiv P).injective
@[ext] lemma ext {s t : Sec P} (h : ∀ m, s.coeff m = t.coeff m) : s = t :=
  coeff_injective P (Finsupp.ext h)

variable (P) in
@[simp] lemma coeff_zero : (0 : Sec P).coeff = 0 := (coeffEquiv P).map_zero
@[simp] lemma coeff_add : (s + t).coeff = s.coeff + t.coeff := (coeffEquiv P).map_add s t
@[simp] lemma coeff_neg : (-s).coeff = -s.coeff := (coeffEquiv P).map_neg s
@[simp] lemma coeff_sub : (s - t).coeff = s.coeff - t.coeff := (coeffEquiv P).map_sub s t
@[simp] lemma coeff_smul (a : 𝕂) : (a • s).coeff = a • s.coeff :=
  (coeffEquiv P).map_smul a s
@[simp] lemma coeff_sum {I : Type*} (T : Finset I) (f : I → Sec P) :
    (∑ i ∈ T, f i).coeff = ∑ i ∈ T, (f i).coeff :=
  map_sum (coeffEquiv P) f T

@[simp] lemma coeff_eq_zero : s.coeff = 0 ↔ s = 0 :=
  by rw [← coeff_zero P]; exact (coeff_injective P).eq_iff

lemma mem_support (m) : m ∈ s.support ↔ s.coeff m ≠ 0 := Finsupp.mem_support_iff
@[simp] lemma support_coeff : s.coeff.support = s.support := rfl

@[simp] lemma slice_apply (i m u) : s.slice i m u = s.coeff (MMon.put P m i u) := rfl

@[simp] lemma slice_put (i m u) : s.slice i (MMon.put P m i u) = s.slice i m := by
  ext
  simp

lemma coeff_eq_slice (m) (i) : s.coeff m = s.slice i m (m i) := by simp

lemma le_order {a i p} : a ≤ s.order i p ↔
    ∀ m, a ≤ ((P i).expansion p (s.slice i m)).order := le_iInf_iff

end

@[simp] lemma coeff_single (m a) : (single P m a).coeff = Finsupp.single m a :=
  coeff_ofCoeff ..
@[simp] lemma coeff_ofMon (m) : (ofMon P m).coeff = Finsupp.single m 1 :=
  coeff_single ..
@[simp] lemma coeff_one : (1 : Sec P).coeff = Finsupp.single (MMon.one P) 1 :=
  coeff_ofMon ..
lemma one_def : (1 : Sec P) = ofMon P (MMon.one P) := rfl

@[simp] lemma ofMon_ne_zero (m) : ofMon P m ≠ 0 := by
  rw [Ne, ← coeff_eq_zero, coeff_ofMon]; simp

instance : Nontrivial (Sec P) := ⟨⟨1, 0, ofMon_ne_zero P (MMon.one P)⟩⟩

lemma single_eq_smul (m a) : single P m a = a • ofMon P m := by
  apply coeff_injective P
  simp [Finsupp.smul_single]

variable {P}

lemma sum_single (s : Sec P) : ∑ m ∈ s.support, single P m (s.coeff m) = s := by
  apply coeff_injective P
  simp only [coeff_sum, coeff_single]
  exact Finsupp.sum_single s.coeff

lemma sum_ofMon (s : Sec P) : ∑ m ∈ s.support, s.coeff m • ofMon P m = s := by
  simp_rw [← single_eq_smul]
  exact sum_single s

@[elab_as_elim]
lemma induction_on {motive : Sec P → Prop} (s : Sec P)
    (zero : motive 0) (mon : ∀ m, motive (ofMon P m))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (c : 𝕂) a, motive a → motive (c • a)) : motive s := by
  rw [← s.sum_ofMon]
  exact Finset.sum_induction _ motive add zero fun m _ => smul _ _ (mon m)

lemma Pure.slice {s : Sec P} {d} (hs : s.Pure d) (i m) :
    (P i).Pure (s.slice i m) (d i) := by
  intro u hu
  simpa only [MMon.weight_apply, MMon.put_apply_self] using
    congrFun (hs (MMon.put P m i u) hu) i

end Sec

section

-- Univariate sections.
abbrev Pencil.USec (Q : Pencil) := Sec (fun _ : Unit => Q)

variable (Q : Pencil)

def Pencil.uEquiv : Q.USec ≃ₗ[𝕂] (Q.Mon →₀ 𝕂) :=
  (Sec.coeffEquiv _).trans (Finsupp.domLCongr
    { toFun := fun m => m ()
      invFun := fun u _ => u
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

@[expose] def Sec.uni {Q : Pencil} (s : Q.USec) : Q.Mon →₀ 𝕂 := Q.uEquiv s

variable {Q} (s : Q.USec)

lemma Sec.uni_apply (u) : s.uni u = s.coeff (fun _ => u) := by
  unfold uni Pencil.uEquiv
  simp

@[simp] lemma Pencil.uEquiv_apply : Q.uEquiv s = s.uni := rfl

@[simp] lemma Sec.slice_unit (m) : s.slice () m = s.uni := by
  ext u
  rw [slice_apply, uni_apply]
  congr 1
  funext ⟨⟩
  exact MMon.put_apply_self ..

lemma Sec.pure_uni_iff (d : ℕ) : Q.Pure s.uni d ↔ s.Pure (fun _ => d) := by
  constructor
  · intro h m hm
    funext ⟨⟩
    exact h (m ()) (by rw [Sec.uni_apply]; exact hm)
  · intro h
    rw [← s.slice_unit (MMon.one _)]
    exact h.slice () _

end

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
