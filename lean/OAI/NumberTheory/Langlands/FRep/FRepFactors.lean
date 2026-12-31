module

public import OAI.NumberTheory.Langlands.FRep.FactorsBase

/-!
# Simple factors and semisimplification

Additive invariants factor through `X.factors`. Semisimple classes are classified by
multisets of simples. `X.ss` is a choice of semisimplification.
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

/-! ### Universal property -/

theorem eq_sum_factors {M : Type*} [AddCommMonoid M] (f : FRep k G → M)
    (h0 : f 0 = 0) (h : ∀ {X Y Z : FRep k G}, X.SES Y Z → f Y = f X + f Z) :
    f X = (X.factors.map fun i => f i.out).sum := by
  have hcongr {X Y : FRep k G} (e : X.Iso Y) : f X = f Y := by
    rw [h ((Y.ses_prod 0).congr (.refl _) ((prod_zero Y).trans e.symm) (.refl _)),
      h0, add_zero]
  induction X using ses_induction with
  | zero X hx =>
    have e := X.iso_zero_iff.mpr hx
    simp [hcongr e, e.factors, h0]
  | step X Y Z e hx ih =>
    rw [h e, e.factors, hx.factors, Multiset.map_add, Multiset.sum_add,
      Multiset.map_singleton, Multiset.sum_singleton, ih]
    exact congrArg (· + _) (hcongr X.out_cl.symm)

theorem dim_eq_sum_factors : X.dim = (X.factors.map fun i => i.val.dim).sum :=
  X.eq_sum_factors dim dim_zero SES.dim

theorem char_eq_sum_factors : X.char = (X.factors.map fun i => i.val.char).sum :=
  X.eq_sum_factors char char_zero SES.char

@[simp] theorem factors_eq_zero : X.factors = 0 ↔ X.dim = 0 :=
  ⟨fun h => by rw [X.dim_eq_sum_factors, h]; simp,
    fun h => (X.iso_zero_iff.mpr h).factors.trans factors_zero⟩

private theorem bind_eq_sum_map {α β : Type*} (m : Multiset α) (f : α → Multiset β) :
    m.bind f = (m.map f).sum := by
  induction m using Multiset.induction_on <;> simp_all

theorem factors_map_of_exact (F : FRep k G → FRep l H)
    (h : ∀ {X Y Z : FRep k G}, X.SES Y Z → (F X).SES (F Y) (F Z)) :
    (F X).factors = X.factors.bind fun i => (F i.out).factors := by
  have h0 : (F 0).factors = 0 := by
    rw [factors_eq_zero]
    have : (F 0).SES (F 0) (F 0) :=
      h ((ses_prod 0 0).congr (.refl _) (prod_zero _) (.refl _))
    have := this.dim
    omega
  rw [bind_eq_sum_map]
  exact X.eq_sum_factors (fun X => (F X).factors) h0 (fun e => (h e).factors)

theorem factors_comp (f : H →* G) :
    (X.comp f).factors = X.factors.bind fun i => (i.out.comp f).factors :=
  X.factors_map_of_exact _ (SES.comp f)

theorem factors_tensor_left :
    (X.tensor Y).factors = X.factors.bind fun i => (i.out.tensor Y).factors :=
  X.factors_map_of_exact _ (SES.rTensor Y)

theorem factors_tensor_right :
    (X.tensor Y).factors = Y.factors.bind fun i => (X.tensor i.out).factors :=
  Y.factors_map_of_exact _ (SES.lTensor X)

theorem factors_comp_of_surjective {f : H →* G} (hf : Function.Surjective f) :
    (X.comp f).factors = X.factors.map fun i => i.comp hf := by
  rw [factors_comp, ← Multiset.bind_singleton]
  refine Multiset.bind_congr fun i _ => ?_
  rw [← (i.comp hf).factors_out]
  exact (i.out.comp f).out_cl.symm.factors

theorem factors_twist (χ : G →* k) :
    (X.twist χ).factors = X.factors.map fun i => i.twist χ := by
  rw [X.factors_map_of_exact _ (SES.twist χ), ← Multiset.bind_singleton]
  refine Multiset.bind_congr fun i _ => ?_
  rw [← (i.twist χ).factors_out]
  apply Iso.factors
  rw [← cl_eq_iff, cl_twist, (i.twist χ).cl_out, i.cl_out]; rfl

theorem factors_dual :
    X.dual.factors = X.factors.map Irr.dual := by
  rw [show X.dual.factors = (X.factors.map fun i => i.out.dual.factors).sum from
    X.eq_sum_factors _ (by rw [factors_eq_zero]; simp) (fun e => e.dual.factors.trans (add_comm ..)),
    ← bind_eq_sum_map, ← Multiset.bind_singleton]
  exact Multiset.bind_congr fun i _ =>
    i.out.dual.out_cl.symm.factors.trans i.dual.factors_out

/-! ### Factors on classes -/

variable (x y : Class k G)

namespace Class

def factors := x.out.factors

@[simp] theorem factors_cl : X.cl.factors = X.factors := X.out_cl.factors

@[simp] theorem factors_zero : (0 : Class k G).factors = 0 :=
  (factors_cl 0).trans FRep.factors_zero

@[simp] theorem factors_one : (1 : Class k G).factors = {1} :=
  (factors_cl 1).trans FRep.factors_one

@[simp] theorem factors_add : (x + y).factors = x.factors + y.factors :=
  (factors_cl _).trans (x.out.factors_prod y.out)

def factorsHom : Class k G →+ Multiset (Irr k G) :=
  ⟨⟨factors, factors_zero⟩, factors_add⟩

@[simp] theorem factors_sum {ι : Type*} (s : Finset ι) (v : ι → Class k G) :
    (∑ i ∈ s, v i).factors = ∑ i ∈ s, (v i).factors :=
  map_sum factorsHom v s

@[simp] theorem factors_nsmul (n : ℕ) : (n • x).factors = n • x.factors :=
  map_nsmul factorsHom n x

@[simp] theorem factors_irr (i : Irr k G) : i.val.factors = {i} :=
  i.factors_out

variable {x} in
theorem Simple.factors (h : x.Simple) : x.factors = {⟨x, h⟩} :=
  factors_irr ⟨x, h⟩

@[simp] theorem factors_eq_zero : x.factors = 0 ↔ x = 0 :=
  x.out.factors_eq_zero.trans (dim_eq_zero x)

theorem factors_comp (f : H →* G) :
    (x.comp f).factors = x.factors.bind fun i => (i.val.comp f).factors := by
  unfold comp
  simp only [factors_cl]
  exact x.out.factors_comp f

theorem factors_comp_of_surjective {f : H →* G} (hf : Function.Surjective f) :
    (x.comp f).factors = x.factors.map fun i => i.comp hf :=
  (factors_cl _).trans (x.out.factors_comp_of_surjective hf)

theorem factors_dual : x.dual.factors = x.factors.map Irr.dual :=
  (factors_cl _).trans x.out.factors_dual

theorem factors_mul_left :
    (x * y).factors = x.factors.bind fun i => (i.val * y).factors := by
  refine (factors_cl _).trans ((x.out.factors_tensor_left y.out).trans ?_)
  exact Multiset.bind_congr fun i _ => (factors_cl _).symm

theorem factors_mul_right :
    (x * y).factors = y.factors.bind fun i => (x * i.val).factors := by
  refine (factors_cl _).trans ((x.out.factors_tensor_right y.out).trans ?_)
  exact Multiset.bind_congr fun i _ => (factors_cl _).symm

variable {x y} in
theorem factors_mul_congr {x' y' : Class k G} (hx : x.factors = x'.factors)
    (hy : y.factors = y'.factors) : (x * y).factors = (x' * y').factors := by
  calc
    _ = (x' * y).factors := by rw [factors_mul_left, hx, ← factors_mul_left]
    _ = _ := by rw [factors_mul_right, hy, ← factors_mul_right]

theorem dim_eq_sum_factors : x.dim = (x.factors.map fun i => i.val.dim).sum :=
  x.out.dim_eq_sum_factors

theorem char_eq_sum_factors : x.char = (x.factors.map fun i => i.val.char).sum :=
  x.out.char_eq_sum_factors

end Class

@[simp] theorem factors_pi {ι : Type} [Fintype ι] (A : ι → FRep k G) :
    (pi A).factors = ∑ i, (A i).factors := by
  rw [← Class.factors_cl, cl_pi, Class.factors_sum]
  simp only [Class.factors_cl]

@[simp] theorem factors_copies (n : ℕ) : (X.copies n).factors = n • X.factors := by
  simp [copies]

/-! ### Semisimple classification -/

namespace Class

/-- Make a semisimple class from a multiset. -/
def ofFactors : Multiset (Irr k G) →+ Class k G where
  toFun m := (m.map Irr.val).sum
  map_zero' := by simp
  map_add' _ _ := by simp

variable (m : Multiset (Irr k G))

@[simp] theorem ofFactors_singleton (i : Irr k G) : ofFactors {i} = i.val := by
  change (({i} : Multiset _).map Irr.val).sum = _
  simp

@[simp] theorem ofFactors_cons (i : Irr k G) :
    ofFactors (i ::ₘ m) = i.val + ofFactors m := by
  rw [← Multiset.singleton_add, map_add, ofFactors_singleton]

@[simp] theorem factors_ofFactors : (ofFactors m).factors = m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih => rw [ofFactors_cons, factors_add, factors_irr, ih, Multiset.singleton_add]

@[simp] theorem semisimple_ofFactors : (ofFactors m).Semisimple := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    rw [ofFactors_cons]
    exact i.simple.semisimple.add ih

variable {x y}

theorem Semisimple.ofFactors_factors (h : x.Semisimple) : ofFactors x.factors = x := by
  refine h.induction (P := fun x => ofFactors x.factors = x) (by simp) ?_
  intro x y hx _ ih
  erw [factors_add, map_add, hx.factors, ofFactors_singleton, ih]
  rfl

theorem Semisimple.factors_inj (hx : x.Semisimple) (hy : y.Semisimple) :
    x.factors = y.factors ↔ x = y :=
  ⟨fun h => by rw [← hx.ofFactors_factors, h, hy.ofFactors_factors],
    congrArg factors⟩

def semisimpleEquiv : {x : Class k G // x.Semisimple} ≃ Multiset (Irr k G) where
  toFun x := x.1.factors
  invFun m := ⟨_, semisimple_ofFactors m⟩
  left_inv x := Subtype.ext x.2.ofFactors_factors
  right_inv _ := factors_ofFactors _

theorem Semisimple.exists_add_iff (hx : x.Semisimple) (hy : y.Semisimple) :
    (∃ z, y = x + z) ↔ x.factors ≤ y.factors := by
  rw [Multiset.le_iff_exists_add]
  exact ⟨fun ⟨z, h⟩ => ⟨z.factors, by rw [h, factors_add]⟩,
    fun ⟨m, h⟩ => ⟨ofFactors m, by
      rw [← hy.ofFactors_factors, h, map_add, hx.ofFactors_factors]⟩⟩

end Class

section
variable {X Y}

theorem Semisimple.factors_inj (hx : X.Semisimple) (hy : Y.Semisimple) :
    X.factors = Y.factors ↔ X.Iso Y := by
  rw [← Class.factors_cl, ← Class.factors_cl Y, ← cl_eq_iff]
  exact ((Class.semisimple_cl X).mpr hx).factors_inj ((Class.semisimple_cl Y).mpr hy)

theorem Semisimple.embeds_iff (hx : X.Semisimple) (hy : Y.Semisimple) :
    X.Embeds Y ↔ X.factors ≤ Y.factors := by
  refine ⟨fun h => h.isSubquotient.factors_le, ?_⟩
  rw [← Class.factors_cl, ← Class.factors_cl Y,
    ← ((Class.semisimple_cl X).mpr hx).exists_add_iff ((Class.semisimple_cl Y).mpr hy)]
  rintro ⟨z, h⟩
  cases z; rename_i Z
  rw [← cl_prod, cl_eq_iff] at h
  exact (X.ses_prod Z).embeds.trans h.symm.embeds

end

theorem factors_singleton_iff (i : Irr k G) :
    X.factors = {i} ↔ X.Iso i.out := by
  refine ⟨fun h => ?_, fun h => h.factors.trans i.factors_out⟩
  have hm := (X.mem_factors i).mp (by rw [h]; simp)
  refine (hm.iso_of_dim ?_).symm
  rw [dim_eq_sum_factors, X.dim_eq_sum_factors, i.factors_out, h]

/-! ### Multiplicities via Hom -/

variable [DecidableEq (Irr k G)] in
theorem Class.Semisimple.homDim_eq_count_mul {x : Class k G} (hx : x.Semisimple)
    (i : Irr k G) :
    i.val.homDim x = x.factors.count i * i.val.homDim i.val := by
  refine hx.induction (P := fun x =>
    i.val.homDim x = x.factors.count i * i.val.homDim i.val) (by simp) ?_
  intro x y hx _ ih
  rw [Class.homDim_add_right, Class.factors_add, Multiset.count_add, add_mul, ih]
  congr 1
  erw [hx.factors, Multiset.count_singleton]
  split
  next h => rw [h, one_mul]; rfl
  next h => rw [zero_mul]; exact i.simple.homDim_zero hx (fun h' => h (Irr.ext h'))

variable [DecidableEq (Irr k G)] [IsAlgClosed k] in
theorem Class.Semisimple.count_eq_homDim {x : Class k G} (hx : x.Semisimple)
    (i : Irr k G) : x.factors.count i = i.val.homDim x := by
  rw [hx.homDim_eq_count_mul, i.simple.homDim_self, mul_one]

variable {X} [DecidableEq (Irr k G)] [IsAlgClosed k] in
theorem Semisimple.count_eq_homDim (hx : X.Semisimple) (i : Irr k G) :
    X.factors.count i = i.out.homDim X := by
  rw [← Class.factors_cl, ← Class.homDim_cl, i.cl_out]
  exact ((Class.semisimple_cl X).mpr hx).count_eq_homDim i

theorem Class.Semisimple.ext_homDim {x y : Class k G} (hx : x.Semisimple)
    (hy : y.Semisimple) (h : ∀ i : Irr k G, i.val.homDim x = i.val.homDim y) :
    x = y := by
  classical
  rw [← hx.factors_inj hy, Multiset.ext]
  intro i
  specialize h i
  rw [hx.homDim_eq_count_mul, hy.homDim_eq_count_mul] at h
  exact Nat.eq_of_mul_eq_mul_right i.simple.homDim_self_pos h

/-! ### Semisimplification -/

namespace Class

/-- Semisimplification of a class. -/
def ss := ofFactors x.factors

@[simp] theorem factors_ss : x.ss.factors = x.factors := factors_ofFactors _
@[simp] theorem semisimple_ss : x.ss.Semisimple := semisimple_ofFactors _

@[simp] theorem dim_ss : x.ss.dim = x.dim := by
  rw [dim_eq_sum_factors, x.dim_eq_sum_factors, factors_ss]

@[simp] theorem char_ss : x.ss.char = x.char := by
  rw [char_eq_sum_factors, x.char_eq_sum_factors, factors_ss]

@[simp] theorem ss_eq : x.ss = x ↔ x.Semisimple :=
  ⟨fun h => h ▸ semisimple_ss x, Semisimple.ofFactors_factors⟩

@[simp] theorem ss_zero : (0 : Class k G).ss = 0 := (ss_eq _).mpr semisimple_zero
@[simp] theorem ss_one : (1 : Class k G).ss = 1 := (ss_eq _).mpr semisimple_one

@[simp] theorem ss_add : (x + y).ss = x.ss + y.ss := by
  unfold ss
  rw [factors_add, map_add]

theorem ss_eq_ss : x.ss = y.ss ↔ x.factors = y.factors := by
  rw [← x.semisimple_ss.factors_inj y.semisimple_ss, factors_ss, factors_ss]

theorem ss_mul_ss : (x.ss * y.ss).ss = (x * y).ss :=
  (ss_eq_ss ..).mpr (factors_mul_congr x.factors_ss y.factors_ss)

end Class

/-- A choice of semisimplification. -/
def ss : FRep k G := X.cl.ss.out

@[simp] theorem cl_ss : X.ss.cl = X.cl.ss := Class.cl_out _

@[simp] theorem factors_ss : X.ss.factors = X.factors := by
  rw [← Class.factors_cl, cl_ss, Class.factors_ss, Class.factors_cl]

@[simp] theorem semisimple_ss : X.ss.Semisimple := X.cl.semisimple_ss.out

@[simp] theorem dim_ss : X.ss.dim = X.dim := X.cl.dim_ss.trans (Class.dim_cl X)
@[simp] theorem char_ss : X.ss.char = X.char := X.cl.char_ss.trans (Class.char_cl X)

@[simp] theorem ss_iso : X.ss.Iso X ↔ X.Semisimple := by
  rw [← cl_eq_iff, cl_ss, Class.ss_eq, Class.semisimple_cl]

theorem ss_iso_ss : X.ss.Iso Y.ss ↔ X.factors = Y.factors := by
  rw [← cl_eq_iff, cl_ss, cl_ss, Class.ss_eq_ss, Class.factors_cl, Class.factors_cl]

variable {X Y Z}

theorem Iso.ss (e : X.Iso Y) : X.ss.Iso Y.ss :=
  (X.ss_iso_ss Y).mpr e.factors

theorem SES.ss (e : X.SES Y Z) : Y.ss.Iso (X.ss.prod Z.ss) :=
  (Y.semisimple_ss.factors_inj (X.semisimple_ss.prod Z.semisimple_ss)).mp (by simp [e.factors])

/-- Transport a property through semisimplification. -/
theorem ss_preserves {P : FRep k G → Prop}
    (hs : ∀ {X Y Z : FRep k G}, X.SES Y Z → P Y → P X ∧ P Z)
    (hp : ∀ {X Y : FRep k G}, P X → P Y → P (X.prod Y)) :
    P X → P X.ss := by
  have hiso {X Y : FRep k G} (e : X.Iso Y) (h : P Y) : P X :=
    (hs ((X.ses_prod 0).congr (.refl _) ((X.prod_zero).trans e) (.refl _)) h).1
  induction X using ses_induction with
  | zero X hx =>
    exact hiso (X.ss_iso.mpr (semisimple_of_dim_zero hx))
  | step X Y Z e hx ih =>
    intro hy
    obtain ⟨h₁, h₂⟩ := hs e hy
    exact hiso e.ss (hp (hiso (X.ss_iso.mpr hx.semisimple) h₁) (ih h₂))

end OAI.NumberTheory.Langlands.FRep
