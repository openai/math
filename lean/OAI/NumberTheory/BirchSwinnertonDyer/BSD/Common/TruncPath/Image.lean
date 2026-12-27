module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Free
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Dimension.Free


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

variable {X : Type} [TopologicalSpace X] (R : Type*) [CommRing R] (d : ℕ)
variable {a b c : X}

open Path.Homotopic.Quotient

/-- Paths as seen in the truncation quotient. -/
@[ext]
structure Image (a b : X) where
  val : P R d a b
  isClass : val ∈ Set.range (cls R d)

def img (p : Arc a b) : Image R d a b := ⟨_,Set.mem_range_self p⟩

@[simp]
theorem img_val (p : Arc a b) : (img R d p).val = cls R d p := rfl

namespace Image

variable {R d}

theorem img_surj : Function.Surjective (img (a:=a) (b:=b) R d) := by
  intro x
  obtain ⟨p,hp⟩ := x.isClass
  exact ⟨p,Image.ext hp⟩

@[elab_as_elim, induction_eliminator]
theorem inductionOn {motive : Image R d a b → Prop} (x)
    (img : ∀ p, motive (TruncPath.img R d p)) : motive x := by
  obtain ⟨p,rfl⟩ := img_surj x
  exact img _

def trans (x : Image R d a b) (y : Image R d b c) : Image R d a c :=
  ⟨comp x.val y.val, by induction x; induction y; simp⟩

theorem trans_val (x : Image R d a b) (y : Image R d b c) :
    (x.trans y).val = comp x.val y.val := rfl

instance : One (Image R d a a) := ⟨img _ _ (.refl a)⟩

theorem one_val : (1:Image R d a a).val = 1 := rfl

@[simp]
theorem img_trans (p : Arc a b) (q : Arc b c) :
    img R d (p.trans q) = (img R d p).trans (img R d q) := by ext; simp [trans_val]

@[simp]
theorem img_refl : img R d (.refl a) = 1 := rfl

@[simp]
theorem one_trans (x : Image R d a b) : (1:Image R d a a).trans x = x := by
  ext; simp [trans_val,one_val]

@[simp]
theorem trans_one (x : Image R d a b) : x.trans (1:Image R d b b) = x := by
  ext; simp [trans_val,one_val]

theorem trans_assoc {e} (x : Image R d a b) (y : Image R d b c) (z : Image R d c e) :
    (x.trans y).trans z = x.trans (y.trans z) := by ext; simp [trans_val,comp_assoc]

theorem exists_symm (x : Image R d a b) : ∃ y, x.trans y = 1 ∧ y.trans x = 1 := by
  induction x with
  | img p => exact ⟨img _ _ p.symm, by rw [← img_trans]; simp, by rw [← img_trans]; simp⟩

def symm (x : Image R d a b) : Image R d b a := x.exists_symm.choose

@[simp]
theorem trans_symm (x : Image R d a b) : x.trans x.symm = 1 := x.exists_symm.choose_spec.1

@[simp]
theorem symm_trans (x : Image R d a b) : x.symm.trans x = 1 := x.exists_symm.choose_spec.2

theorem trans_inj_left (z : Image R d b c) :
    Function.Injective (fun x : Image R d a b => x.trans z) := fun x y h => by
  change x.trans z = y.trans z at h
  simpa [trans_assoc] using congrArg (fun t => t.trans z.symm) h

theorem trans_inj_right (x : Image R d a b) :
    Function.Injective (fun z : Image R d b c => x.trans z) := fun y z h => by
  change x.trans y = x.trans z at h
  simpa [← trans_assoc] using congrArg x.symm.trans h

@[simp]
theorem img_symm (p : Arc a b) : img R d p.symm = (img R d p).symm := by
  apply trans_inj_left (img _ _ p); dsimp only; rw [symm_trans, ← img_trans]; simp

instance : Group (Image R d a a) where
  mul := trans
  inv := symm
  mul_assoc := trans_assoc
  one_mul := one_trans
  mul_one := trans_one
  inv_mul_cancel := symm_trans

def loop : Loop a →* Image R d a a where
  toFun x := img _ _ (Loop.arc x)
  map_one' := rfl
  map_mul' _ _ := img_trans _ _

theorem loop_surj : Function.Surjective (loop (R:=R) (d:=d) (a:=a)) :=
  img_surj.comp Loop.arc.surjective

instance [Finite R] [Group.FG (Loop a)] : Finite (P R d a b) := Module.finite_of_finite R

instance [Finite R] [Group.FG (Loop a)] : Finite (Image R d a b) :=
  Finite.of_injective val (fun _ _ => Image.ext)

variable (d a b) in
theorem card_le [Group.FG (Loop a)] :
    ∃ n : ℕ, ∀ (R : Type) [CommRing R] [Finite R], Nat.card (Image R d a b) ≤ Nat.card R ^ n := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R:=ℤ) (M:=P ℤ d a b)
  refine ⟨n, fun R _ _ => (Nat.card_le_card_of_injective val (fun _ _ => Image.ext)).trans ?_⟩
  set S := Submodule.span R (Set.range fun i => extend R (v i))
  have h : S = ⊤ := by
    apply top_unique; rw [← span_cls]; apply Submodule.span_le.mpr; rintro _ ⟨p,rfl⟩
    have hh : ⊤ ≤ (S.restrictScalars ℤ).comap (extend R) := by
      rw [← hv]; apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact show extend R (v i) ∈ S from Submodule.subset_span ⟨i,rfl⟩
    rw [← extend_cls (R:=ℤ)]
    exact hh (Submodule.mem_top (x:=cls _ _ p))
  rw [show Nat.card R ^ n = Nat.card (Fin n → R) by simp [Nat.card_fun]]
  apply Nat.card_le_card_of_surjective (Fintype.linearCombination R (fun i => extend R (v i)))
  exact LinearMap.range_eq_top.mp ((Fintype.range_linearCombination _ _).trans h)

end Image

section
variable {M : Type*} [AddCommGroup M]

/-- Along powers of a loop, functions killed by I^n are periodic if the target
is killed by m, with period m^n. -/
theorem Order.period {f : Arc a b → M} {n} (hf : Order n f)
    (m : ℕ) (hm : ∀ x : M, m • x = 0)
    (g : Loop a) (p : Arc a b) : f (g^(m^n) • p) = f p := by
  induction n generalizing f p with
  | zero => simp [order_zero.mp hf]
  | succ n ih =>
    let h := g^(m^n)
    let x := f (h • p) - f p
    let Δ (q : Arc a b) := f (h • q) - f q
    have hΔ : Order n Δ := (order_succ _).mp hf (Loop.arc h)
    have hh (k : ℕ) : Δ (h^k • p) = x := by
      induction k with
      | zero => simp; rfl
      | succ k ih' =>
        rw [pow_succ', mul_smul]
        exact (ih hΔ _).trans ih'
    have aux (k : ℕ) : f (h^k • p) = f p + k • x := by
      induction k with
      | zero => simp
      | succ k ih' =>
        rw [pow_succ', mul_smul, sub_eq_iff_eq_add.mp (hh k), ih', add_smul, one_smul]
        abel
    rw [pow_succ, pow_mul]
    exact (aux _).trans (by rw [hm,add_zero])
end

theorem Image.pow_exponent (m : ℕ) (hm : (m:R) = 0) (x : Image R d a a) :
    x^(m^(d+1)) = 1 := by
  obtain ⟨g,rfl⟩ := loop_surj x
  rw [← map_pow]
  ext

  change cls R d (Loop.arc (g ^ _)) = cls R d (.refl a)
  rw [← Path.Homotopic.Quotient.trans_refl (Loop.arc (g ^ (m^(d+1))))]
  exact (order_cls R d).period m
    (fun _ => by rw [← Nat.cast_smul_eq_nsmul R, hm, zero_smul]) g (.refl a)

theorem Image.isPGroup (p n : ℕ) (hm : (p:R)^n = 0) :
    IsPGroup p (Image R d a a) :=
  fun x => ⟨n*(d+1), by rw [pow_mul]; exact pow_exponent _ _ _ (by simpa) x⟩

section
variable {R d}

def Image.change (S : Type*) [CommRing S] [Algebra R S] (x : Image R d a b) :
    Image S d a b :=
  ⟨extend _ x.val, by induction x; simp⟩

@[simp]
theorem Image.change_img (S : Type*) [CommRing S] [Algebra R S] (p : Arc a b) :
    (img R d p).change S = img S d p := by ext; exact extend_cls (R:=R) (d:=d) S p

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
