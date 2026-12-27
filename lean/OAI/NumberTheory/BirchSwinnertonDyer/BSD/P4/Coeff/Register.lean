module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lucid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.ToV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact

/-!
# Local registers

Sections over a coefficient: at infinity, over finite local extensions,
and the full ledger of sections integral at almost all coefficient
primes (for fixed place). Left exact on lattice short exact sequences.

Used to specify precisely the markings realized by the operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

open Function Hodge

/-- Shorthand for additive section functor with left exactness. -/
structure Register where
  sec : Coeff → Type
  [add : ∀ A, AddCommGroup (sec A)]
  map : {A B : Coeff} → (A ⟶ B) → sec A →+ sec B
  id {A} (x : sec A) : map (𝟙 A) x = x
  comp {A B C : Coeff} (f : A ⟶ B) (g : B ⟶ C) (x) : map (f ≫ g) x = map g (map f x)
  plus {A B} (f g : A ⟶ B) (x) : map (f + g) x = map f x + map g x
  inj {A B C : Coeff} {f : A ⟶ B} {g : B ⟶ C} (s : Matrix.Splitting f.matrix g.matrix) :
    Injective (map f)
  reach {A B C : Coeff} {f : A ⟶ B} {g : B ⟶ C} (s : Matrix.Splitting f.matrix g.matrix)
    (y : sec B) : map g y = 0 → ∃ x, map f x = y

namespace Register

attribute [instance] add

variable {A B C : Coeff}

variable (L : Register)

lemma zero (x : L.sec A) : L.map (0 : A ⟶ B) x = 0 := by
  simpa using L.plus (0 : A ⟶ B) 0 x

lemma minus (f g : A ⟶ B) (x) : L.map (f - g) x = L.map f x - L.map g x := by
  rw [eq_sub_iff_add_eq, ← L.plus, sub_add_cancel]

@[instance_reducible] def prod (R : Register) : Register where
  sec A := L.sec A × R.sec A
  map f := (L.map f).prodMap (R.map f)
  id _ := Prod.ext (L.id _) (R.id _)
  comp _ _ _ := Prod.ext (L.comp ..) (R.comp ..)
  plus _ _ _ := Prod.ext (L.plus ..) (R.plus ..)
  inj s _ _ h := Prod.ext (L.inj s (congrArg Prod.fst h)) (R.inj s (congrArg Prod.snd h))
  reach s _ h :=
    let ⟨a,ha⟩ := L.reach s _ (congrArg Prod.fst h)
    let ⟨b,hb⟩ := R.reach s _ (congrArg Prod.snd h)
    ⟨(a,b), Prod.ext ha hb⟩

@[instance_reducible] def pi {ι : Type} (F : ι → Register) : Register where
  sec A := ∀ i, (F i).sec A
  map f := AddMonoidHom.pi fun i => ((F i).map f).comp (Pi.evalAddMonoidHom _ i)
  id _ := funext fun i => (F i).id _
  comp _ _ _ := funext fun i => (F i).comp ..
  plus _ _ _ := funext fun i => (F i).plus ..
  inj s _ _ h := funext fun i => (F i).inj s (congrFun h i)
  reach s y h := by
    choose x e using fun i => (F i).reach s (y i) (congrFun h i)
    exact ⟨x,funext e⟩

@[instance_reducible] def sub (P : ∀ A, AddSubgroup (L.sec A))
    (push : ∀ {A B} (f : A ⟶ B) {x}, x ∈ P A → L.map f x ∈ P B)
    (pull : ∀ {A B C : Coeff} {f : A ⟶ B} {g : B ⟶ C},
      Matrix.Splitting f.matrix g.matrix → ∀ {x}, L.map f x ∈ P B → x ∈ P A) :
    Register where
  sec A := P A
  map f := ((L.map f).comp (P _).subtype).codRestrict _ fun x => push f x.property
  id _ := Subtype.ext (L.id _)
  comp _ _ _ := Subtype.ext (L.comp ..)
  plus _ _ _ := Subtype.ext (L.plus ..)
  inj s _ _ h := Subtype.ext (L.inj s (congrArg Subtype.val h))
  reach s y h := by
    obtain ⟨x,e⟩ := L.reach s y.val (congrArg Subtype.val h)
    exact ⟨⟨x,pull s (e.symm ▸ y.property)⟩, Subtype.ext e⟩

@[instance_reducible] def fixed {ι : Type} (α : ∀ A, ι → (L.sec A →+ L.sec A))
    (comm : ∀ {A B} (f : A ⟶ B) i x, α B i (L.map f x) = L.map f (α A i x)) :
    Register :=
  L.sub
    (fun A =>
      { carrier := {x | ∀ i, α A i x = x}
        zero_mem' := fun _ => map_zero _
        add_mem' := by intro x y h k i; rw [map_add, h, k]
        neg_mem' := by intro x h i; rw [map_neg, h] })
    (fun _ _ h i => by rw [comm, h i])
    (fun s _ h i => L.inj s (by rw [← comm]; exact h i))

@[instance_reducible] def bare (R : Type) [CommRing R] : Register where
  sec A := A.ι → R
  map f := (f.matrix.castInt R).toLin'.toAddMonoidHom
  id _ := by change _ *ᵥ _ = _; simp
  comp _ _ _ := by
    change _ *ᵥ _ = _ *ᵥ _ *ᵥ _
    rw [comp_matrix, Matrix.castInt_mul, Matrix.mulVec_mulVec]
  plus _ _ _ := by
    change _ *ᵥ _ = _ *ᵥ _ + _ *ᵥ _
    rw [add_matrix, Matrix.castInt_add, Matrix.add_mulVec]
  inj s := (s.map (Int.castRingHom R)).injective
  reach s y := ((s.map (Int.castRingHom R)).exact_iff y).mp

/-- Integral vectors fixed by complex conjugation. -/
@[instance_reducible] def arch : Register :=
  (bare ℤ).fixed
    (fun A (_ : Unit) => A.conj.toLin'.toAddMonoidHom)
    (fun f _ _ => by
      change _ *ᵥ _ *ᵥ _ = _ *ᵥ _ *ᵥ _
      rw [show f.matrix.castInt ℤ = f.matrix by ext; simp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f.conj])

lemma arch_val (f : A ⟶ B) (x) : (arch.map f x).val = f.matrix *ᵥ x.val := by
  change f.matrix.castInt ℤ *ᵥ x.val = _
  rw [show f.matrix.castInt ℤ = f.matrix by ext; simp]

variable {p : Nat.Primes} (K : Base p)

/-- Local invariants. -/
@[instance_reducible] def inv (ℓ : Nat.Primes) : Register :=
  (bare ℚ_[ℓ]).fixed
    (fun A g => ((A.atBaseV K ℓ).ρ g).toAddMonoidHom)
    (fun f g x => ((f.atPrimeV ..).comm (K.iota g) x).symm)

abbrev fiber := atPrimeV p p ⋙ CRep.resFunctor K.iota

@[instance_reducible] def cris : Register where
  sec A := Cris K (A.atBaseV K p)
  map f := (D.map .cris K ((fiber K).map f)).toAddMonoidHom
  id x := by rw [(fiber K).map_id]; rfl
  comp _ _ _ := by rw [Functor.map_comp]; rfl
  plus _ _ _ := by rw [Functor.map_add, D.map_add]; rfl
  inj s := D.map_injective .cris ((bare ℚ_[p]).inj s)
  reach s y := (D.map_exact .cris ((bare ℚ_[p]).inj s)
    (fun x => (s.map (Int.castRingHom ℚ_[p])).exact_iff x) y).mp

/-- Frobenius-fixed crystalline periods. -/
@[instance_reducible] def phi : Register :=
  (cris K).fixed
    (fun _ (_ : Unit) => (Cris.phi K _).toAddMonoidHom)
    (fun _ _ _ => rfl)

variable (p)

open Filter

abbrev awayRaw : Register :=
  pi (fun ℓ : {ℓ : Nat.Primes // ℓ ≠ p} => inv (Hodge.base p) ℓ)

def integral {ℓ : Nat.Primes} {ι : Type} (x : ι → ℚ_[ℓ]) : Prop :=
  ∀ i, x i ∈ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).range

lemma integral.map {ℓ : Nat.Primes} {ι κ : Type} [Fintype ι]
    {x : ι → ℚ_[ℓ]} (h : integral x) (f : Matrix κ ι ℤ) :
    integral (f.castInt _ *ᵥ x) := by
  intro i
  apply Subring.sum_mem
  intro j _
  exact Subring.mul_mem _ (intCast_mem ..) (h j)

def limited (A) : AddSubgroup ((awayRaw p).sec A) where
  carrier := {x | ∀ᶠ ℓ in cofinite, ∀ h : ℓ ≠ p, integral (x ⟨ℓ,h⟩).val}
  zero_mem' := by
    rw [_root_.Set.mem_ofPred]
    exact Eventually.of_forall fun _ _ _ => Subring.zero_mem _
  add_mem' := by
    simp only [_root_.Set.mem_ofPred]
    exact fun h k => (h.and k).mono fun _ e u i => Subring.add_mem _ (e.1 u i) (e.2 u i)
  neg_mem' := by
    simp only [_root_.Set.mem_ofPred]
    exact fun h => h.mono fun _ e u i => Subring.neg_mem _ (e u i)

lemma mem_limited (x : (awayRaw p).sec A) :
    x ∈ limited p A ↔ ∀ᶠ ℓ in cofinite, ∀ h : ℓ ≠ p, integral (x ⟨ℓ,h⟩).val := Iff.rfl

abbrev away : Register :=
  (awayRaw p).sub (limited p)
    (by
      intro A B f x
      rw [mem_limited, mem_limited]
      exact fun h => h.mono fun _ e u => (e u).map f.matrix)
    (by
      intro A B C f g s x
      rw [mem_limited, mem_limited]
      refine fun h => h.mono fun ℓ e u => ?_
      have k := (e u).map s.r
      change integral (_ *ᵥ f.matrix.castInt ℚ_[ℓ] *ᵥ _) at k
      rwa [Matrix.mulVec_mulVec, ← Matrix.castInt_mul, s.ri, Matrix.castInt_one,
        Matrix.one_mulVec] at k)

/-- Ledger at one prime. -/
abbrev slip := (away p).prod (phi (Hodge.base p))

/-- Complete ledger. -/
abbrev book := arch.prod (pi slip)

lemma trivial_over {q : Nat.Primes}
    (x : unit.atBaseV (Hodge.base p) q) (g) :
    (unit.atBaseV (Hodge.base p) q).ρ g x = x := by
  change (1 : Matrix _ _ ℤ_[q]).map (algebraMap _ ℚ_[q]) *ᵥ x = _
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

def oneSlip : (slip p).sec unit :=
  (⟨fun _ => ⟨fun _ => 1, trivial_over p _⟩,
    (mem_limited ..).mpr (Eventually.of_forall fun _ _ _ => Subring.one_mem _)⟩,
    ⟨⟨Periods.pure p _ (Pi.single () 1),
      (fun g => by rw [Periods.gal_pure, trivial_over]), fun _ => Subalgebra.algebraMap_mem ..⟩,
      fun _ => by
        refine D.ext (Periods.ext fun l => ?_)
        change BDR.phi (algebraMap ℚ_[p] _ _) = algebraMap ℚ_[p] _ _
        rw [Algebra.algebraMap_eq_smul_one, map_smul, BDR.phi_one]⟩)
/-- Family lifting 1. -/
def first : book.sec unit :=
  (⟨fun _ => 1, fun _ => Matrix.one_mulVec (fun _ : Unit => (1 : ℤ))⟩, oneSlip)

variable {p} {ℓ : Nat.Primes}

/-- Away-column over K. -/
def toInv (hne : ℓ ≠ p) (x : (slip p).sec A) : (inv K ℓ).sec A :=
  let y := x.1.val ⟨_,hne⟩
  ⟨y.val, fun g => y.property (K.iota g)⟩

/-- Crystalline column over K. -/
def toPhi (x : (slip p).sec A) : (phi K).sec A :=
  ⟨D.resBase .cris K _ x.2.val,
    fun _ => congrArg (D.resBase .cris K _) (x.2.property ())⟩

lemma toInv_nat (hne : ℓ ≠ p) (f : A ⟶ B) (x) :
    toInv K hne ((slip p).map f x) = (inv K ℓ).map f (toInv K hne x) := rfl

lemma toPhi_nat (f : A ⟶ B) (x) :
    toPhi K ((slip p).map f x) = (phi K).map f (toPhi K x) := rfl

section unique

variable {f : A ⟶ B} {g : B ⟶ C} (s : Matrix.Splitting f.matrix g.matrix)
include s

lemma unique (h : ∀ x : L.sec A, x = 0) :
    Injective (L.map g) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := L.reach s y hy
  rw [h x, map_zero]

lemma unique_inv (h : A.Lucid) (hne : ℓ ≠ p) (x : (slip p).sec B) (y) :
    (inv K ℓ).map g y = toInv K hne ((slip p).map g x) ↔ y = toInv K hne x := by
  rw [toInv_nat]
  exact ((inv K ℓ).unique s (fun u => Subtype.ext (h.away K hne u.val u.property))).eq_iff

lemma unique_phi (h : A.Lucid) (x : (slip p).sec B) (y) :
    (phi K).map g y = toPhi K ((slip p).map g x) ↔ y = toPhi K x := by
  rw [toPhi_nat]
  exact ((phi K).unique s (fun u => Subtype.ext (h.here K u.val (u.property ())))).eq_iff

end unique
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Register
