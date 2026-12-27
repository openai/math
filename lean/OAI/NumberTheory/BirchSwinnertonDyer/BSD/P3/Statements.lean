module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactFin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Size


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open Raw Common _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : P4.Context} {S : Finset Nat.Primes}

namespace Raw.Atlas

variable {K : Type} [Field K] [NumberField K] [Places K]
    (A : Atlas K S) (D : Sheet C) (J : Finset ℝ) (M : FRep (GalS K S))

attribute [local instance 1101] Pi.module

abbrev uSrc (i : ℤ) := ModuleCat.of ℤ (M.obj.finiteLocalH A.ref i)

def uAr (i : ℤ) : A.uSrc M i ⟶ M.obj.Hc A.ref (i+1) :=
  ModuleCat.ofHom (M.obj.toCompactFin A.ref i)

/-- Finite-place map of the numerical criterion. -/
def u (i : ℤ) :=
  D.PW.map (A.uAr M i) ≫ A.alpha D J M (i+1)

/-- The length of the numerical criterion. Each term should refer to
an object of finite normalized length. -/
def T : ℝ :=
  D.nlen (cokernel (A.u D J M 0)) + D.nlen (kernel (A.u D J M 1))

open scoped Classical

def uArParts (i : ℤ) : Parts (fun v : SFPlace K S => (M.obj.loc A.ref v.toSPlace).H i)
    (A.uSrc M i) :=
  Parts.ofMono
    (fun v => ModuleCat.ofHom (LinearMap.single ℤ (fun v : SFPlace K S =>
      (M.obj.loc A.ref v.toSPlace).H i) v))
    (fun v => ModuleCat.ofHom (LinearMap.proj v))
    (fun v => ConcreteCategory.hom_ext _ _ (fun x =>
      Pi.single_eq_same (M := fun w : SFPlace K S => (M.obj.loc A.ref w.toSPlace).H i) v x))
    (fun h => ConcreteCategory.hom_ext _ _ (fun x =>
      Pi.single_eq_of_ne (M := fun w : SFPlace K S => (M.obj.loc A.ref w.toSPlace).H i) (Ne.symm h) x))
    .finite (fun _ _ e => ConcreteCategory.hom_ext _ _ (fun x => funext fun v =>
      ConcreteCategory.congr_hom (e v) x))

lemma ι_uAr (i : ℤ) (v) :
    (A.uArParts M i).ι v ≫ A.uAr M i = M.obj.toCompactAt A.ref v.toSPlace i :=
  ConcreteCategory.hom_ext _ _ (fun x => M.obj.toCompactFin_single A.ref i v x)

def uParts (i : ℤ) := (A.uArParts M i).map D.PW

lemma ι_u (i : ℤ) (v) :
    (A.uParts D M i).ι v ≫ A.u D J M i =
      A.laurentAlpha D J M v.toSPlace i ≫ A.toCompactAt D J M v.toSPlace i := by
  change D.PW.map ((A.uArParts M i).ι v) ≫ _ = _
  rw [u, ← Category.assoc, ← Functor.map_comp, ι_uAr, laurentAlpha_toCompactAt]


end Raw.Atlas

namespace Recovery

variable {p : Nat.Primes}

abbrev dyad : Nat.Primes := ⟨2,Nat.prime_two⟩

abbrev mu {n : ℕ} (hn : SupportedOn S n) : FRep (GalS ℚ S) :=
  letI : NeZero n := ⟨hn.ne_zero⟩
  FRep.of (muS ℚ n hn)

lemma mu_card {n} (hn : SupportedOn S n) : Nat.card (mu hn).obj = n :=
  muS.card ℚ n hn

lemma primary_mu {n} (hn : SupportedOn S n) (hnp : SupportedOn {p} n)
    (hp : p ∈ S) (h₂ : dyad ∈ S) : Stable.PrimaryAt p (mu hn) := by
  refine ⟨hp,h₂,?_⟩
  unfold Admissible
  rw [mu_card]
  exact hnp

abbrev mu₁ (hp : p ∈ S) := mu (SupportedOn.prime hp)
abbrev muPower (hp : p ∈ S) (a : ℕ) := mu ((SupportedOn.prime hp).pow a)

lemma primary_mu₁ (hp : p ∈ S) (h₂ : dyad ∈ S) : Stable.PrimaryAt p (mu₁ hp) :=
  primary_mu _ (.prime (Finset.mem_singleton_self _)) hp h₂

lemma primary_muPower (hp : p ∈ S) (h₂ : dyad ∈ S) (a : ℕ) :
    Stable.PrimaryAt p (muPower hp a) :=
  primary_mu _ (.pow (.prime (Finset.mem_singleton_self _)) _) hp h₂

structure Ready (C : P4.Context) (J : Finset ℝ) : Prop where
  live : ↑J ⊆ C.model.axes
  size : 5 ≤ J.card

lemma ready {J} (h : Stable.Room C J 0) : Ready C J :=
  ⟨h.live, (show 5 ≤ 10 by decide).trans h.ten⟩

/-- A weak form of the numerical hypothesis; we even allow a different
S,D,J for every error tolerance. -/
def Bound (C : P4.Context) (p : Nat.Primes) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (S : Finset Nat.Primes) (D : Sheet C) (J : Finset ℝ) (a : ℕ) (hp : p ∈ S),
      dyad ∈ S ∧ Ready C J ∧ 0 < a ∧
      (rational S).T D J (muPower hp a) ≤
        (S.card + ε) * Real.log (↑(p.val ^ a) : ℝ)

structure Local (C : P4.Context) : Prop where
  low {S : Finset Nat.Primes} (D : Sheet C) {J} (h : Ready C J)
      (M : FRep (GalS ℚ S)) (v : Place ℚ) :
    IsIso ((rational S).laurentAlpha D J M v 0) ∧
      Mono ((rational S).laurentAlpha D J M v 1)
  regular {S : Finset Nat.Primes} (D : Sheet C) {J} (h : Ready C J)
      (M : FRep (GalS ℚ S)) (v : Place ℚ) (i : J)
      (hi : (Node.laur v).Ok C.model.axes (.single i.val)) :
    ∃ f, f ≫ Pro.const.map (((D.wide (.single i.val) M.ab).band v).jetι 0) =
      ((rational S).laurent D J M v).iCycles 0 ≫
        faceCochain.π _ _ _ 0 ⟨{i.val}, by simp⟩ ≫
        ((rational S).L M v).proj D ⟨_,hi⟩ le_rfl

structure Results (C : P4.Context) : Prop extends Local C where
  finite_u {p : Nat.Primes} {S : Finset Nat.Primes} (D : Sheet C) {J} (h : Ready C J)
      (M : FRep (GalS ℚ S)) (hm : Stable.PrimaryAt p M) :
    FinLen (cokernel ((rational S).u D J M 0)) ∧
      FinLen (kernel ((rational S).u D J M 1))
  two : StableInput C dyad
  low_two {S : Finset Nat.Primes} (D : Sheet C) (J) (M : FRep (GalS ℚ S))
      (hm : Stable.PrimaryAt dyad M) (h : Ready C J) (v : SPlace ℚ S) :
    IsIso ((rational S).laurentAlpha D J M v.val 0) ∧
      IsIso ((rational S).laurentAlpha D J M v.val 1) ∧
      Mono ((rational S).laurentAlpha D J M v.val 2)
  dyad_T {S : Finset Nat.Primes} (D : Sheet C) {J} (h : Ready C J) (h₂ : dyad ∈ S) :
    (rational S).T D J (mu₁ h₂) = S.card * Real.log 2
  of_bound {p : Nat.Primes} : Bound C p → StableInput C p

def Challenge (C : P4.Context) : Prop :=
  Results C → ∀ p, p ≠ dyad → Bound C p

theorem Results.all (h : Results C) (ho : Challenge C) (p) : StableInput C p := by
  by_cases hp : p = dyad
  · exact hp.symm ▸ h.two
  · exact h.of_bound (ho h p hp)

end Recovery
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
