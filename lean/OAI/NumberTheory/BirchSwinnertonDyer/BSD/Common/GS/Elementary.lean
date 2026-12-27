module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes

/-!
# Coordinates on some elementary group schemes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial

namespace BSD.Common.GS

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

structure RootCoord (G : GS R) (f : R[X]) where
  monic : f.Monic
  val : ∀ {S} [CommRing S] (a : R →+* S), G.pt a → S
  inj : ∀ {S} [CommRing S] (a : R →+* S), Function.Injective (val a)
  map : ∀ {S T} [CommRing S] [CommRing T] {a : R →+* S} {b : R →+* T}
    (i : S →+* T) (w : i.comp a = b) (x), val b (G.map i w x) = i (val a x)
  range : ∀ {S} [CommRing S] (a : R →+* S) (x),
    x ∈ Set.range (val a) ↔ f.eval₂ a x = 0

namespace RootCoord
variable {G : GS R} {f : R[X]}

lemma univ (e : RootCoord G f) :
    ∃ x : G.pts (AdjoinRoot f), e.val _ x = AdjoinRoot.root f ∧ G.Univ x := by
  obtain ⟨x,hx⟩ := (e.range (algebraMap R (AdjoinRoot f)) _).mpr (AdjoinRoot.eval₂_root f)
  refine ⟨x,hx,Sch.univ_iff.mpr (fun a => ⟨?_,?_⟩)⟩
  · intro i j h
    refine Subtype.ext (AdjoinRoot.ringHom_ext (i.property.trans j.property.symm) ?_)
    rw [← hx, ← e.map _ i.property x, ← e.map _ j.property x]
    exact congrArg _ h
  · intro y
    have hy := (e.range _ _).mp ⟨y,rfl⟩
    refine ⟨⟨AdjoinRoot.lift _ _ hy, RingHom.ext (fun _ => AdjoinRoot.lift_of hy)⟩,
      e.inj a ?_⟩
    change e.val a (G.map _ _ _) = _
    rw [e.map, hx]
    exact AdjoinRoot.lift_root hy

def pow (e : RootCoord G f) : PowerBasis R G.Func :=
  (AdjoinRoot.powerBasis' e.monic).map
    (Sch.Univ.algEquiv e.univ.choose_spec.2).symm

lemma finiteFree (e : RootCoord G f) : G.FiniteFree :=
  have := Sch.Univ.aff e.univ.choose_spec.2
  ⟨e.pow.finite, Module.Free.of_basis e.pow.basis⟩

lemma finOrder [Nontrivial R] (e : RootCoord G f) : G.finOrder = f.natDegree :=
  e.pow.finrank

end RootCoord

def Gm.tors_rootCoord (R : Type) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    RootCoord ((Gm R).tors n) (X^n - C 1) where
  monic := monic_X_pow_sub_C _ hn
  val _ x := x.val.toMul.val
  inj _ _ _ h := Subtype.ext (Additive.toMul.injective (Units.ext h))
  map _ _ _ := rfl
  range a x := by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, map_one, sub_eq_zero]
    constructor
    · rintro ⟨y,rfl⟩
      exact congrArg (fun z => z.toMul.val) (tors_val_nsmul y)
    · intro h
      have : IsUnit x := (isUnit_pow_iff hn).mp (by rw [h]; exact isUnit_one)
      exact ⟨⟨Additive.ofMul this.unit, Units.ext h⟩,rfl⟩

lemma Gm.tors_finiteFree (R : Type) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    ((Gm R).tors n).FiniteFree :=
  (Gm.tors_rootCoord R hn).finiteFree

lemma Gm.tors_finOrder (R : Type) [CommRing R] [Nontrivial R] {n : ℕ} (hn : n ≠ 0) :
    ((Gm R).tors n).finOrder = n :=
  (Gm.tors_rootCoord R hn).finOrder.trans natDegree_X_pow_sub_C

variable (p : Nat.Primes) (k : Type) [Field k] [CharP k p.val]

def addFrob : Ga k ⟶ Ga k where
  app {S} _ a :=
    { toFun := fun x => (x : S)^p.val
      map_zero' := zero_pow p.property.ne_zero
      map_add' := fun x y => by
        change S at x y
        change (x+y)^p.val = x^p.val + y^p.val
        cases subsingleton_or_nontrivial S
        · exact Subsingleton.elim _ _
        · have := (a.charP_iff a.injective p.val).mp inferInstance
          exact add_pow_char x y p.val }
  naturality i _ x := (map_pow i x p.val).symm

lemma addFrob_app (a : k →+* S) (x) : (addFrob p k).app a x = (x : S)^p.val := rfl

@[instance_reducible]
def alpha : GS k := ker (addFrob p k)
@[instance_reducible]
def zmod : GS k := ker (addFrob p k - 𝟙 _)
@[instance_reducible]
def mu : GS k := (Gm k).tors p.val

def alphaRoot : RootCoord (alpha p k) (X^p.val) where
  monic := monic_X_pow _
  val _ x := x.val
  inj _ _ _ := Subtype.ext
  map _ _ _ := rfl
  range a x := by
    rw [eval₂_pow,eval₂_X]
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

omit [CharP k p.val] in
lemma zmod_lt : (X : k[X]).natDegree < (X^p.val : k[X]).natDegree := by
  simpa using p.property.one_lt

def zmodRoot : RootCoord (zmod p k) (X^p.val-X) where
  monic := (monic_X_pow _).sub_of_left (degree_lt_degree (zmod_lt p k))
  val _ x := x.val
  inj _ _ _ := Subtype.ext
  map _ _ _ := rfl
  range a x := by
    rw [eval₂_sub,eval₂_pow,eval₂_X]
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

def muRoot : RootCoord (mu p k) (X^p.val-C 1) := Gm.tors_rootCoord k p.property.ne_zero

instance : (alpha p k).FiniteFree := (alphaRoot p k).finiteFree
instance : (zmod p k).FiniteFree := (zmodRoot p k).finiteFree
instance : (mu p k).FiniteFree := (muRoot p k).finiteFree

lemma Ga_killed : p.val • 𝟙 (Ga k) = 0 := by
  ext T _ a x
  change T at x
  change p.val • x = 0
  rw [nsmul_eq_mul, ← map_natCast a, CharP.cast_eq_zero, map_zero, zero_mul]

variable {k}

def Simple (G : GS k) : Prop :=
  G = alpha p k ∨ G = zmod p k ∨ G = mu p k

namespace Simple
variable {p} {G : GS k}

lemma finiteFree (h : Simple p G) : G.FiniteFree := by
  rcases h with rfl|rfl|rfl <;> infer_instance

lemma finOrder (h : Simple p G) : G.finOrder = p.val := by
  rcases h with rfl|rfl|rfl
  · rw [(alphaRoot p k).finOrder, natDegree_X_pow]
  · rw [(zmodRoot p k).finOrder, natDegree_sub_eq_left_of_natDegree_lt (zmod_lt ..),
      natDegree_X_pow]
  · exact Gm.tors_finOrder k p.property.ne_zero

lemma killed (h : Simple p G) : p.val • 𝟙 G = 0 := by
  have aux (f : Ga k ⟶ Ga k) : p.val • 𝟙 (ker f) = 0 := by
    rw [← cancel_mono (kerι f)]
    simpa using congrArg (fun v => kerι f ≫ v) (Ga_killed p k)
  rcases h with rfl|rfl|rfl
  · exact aux _
  · exact aux _
  · exact tors_killed _ _

lemma powerBasis (h : Simple p G) : Nonempty (PowerBasis k G.Func) := by
  rcases h with rfl|rfl|rfl
  · exact ⟨(alphaRoot p k).pow⟩
  · exact ⟨(zmodRoot p k).pow⟩
  · exact ⟨(muRoot p k).pow⟩

end Simple

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
