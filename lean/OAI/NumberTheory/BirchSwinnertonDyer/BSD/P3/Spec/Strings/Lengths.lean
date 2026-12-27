module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Lengths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.EndgameDefs

/-!
# Length recovery and pro comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent Score Impact Replay

open Common Opposite

section

variable {L : Lobby} {p : Nat.Primes} (r : Score.Loop L p) (i : ℤ)

abbrev after (t : ModCat ℤ_[p] ⥤ ℕᵒᵖ ⥤ ModCat ℤ_[p]) :
    Staff L p (ModCat ℤ_[p]) where
  obj T n := (t.obj (r.H T i)).obj (op n)
  step T {_ _} h := (t.obj (r.H T i)).map (homOfLE h).op
  via f n := (t.map (r.Hmap f i)).app (op n)

lemma reduces (M : ModCat ℤ_[p]) (n) : Reduces n (modPowTower.π M n) := by
  refine ⟨(ModuleCat.epi_iff_surjective _).mp inferInstance, fun x => ?_⟩
  rw [modPowTower.π_zero, ← Nat.cast_pow]
  simp only [Nat.cast_smul_eq_nsmul]

def head : Head r i where
  toStaff := after r i (modPowTower p)
  π T n := modPowTower.π (r.H T i) n
  reduces _ := reduces _
  step_π _ _ _ h :=
    ConcreteCategory.congr_hom (modPowTower.π_transition (homOfLE h).op)
  via_π f _ := ConcreteCategory.congr_hom (modPowTower.π_map (r.Hmap f i))


def tail : Score.Tail r i where
  toStaff := after r i (torsTower p)
  ι T n := ModuleCat.ofHom (FGP.tors p n (r.H T i)).subtype
  inj T n := Subtype.val_injective
  tors T n x := by
    constructor
    · rintro ⟨y,rfl⟩
      exact Torsion.zero y
    · exact fun h => ⟨⟨x,(Submodule.mem_torsionBy_iff ..).mpr h⟩,rfl⟩
  step_ι _ _ _ _ _ := rfl
  via_ι _ _ _ := rfl

end

open Raw Common
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {p : Nat.Primes}
  (A : Atlas K S)

section
variable {C : Type 1} [LargeCategory C]
  {x y z : Systems (Lattices K S p) C}

abbrev staff (x : Systems (Lattices K S p) C) : Staff (Hub.lobby A) p C where
  obj T n := (x.obj (lat T)).obj (op n)
  step T {_ _} h := (x.obj (lat T)).map (homOfLE h).op
  via f n := (x.map (run f)).app (op n)

abbrev move (u : x ⟶ y) : Score.Move (staff A x) (staff A y) where
  map T n := (u.app (lat T)).app (op n)
  step T _ _ h := (u.app (lat T)).naturality (homOfLE h).op
  via f n := NatTrans.congr_app (u.naturality (run f)) (op n)

lemma smooth [Abelian C] {f : x ⟶ y} {g : y ⟶ z} (h : GoodSequence f g) :
    Smooth (staff A x) (staff A y) (staff A z) := by
  refine ⟨move A f,move A g,fun T n => Hub.ses_iff.mpr (h.ses _ _),fun T m => ?_⟩
  obtain ⟨n,u,v,hv⟩ := h.pro (lat T) (op m)
  exact ⟨n.unop,leOfHom u.unop,v,hv⟩

end

variable {C : P4.Context} (D : Sheet C) (I : Finset ℝ)

variable {A D I} (h : A.FComparison D I) (hp : p ∈ S)

include h in
lemma smooth_ok (i : ℤ) (hi : i < I.card) :
    Smooth (wrote (Hub.wire D) (head (loop A hp) i).toStaff)
      (middle (transfers A D I) (scale A hp) i)
      (wrote (Hub.wire D) (tail (loop A hp) (i+1)).toStaff) := by
  obtain ⟨_,g⟩ := Precision.success (A.comparisonArrowF D I i) hp
    (fun N a => (h.compact N a).iso i hi)
  exact smooth A g

variable (A) in
abbrev counts (T : Firm (Hub.lobby A) p) (i : ℤ) (n : ℕ) :=
  alog p (((lat T).obj.modPow n).Hc A.ref i)

include h in
lemma digit_ok (T : Firm (Hub.lobby A) p) (i : ℤ) (hi : i < I.card) (n : ℕ) :
    Digit (Hub.wire D) p (listen (Hub.diagram D A I) (scale A hp) i T n)
      (counts A T i n) := by
  let e := @asIso _ _ _ _ _
    ((h.compact _ (Precision.adm hp (lat T) (op n))).iso i hi)
  let M := (lat T).obj.modPow n
  have : Finite (M.Hc A.ref i) := ((lat T).obj.isCompactTower A.ref hp).finiteLevel n i
  exact ⟨(underlying _).obj (M.Hc A.ref i), this, FGP.card_eq p (M.Hc A.ref i),
    ⟨(D.PWC .f).mapIso (M.HcAb A.ref i).symm ≪≫ e⟩⟩


lemma reads (T : Firm (Hub.lobby A) p) :
    Decoder.read (loop A hp) T (counts A T 1) (counts A T 2) := by
  let c : CompactLengths := ⟨counts A T 1,counts A T 2⟩
  have r := ((lat T).obj.isCompactTower A.ref hp).reads c (fun _ => rfl) (fun _ => rfl)
  intro i
  refine ⟨?_,r.reconstruction i⟩
  change ∀ᶠ n in Filter.atTop, c.mult i n = 0
  rw [r.mult_eq]
  have := r.finite i
  exact FGP.eventually_mult_zero ..

include h in
theorem lengths : Score.Lengths (Hub.diagram D A I) I.card :=
  ⟨transfers A D I,fun _ hp => ⟨loop A hp,scale A hp,
    fun i hi => ⟨_,_,smooth_ok h hp i hi⟩,
    fun T => ⟨counts A T,digit_ok h hp T,fun _ => reads hp T⟩⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
