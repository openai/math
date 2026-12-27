module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Tools


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter SharedCat.FM
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}
variable {S : Series σ} {a b : Block I} {t : Stats C}
variable {m i j k : ℤ}

namespace Factor

/-- One-periodic (up to sign) complex with an action. -/
structure Period (σ : Supports I R) (C : Type*) [Category* C] [Abelian C]
    (b : Block I) where
  Z : C
  A : Act σ Z
  valid : A.Valid b.s
  q : Z ⟶ Z
  eqv : A.Eqv A b.s q
  sq (z) : ap q (ap q z) = 0

namespace Period

variable (P : Period σ C b)

def cyc := kernelSubobject P.q
abbrev onCyc := P.A.sub P.cyc
abbrev ι := P.cyc.arrow
lemma inv : P.A.Inv b.s P.cyc := P.eqv.kernel

def edge : P.Z ⟶ P.cyc :=
  P.cyc.factorThru P.q ((factors_iff ..).mpr fun z =>
    (mem_kernelSubobject ..).mpr (P.sq z))

lemma edge_ι : P.edge ≫ P.ι = P.q := by simp [edge, ι]

lemma eqvEdge : P.A.Eqv P.onCyc b.s P.edge :=
  P.inv.arrow.cancel_right (by rw [edge_ι]; exact P.eqv)

abbrev bd := imageSubobject P.edge
abbrev H := P.bd.quot
abbrev co := P.onCyc.quot P.bd
abbrev π := P.bd.proj

lemma validCyc : P.onCyc.Valid b.s := P.valid.sub P.inv
lemma validCo : P.co.Valid b.s := P.validCyc.quot P.eqvEdge.image

lemma eqvπ : P.onCyc.Eqv P.co b.s P.π :=
  P.eqvEdge.image.proj

lemma ap_edge (z) : ap P.ι (ap P.edge z) = ap P.q z := by
  rw [← ap_comp, P.edge_ι]

lemma ap_π (y) :
    ap P.π y = 0 ↔ ∃ z, ap P.edge z = y :=
  ap_proj_eq_zero.trans (mem_imageSubobject ..)

/-- The new coefficients, a quotient of cone H⁰. -/
structure Change (S : Series σ) (t : Stats C) (A : Act σ X) (e : P.Z ⟶ X) where
  Core : C
  B : Act σ Core
  valid : B.Valid b.s
  i : X ⟶ Core
  j : (P.cyc : C) ⟶ Core
  left : A.Eqv B b.s i
  right : P.onCyc.Eqv B b.s j
  mono : Mono i
  solid : t.Solid Core
  ex : S.Exact t.e (B.quot (imageSubobject i))
  kill (z) : ap i (ap e z) - ap j (ap P.edge z) = 0

section
variable [Uncountable I] [S.Bond C]

lemma change (tor : t.HasTorsion) (ex : S.Exact t.e P.co)
    (a : A.Valid b.s) (s : t.Solid X) {e : P.Z ⟶ X}
    (he : P.A.Eqv A b.s e)
    (boundary : ∀ z, ap e (ap P.q z) = 0) :
    Nonempty (P.Change S t A e) := by
  let T := imageSubobject (biprod.lift e (-P.edge))
  -- X injects into H⁰(cone).
  have ker : P.ι ≫ e = 0 := by
    refine s.kill ex.fin P.π _ fun y hy => ?_
    obtain ⟨z,rfl⟩ := (P.ap_π ..).mp hy
    rw [ap_comp, ap_edge]
    exact boundary _
  have : Mono (biprod.inl ≫ T.proj) := by
    rw [FM.mono_iff_injective, injective_iff_map_eq_zero]
    intro x hx
    rw [ap_comp, ap_proj_eq_zero] at hx
    obtain ⟨z,hz⟩ := (mem_imageSubobject ..).mp hx
    have e₁ := congrArg (ap biprod.fst) hz
    have e₂ := congrArg (ap biprod.snd) hz
    simp at e₁ e₂
    have : z ∈ P.cyc := by
      refine (mem_kernelSubobject ..).mpr ((P.ap_edge z).symm.trans ?_)
      rw [e₂, map_zero]
    obtain ⟨u,rfl⟩ := mem_iff.mp this
    rw [← e₁, ← ap_comp, ker, ap_zero]
  let D := A.plus P.onCyc
  have tInv : D.Inv b.s T := (he.lift P.eqvEdge.neg).image
  obtain ⟨U,hU,u⟩ := tor T.quot
  have uInv := u.inv U hU (D.quot T) b.s
  let p := T.proj ≫ U.proj
  let i := biprod.inl ≫ p
  let j := biprod.inr ≫ p
  have hm : Mono i := by
    rw [show i = (biprod.inl ≫ T.proj) ≫ U.proj by rw [Category.assoc]]
    exact s.mono _ U hU
  have hp := tInv.proj.comp uInv.proj
  have hi := (A.inl _ _).comp hp
  have hj := (A.inr _ _).comp hp
  have kill (z) : ap i (ap e z) - ap j (ap P.edge z) = 0 := by
    rw [ap_comp, ap_comp _ p, sub_eq_add_neg, ← map_neg, ← map_add]
    rw [← map_neg, ← ap_neg]
    change ap p (biPair _ _) = _
    rw [← ap_biprod_lift, ap_comp]
    rw [ap_proj_eq_zero.mpr ((mem_imageSubobject ..).mpr ⟨_,rfl⟩), map_zero]
  refine ⟨⟨_,_, ((a.plus P.validCyc).quot tInv).quot uInv,i,j,hi,hj,hm,u, ?_, kill⟩⟩
  -- Cokernel is a quotient of the next cohomology.
  let V := imageSubobject i
  have vanish (x) : ap V.proj (ap i x) = 0 :=
    ap_proj_eq_zero.mpr ((mem_imageSubobject ..).mpr ⟨_,rfl⟩)
  refine ex.descend P.eqvπ.empty (hj.comp hi.image.proj).empty ?_ ?_
  · intro z hz
    obtain ⟨w,rfl⟩ := (P.ap_π ..).mp hz
    have e₁ := congrArg (ap V.proj) (kill w)
    rw [map_sub, vanish, zero_sub, map_zero, neg_eq_zero] at e₁
    rwa [ap_comp]
  · intro w
    obtain ⟨z,rfl⟩ := surjective_ap (p ≫ V.proj) w
    obtain ⟨x,y,rfl⟩ := biPair_surjective z
    refine ⟨y,?_⟩
    rw [ap_comp, ap_comp _ V.proj, biPair, map_add, map_add,
      ← ap_comp biprod.inl, ← ap_comp biprod.inr, vanish, zero_add]

end

variable {P} {e : P.Z ⟶ X} (N : P.Change S t A e)

/-- Restore the term Y⁰, by pushing out the cycles in Z¹ along
the map to the new core. -/
structure Push where
  Y : C
  F : Act σ Y
  valid : F.Valid b.s
  k : N.Core ⟶ Y
  j : P.Z ⟶ Y
  d : Y ⟶ P.Z
  ek : N.B.Eqv F b.s k
  ej : P.A.Eqv F b.s j
  ed : F.Eqv P.A b.s d
  mono : Mono k
  exact (y) : ap d y = 0 ↔ ∃ x, ap k x = y
  compat (z) : ap j (ap P.ι z) = ap k (ap N.j z)
  dj (z) : ap d (ap j z) = ap P.q z
  range (y) : ∃ x z, y = ap k x + ap j z

lemma push : Nonempty (Push N) := by
  let B := N.B.plus P.A
  let T := imageSubobject (biprod.lift (-N.j) P.ι)
  have inv : B.Inv b.s T := (N.right.neg.lift P.inv.arrow).image
  have snd : B.Eqv P.A b.s biprod.snd :=
    ⟨Eventually.of_forall fun r => biprod.map_snd ..⟩
  obtain ⟨d,hd⟩ := descend T.proj (biprod.snd ≫ P.q) (fun x hx => by
    obtain ⟨z,rfl⟩ := (mem_imageSubobject ..).mp (ap_proj_eq_zero.mp hx)
    simp
    exact (mem_kernelSubobject ..).mp (arrow_mem P.cyc z))
  let k := biprod.inl ≫ T.proj
  let j := biprod.inr ≫ T.proj
  have left x : ap d (ap k x) = 0 := by rw [ap_comp,← ap_comp,hd]; simp
  have right z : ap d (ap j z) = ap P.q z := by rw [ap_comp,← ap_comp,hd]; simp
  have rg y : ∃ x z, y = ap k x + ap j z := by
    obtain ⟨a,rfl⟩ := surjective_ap T.proj y
    obtain ⟨x,z,rfl⟩ := biPair_surjective a
    exact ⟨x,z,by rw [biPair,map_add,ap_comp,ap_comp]⟩
  have both z : ap j (ap P.ι z) = ap k (ap N.j z) := by
    symm
    rw [ap_comp,ap_comp,← neg_add_eq_zero,← map_neg,← map_add,
      ← map_neg,← ap_neg]
    exact ap_proj_eq_zero.mpr ((mem_imageSubobject ..).mpr ⟨z, ap_biprod_lift ..⟩)
  refine ⟨_,_,(N.valid.plus P.valid).quot inv,k,j,d,
    (N.B.inl _ _).comp inv.proj,(N.B.inr _ _).comp inv.proj,
    inv.proj.cancel_left (by rw [hd]; exact snd.comp P.eqv),?_,?_,both,right,rg⟩
  · rw [FM.mono_iff_injective,injective_iff_map_eq_zero]
    intro x hx
    rw [ap_comp] at hx
    obtain ⟨z,hz⟩ := (mem_imageSubobject ..).mp (ap_proj_eq_zero.mp hx)
    have zero : z = 0 := injective_ap P.ι (by simpa using congrArg (ap biprod.snd) hz)
    simpa [zero] using congrArg (ap biprod.fst) hz.symm
  · intro y
    refine ⟨fun hy => ?_,by rintro ⟨x,rfl⟩; exact left x⟩
    obtain ⟨x,z,rfl⟩ := rg y
    rw [map_add,left,right,zero_add] at hy
    obtain ⟨u,rfl⟩ := mem_iff.mp (show z ∈ P.cyc from (mem_kernelSubobject ..).mpr hy)
    rw [show P.cyc.arrow = P.ι from rfl,both,← map_add]
    exact ⟨_,rfl⟩

end Period

end Factor

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
