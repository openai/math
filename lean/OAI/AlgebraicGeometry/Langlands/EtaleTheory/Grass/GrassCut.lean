module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grassy
public import OAI.NumberTheory.Langlands.AG.Away

/-! # Binary partitions and the denominator argument -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grass

open CategoryTheory NumberTheory.Langlands.AG Space

variable {R : Type} [CommRing R]
section
variable {M A B D : Ab}

structure Fraction
    (ρ : R →+* AddMonoid.End M) (μ : R →+* AddMonoid.End A)
    (a : R) (u : M →+ A) : Prop where
  lin (r x) : u (ρ r x) = μ r (u x)
  up (y) : ∃ (n : ℕ) (x : M), u x = μ (a^n) y
  ker (x) : u x = 0 → ∃ n : ℕ, ρ (a^n) x = 0

structure Partition
    (u : M →+ A) (v : M →+ B) (f : A →+ D) (g : B →+ D) : Prop where
  sep (x) : u x = 0 → v x = 0 → x = 0
  glue (y z) : f y = g z → ∃ x, u x = y ∧ v x = z
  parts (t) : ∃ y z, f y - g z = t

section
variable {ρ : R →+* AddMonoid.End M} {μ : R →+* AddMonoid.End A}
    {ν : R →+* AddMonoid.End B} {δ : R →+* AddMonoid.End D}
    {u : M →+ A} {v : M →+ B} {f : A →+ D} {g : B →+ D}
    {a b : R}
    (hu : Fraction ρ μ a u) (hv : Fraction ρ ν b v)
    (hf : Fraction μ δ b f) (hg : Fraction ν δ a g)
    (w : ∀ x, f (u x) = g (v x))

private lemma mul (ρ : R →+* AddMonoid.End M) (a b x) :
    ρ (a*b) x = ρ a (ρ b x) := by rw [map_mul]; rfl

private lemma partition (ρ : R →+* AddMonoid.End M) {s t}
    (e : s*a + t*b = 1) (x) : ρ s (ρ a x) + ρ t (ρ b x) = x := by
  rw [← mul, ← mul, ]
  change (ρ (s*a) + ρ (t*b)) x = _
  rw [← map_add,e,map_one]
  rfl

include hu hv hf hg w

private lemma half (y z) (h : f y = g z) :
    ∃ (n : ℕ) (x : M), u x = μ (a^n) y ∧ v x = ν (a^n) z := by
  obtain ⟨m,x,hx⟩ := hu.up y
  obtain ⟨n,hn⟩ := hg.ker (v x - ν (a^m) z)
    (by rw [map_sub,← w,hx,hf.lin,h,hg.lin,sub_self])
  rw [map_sub,sub_eq_zero] at hn
  exact ⟨n+m,ρ (a^n) x,by rw [hu.lin,hx,pow_add,mul], by rw [hv.lin,pow_add,mul,hn]⟩

lemma split (e : IsCoprime a b) : Partition u v f g where
  sep x p q := by
    obtain ⟨m,hm⟩ := hu.ker x p
    obtain ⟨n,hn⟩ := hv.ker x q
    obtain ⟨s,t,h⟩ := e.pow (m:=m) (n:=n)
    rw [← partition ρ h x,hm,hn,map_zero,map_zero,zero_add]
  glue y z h := by
    obtain ⟨m,x,hx,ix⟩ := half hu hv hf hg w y z h
    obtain ⟨n,l,il,hl⟩ := half hv hu hg hf (fun _ ↦ (w _).symm) z y h.symm
    obtain ⟨s,t,h⟩ := e.pow (m:=m) (n:=n)
    exact ⟨ρ s x + ρ t l, by rw [map_add,hu.lin,hu.lin,hx,hl,partition μ h],
      by rw [map_add,hv.lin,hv.lin,ix,il,partition ν h]⟩
  parts t := by
    obtain ⟨m,z,hz⟩ := hg.up t
    obtain ⟨n,y,hy⟩ := hf.up t
    obtain ⟨r,s,h⟩ := e.pow (m:=m) (n:=n)
    exact ⟨μ s y,-ν r z,by rw [hf.lin,map_neg,hg.lin,hy,hz,sub_neg_eq_add,add_comm,partition δ h]⟩
end


end
variable {O : CommAlgCat.{0} ℤ}

/-- A binary cover of an affine by principal opens. -/
structure Cut (O : CommAlgCat.{0} ℤ) where
  a : O
  b : O
  e : IsCoprime a b

namespace Cut

variable (c : Cut O)

abbrev A := AwayAlg c.a
abbrev B := AwayAlg c.b
abbrev i := toAway c.a
abbrev j := toAway c.b
abbrev D := AwayAlg (c.i c.b)
abbrev l := toAway (c.i c.b)
def r : c.B ⟶ c.D :=
  liftAway c.b (c.i ≫ c.l) (isUnit_toAway _)
lemma sq : c.j ≫ c.r = c.i ≫ c.l :=
  toAway_liftAway ..
abbrev u := Spec.map c.i
abbrev v := Spec.map c.j
abbrev f := Spec.map c.l
abbrev g := Spec.map c.r

lemma w : c.g ≫ c.v = c.f ≫ c.u := congrArg Spec.map c.sq

lemma po : IsPushout c.i c.j c.l c.r := by
  refine IsPushout.mk' c.sq.symm (fun _ _ _ h _ ↦ (cancel_epi c.l).mp h) ?_
  intro T x y h
  have t : IsUnit ((c.i ≫ x) c.b) := h ▸ isUnit_comp_toAway c.b y
  obtain ⟨p,rfl⟩ := exists_liftAway (c.i c.b) x t
  exact ⟨p,rfl,(cancel_epi c.j).mp (by rw [← Category.assoc,c.sq,Category.assoc,h])⟩

end Cut

/-- Restriction to the binary partition and its intersection. -/
abbrev Cut.Part (c : Cut O) (F : Psh (Spec O)) : Prop :=
  Partition (F.ρ c.u) (F.ρ c.v) (F.r c.u c.f) (F.res c.g c.w)

abbrev intA (A : Type) [CommRing A] := CommAlgCat.of ℤ A

@[elab_as_elim] theorem intA_cases {P : CommAlgCat.{0} ℤ → Prop} (A : CommAlgCat.{0} ℤ)
    (canon : ∀ (R : Type) [CommRing R], P (intA R)) : P A := by
  have h : A = intA A := by
    unfold intA
    rw [Subsingleton.elim (Ring.toIntAlgebra A) (inferInstance : Algebra ℤ A)]
    rfl
  exact h.symm ▸ canon A

section

variable {F : Psh (spec R)}
  (H : Grass (R:=R) (fun x ↦ F.val (sp x)) (fun x u ↦ F.r (sp x) (sp u)))

variable {A B : Type} [CommRing A] [CommRing B]

private abbrev actBase (x : intA R ⟶ intA A) :
    R →+* AddMonoid.End (F.val (Spec.map x)) :=
  (H.act x.hom.toRingHom).comp x.hom.toRingHom

set_option backward.isDefEq.respectTransparency.types false in
private lemma frac (x : intA R ⟶ intA A) (y : intA R ⟶ intA B) (g : intA A ⟶ intA B)
    (w : x ≫ g = y) (a : R)
    (h : letI := g.hom.toAlgebra; IsLocalization.Away (x a) B) :
    Fraction (actBase H x) (actBase H y) a
      (F.res (Spec.map g) (show _ ≫ Spec.map x = Spec.map y from congrArg Spec.map w)) := by
  subst y
  let := g.hom.toAlgebra
  have : IsLocalization.Away (x a) B := h
  obtain ⟨up,ker⟩ := H.loc (B:=B) x.hom.toRingHom (x a)
  refine ⟨fun r ↦ H.linear x.hom.toRingHom g.hom.toRingHom (x r), ?_, ?_⟩
  · simpa only [actBase,RingHom.comp_apply,map_pow] using! up
  · simpa only [actBase,RingHom.comp_apply,map_pow] using! ker

end

def Loc {A B : CommAlgCat.{0} ℤ} (g : A ⟶ B) (a : A) : Prop :=
  letI := g.hom.toAlgebra
  IsLocalization.Away a B

private lemma partAux
    {F : Psh (spec R)} (h : F.Grassy)
    {a b : R} (e : IsCoprime a b)
    {A B D : CommAlgCat.{0} ℤ} (i : intA R ⟶ A) (j : intA R ⟶ B)
    (l : A ⟶ D) (r : B ⟶ D) (w : j ≫ r = i ≫ l)
    (hi : Loc i a) (hj : Loc j b) (hl : Loc l (i b)) (hr : Loc r (j a)) :
    Partition (F.ρ (Spec.map i)) (F.ρ (Spec.map j))
      (F.r (Spec.map i) (Spec.map l)) (F.res (Spec.map r) (show Spec.map r ≫ Spec.map j = Spec.map l ≫ Spec.map i from congrArg Spec.map w)) := by
  cases A using intA_cases
  cases B using intA_cases
  cases D using intA_cases
  obtain ⟨H⟩ := h
  refine split (M:=F.Ob) (D:=F.val (Spec.map l ≫ Spec.map i))
    (ρ:=actBase H (𝟙 _)) (μ:=actBase H i) (ν:=actBase H j)
    (δ:=actBase H (i ≫ l)) ?_ ?_ ?_ ?_ ?_ e
  · exact frac H (𝟙 _) i i rfl a hi
  · exact frac H (𝟙 _) j j rfl b hj
  · exact frac H i _ l rfl b hl
  · exact frac H j _ r w a hr
  · intro x
    rw [F.r_ρ,F.res_ρ]

private lemma away (a : O) : Loc (toAway a) a := by
  unfold Loc
  -- Algebra structures differ?
  change @IsLocalization.Away O _ a (AwayAlg a) _ (toAway a).hom.toAlgebra
  have e : (toAway a).hom.toAlgebra = inferInstanceAs (Algebra O (AwayAlg a)) := by
    exact Algebra.algebra_ext _ _ (fun _ ↦ rfl)
  rw [e]
  infer_instance

private lemma rightLoc (c : Cut O) : Loc c.r (c.j c.a) := by
  let := c.r.hom.toAlgebra
  have : IsScalarTower O c.B c.D := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply O c.A c.D]
    exact ConcreteCategory.congr_hom c.sq.symm x
  have : IsLocalization.Away (algebraMap O c.A c.b) c.D :=
    inferInstanceAs (IsLocalization.Away (c.i c.b) c.D)
  exact IsLocalization.Away.commutes c.B c.A c.D c.b c.a

lemma Cut.part (c : Cut (intA R)) {F : Psh (spec R)} (h : F.Grassy) : c.Part F :=
  partAux h c.e c.i c.j c.l c.r c.sq (away _) (away _) (away _) (rightLoc c)

lemma sub (F : Psh (spec R)) (h : F.Grassy) [Subsingleton R] : Subsingleton F.Ob := by
  obtain ⟨H⟩ := h
  let ρ : R →+* AddMonoid.End F.Ob := H.act (.id R)
  have e : (1 : AddMonoid.End F.Ob) = 0 := by
    rw [← map_one ρ,Subsingleton.elim (1:R) 0,map_zero]
  have z (x : F.Ob) : x = 0 := DFunLike.congr_fun e x
  exact ⟨fun x y ↦ (z x).trans (z y).symm⟩

lemma grassy_pull {F : Psh (spec R)} (h : F.Grassy) {A : Type} [CommRing A] (x : R →+* A) :
    (F.pull (sp x)).Grassy := by
  obtain ⟨H⟩ := h
  exact ⟨{
    act y := H.act (y.comp x)
    linear y := H.linear (y.comp x)
    loc y := H.loc (y.comp x)
  }⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grass
