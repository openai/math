module

public import OAI.AlgebraicGeometry.Langlands.TrCurve.Catalog
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Killed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Journey
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Monodromy
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Exact
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sub

/-!
The catalog of finite lisse ℓ-primary sheaves.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve

open EtaleTheory

@[expose] public section

structure Entry (ℓ : ℕ) (S : Site) (X : Spc) where
  F : Sh S X
  lisse : F.FinLisse
  k : ℕ
  small : F.Killed (ℓ^k)

variable {S : Site} {X : Spc}

def shelf (ℓ : ℕ) [Fact ℓ.Prime] (p : S.Pt X) : Catalog ℤ_[ℓ] (Loop p) where
  Obj := Entry ℓ S X
  V A := A.F.pt p
  modl A := Tower.moduleOfKilled (A.small p)
  fin A := A.lisse.finite p
  act A :=
    letI := Tower.moduleOfKilled (A.small p)
    let r := A.lisse.monodromy p
    { toFun := fun γ =>
        { r γ with map_smul' := Tower.map_smul_padic (r γ) (A.small p) }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

variable {ℓ : ℕ} {A B D : Entry ℓ S X}
namespace Entry

section
variable [Fact ℓ.Prime] (p : S.Pt X)

set_option backward.isDefEq.respectTransparency.types false in
/-- Passage between sheaf morphisms and catalog morphisms on fibers. -/
def atPoint : A.F.Hom B.F →+ (shelf ℓ p).Hom A B where
  toFun f :=
    let v : (shelf ℓ p).V A →+ (shelf ℓ p).V B := f.pt p
    ⟨{ v with map_smul' := Tower.map_smul_padic v (B.small p) },
      fun γ x => (γ.natural A.lisse B.lisse f x).symm⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma atPoint_id (A : Entry ℓ S X) :
    atPoint p A.F.id = (shelf ℓ p).id A := rfl

lemma atPoint_comp (g : B.F.Hom D.F) (f : A.F.Hom B.F) :
    atPoint p (g.comp f) = (shelf ℓ p).comp (atPoint p g) (atPoint p f) := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma bijective_atPoint (h : S.PathBase X) :
    Function.Bijective (atPoint (A := A) (B := B) p) := by
  constructor
  · intro f g he
    apply h.faithful A.lisse B.lisse p
    exact congrArg (fun m => m.val.toAddMonoidHom) he
  · intro f
    obtain ⟨g,hg⟩ := h.full A.lisse B.lisse (p := p) f.val.toAddMonoidHom
      (fun γ x => (f.property γ x).symm)
    refine ⟨g, Subtype.ext (LinearMap.ext fun x => ?_)⟩
    exact DFunLike.congr_fun hg x

end

end Entry
end

variable {S : Site} {X : Spc} {ℓ : ℕ} {A B D : Entry ℓ S X}

namespace Entry

def sub {G : Sh S X} (f : G.Hom A.F) (h : f.Injective) (hl : G.FinLisse) : Entry ℓ S X where
  F := G
  lisse := hl
  k := A.k
  small q x := h q (by rw [map_nsmul, A.small, map_zero])

def image (f : A.F.Hom B.F) : Entry ℓ S X :=
  sub (A := B) f.range.ι f.range.injective
    (Sh.finLisse_image A.lisse B.lisse f.factor _ f.factor_surjective f.range.injective)

def kernel (f : A.F.Hom B.F) : Entry ℓ S X :=
  sub (A := A) f.ker.ι f.ker.injective
    (f.ses_factor.lisse_left A.lisse (image f).lisse)

def cokernel (f : A.F.Hom B.F) : Entry ℓ S X where
  F := f.range.quot
  lisse := f.range.ses.lisse_right (image f).lisse B.lisse
  k := B.k
  small q x := by
    obtain ⟨y,rfl⟩ := f.range.surjective q x
    rw [← map_nsmul, B.small, map_zero]

lemma powers (hp : S.PathBase X) (p : S.Pt X) (A : Entry ℓ S X) (n : ℕ) :
    ∃ B : Entry ℓ S X, ∃ f : Fin n → B.F.Hom A.F,
      Function.Bijective fun x i => (f i).pt p x := by
  let ρ : Monodromy p (Fin n → A.F.pt p) :=
    { act :=
        { toFun := fun γ => AddMonoidHom.mk' (fun x i => γ.map A.lisse (x i))
            (fun _ _ => funext fun _ => map_add ..)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      trivial := by
        filter_upwards [(1 : Loop p).locally_map A.lisse] with γ h
        exact AddMonoidHom.ext fun _ => funext fun _ => DFunLike.congr_fun h _ }
  have := A.lisse.finite p
  let B : Entry ℓ S X := ⟨ρ.inflate hp, ρ.lisse hp, A.k, fun _ _ => funext fun _ => A.small ..⟩
  have (i : Fin n) : ∃ f : B.F.Hom A.F, ∀ x : Fin n → A.F.pt p, f.pt p x = x i := by
    obtain ⟨f,h⟩ := hp.full B.lisse A.lisse (p := p)
      (.mk' (fun x : Fin n → A.F.pt p => x i) (by intros; rfl))
      (fun γ x => congrFun (ρ.loop hp γ x).symm i)
    exact ⟨f, fun x => DFunLike.congr_fun h x⟩
  choose f e using this
  refine ⟨B,f,?_⟩
  erw [show (fun x i => (f i).pt p x) = id from funext fun x => funext fun i => e i x]
  exact Function.bijective_id

end Entry

open Entry

public theorem shelf_rich [Fact ℓ.Prime] (hp : S.PathBase X) (p : S.Pt X) :
    (shelf ℓ p).Rich where
  kernel := by
    intro A B f
    obtain ⟨f,rfl⟩ := (bijective_atPoint p hp).2 f
    refine ⟨kernel f, atPoint p f.ker.ι, f.ker.injective p, ?_⟩
    exact fun x => ⟨fun hx => ⟨⟨_,hx⟩,rfl⟩, by rintro ⟨⟨y,hy⟩,rfl⟩; exact hy⟩
  power A n := by
    obtain ⟨B,f,h⟩ := powers hp p A n
    exact ⟨B, fun i => atPoint p (f i), h⟩

/-- A finite-valued additive exact functor with a natural endomorphism. -/
public structure Test (ℓ : ℕ) (S : Site) (X : Spc) where
  V : Entry ℓ S X → EtaleTheory.Ab
  finite : ∀ A, Finite (V A)
  map : ∀ {A B : Entry ℓ S X}, A.F.Hom B.F → V A →+ V B
  add : ∀ {A B : Entry ℓ S X} (f g : A.F.Hom B.F), map (f+g) = map f + map g
  id : ∀ A : Entry ℓ S X, map A.F.id = AddMonoidHom.id _
  comp : ∀ {A B D : Entry ℓ S X} (g : B.F.Hom D.F) (f : A.F.Hom B.F),
    map (g.comp f) = (map g).comp (map f)
  exact : ∀ {A B D : Entry ℓ S X} (f : A.F.Hom B.F) (g : B.F.Hom D.F),
    Sh.SES f g → ShortExact (map f) (map g)
  op : ∀ A, V A →+ V A
  natural : ∀ {A B : Entry ℓ S X} (f : A.F.Hom B.F) x,
    op B (map f x) = map f (op A x)

namespace Test
variable (T : Test ℓ S X)

public lemma killed (x : T.V A) : (ℓ^A.k : ℕ) • x = 0 := by
  let m : A.F.Hom A.F →+ (T.V A →+ T.V A) := .mk' T.map T.add
  have h : (ℓ^A.k : ℕ) • A.F.id = 0 := by
    ext q y
    let e : A.F.Hom A.F →+ A.F.pt q := .mk' (fun f => f.pt q y) (fun _ _ => rfl)
    exact (map_nsmul e _ _).trans (A.small q y)
  calc
   _ = ((ℓ^A.k : ℕ) • m A.F.id) x := by
     rw [show m A.F.id = AddMonoidHom.id _ from T.id _]; rfl
   _ = 0 := by rw [← map_nsmul, h, map_zero]; rfl

lemma surj (f : A.F.Hom B.F) (hf : f.Surjective) : Function.Surjective (T.map f) :=
  (T.exact (A := kernel f) f.ker.ι f (fun q =>
    ⟨f.ker.injective q, fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩, by
      rintro ⟨x,rfl⟩; exact x.property⟩, hf q⟩)).surj

lemma exact_of_stalk (h : S.PathBase X) (p : S.Pt X)
    (f : A.F.Hom B.F) (g : B.F.Hom D.F)
    (he : Function.Exact (f.pt p) (g.pt p)) :
    Function.Exact (T.map f) (T.map g) := by
  have hgf : g.comp f = 0 := by
    apply h.faithful A.lisse D.lisse p
    exact AddMonoidHom.ext fun x => (he _).mpr ⟨x,rfl⟩
  let K := kernel g
  let R := image g
  let u : A.F.Hom K.F := g.ker.lift f fun q x =>
    show (g.comp f).pt q x = 0 from by rw [hgf]; rfl
  let i : K.F.Hom B.F := g.ker.ι
  let a : B.F.Hom R.F := g.factor
  let b : R.F.Hom D.F := g.range.ι
  have hx := (T.exact i a g.ses_factor).exact
  have hb := (T.exact (D := cokernel g) b g.range.π g.range.ses).inj
  have hu := T.surj u (h.surjective A.lisse K.lisse (p := p) (by
    rintro ⟨y,hy⟩
    obtain ⟨x,e⟩ := (he _).mp hy
    exact ⟨x,Subtype.ext e⟩))
  change Function.Exact (T.map (i.comp u)) (T.map (b.comp a))
  rw [T.comp,T.comp]
  intro x
  rw [AddMonoidHom.comp_apply, map_eq_zero_iff _ hb, hx]
  exact ⟨by
    rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := hu y
    exact ⟨z,rfl⟩, by rintro ⟨z,rfl⟩; exact ⟨_,rfl⟩⟩

@[expose] public section
variable [Fact ℓ.Prime]

@[instance_reducible] def module (A : Entry ℓ S X) : Module ℤ_[ℓ] (T.V A) :=
  Tower.moduleOfKilled (T.killed (A := A))

attribute [local instance] module

def linear (f : A.F.Hom B.F) : T.V A →ₗ[ℤ_[ℓ]] T.V B :=
  { T.map f with map_smul' := Tower.map_smul_padic _ T.killed }

variable (h : S.PathBase X) (p : S.Pt X)

def action (h : S.PathBase X) (p : S.Pt X) :
    (shelf ℓ p).Hom A B →ₗ[ℤ_[ℓ]] (T.V A →ₗ[ℤ_[ℓ]] T.V B) :=
  let e := (AddEquiv.ofBijective _ (bijective_atPoint (A := A) (B := B) p h)).symm
  let L : A.F.Hom B.F →+ (T.V A →ₗ[ℤ_[ℓ]] T.V B) :=
    .mk' T.linear fun f g => LinearMap.ext fun x => DFunLike.congr_fun (T.add f g) x
  { L.comp e.toAddMonoidHom with
    map_smul' := Tower.map_smul_padic _ (fun _ => LinearMap.ext fun _ => T.killed _) }

lemma action_at (f : A.F.Hom B.F) :
    T.action h p (atPoint p f) = T.linear f :=
  congrArg T.linear ((AddEquiv.ofBijective _ (bijective_atPoint p h)).symm_apply_apply f)

set_option backward.isDefEq.respectTransparency.types false in
def exactOp (h : S.PathBase X) (p : S.Pt X) : ExactOp (shelf ℓ p) where
  V A := T.V A
  fin A := T.finite A
  map := T.action h p
  op A := { T.op A with map_smul' := Tower.map_smul_padic _ T.killed }
  natural f x := by
    obtain ⟨f,rfl⟩ := (bijective_atPoint p h).2 f
    rw [T.action_at]
    exact T.natural f x
  map_id A := by
    rw [← atPoint_id p A, T.action_at]
    exact LinearMap.ext fun x => DFunLike.congr_fun (T.id A) x
  map_comp g f := by
    obtain ⟨f,rfl⟩ := (bijective_atPoint p h).2 f
    obtain ⟨g,rfl⟩ := (bijective_atPoint p h).2 g
    rw [← atPoint_comp,T.action_at,T.action_at,T.action_at]
    exact LinearMap.ext fun x => DFunLike.congr_fun (T.comp g f) x
  map_surj {A B} f hf := by
    obtain ⟨f,rfl⟩ := (bijective_atPoint p h).2 f
    rw [T.action_at]
    exact T.surj f (h.surjective A.lisse B.lisse hf)
  map_exact f g he := by
    obtain ⟨f,rfl⟩ := (bijective_atPoint p h).2 f
    obtain ⟨g,rfl⟩ := (bijective_atPoint p h).2 g
    rw [T.action_at,T.action_at]
    exact T.exact_of_stalk h p f g he

lemma exactOp_at (f : A.F.Hom B.F) (x : T.V A) :
    (T.exactOp h p).map (atPoint p f) x = T.map f x :=
  DFunLike.congr_fun (action_at T h p f) x

end

end Test
end OAI.AlgebraicGeometry.Langlands.TrCurve
