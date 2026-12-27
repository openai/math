module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pair

/-!
# Pullback and sections on subsets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R S : Type} [CommRing R] [CommRing S] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B : Sheaf Y} {C : Sheaf Z} {D : Sheaf X}
  {f : CMap Y X} {g : CMap Z Y}

/-- Inverse image, with literally the original stalks. -/
@[instance_reducible] def pull (A : Sheaf X) (f : CMap Y X) : Sheaf Y where
  stalk y := A.stalk (f y)
  Good y t := ∃ s, A.Good (f y) s ∧ ∀ᶠ z in 𝓝 y, s (f z) = t z
  good_congr := by
    rintro _ _ _ ⟨s,hs,d⟩ e
    exact ⟨s,hs,(d.and e).mono fun _ h => h.1.trans h.2⟩
  good_eventually := by
    rintro y _ ⟨s,hs,e⟩
    exact (((f.tendsto y).eventually hs.eventually).and e.eventually_nhds).mono
      fun _ h => ⟨s,h.1,h.2⟩
  good_zero _ := ⟨0,A.good_zero _,.of_forall fun _ => rfl⟩
  good_add := by
    rintro _ _ _ ⟨s,hs,es⟩ ⟨t,ht,et⟩
    exact ⟨_,hs.add ht,(es.and et).mono fun _ h => congrArg₂ _ h.1 h.2⟩
  good_neg := by
    rintro _ _ ⟨s,hs,e⟩
    exact ⟨_,hs.neg,e.mono fun _ h => congrArg Neg.neg h⟩
  good_part := by
    rintro _ _ ⟨s,hs,e⟩ i
    exact ⟨_,hs.part i,e.mono fun _ h => congrArg _ h⟩
  good_d := by
    rintro _ _ ⟨s,hs,e⟩
    exact ⟨_,hs.d,e.mono fun _ h => congrArg _ h⟩
  separated := by
    rintro y _ ⟨s,hs,e⟩ h
    exact (e.and ((f.tendsto y).eventually (hs.eq_zero (e.self_of_nhds.trans h)))).mono
      fun _ h => h.1.symm.trans h.2
  realize a := by
    obtain ⟨s,hs,e⟩ := A.realize a
    exact ⟨_,⟨s,hs,.of_forall fun _ => rfl⟩,e⟩
  bdd := A.bdd.imp fun _ h _ => h _

theorem pull_good {t} {y} : (A.pull f).Good y t ↔
    ∃ s, A.Good (f y) s ∧ ∀ᶠ z in 𝓝 y, s (f z) = t z := Iff.rfl

instance (priority := high) [∀ x, Module R (A.stalk x)] (y) : Module R ((A.pull f).stalk y) :=
  (inferInstance : Module R (A.stalk (f y)))

theorem pull_linear [∀ x, Module R (A.stalk x)] [A.Linear R] : (A.pull f).Linear R where
  stalk y := (inferInstance : (A.stalk (f y)).Linear R)
  smul := by
    rintro y _ ⟨s,hs,e⟩ r
    exact ⟨_,hs.smul r,e.mono fun _ h => congrArg (r • ·) h⟩

theorem GE.pull (h : A.GE i) (f : CMap Y X) : (A.pull f).GE i := fun _ => h _
theorem LE.pull (h : A.LE i) (f : CMap Y X) : (A.pull f).LE i := fun _ => h _
theorem Single.pull (h : A.Single i) (f : CMap Y X) : (A.pull f).Single i := fun _ => h _
theorem Acyclic.pull (h : A.Acyclic) (f : CMap Y X) : (A.pull f).Acyclic := fun _ => h _

def toPull (A : Sheaf X) (f : CMap Y X) : A.Map f (A.pull f) where
  at_ _ := DG.id _
  good' hs := ⟨_,hs,.of_forall fun _ => rfl⟩

instance [m : ∀ x, Module R (A.stalk x)] [A.Linear R]
    {n : ∀ y, Module R ((A.pull f).stalk y)}
    [e : Same (fun y => m (f y)) n] :
    @Linear _ _ (A.pull f) R _ n := by
  obtain rfl := e.eq
  exact pull_linear

@[simp] theorem toPull_apply (A : Sheaf X) (f : CMap Y X) (y a) : A.toPull f y a = a := rfl

theorem toPull_linear (A : Sheaf X) (R : Type) [CommRing R]
    [∀ x, Module R (A.stalk x)] (f : CMap Y X) :
    (A.toPull f).Linear R := fun _ _ _ => rfl

theorem toPull_bijective (A : Sheaf X) (f : CMap Y X) : (A.toPull f).Bijective :=
  fun _ => Function.bijective_id

theorem Good.pull (f : CMap Y X) {y} {s} (h : A.Good (f y) s) :
    (A.pull f).Good y (fun z => s (f z)) :=
  (A.toPull f).good h

namespace Map

/-- Factor a map over a composite through pullback. -/
def factor (f : CMap Y X) (g : CMap Z Y) (u : A.Map (f.comp g) C i) :
    (A.pull f).Map g C i where
  at_ z := u z
  good' {z t} ht := by
    obtain ⟨s,hs,e⟩ := ht
    refine (u.good hs).congr (((g.tendsto z).eventually e).mono ?_)
    exact fun w hw => congrArg (u w) hw

@[simp] theorem factor_apply (u : A.Map (f.comp g) C i) (z) : u.factor f g z = u z := rfl

def adjoint (u : A.Map f B i) : (A.pull f).Hom B i := u.factor f (.id Y)

@[simp] theorem adjoint_apply (u : A.Map f B i) (y) : u.adjoint y = u y := rfl

def pull (u : A.Hom D i) (f : CMap Y X) : (A.pull f).Hom (D.pull f) i :=
  ((D.toPull f).composeLeft u).adjoint

@[simp] theorem pull_apply (u : A.Hom D i) (f : CMap Y X) (y) : u.pull f y = u (f y) := rfl

theorem Semilinear.pull [∀ x, Module R (A.stalk x)] [∀ x, Module S (D.stalk x)]
    {σ : R →+* S} {u : A.Hom D i} (h : u.Semilinear σ) (f : CMap Y X) :
    (u.pull f).Semilinear σ := fun y => h (f y)

section Square

variable {X' : Type} [TopologicalSpace X'] (u : A.Map f B i)
    (p : CMap X' X) (q : CMap Z Y) (g : CMap Z X') (e : p.comp g = f.comp q)

def pullSquare : (A.pull p).Map g (B.pull q) i :=
  (((B.toPull q).composeLeft u).rebase e.symm).factor p g

theorem pullSquare_apply (z a) :
    u.pullSquare p q g e z a = u (q z) (A.move (CMap.congr_point e z) a) :=
  ((B.toPull q).composeLeft u).rebase_apply e.symm z a

theorem pullSquare_family (z) (s : ∀ x, A.stalk x) :
    u.pullSquare p q g e z (s (p (g z))) = u (q z) (s (f (q z))) := by
  rw [pullSquare_apply,A.move_apply]

end Square

end Map

def Pair.pull {E : Sheaf X} (p : A.Pair D E) (f : CMap Y X) :
    (A.pull f).Pair (D.pull f) (E.pull f) where
  at_ y := p (f y)
  good' := by
    rintro _ _ _ ⟨s,hs,es⟩ ⟨t,ht,et⟩
    exact ⟨_,p.good hs ht,(es.and et).mono fun z h =>
      congrArg₂ (fun a b => p (f z) a b) h.1 h.2⟩

@[simp] theorem Pair.pull_apply {E : Sheaf X} (p : A.Pair D E) (f : CMap Y X) (y) :
    p.pull f y = p (f y) := rfl

/-- Canonical comparison to iterated pullback. Bijective on stalks. -/
def pullComp (A : Sheaf X) (f : CMap Y X) (g : CMap Z Y) :
    (A.pull (f.comp g)).Hom ((A.pull f).pull g) :=
  (((A.pull f).toPull g).comp (A.toPull f)).adjoint

@[simp] theorem pullComp_apply (z a) : A.pullComp f g z a = a := rfl

theorem pullComp_bijective : (A.pullComp f g).Bijective := fun _ => Function.bijective_id

theorem pull_comp_good {z s} :
    ((A.pull f).pull g).Good z s ↔ (A.pull (f.comp g)).Good z s :=
  (A.pullComp f g).good_iff pullComp_bijective.injective

/-- Restriction to an arbitrary subset (ambient germs). -/
abbrev restrict (A : Sheaf X) (U : Set X) : Sheaf U := A.pull (.subtype U)

/-- Sections over a subset. -/
abbrev ΓOn (A : Sheaf X) (U : Set X) : DG := (A.restrict U).Γ

variable {U V : Set X} {S₁ : Set Y}

def Map.restrict (u : A.Map f B i) (h : Set.MapsTo f S₁ U) :
    (A.restrict U).Map (f.restrict h) (B.restrict S₁) i :=
  ((B.toPull (.subtype S₁)).composeLeft u).factor (.subtype U) _

@[simp] theorem Map.restrict_apply (u : A.Map f B i) (h : Set.MapsTo f S₁ U) (y) :
    u.restrict h y = u y := rfl

def Map.ΓOn (u : A.Map f B i) (h : Set.MapsTo f S₁ U) :
    (A.ΓOn U).Hom (B.ΓOn S₁) i :=
  (u.restrict h).Γ

@[simp] theorem Map.ΓOn_apply (u : A.Map f B i) (h : Set.MapsTo f S₁ U) (s y) :
    u.ΓOn h s y = u y (s ⟨f y,h y.property⟩) := rfl

def Map.on (u : A.Hom D i) (U : Set X) : (A.ΓOn U).Hom (D.ΓOn U) i :=
  u.ΓOn (fun _ hx => hx)

@[simp] theorem Map.on_apply (u : A.Hom D i) (U : Set X) (s z) :
    u.on U s z = u z (s z) := rfl

def res (A : Sheaf X) (U : Set X) : A.Γ.Hom (A.ΓOn U) :=
  (A.toPull (.subtype U)).Γ

def resOn (A : Sheaf X) (h : V ⊆ U) : (A.ΓOn U).Hom (A.ΓOn V) :=
  A.id.ΓOn h

@[simp] theorem res_apply (s : A.Γ) (z : U) : A.res U s z = s z := rfl
@[simp] theorem resOn_apply (h : V ⊆ U) (s z) : A.resOn h s z = s ⟨z,h z.property⟩ := rfl

@[simp] theorem resOn_res (h : V ⊆ U) (s) : A.resOn h (A.res U s) = A.res V s := rfl
@[simp] theorem resOn_refl (s : A.ΓOn U) : A.resOn (Set.Subset.refl U) s = s := rfl
@[simp] theorem resOn_resOn {W : Set X} (g : W ⊆ V) (h : V ⊆ U) (s) :
    A.resOn g (A.resOn h s) = A.resOn (g.trans h) s := rfl

theorem Map.res_Γ (u : A.Map f B i) (h : Set.MapsTo f S₁ U) (s) :
    B.res S₁ (u.Γ s) = u.ΓOn h (A.res U s) := rfl

theorem Map.resOn_ΓOn (u : A.Map f B i) {S₂ : Set Y} (h : Set.MapsTo f S₁ U)
    (h' : Set.MapsTo f S₂ V) (hV : V ⊆ U) (hS : S₂ ⊆ S₁) (s) :
    B.resOn hS (u.ΓOn h s) = u.ΓOn h' (A.resOn hV s) := rfl

def Pair.on {E : Sheaf X} (p : A.Pair D E) (U : Set X) : DG.Pair (A.ΓOn U) (D.ΓOn U) (E.ΓOn U) :=
  (p.pull (.subtype U)).Γ

@[simp] theorem Pair.on_apply {E : Sheaf X} (p : A.Pair D E) (U : Set X) (s t z) :
    p.on U s t z = p z (s z) (t z) := rfl

section Scalar

variable [∀ x, Module R (A.stalk x)] [A.Linear R]

theorem res_linear (U : Set X) : (A.res U).Linear R := fun _ _ => rfl
theorem resOn_linear (h : V ⊆ U) : (A.resOn h).Linear R := fun _ _ => rfl

variable {σ : R →+* S}

theorem Map.Semilinear.ΓOn [∀ y, Module S (B.stalk y)] [B.Linear S]
    {u : A.Map f B i} (hu : u.Semilinear σ) (h : Set.MapsTo f S₁ U) :
    (u.ΓOn h).Semilinear σ :=
  Map.Semilinear.Γ (u:=u.restrict h) (fun y => hu y)

theorem Map.Semilinear.on [∀ x, Module S (D.stalk x)] [D.Linear S]
    {u : A.Hom D i} (hu : u.Semilinear σ) (U : Set X) :
    (u.on U).Semilinear σ := hu.ΓOn _

theorem Pair.Bilinear.on {E : Sheaf X} [∀ x, Module R (D.stalk x)] [D.Linear R]
    [∀ x, Module R (E.stalk x)] [E.Linear R] {p : A.Pair D E}
    (hp : p.Bilinear R) (U : Set X) : (p.on U).Bilinear R :=
  Pair.Bilinear.Γ (p:=p.pull (.subtype U)) (fun z => hp z)

end Scalar

section Local

theorem eventually_subtype {z : U} {P : U → Prop} :
    (∀ᶠ w in 𝓝 z, P w) ↔ ∀ᶠ w in 𝓝 (z : X), ∀ h, P ⟨w,h⟩ := by
  cases z
  rw [nhds_subtype_eq_comap,eventually_comap]
  exact ⟨fun h => h.mono fun _ k e => k ⟨_,e⟩ rfl,fun h => h.mono (by rintro _ k ⟨_,e⟩ rfl; exact k e)⟩

theorem restrict_good {z : U} {t} :
    (A.restrict U).Good z t ↔
      ∃ s, A.Good z s ∧ ∀ᶠ w in 𝓝 (z : X), ∀ h, s w = t ⟨w,h⟩ := by
  rw [pull_good]
  exact exists_congr fun _ => and_congr Iff.rfl eventually_subtype

theorem restrict_good_nhds {z : U} (h : U ∈ 𝓝 (z : X)) (s : ∀ x, A.stalk x) :
    (A.restrict U).Good z (fun w => s w) ↔ A.Good z s := by
  refine ⟨fun hs => ?_,fun hs => hs.pull _⟩
  obtain ⟨t,ht,e⟩ := restrict_good.mp hs
  exact ht.congr ((e.and h).mono fun _ k => k.1 k.2)

/-- Section represented by an ambient good family. -/
def ofGoodOn (A : Sheaf X) (U : Set X) (s)
    (h : ∀ x ∈ U, A.Good x s) (j : DG.Joint A.stalk s) : A.ΓOn U :=
  Γ.mk _ (fun x => (h x x.property).pull _) (j.comp _)

@[simp] theorem ofGoodOn_apply (s h j) (z : U) : A.ofGoodOn U s h j z = s z := rfl

namespace Sections

variable (t : A.ΓOn U)

open Classical in
/-- Zero extension as family, not asserting goodness away from U. -/
def pad (x : X) : A.stalk x := if h : x ∈ U then t ⟨x,h⟩ else 0

theorem pad_of_mem (hx : x ∈ U) : t.pad x = t ⟨x,hx⟩ := _root_.dite_eq_left _

@[simp] theorem pad_coe (z : U) : t.pad z = t z := t.pad_of_mem z.property

theorem pad_of_notMem (hx : x ∉ U) : t.pad x = 0 := _root_.dite_eq_right hx

theorem pad_joint : DG.Joint A.stalk t.pad := by
  obtain ⟨s,h⟩ := DG.joint_iff.mp t.joint
  refine DG.joint_iff.mpr ⟨s,fun k hk z => ?_⟩
  by_cases hz : z ∈ U
  · rw [t.pad_of_mem hz]
    exact h k hk ⟨z,hz⟩
  · rw [t.pad_of_notMem hz,map_zero]

theorem pad_good_nhds (h : U ∈ 𝓝 x) : A.Good x t.pad :=
  (restrict_good_nhds (z:=⟨x,mem_of_mem_nhds h⟩) h t.pad).mp (by
    exact (t.good _).congr (.of_forall fun z => (t.pad_coe z).symm))

theorem pad_good (hu : IsOpen U) (hx : x ∈ U) : A.Good x t.pad :=
  t.pad_good_nhds (hu.mem_nhds hx)

/-- Germwise local representative, jointly finite. -/
theorem germ_joint (z : U) :
    ∃ s, A.Good z s ∧ DG.Joint A.stalk s ∧
      ∀ᶠ w in 𝓝 (z : X), ∀ h, s w = t ⟨w,h⟩ := by
  obtain ⟨s,hs,e⟩ := restrict_good.mp (t.good z)
  obtain ⟨s',js',hs',d⟩ := hs.joint
  exact ⟨s',hs',js',(d.and e).mono fun _ h k => h.1.trans (h.2 k)⟩

end Sections

theorem realize_open (A : Sheaf X) (a : A.stalk x) :
    ∃ U : Set X, IsOpen U ∧ ∃ (h : x ∈ U) (t : A.ΓOn U), t ⟨x,h⟩ = a := by
  obtain ⟨s,hs,j,rfl⟩ := A.realize_joint a
  exact ⟨_,A.isOpen_good s,hs,A.ofGoodOn _ s (fun _ h => h) j,rfl⟩

theorem realize_open_deg (A : Sheaf X) {a : A.stalk x} (ha : (A.stalk x).Deg i a) :
    ∃ U : Set X, IsOpen U ∧ ∃ (h : x ∈ U) (t : A.ΓOn U),
      (A.ΓOn U).Deg i t ∧ t ⟨x,h⟩ = a := by
  obtain ⟨U,o,h,t,rfl⟩ := A.realize_open a
  exact ⟨U,o,h,_,DG.deg_part _ i t,ha⟩

theorem eq_local {s : A.ΓOn U} {t : A.ΓOn V}
    {hx : x ∈ U} {kx : x ∈ V} (e : s ⟨x,hx⟩ = t ⟨x,kx⟩) :
    ∀ᶠ z in 𝓝 x, ∀ h k, s ⟨z,h⟩ = t ⟨z,k⟩ := by
  obtain ⟨s',hs',d⟩ := restrict_good.mp (s.good ⟨x,hx⟩)
  obtain ⟨t',ht',f⟩ := restrict_good.mp (t.good ⟨x,kx⟩)
  have h : s' x = t' x := (d.self_of_nhds hx).trans (e.trans (f.self_of_nhds kx).symm)
  exact ((d.and f).and (hs'.eq ht' h)).mono fun _ a b c =>
    (a.1.1 b).symm.trans (a.2.trans (a.1.2 c))

theorem eq_local_open {s : A.ΓOn U} {t : A.ΓOn V}
    (hx : U ∈ 𝓝 x) (kx : V ∈ 𝓝 x)
    (e : s ⟨x,mem_of_mem_nhds hx⟩ = t ⟨x,mem_of_mem_nhds kx⟩) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ (h : W ⊆ U) (k : W ⊆ V), A.resOn h s = A.resOn k t := by
  obtain ⟨W,h,o,m⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hx kx) (eq_local e))
  exact ⟨W,o,m,fun _ z => (h z).1.1,fun _ z => (h z).1.2,Γ.ext fun z => (h z.property).2 _ _⟩

end Local

theorem toPull_Γ_bijective (A : Sheaf X) (f : CMap Y X)
    (hf : IsInducing f) (surj : Function.Surjective f) :
    Function.Bijective (A.toPull f).Γ := by
  refine ⟨(A.toPull_bijective f).injective.Γ_of_surjective surj,
    DG.Hom.surjective_of_deg _ ?_⟩
  intro i t dt
  have loc (x : X) : ∃ s, A.Good x s ∧
      ∀ᶠ z in 𝓝 x, ∀ y, (e : f y = z) → A.move e (t y) = s z := by
    obtain ⟨y,rfl⟩ := surj x
    obtain ⟨s,hs,e⟩ := t.good y
    rw [hf.nhds_eq_comap,eventually_comap] at e
    exact ⟨_,hs,e.mono (by rintro _ h w rfl; exact (h w rfl).symm)⟩
  choose s hs e using loc
  refine ⟨Γ.mk (fun x => s x x) ?_ ?_,Γ.ext fun y => ((e (f y)).self_of_nhds y rfl).symm⟩
  · intro x
    refine (hs x).congr ((e x).mono fun z hz => ?_)
    obtain ⟨y,rfl⟩ := surj z
    exact (hz y rfl).symm.trans ((e _).self_of_nhds y rfl)
  · apply DG.joint_of_deg i
    intro x
    obtain ⟨y,rfl⟩ := surj x
    rw [← (e (f y)).self_of_nhds y rfl]
    exact (Γ.deg_iff _).mp dt y

theorem Map.Bijective.Γ_of_inducing {u : A.Map f B i} (h : u.Bijective)
    (hf : IsInducing f) (surj : Function.Surjective f) : Function.Bijective u.Γ :=
  (show u.adjoint.Bijective from h).Γ.comp (A.toPull_Γ_bijective f hf surj)

theorem res_univ_bijective (A : Sheaf X) : Function.Bijective (A.res Set.univ) :=
  A.toPull_Γ_bijective _ .subtypeVal (fun x => ⟨⟨x,trivial⟩,rfl⟩)

theorem Map.ΓOn_bijective (u : A.Map f B i) (h : Set.MapsTo f S₁ U)
    (hf : IsInducing (f.restrict h)) (surj : Set.SurjOn f S₁ U)
    (hu : ∀ y ∈ S₁, Function.Bijective (u y)) :
    Function.Bijective (u.ΓOn h) :=
  (show (u.restrict h).Bijective from fun y => hu y y.property).Γ_of_inducing hf (by
    intro x
    obtain ⟨y,hy,e⟩ := surj x.property
    exact ⟨⟨y,hy⟩,Subtype.ext e⟩)

theorem toPull_ΓOn_bijective (A : Sheaf X) (f : CMap Y X) (hf : IsInducing f)
    (h : Set.MapsTo f S₁ U) (surj : Set.SurjOn f S₁ U) :
    Function.Bijective ((A.toPull f).ΓOn h) :=
  (A.toPull f).ΓOn_bijective h
    (.of_comp (f.restrict h).continuous continuous_subtype_val (hf.comp .subtypeVal))
    surj (fun _ _ => Function.bijective_id)

theorem eval_bijective (A : Sheaf X) [Subsingleton X] (x : X) :
    Function.Bijective (A.eval x) := by
  refine ⟨fun s t e => Γ.ext fun y => Subsingleton.elim x y ▸ e,fun a => ?_⟩
  obtain ⟨s,hs,j,rfl⟩ := A.realize_joint a
  exact ⟨Γ.mk s (fun y => Subsingleton.elim x y ▸ hs) j,rfl⟩

theorem eval_surjective_of_discrete (A : Sheaf X) [DiscreteTopology X] (x : X) :
    Function.Surjective (A.eval x) := by
  intro a
  obtain ⟨s,hs,j,rfl⟩ := A.realize_joint a
  refine ⟨Γ.mk s (fun y => ?_) j,rfl⟩
  obtain ⟨t,ht,e⟩ := A.realize (s y)
  exact ht.congr (by simp [e])

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
