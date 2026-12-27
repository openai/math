module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Map.Here
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Sub

/-!
# Subcomplexes of sheaves

Finite lattice operations are pointwise. Image makes sense over arbitrary
maps of spaces (image of pullback); comap and kernel here are over the identity.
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

/-- A subsheaf: stalkwise subcomplexes, open in the étale space. -/
structure Sub (A : Sheaf X) where
  at_ (x : X) : (A.stalk x).Sub
  stable' {x : X} {w} : A.Good x w → w x ∈ at_ x → ∀ᶠ z in 𝓝 x, w z ∈ at_ z

namespace Sub

instance : DFunLike A.Sub X (fun x => (A.stalk x).Sub) where
  coe := at_
  coe_injective := by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

variable {s t : A.Sub}

@[simp] theorem at_eq : s.at_ = ⇑s := rfl

@[simp] theorem mk_apply (f : ∀ x, (A.stalk x).Sub) (h z) : mk f h z = f z := rfl

@[ext] theorem ext (h : ∀ x, s x = t x) : s = t := DFunLike.ext _ _ h

instance : PartialOrder A.Sub := PartialOrder.lift _ DFunLike.coe_injective

theorem le_def : s ≤ t ↔ ∀ x, s x ≤ t x := Iff.rfl

variable (s)

theorem stable {w} (h : A.Good x w) (m : w x ∈ s x) :
    ∀ᶠ z in 𝓝 x, w z ∈ s z := s.stable' h m

theorem realize {a} (ha : a ∈ s x) :
    ∃ w, A.Good x w ∧ (∀ z, w z ∈ s z) ∧ w x = a := by
  classical
  obtain ⟨w,h,rfl⟩ := A.realize a
  refine ⟨fun z => if w z ∈ s z then w z else 0,
    h.congr ((s.stable h ha).mono fun _ m => (_root_.ite_eq_left m).symm), ?_, _root_.ite_eq_left ha⟩
  intro z
  by_cases w z ∈ s z <;> simp [*]

/-- The subsheaf itself. -/
@[instance_reducible] def sheaf : Sheaf X where
  stalk x := (s x).dg
  Good x w := A.Good x (fun z => w z)
  good_congr h e := h.congr (e.mono fun _ => congrArg Subtype.val)
  good_eventually h := h.eventually
  good_zero := A.good_zero
  good_add h k := h.add k
  good_neg h := h.neg
  good_part h := h.part
  good_d h := h.d
  separated h e := (h.eq_zero (congrArg Subtype.val e)).mono fun _ h => Subtype.ext h
  realize a := by
    obtain ⟨w,h,m,e⟩ := s.realize a.prop
    exact ⟨fun z => ⟨w z,m z⟩,h,Subtype.ext e⟩
  bdd := A.bdd.imp fun _ h z => (s z).ge (h z)

instance : CoeOut (s.sheaf.stalk x) (A.stalk x) := ⟨Subtype.val⟩

theorem sheaf_good {w} : s.sheaf.Good x w ↔ A.Good x (fun z => w z) := Iff.rfl

@[instance_reducible] def ι : s.sheaf.Hom A := ⟨fun x => (s x).ι,fun h => h⟩

theorem ι_stalk (z) : s.ι z = (s z).ι := rfl

@[simp] theorem ι_apply (z a) : s.ι.here z a = (a : A.stalk z) := rfl

theorem injective_ι : s.ι.Injective := fun z => (s z).injective_ι

theorem ge (h : A.GE i) : s.sheaf.GE i := fun z => (s z).ge (h z)
theorem le (h : A.LE i) : s.sheaf.LE i := fun z => (s z).le (h z)

@[simp] theorem coe_zero (z) : ((0 : s.sheaf.stalk z) : A.stalk z) = 0 := rfl

variable {s}
@[ext] theorem stalk_ext {a b : s.sheaf.stalk x} (e : (a : A.stalk x) = b) :
    a = b := Subtype.ext e

section
variable (a b : s.sheaf.stalk x)

@[simp] theorem coe_add : ((a+b : s.sheaf.stalk x) : A.stalk x) =
    (a : A.stalk x) + (b : A.stalk x) := rfl
@[simp] theorem coe_neg : ((-a : s.sheaf.stalk x) : A.stalk x) = -(a : A.stalk x) := rfl
@[simp] theorem coe_sub : ((a-b : s.sheaf.stalk x) : A.stalk x) =
    (a : A.stalk x) - (b : A.stalk x) := rfl
@[simp] theorem coe_nsmul (n : ℕ) :
    ((n • a : s.sheaf.stalk x) : A.stalk x) = n • (a : A.stalk x) := rfl

@[simp] theorem coe_d :
    ((s.sheaf.stalk x).d a : A.stalk x) = (A.stalk x).d a := rfl
@[simp] theorem coe_part (i) :
    ((s.sheaf.stalk x).part i a : A.stalk x) = (A.stalk x).part i a := rfl
@[simp] theorem coe_odd :
    ((s.sheaf.stalk x).odd a : A.stalk x) = (A.stalk x).odd a := DG.Sub.coe_odd _
@[simp] theorem coe_par (i) :
    ((s.sheaf.stalk x).par i a : A.stalk x) = (A.stalk x).par i a := DG.Sub.coe_par ..
@[simp] theorem coe_tw (i) : ((tw i a : s.sheaf.stalk x) : A.stalk x) = tw i (a : A.stalk x) :=
  map_tw (s.ι x) ..
@[simp] theorem coe_sum {I : Type*} (t : Finset I) (w : I → s.sheaf.stalk x) :
    ((∑ i ∈ t, w i : s.sheaf.stalk x) : A.stalk x) = ∑ i ∈ t, (w i : A.stalk x) :=
  map_sum (s.ι x) ..

theorem deg_iff : (s.sheaf.stalk x).Deg i a ↔ (A.stalk x).Deg i a := DG.Sub.dg_deg
theorem cycle_iff : (s.sheaf.stalk x).Cycle a ↔ (A.stalk x).Cycle a := DG.Sub.dg_cycle

end

class Linear (s : A.Sub) (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)] : Prop where
  stalk (x : X) : (s x).Linear R

instance : s.Linear ℤ := ⟨fun _ => inferInstance⟩

section

variable [m : ∀ x, Module R (A.stalk x)] [s.Linear R]

instance {n : Module R (A.stalk x)} [e : Same (m x) n] :
    @DG.Sub.Linear _ (s x) R _ n := by
  obtain rfl := e.eq
  exact Linear.stalk x

instance : Module R (s.sheaf.stalk x) :=
  (inferInstance : Module R ((s x).dg))

@[simp] theorem coe_smul (r : R) (a : s.sheaf.stalk x) :
    ((r • a : s.sheaf.stalk x) : A.stalk x) = r • (a : A.stalk x) := rfl

instance [A.Linear R] : s.sheaf.Linear R where
  stalk x := (inferInstance : (s x).dg.Linear R)
  smul h r := ((s.sheaf_good).mp h).smul r

variable (s R)
theorem ι_linear : s.ι.Linear R := fun _ _ _ => rfl

end

/-- If a family of candidate subcomplexes is not necessarily open,
take its interior. -/
def inner (p : ∀ x, (A.stalk x).Sub) : A.Sub where
  at_ x := {
    carrier := { a | ∃ w, A.Good x w ∧ (∀ᶠ z in 𝓝 x, w z ∈ p z) ∧ w x = a }
    zero_mem' := ⟨_,A.good_zero _,.of_forall fun _ => DG.Sub.zero_mem _,rfl⟩
    add_mem' := by
      rintro _ _ ⟨u,h,m,rfl⟩ ⟨v,k,n,rfl⟩
      exact ⟨_,h.add k,(m.and n).mono fun _ a => DG.Sub.add_mem _ a.1 a.2,rfl⟩
    neg_mem' := by
      rintro _ ⟨u,h,m,rfl⟩
      exact ⟨_,h.neg,m.mono fun _ => DG.Sub.neg_mem _,rfl⟩
    d_mem' := by
      rintro _ ⟨u,h,m,rfl⟩
      exact ⟨_,h.d,m.mono fun _ => DG.Sub.d_mem _,rfl⟩
    part_mem' := by
      rintro _ ⟨u,h,m,rfl⟩ i
      exact ⟨_,h.part i,m.mono fun _ a => DG.Sub.part_mem _ a i,rfl⟩ }
  stable' {x w} h hw := by
    obtain ⟨u,k,m,e⟩ := hw
    filter_upwards [k.eventually,m.eventually_nhds,k.eq h e] with z k m e using ⟨u,k,m,e⟩

section

variable (p : ∀ x, (A.stalk x).Sub)

theorem inner_le (z) : inner p z ≤ p z := by
  rintro _ ⟨_,_,m,rfl⟩
  exact m.self_of_nhds

theorem le_inner : s ≤ inner p ↔ ∀ z, s z ≤ p z := by
  refine ⟨fun h z => (h z).trans (inner_le p z), ?_⟩
  intro h z a ha
  obtain ⟨w,k,m,rfl⟩ := s.realize ha
  exact ⟨w,k,.of_forall fun z => h z (m z),rfl⟩

theorem mem_inner {w} (h : A.Good x w) :
    w x ∈ inner p x ↔ ∀ᶠ z in 𝓝 x, w z ∈ p z :=
  ⟨fun m => ((inner p).stable h m).mono fun _ a => inner_le p _ a,fun m => ⟨_,h,m,rfl⟩⟩

instance [∀ x, Module R (A.stalk x)] [A.Linear R] [∀ x, (p x).Linear R] :
    (inner p).Linear R where
  stalk x := ⟨by
    rintro r _ ⟨w,k,m,rfl⟩
    exact ⟨_, k.smul r, m.mono fun z => (p z).smul_mem r, rfl⟩⟩

/-- Build a subsheaf by showing that its inner part already covers. -/
@[instance_reducible] def ofInner (h : ∀ x, p x ≤ inner p x) : A.Sub where
  at_ := p
  stable' hw m := (mem_inner p hw).mp (h _ m)

end

section Lattice

instance : Top A.Sub := ⟨⟨fun _ => ⊤,fun _ _ => .of_forall fun _ => DG.Sub.mem_top⟩⟩
instance : Bot A.Sub := ⟨⟨fun _ => ⊥,fun h m => h.eq_zero m⟩⟩

instance : Min A.Sub :=
  ⟨fun s t => ⟨fun x => s x ⊓ t x,fun h m => (s.stable h m.1).and (t.stable h m.2)⟩⟩

instance : Max A.Sub :=
  ⟨fun s t => ofInner (fun x => s x ⊔ t x) (fun x => sup_le
    ((le_inner _ (s:=s)).mpr (fun _ => le_sup_left) x)
    ((le_inner _ (s:=t)).mpr (fun _ => le_sup_right) x))⟩

instance : SupSet A.Sub :=
  ⟨fun F => ofInner (fun x => ⨆ s ∈ F, s x) (fun x => iSup₂_le fun s h =>
    ((le_inner _ (s:=s)).mpr (fun _ => le_iSup₂ (f:=fun t (_ : t ∈ F) => t _) s h) x))⟩

instance : InfSet A.Sub :=
  ⟨fun F => inner (fun x => ⨅ s ∈ F, s x)⟩

instance : CompleteLattice A.Sub where
  sup := max
  inf := min
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k x := sup_le (h x) (k x)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k x := le_inf (h x) (k x)
  le_top _ _ := le_top
  bot_le _ _ := bot_le
  isLUB_sSup F :=
    ⟨fun s h x => le_iSup₂ (f:=fun t (_ : t ∈ F) => t x) s h,
     fun _ h x => iSup₂_le fun _ k => h k x⟩
  isGLB_sInf F :=
    ⟨fun s h x => (inner_le _ x).trans (iInf₂_le (f:=fun t (_ : t ∈ F) => t x) s h),
     fun _ h => (le_inner _).mpr fun x => le_iInf₂ fun _ k => h k x⟩

instance : IsModularLattice A.Sub where
  sup_inf_le_assoc_of_le t _ h x := (sup_inf_assoc_of_le (t x) (h x)).le

@[simp] theorem top_apply (x : X) : (⊤ : A.Sub) x = ⊤ := rfl
@[simp] theorem bot_apply (x : X) : (⊥ : A.Sub) x = ⊥ := rfl
@[simp] theorem inf_apply (s t : A.Sub) (z) : (s ⊓ t) z = s z ⊓ t z := rfl
@[simp] theorem sup_apply (s t : A.Sub) (z) : (s ⊔ t) z = s z ⊔ t z := rfl

variable {I : Sort*}

theorem iInf_def (p : I → A.Sub) : (⨅ i, p i) = inner (fun z => ⨅ i, p i z) := by
  refine le_antisymm ((le_inner _).mpr fun z => le_iInf fun i => iInf_le p i z) ?_
  exact le_iInf fun i z => (inner_le _ z).trans (iInf_le (fun i => p i z) i)

@[simp] theorem iSup_apply (p : I → A.Sub) (z) : (⨆ i, p i) z = ⨆ i, p i z := iSup_range

@[simp] theorem iInf_apply [Finite I] (p : I → A.Sub) (z) : (⨅ i, p i) z = ⨅ i, p i z := by
  rw [iInf_def]
  refine le_antisymm (inner_le _ _) (fun a ha => ?_)
  obtain ⟨w,h,rfl⟩ := A.realize a
  exact (mem_inner _ h).mpr ((eventually_all.2 fun i =>
    (p i).stable h (DG.Sub.mem_iInf.mp ha i)).mono fun _ => DG.Sub.mem_iInf.mpr)

variable [∀ x, Module R (A.stalk x)]

instance : (⊤ : A.Sub).Linear R := ⟨by simp; intros; infer_instance⟩
instance : (⊥ : A.Sub).Linear R := ⟨by simp; intros; infer_instance⟩

instance [s.Linear R] [t.Linear R] : (s ⊓ t).Linear R :=
  ⟨by simp; intros; infer_instance⟩
instance [s.Linear R] [t.Linear R] : (s ⊔ t).Linear R :=
  ⟨by simp; intros; infer_instance⟩

variable (p : I → A.Sub) [∀ i, (p i).Linear R]

instance : (⨆ i, p i).Linear R := ⟨by simp; intros; infer_instance⟩

instance [A.Linear R] : (⨅ i, p i).Linear R := by
  rw [iInf_def]
  infer_instance

end Lattice
end Sub

namespace Map

/-- Restrict to a subcomplex of the codomain. -/
def codRestrict (u : A.Map f B i) (t : B.Sub) (h : ∀ y a, u y a ∈ t y) :
    A.Map f t.sheaf i where
  at_ y := (u y).codRestrict (t y) (h y)
  good' k := u.good k

@[simp] theorem coe_codRestrict (u : A.Map f B i) (t : B.Sub) (h y a) :
    ((u.codRestrict t h).getHere y a : B.stalk y) = u y a := rfl

def Maps (u : A.Map f B i) (s : A.Sub) (t : B.Sub) : Prop :=
  ∀ y a, a ∈ s (f y) → u y a ∈ t y

def subMap (u : A.Map f B i) (s : A.Sub) (t : B.Sub) (h : u.Maps s t) :
    s.sheaf.Map f t.sheaf i :=
  (u.composeRight s.ι).codRestrict t fun y a => h y _ a.prop

@[simp] theorem coe_subMap (u : A.Map f B i) (s : A.Sub) (t : B.Sub) (h y a) :
    ((u.subMap s t h).getHere y a : B.stalk y) = u y a := rfl

variable [∀ x, Module R (A.stalk x)] [∀ y, Module S (B.stalk y)]
    {σ : R →+* S} {u : A.Map f B i}

theorem Semilinear.codRestrict (hu : u.Semilinear σ) (t : B.Sub) [t.Linear S] (h) :
    (u.codRestrict t h).Semilinear σ :=
  fun y r a => Subtype.ext (hu y r a)

theorem Semilinear.subMap (hu : u.Semilinear σ) (s : A.Sub) (t : B.Sub)
    [s.Linear R] [t.Linear S] (h) :
    (u.subMap s t h).Semilinear σ :=
  fun y r a => Subtype.ext (hu y r a)

end Map

namespace Pair

variable {E : Sheaf X}

def codRestrict (p : A.Pair D E) (v : E.Sub) (h : ∀ x a b, p x a b ∈ v x) :
    A.Pair D v.sheaf where
  at_ x := (p x).codRestrict (v x) (h x)
  good' hw hk := p.good hw hk

@[simp] theorem coe_codRestrict (p : A.Pair D E) (v : E.Sub) (h z a b) :
    (p.codRestrict v h z a b : E.stalk z) = p z a b := rfl

def Maps (p : A.Pair D E) (s : A.Sub) (t : D.Sub) (v : E.Sub) : Prop :=
  ∀ x, ∀ a ∈ s x, ∀ b ∈ t x, p x a b ∈ v x

def subPair (p : A.Pair D E) (s : A.Sub) (t : D.Sub) (v : E.Sub) (h : p.Maps s t v) :
    s.sheaf.Pair t.sheaf v.sheaf :=
  (p.comp s.ι t.ι).codRestrict v fun x a b => h x _ a.prop _ b.prop

@[simp] theorem coe_subPair (p : A.Pair D E) (s : A.Sub) (t : D.Sub) (v : E.Sub) (h z a b) :
    (p.subPair s t v h z a b : E.stalk z) = p z a b := rfl

variable [∀ x, Module R (A.stalk x)] [∀ x, Module R (D.stalk x)] [∀ x, Module R (E.stalk x)]
    {p : A.Pair D E}

theorem Bilinear.codRestrict (hp : p.Bilinear R) (v : E.Sub) [v.Linear R] (h) :
    (p.codRestrict v h).Bilinear R :=
  fun x => (hp x).codRestrict (v x) (h x)

theorem Bilinear.subPair (hp : p.Bilinear R) (s : A.Sub) (t : D.Sub) (v : E.Sub)
    [s.Linear R] [t.Linear R] [v.Linear R] (h) : (p.subPair s t v h).Bilinear R :=
  (hp.comp (s.ι_linear R) (t.ι_linear R)).codRestrict v (fun x a b => h x _ a.prop _ b.prop)

end Pair

namespace Sub

variable {s t : A.Sub}

def inclusion (h : s ≤ t) : s.sheaf.Hom t.sheaf :=
  s.ι.codRestrict t fun x a => h x a.prop

@[simp] theorem coe_inclusion (h : s ≤ t) (z a) :
    ((inclusion h).here z a : A.stalk z) = a := rfl

theorem injective_inclusion (h : s ≤ t) : (inclusion h).Injective :=
  fun x => DG.Sub.injective_inclusion (h x)

theorem inclusion_linear (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)]
    [s.Linear R] [t.Linear R] (h : s ≤ t) :
    (inclusion h).Linear R := fun _ _ _ => rfl

/-- Image, taken from the pullback of s. -/
@[instance_reducible] def map (u : A.Map f B i) (s : A.Sub) : B.Sub where
  at_ y := (s (f y)).map (u y)
  stable' {y w} h m := by
    obtain ⟨a,ha,e⟩ := m
    obtain ⟨v,k,n,rfl⟩ := s.realize ha
    exact ((u.good k).eq h e).mono fun z hz => ⟨_,n (f z),hz⟩

/-- Inverse image, for maps over the identity. -/
@[instance_reducible] def comap (u : A.Hom D i) (v : D.Sub) : A.Sub where
  at_ x := (v x).comap (u x)
  stable' h m := v.stable (u.good h) m

@[simp] theorem map_apply (u : A.Map f B i) (s : A.Sub) (y) :
    s.map u y = (s (f y)).map (u y) := rfl

@[simp] theorem comap_apply (u : A.Hom D i) (v : D.Sub) (z) :
    v.comap u z = (v z).comap (u.here z) := rfl

section
variable {u : A.Map f B i} {q : B.Sub}

theorem map_le : s.map u ≤ q ↔ u.Maps s q :=
  forall_congr' fun _ => DG.Sub.map_le

theorem map_mono (h : s ≤ t) : s.map u ≤ t.map u :=
  fun y => DG.Sub.map_mono (h (f y))

@[simp] theorem map_bot : map u ⊥ = ⊥ :=
  ext fun _ => DG.Sub.map_bot

theorem map_sup : (s ⊔ t).map u = s.map u ⊔ t.map u :=
  ext fun _ => DG.Sub.map_sup

theorem map_iSup {I : Sort*} (p : I → A.Sub) :
    (⨆ i, p i).map u = ⨆ i, (p i).map u :=
  ext fun _ => by simp [DG.Sub.map_iSup]

theorem map_compose (v : B.Map g C j) :
    s.map (v.compose u) = (s.map u).map v :=
  ext fun z => DG.Sub.map_compose (v z)

theorem semilinear_map [∀ x, Module R (A.stalk x)] [∀ y, Module S (B.stalk y)]
    [s.Linear R] {σ : R →+* S} (hu : u.Semilinear σ) (e : Function.Surjective σ) :
    (s.map u).Linear S :=
  ⟨fun y => DG.Sub.semilinear_map (s:=s (f y)) (hu y) e⟩

theorem linear_map [∀ x, Module R (A.stalk x)] [∀ y, Module R (B.stalk y)]
    [s.Linear R] (hu : u.Linear R) :
    (s.map u).Linear R := semilinear_map hu fun r => ⟨r,rfl⟩

theorem map_inf (h : u.Injective) : (s ⊓ t).map u = s.map u ⊓ t.map u :=
  ext fun y => DG.Sub.map_inf (h y)

end

variable {v w : D.Sub} {u : A.Hom D i}

theorem map_le_iff_le_comap : s.map u ≤ v ↔ s ≤ v.comap u :=
  forall_congr' fun _ => DG.Sub.map_le_iff_le_comap

theorem gc (u : A.Hom D i) : GaloisConnection (map u) (comap u) :=
  fun _ _ => map_le_iff_le_comap

theorem comap_mono (h : v ≤ w) : v.comap u ≤ w.comap u := (gc u).monotone_u h
theorem le_comap_map : s ≤ (s.map u).comap u := (gc u).le_u_l _
theorem map_comap_le : (v.comap u).map u ≤ v := (gc u).l_u_le _

@[simp] theorem comap_top : comap u ⊤ = ⊤ := (gc u).u_top
theorem comap_inf : (v ⊓ w).comap u = v.comap u ⊓ w.comap u := (gc u).u_inf

theorem comap_iInf {I : Sort*} (p : I → D.Sub) :
    (⨅ i, p i).comap u = ⨅ i, (p i).comap u := (gc u).u_iInf

@[simp] theorem comap_id : s.comap A.id = s := rfl
@[simp] theorem map_id : s.map A.id = s := ext fun _ => DG.Sub.map_id

theorem comap_compose {E : Sheaf X} (p : D.Hom E j) (q : E.Sub) :
    q.comap (p.compose u) = (q.comap p).comap u := rfl

theorem map_inf_comap :
    (s ⊓ v.comap u).map u = s.map u ⊓ v :=
  ext fun _ => DG.Sub.map_inf_comap

theorem comap_sup_map :
    (v ⊔ s.map u).comap u = v.comap u ⊔ s :=
  ext fun _ => DG.Sub.comap_sup_map

theorem linear_comap [∀ x, Module R (A.stalk x)] [∀ x, Module S (D.stalk x)]
    [v.Linear S] {σ : R →+* S} (hu : u.Semilinear σ) : (v.comap u).Linear R :=
  ⟨fun x => DG.Sub.linear_comap (u:=v x) (hu x)⟩

end Sub

namespace Map

@[instance_reducible] def ker (u : A.Hom D i) : A.Sub where
  at_ x := (u x).ker
  stable' h m := (u.good h).eq_zero m

@[simp] theorem ker_apply (u : A.Hom D i) (z) : u.ker z = (u.here z).ker := rfl

theorem ker_eq_bot {u : A.Hom D i} : u.ker = ⊥ ↔ u.Injective := by
  rw [DFunLike.ext_iff]
  exact forall_congr' fun _ => DG.Hom.ker_eq_bot

theorem Semilinear.linear_ker [∀ x, Module R (A.stalk x)] [∀ x, Module S (D.stalk x)]
    {σ : R →+* S} {u : A.Hom D i} (hu : u.Semilinear σ) : u.ker.Linear R :=
  ⟨fun x => (hu x).linear_ker⟩

@[instance_reducible] def range (u : A.Map f B i) : B.Sub where
  at_ y := (u y).range
  stable' h m := by
    obtain ⟨a,e⟩ := m
    obtain ⟨w,_,_,d⟩ := u.realize_lift h e
    exact d.mono fun _ k => ⟨_,k⟩

@[simp] theorem range_apply (u : A.Map f B i) (y) : u.range y = (u y).range := rfl

variable {u : A.Map f B i}

theorem range_eq_top : u.range = ⊤ ↔ u.Surjective := by
  rw [DFunLike.ext_iff]
  exact forall_congr' fun _ => DG.Hom.range_eq_top

theorem range_le {t : B.Sub} : u.range ≤ t ↔ ∀ y a, u y a ∈ t y :=
  forall_congr' fun _ => DG.Hom.range_le

def rangeRestrict (u : A.Map f B i) : A.Map f u.range.sheaf i :=
  u.codRestrict _ fun _ a => ⟨a,rfl⟩

@[simp] theorem coe_rangeRestrict (u : A.Map f B i) (y a) :
    (u.rangeRestrict.getHere y a : B.stalk y) = u y a := rfl

theorem rangeRestrict_surjective (u : A.Map f B i) : u.rangeRestrict.Surjective :=
  fun y => (u y).rangeRestrict_surjective

theorem Linear.linear_range [∀ x, Module R (A.stalk x)] [∀ y, Module R (B.stalk y)]
    (hu : u.Linear R) : u.range.Linear R :=
  ⟨fun y => DG.Hom.Linear.linear_range (hu y)⟩

end Map

namespace Sub

variable {s t : A.Sub} {v w : D.Sub} {u : A.Hom D i}

@[simp] theorem map_top (u : A.Map f B i) : map u ⊤ = u.range :=
  ext fun _ => DG.Sub.map_top

@[simp] theorem comap_bot : comap u ⊥ = u.ker := rfl

theorem map_comap : (v.comap u).map u = u.range ⊓ v :=
  ext fun _ => DG.Sub.map_comap
theorem comap_map : (s.map u).comap u = u.ker ⊔ s :=
  ext fun _ => DG.Sub.comap_map

theorem comap_map_of_injective (h : u.Injective) : (s.map u).comap u = s :=
  ext fun x => DG.Sub.comap_map_of_injective (h x)

theorem map_comap_of_surjective (h : u.Surjective) : (v.comap u).map u = v :=
  ext fun x => DG.Sub.map_comap_of_surjective (h x)

theorem comap_sup (h : u.Surjective) : (v ⊔ w).comap u = v.comap u ⊔ w.comap u :=
  ext fun x => DG.Sub.comap_sup (h x)

@[simp] theorem range_ι (s : A.Sub) : s.ι.range = s :=
  ext fun x => DG.Sub.range_ι (s x)

@[simp] theorem comap_ι (s : A.Sub) : s.comap s.ι = ⊤ :=
  ext fun x => DG.Sub.comap_ι (s x)

instance [∀ x, Module R (A.stalk x)] [s.Linear R] [t.Linear R] :
    (s.comap t.ι).Linear R := linear_comap (t.ι_linear R)

instance [∀ x, Module R (A.stalk x)] [s.Linear R] {q : s.sheaf.Sub} [q.Linear R] :
    (q.map s.ι).Linear R := linear_map (s.ι_linear R)

@[instance_reducible] def pull (s : A.Sub) (f : CMap Y X) : (A.pull f).Sub where
  at_ y := s (f y)
  stable' {y w} h m := by
    obtain ⟨v,k,e⟩ := h
    have m' : v (f y) ∈ s (f y) := e.self_of_nhds.symm ▸ m
    exact (e.and ((f.tendsto y).eventually (s.stable k m'))).mono
      fun _ h => h.1 ▸ h.2

theorem pull_apply (s : A.Sub) (f : CMap Y X) (y) : s.pull f y = s (f y) := rfl

theorem map_toPull (s : A.Sub) (f : CMap Y X) : s.map (A.toPull f) = s.pull f :=
  ext fun _ => DG.Sub.map_id

theorem pull_mono (h : s ≤ t) : s.pull f ≤ t.pull f := fun y => h (f y)

@[simp] theorem pull_top : pull (⊤ : A.Sub) f = ⊤ := rfl
@[simp] theorem pull_bot : pull (⊥ : A.Sub) f = ⊥ := rfl
@[simp] theorem pull_inf : (s ⊓ t).pull f = s.pull f ⊓ t.pull f := rfl
@[simp] theorem pull_sup : (s ⊔ t).pull f = s.pull f ⊔ t.pull f := rfl

theorem pull_iSup {I : Sort*} (s : I → A.Sub) :
    (⨆ i, s i).pull f = ⨆ i, (s i).pull f := by
  simp_rw [← map_toPull]
  exact map_iSup s

instance [m : ∀ x, Module R (A.stalk x)] [s.Linear R]
    {n : ∀ y, Module R ((A.pull f).stalk y)} [e : Same (fun y => m (f y)) n] :
    @Linear _ _ _ (s.pull f) R _ n := by
  obtain rfl := e.eq
  exact ⟨fun y => (inferInstance : (s (f y)).Linear R)⟩

/-- Identification on the nose on stalks. -/
def pullComparison (s : A.Sub) (f : CMap Y X) :
    (s.sheaf.pull f).Hom (s.pull f).sheaf :=
  (s.ι.pull f).codRestrict (s.pull f) (fun _ a => a.prop)

@[simp] theorem pullComparison_apply (s : A.Sub) (f : CMap Y X) (y a) :
    (s.pullComparison f).here y a = a := rfl

theorem pullComparison_bijective : (s.pullComparison f).Bijective :=
  fun _ => Function.bijective_id

theorem pull_sheaf_good {y w} :
    (s.pull f).sheaf.Good y w ↔ (s.sheaf.pull f).Good y w :=
  (s.pullComparison f).good_iff pullComparison_bijective.injective

/-- Subcomplex of global sections. -/
def Γ (s : A.Sub) : A.Γ.Sub where
  carrier := { w | ∀ x, w x ∈ s x }
  zero_mem' x := (s x).zero_mem
  add_mem' h k x := (s x).add_mem (h x) (k x)
  neg_mem' h x := (s x).neg_mem (h x)
  d_mem' _ h x := (s x).d_mem (h x)
  part_mem' _ h i x := (s x).part_mem (h x) i

theorem mem_Γ {w : A.Γ} : w ∈ s.Γ ↔ ∀ x, w x ∈ s x := Iff.rfl

instance [∀ x, Module R (A.stalk x)] [A.Linear R] [s.Linear R] : s.Γ.Linear R :=
  ⟨fun r _ h x => (s x).smul_mem r (h x)⟩

theorem Γ_mono (h : s ≤ t) : s.Γ ≤ t.Γ := fun _ k x => h x (k x)

@[simp] theorem Γ_top : (⊤ : A.Sub).Γ = ⊤ := DG.Sub.ext fun _ => by simp [mem_Γ]

@[simp] theorem Γ_bot : (⊥ : A.Sub).Γ = ⊥ :=
  DG.Sub.ext fun _ => by simp [mem_Γ,DFunLike.ext_iff (F:=A.Γ)]

@[simp] theorem Γ_inf : (s ⊓ t).Γ = s.Γ ⊓ t.Γ :=
  DG.Sub.ext fun _ => forall_and

theorem Γ_comap : (v.comap u).Γ = v.Γ.comap u.Γ := rfl

theorem map_Γ_le (u : A.Map f B i) : s.Γ.map u.Γ ≤ (s.map u).Γ :=
  DG.Sub.map_le.mpr fun _ h y => DG.Sub.map_mem (h (f y))

theorem Γ_iInf {I : Sort*} (s : I → A.Sub) : (⨅ i, s i).Γ = ⨅ i, (s i).Γ := by
  refine le_antisymm (le_iInf fun i => Γ_mono (iInf_le s i)) ?_
  intro w h
  rw [iInf_def,mem_Γ]
  exact fun x => (mem_inner _ (w.good x)).mpr (.of_forall fun z =>
    DG.Sub.mem_iInf.mpr fun i => DG.Sub.mem_iInf.mp h i z)

theorem Γ_eq_range (s : A.Sub) : s.Γ = s.ι.Γ.range :=
  le_antisymm
    (fun w h => s.injective_ι.lift_Γ w fun x => ⟨⟨_,h x⟩,rfl⟩)
    (DG.Hom.range_le.mpr fun w x => (w x).prop)

def ΓComparison (s : A.Sub) : s.sheaf.Γ.Hom s.Γ.dg :=
  s.ι.Γ.codRestrict _ fun w x => (w x).prop

@[simp] theorem coe_ΓComparison (w) :
    (s.ΓComparison w : A.Γ) = s.ι.Γ w := rfl

theorem ΓComparison_bijective : Function.Bijective s.ΓComparison := by
  refine ⟨fun _ _ e => s.injective_ι.Γ (congrArg Subtype.val e),?_⟩
  rintro ⟨w,h⟩
  rw [Γ_eq_range] at h
  obtain ⟨u,e⟩ := h
  exact ⟨u,Subtype.ext e⟩

theorem ΓComparison_linear [∀ x, Module R (A.stalk x)] [A.Linear R] [s.Linear R] :
    s.ΓComparison.Linear R := fun _ _ => rfl

abbrev ΓOn (s : A.Sub) (U : Set X) : (A.ΓOn U).Sub := (s.pull (.subtype U)).Γ

theorem mem_ΓOn {U : Set X} {w : A.ΓOn U} :
    w ∈ s.ΓOn U ↔ ∀ z : U, w z ∈ s z := Iff.rfl

theorem ΓOn_eq_range (s : A.Sub) (U : Set X) : s.ΓOn U = (s.ι.on U).range :=
  le_antisymm
    (fun w h =>
      (show (s.ι.pull (.subtype U)).Injective from fun x => s.injective_ι x).lift_Γ w
        (fun x => ⟨⟨_,h x⟩,rfl⟩))
    (DG.Hom.range_le.mpr fun w x => (w x).prop)

end Sub

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
