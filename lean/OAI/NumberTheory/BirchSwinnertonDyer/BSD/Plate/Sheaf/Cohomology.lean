module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# Cohomology sheaves

The sheaf `A.H` has stalks the cohomology DGs. Quasi-isomorphism here (`u.QI`) is
the stalkwise condition; over arbitrary base map it concerns the factor through
inverse image. Also see `A.edgeΓ` evaluating section cohomology in `A.H`.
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

theorem Good.boundary {w} (h : A.Good x w) (b : (A.stalk x).Boundary (w x)) :
    ∀ᶠ z in 𝓝 x, (A.stalk z).Boundary (w z) := by
  obtain ⟨a,e⟩ := b
  obtain ⟨t,g,rfl⟩ := A.realize a
  exact (g.d.eq h e).mono fun z ez => ⟨t z,ez⟩

@[instance_reducible] def cycles (A : Sheaf X) : A.Sub where
  at_ x := (A.stalk x).cycles
  stable' h := h.cycle

@[instance_reducible] def boundaries (A : Sheaf X) : A.Sub where
  at_ x := (A.stalk x).boundaries
  stable' h := h.boundary

@[simp] theorem cycles_apply (A : Sheaf X) (x) : A.cycles x = (A.stalk x).cycles := rfl

@[simp] theorem boundaries_apply (A : Sheaf X) (x) :
    A.boundaries x = (A.stalk x).boundaries := rfl

theorem boundaries_le_cycles : A.boundaries ≤ A.cycles := fun _ => DG.boundaries_le_cycles

@[simp] theorem cycles_cycle (a : A.cycles.sheaf.stalk x) : (A.stalk x).Cycle a := a.prop

@[simp] theorem d_cycles (a : A.cycles.sheaf.stalk x) : (A.cycles.sheaf.stalk x).d a = 0 :=
  Subtype.ext a.prop

section
variable [∀ x, Module R (A.stalk x)] [A.Linear R]

instance : A.cycles.Linear R where
  stalk x := (inferInstance : (A.stalk x).cycles.Linear R)

instance : A.boundaries.Linear R where
  stalk x := (inferInstance : (A.stalk x).boundaries.Linear R)

end

/-- Cohomology sheaf (with zero differential). -/
@[instance_reducible] def H (A : Sheaf X) : Sheaf X :=
  A.cycles.sheaf.ofSurjective (fun x => (A.stalk x).H) (fun x => (A.stalk x).classMap)
    (fun x => (A.stalk x).surjective_classMap)
    (fun h e => ((A.cycles.sheaf_good.mp h).boundary ((DG.classMap_eq_zero _).mp e)).mono
      fun _ => (DG.classMap_eq_zero _).mpr)

theorem H_stalk (A : Sheaf X) (x) : A.H.stalk x = (A.stalk x).H := rfl

@[simp] theorem d_H (a) : (A.H.stalk x).d a = 0 := DG.d_H _ a
@[simp] theorem cycle_H (a) : (A.H.stalk x).Cycle a := d_H _

theorem GE.H (h : A.GE i) : A.H.GE i := fun x => (h x).H
theorem LE.H (h : A.LE i) : A.H.LE i := fun x => (h x).H

@[instance_reducible] def classMap (A : Sheaf X) : A.cycles.sheaf.Hom A.H where
  at_ x := (A.stalk x).classMap
  good' h := ⟨_,h,.of_forall fun _ => rfl⟩

theorem surjective_classMap (A : Sheaf X) : A.classMap.Surjective :=
  fun x => (A.stalk x).surjective_classMap

theorem classMap_stalk (A : Sheaf X) (x) : A.classMap x = (A.stalk x).classMap := rfl

theorem classMap_apply (a) : A.classMap x a = (A.stalk x).cl a (cycles_cycle a) := rfl

@[simp] theorem classMap_eq_zero (a) : A.classMap.here x a = 0 ↔ (A.stalk x).Boundary a :=
  DG.classMap_eq_zero _

section
variable (A R) [∀ x, Module R (A.stalk x)] [A.Linear R]

instance : Module R (A.H.stalk x) := (inferInstance : Module R (A.stalk x).H)

theorem classMap_linear : A.classMap.Linear R := fun x => (A.stalk x).classMap_linear R

instance : A.H.Linear R :=
  .of_surjective A.classMap A.surjective_classMap (A.classMap_linear R)

end

theorem Good.cl {w} (h : A.Good x w) (c : ∀ z, (A.stalk z).Cycle (w z)) :
    A.H.Good x (fun z => (A.stalk z).cl (w z) (c z)) :=
  ⟨fun z => ⟨_,c z⟩,h,.of_forall fun _ => rfl⟩

theorem H_good {w} :
    A.H.Good x w ↔ ∃ t, A.Good x t ∧ ∃ c : ∀ z, (A.stalk z).Cycle (t z),
      ∀ᶠ z in 𝓝 x, (A.stalk z).cl (t z) (c z) = w z := by
  constructor
  · rintro ⟨v,h,e⟩
    exact ⟨fun z => v z,h, fun z => (v z).prop,e⟩
  · rintro ⟨_,h,c,e⟩
    exact (h.cl c).congr e

namespace Map

theorem maps_cycles (u : A.Map f B i) : u.Maps A.cycles B.cycles := fun y _ => (u y).cycle
theorem maps_boundaries (u : A.Map f B i) : u.Maps A.boundaries B.boundaries :=
  fun y _ => (u y).boundary

def cycles (u : A.Map f B i) : A.cycles.sheaf.Map f B.cycles.sheaf i :=
  u.subMap _ _ u.maps_cycles

theorem cycles_stalk (u : A.Map f B i) (y) : u.cycles y = (u y).cycles := rfl

@[simp] theorem coe_cycles (u : A.Map f B i) (y a) :
    (u.cycles.getHere y a : B.stalk y) = u y a := rfl

@[instance_reducible] def H (u : A.Map f B i) : A.H.Map f B.H i where
  at_ y := (u y).H
  good' {y w} h := by
    obtain ⟨t,g,c,e⟩ := H_good.mp h
    refine ((u.good g).cl (fun z => (u z).cycle (c (f z)))).congr ?_
    exact ((f.tendsto y).eventually e).mono fun z hz =>
      ((u z).H_cl _ _).symm.trans (congrArg _ hz)

theorem H_apply (u : A.Map f B i) (y) : u.H y = (u y).H := rfl

@[simp] theorem H_classMap (u : A.Map f B i) (y a) :
    u.H.getHere y (A.classMap.here (no_index (f y)) a) = B.classMap y (u.cycles y a) :=
  (u y).H_classMap a

theorem H_cl (u : A.Map f B i) (y a c) :
    u.H y ((A.stalk (f y)).cl a c) = (B.stalk y).cl (u y a) ((u y).cycle c) :=
  (u y).H_cl a c

@[simp] theorem H_id (A : Sheaf X) : A.id.H = A.H.id :=
  ext fun _ => DG.Hom.H_id _

@[simp] theorem H_cast (u : A.Map f B i) (e : i = j) : (u.cast e).H = u.H.cast e := by
  subst j; rfl

@[simp] theorem H_rebase (u : A.Map f B i) {f'} (e : f = f') :
    (u.rebase e).H = u.H.rebase e := by subst f'; rfl

@[simp] theorem H_compose (v : B.Map g C j) (u : A.Map f B i) :
    (v.compose u).H = v.H.compose u.H :=
  ext fun z => (v z).H_compose (u (g z))

@[simp] theorem H_composeLeft (v : B.Map g C) (u : A.Map f B i) :
    (v.composeLeft u).H = v.H.composeLeft u.H :=
  ext fun z => (v z).H_composeLeft (u (g z))

@[simp] theorem H_composeRight (v : B.Map g C j) (u : A.Map f B) :
    (v.composeRight u).H = v.H.composeRight u.H :=
  ext fun z => (v z).H_composeRight (u (g z))

@[simp] theorem H_comp (v : B.Map g C) (u : A.Map f B) :
    (v.comp u).H = v.H.comp u.H :=
  ext fun z => (v z).H_comp (u (g z))

@[simp] theorem H_zero : (0 : A.Map f B i).H = 0 :=
  ext fun _ => DG.Hom.H_zero

@[simp] theorem H_add (u v : A.Map f B i) : (u+v).H = u.H + v.H :=
  ext fun y => (u y).H_add (v y)

def toH : A.Map f B i →+ A.H.Map f B.H i := .mk' H H_add

@[simp] theorem H_neg (u : A.Map f B i) : (-u).H = -u.H := map_neg toH u
@[simp] theorem H_sub (u v : A.Map f B i) : (u-v).H = u.H - v.H := map_sub toH u v
@[simp] theorem H_tw (j) (u : A.Map f B i) : (tw j u).H = tw j u.H := map_tw toH j u

theorem H_sum {I : Type*} (s : Finset I) (u : I → A.Map f B i) :
    (∑ k ∈ s, u k).H = ∑ k ∈ s, (u k).H := map_sum toH ..

@[simp] theorem H_differential : A.differential.H = 0 := ext fun _ => DG.Hom.H_differential

@[simp] theorem H_smul [∀ y, Module R (B.stalk y)] [B.Linear R] (r : R) (u : A.Map f B i) :
    (r • u).H = r • u.H :=
  ext fun y => DG.Hom.H_smul r (u y)

@[simp] theorem H_scale [∀ x, Module R (A.stalk x)] [A.Linear R] (r : R) :
    (A.scale R r).H = A.H.scale R r :=
  ext fun _ => DG.Hom.H_scale _ R r

section
variable [∀ x, Module R (A.stalk x)] [A.Linear R] [∀ y, Module S (B.stalk y)] [B.Linear S]
    {u : A.Map f B i} {σ : R →+* S}

theorem Semilinear.H (h : u.Semilinear σ) : u.H.Semilinear σ := fun y => (h y).H
theorem Semilinear.cycles (h : u.Semilinear σ) : u.cycles.Semilinear σ :=
  h.subMap _ _ _

end

/-- Quasi-isomorphism on stalks. -/
def QI (u : A.Map f B i) : Prop := ∀ y, (u y).QI

theorem qi_iff (u : A.Map f B i) : u.QI ↔ u.H.Bijective := Iff.rfl

@[simp] theorem qi_id (A : Sheaf X) : A.id.QI := fun _ => DG.Hom.qi_id _

variable {u : A.Map f B i} {v : B.Map g C j}

theorem QI.bijective (h : u.QI) : u.H.Bijective := h

theorem Bijective.qi (h : u.Bijective) : u.QI := fun y => (u y).qi_of_bijective (h y)

@[simp] theorem qi_cast (e : i = j) : (u.cast e).QI ↔ u.QI := by subst j; rfl

@[simp] theorem qi_rebase {f'} (e : f = f') : (u.rebase e).QI ↔ u.QI := by subst f'; rfl

theorem QI.compose (k : v.QI) (h : u.QI) : (v.compose u).QI :=
  fun z => (k z).compose (h (g z))

theorem QI.compose_right_iff (h : u.QI) : (v.compose u).QI ↔ v.QI :=
  forall_congr' fun z => (h (g z)).compose_right_iff

theorem QI.compose_left_iff_of_surjective (k : v.QI) (hg : Function.Surjective g) :
    (v.compose u).QI ↔ u.QI := by
  refine ⟨fun h y => ?_,k.compose⟩
  obtain ⟨z,rfl⟩ := hg y
  exact (k z).compose_left_iff.mp (h z)

theorem QI.compose_left_iff {E : Sheaf Y} {v : B.Hom E j} (k : v.QI) :
    (v.compose u).QI ↔ u.QI :=
  k.compose_left_iff_of_surjective Function.surjective_id

theorem QI.composeLeft {v : B.Map g C} (k : v.QI) (h : u.QI) : (v.composeLeft u).QI :=
  (qi_cast _).mpr (k.compose h)

theorem QI.composeRight {u : A.Map f B} (k : v.QI) (h : u.QI) : (v.composeRight u).QI :=
  (qi_cast _).mpr (k.compose h)

section
variable {u : A.Map f B} {v : B.Map g C}

theorem QI.comp (k : v.QI) (h : u.QI) : (v.comp u).QI := k.compose h
theorem QI.comp_right_iff (h : u.QI) : (v.comp u).QI ↔ v.QI := h.compose_right_iff
theorem QI.comp_left_iff {E : Sheaf Y} {v : B.Hom E} (k : v.QI) :
    (v.comp u).QI ↔ u.QI := k.compose_left_iff
end

theorem QI.acyclic (h : u.QI) (a : A.Acyclic) : B.Acyclic :=
  fun y => (h y).acyclic_iff.mp (a (f y))

theorem QI.acyclic_iff {u : A.Hom D i} (h : u.QI) : A.Acyclic ↔ D.Acyclic :=
  forall_congr' fun x => (h x).acyclic_iff

theorem qi_of_acyclic (u : A.Map f B i) (a : A.Acyclic) (b : B.Acyclic) : u.QI :=
  fun y => (u y).qi_of_acyclic (a (f y)) (b y)

@[simp] theorem qi_factor (u : A.Map (f.comp g) C i) : (u.factor f g).QI ↔ u.QI := Iff.rfl

theorem QI.pull {u : A.Hom D i} (h : u.QI) (f : CMap Y X) :
    (u.pull f).QI := fun y => h (f y)

theorem QI.restrict (h : u.QI) {U V} (e : Set.MapsTo f V U) : (u.restrict e).QI :=
  fun y => h y

end Map

namespace Pair
variable {E : Sheaf X}

@[instance_reducible] def H (p : A.Pair D E) : A.H.Pair D.H E.H where
  at_ x := (p x).H
  good' ha hb := by
    obtain ⟨a,g,c,e⟩ := H_good.mp ha
    obtain ⟨b,k,d,f⟩ := H_good.mp hb
    refine ((p.good g k).cl (fun z => (p z).cycle (c z) (d z))).congr ?_
    filter_upwards [e,f] with z h₁ h₂
    rw [← h₁, ← h₂]
    exact ((p z).H_cl (a z) (c z) (b z) (d z)).symm

variable {A' D' E' : Sheaf X} (p : A.Pair D E)

theorem H_apply (x) : p.H x = (p x).H := rfl

theorem H_cl (x a c b d) :
    p.H x ((A.stalk x).cl a c) ((D.stalk x).cl b d) =
      (E.stalk x).cl (p x a b) ((p x).cycle c d) :=
  (p x).H_cl a c b d

@[simp] theorem H_flip : p.flip.H = p.H.flip := ext fun x => (p x).H_flip

@[simp] theorem H_compose {k} (u : A'.Hom A i) (v : D'.Hom D j) (w : E.Hom E' k) (e) :
    (p.compose u v w e).H = p.H.compose u.H v.H w.H e :=
  ext fun x => (p x).H_compose (u x) (v x) (w x) e

@[simp] theorem H_comp (u : A'.Hom A) (v : D'.Hom D) :
    (p.comp u v).H = p.H.comp u.H v.H :=
  ext fun x => (p x).H_comp (u x) (v x)

@[simp] theorem H_post (w : E.Hom E') : (p.post w).H = p.H.post w.H :=
  ext fun x => (p x).H_post (w x)

variable {p}
theorem Bilinear.H [∀ x, Module R (A.stalk x)] [∀ x, Module R (D.stalk x)]
    [∀ x, Module R (E.stalk x)] [A.Linear R] [D.Linear R] [E.Linear R]
    (h : p.Bilinear R) : p.H.Bilinear R :=
  fun x => (h x).H

end Pair

@[simp] theorem qi_toPull (A : Sheaf X) (f : CMap Y X) : (A.toPull f).QI :=
  fun _ => DG.Hom.qi_id _

theorem H_toPull (A : Sheaf X) (f : CMap Y X) (y) :
    (A.toPull f).H y = ((A.stalk (f y)).H).id :=
  DG.Hom.H_id _

/-- The comparison with cohomology after pullback uses identity on stalks. -/
theorem pull_H_good {y w} : (A.pull f).H.Good y w ↔ (A.H.pull f).Good y w := by
  have b : ((A.toPull f).H.factor f (CMap.id Y)).Bijective := A.qi_toPull f
  rw [← Map.good_iff _ b.injective]
  simp only [Map.factor_apply,H_toPull]
  rfl

def pullH (A : Sheaf X) (f : CMap Y X) : (A.H.pull f).Hom (A.pull f).H :=
  ⟨fun _ => DG.id _,fun h => pull_H_good.mpr h⟩

def unpullH (A : Sheaf X) (f : CMap Y X) : (A.pull f).H.Hom (A.H.pull f) :=
  ⟨fun _ => DG.id _,fun h => pull_H_good.mp h⟩

@[simp] theorem pullH_apply (y a) : (A.pullH f).here y a = a := rfl
@[simp] theorem unpullH_apply (y a) : (A.unpullH f).here y a = a := rfl

section Edge

/-- Section cohomology to sections of the cohomology sheaf. -/
def edgeΓ (A : Sheaf X) : A.Γ.H.Hom A.H.Γ :=
  Γ.lift (fun x => (A.eval x).H) (by
    intro a x
    obtain ⟨w,c,rfl⟩ := A.Γ.exists_cl a
    exact ((w.good x).cl (fun z => (A.eval z).cycle c)).congr
      (.of_forall fun z => ((A.eval z).H_cl w c).symm))

theorem edgeΓ_apply (a x) : A.edgeΓ a x = (A.eval x).H a := rfl

theorem edgeΓ_cl (w c x) :
    A.edgeΓ (A.Γ.cl w c) x = (A.stalk x).cl (w x) ((Γ.cycle_iff w).mp c x) :=
  (A.eval x).H_cl w c

theorem edgeΓ_linear (A : Sheaf X) (R : Type) [CommRing R]
    [∀ x, Module R (A.stalk x)] [A.Linear R] :
    A.edgeΓ.Linear R := fun r a => Γ.ext fun x => (A.eval_linear R x).H r a

theorem Map.edgeΓ (u : A.Map f B i) (a) :
    B.edgeΓ (u.Γ.H a) = u.H.Γ (A.edgeΓ a) :=
  Γ.ext fun y => @DG.Hom.H_comm _ _ _ _ _ _ _ _ u.Γ (B.eval y)
    (A.eval (f y)) (u y) (fun _ => rfl) a

variable {E : Sheaf X}

theorem Pair.edgeΓ (p : A.Pair D E) (a b) :
    E.edgeΓ (p.Γ.H a b) = p.H.Γ (A.edgeΓ a) (D.edgeΓ b) := by
  obtain ⟨u,c,rfl⟩ := A.Γ.exists_cl a
  obtain ⟨v,d,rfl⟩ := D.Γ.exists_cl b
  ext x
  rw [Pair.Γ_apply, DG.Pair.H_cl, edgeΓ_cl, edgeΓ_cl, edgeΓ_cl]
  exact ((p x).H_cl ..).symm

def edgeΓOn (A : Sheaf X) (U : Set X) : (A.ΓOn U).H.Hom (A.H.ΓOn U) :=
  (A.unpullH (.subtype U)).Γ.comp (A.restrict U).edgeΓ

variable {U : Set X}

theorem edgeΓOn_apply (a x) : A.edgeΓOn U a x = ((A.restrict U).eval x).H a := rfl

theorem edgeΓOn_cl (w c x) :
    A.edgeΓOn U ((A.ΓOn U).cl w c) x =
      (A.stalk x).cl (w x) ((Γ.cycle_iff w).mp c x) :=
  edgeΓ_cl w c x

theorem edgeΓOn_linear (A : Sheaf X) (R : Type) [CommRing R]
    [∀ x, Module R (A.stalk x)] [A.Linear R] (U : Set X) :
    (A.edgeΓOn U).Linear R :=
  fun r a => Γ.ext fun x => ((A.restrict U).eval_linear R x).H r a

theorem Map.edgeΓOn (u : A.Map f B i) {V} (h : Set.MapsTo f V U) (a) :
    B.edgeΓOn V ((u.ΓOn h).H a) = u.H.ΓOn h (A.edgeΓOn U a) :=
  Γ.ext fun y => DFunLike.congr_fun ((u.restrict h).edgeΓ a) y

theorem Map.edge_on (u : A.Hom D i) (U : Set X) (a) :
    D.edgeΓOn U ((u.on U).H a) = u.H.on U (A.edgeΓOn U a) :=
  u.edgeΓOn (Set.mapsTo_id U) a

theorem Pair.edgeΓOn (p : A.Pair D E) (U : Set X) (a b) :
    E.edgeΓOn U ((p.on U).H a b) = p.H.on U (A.edgeΓOn U a) (D.edgeΓOn U b) :=
  Γ.ext fun x => DFunLike.congr_fun ((p.pull (.subtype U)).edgeΓ a b) x

theorem edgeΓ_res (A : Sheaf X) (U) (a) :
    A.edgeΓOn U ((A.res U).H a) = A.H.res U (A.edgeΓ a) :=
  Γ.ext fun x => DG.Hom.H_comm (g:= (A.restrict U).eval x) (t:=(A.stalk x).id)
    (f:=A.res U) (h:=A.eval x) (fun _ => rfl) a |>.trans (by rw [DG.Hom.H_id]; rfl)

theorem edgeΓ_resOn (A : Sheaf X) {V} (h : V ⊆ U) (a) :
    A.edgeΓOn V ((A.resOn h).H a) = A.H.resOn h (A.edgeΓOn U a) := by
  have e := A.id.edgeΓOn (V:=V) (U:=U) h a
  rw [Map.H_id] at e
  exact e

end Edge

/-- First edge in any degree without boundaries. -/
theorem edgeΓ_slice_bijective
    (h : ∀ (x : X) a, (A.stalk x).Deg i a → (A.stalk x).Boundary a → a = 0) :
    Function.Bijective (A.edgeΓ.slice i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,d⟩ e
    change A.Γ.H.Deg i a at d
    obtain ⟨w,c,dw,rfl⟩ := d.exists_cl
    have wz : w = 0 := by
      ext x
      apply h x _ ((Γ.deg_iff w).mp dw x)
      have ez : A.edgeΓ (A.Γ.cl w c) x = 0 :=
        DFunLike.congr_fun (congrArg Subtype.val e) x
      rwa [edgeΓ_cl,DG.cl_eq_zero] at ez
    subst w
    exact Subtype.ext (DG.cl_zero _)
  · rintro ⟨v,d⟩
    have dv (x) : (A.stalk x).H.Deg i (v x) := (Γ.deg_iff v).mp d x
    choose a c da e using fun x => (dv x).exists_cl
    have g (x) : A.Good x a := by
      obtain ⟨t,k,ct,f⟩ := H_good.mp (v.good x)
      refine (k.part i).congr (f.mono fun z hz => ?_)
      apply sub_eq_zero.mp
      apply h z _ ((DG.deg_part ..).sub (da z))
      rw [← DG.cl_eq ((ct z).part i) (c z), ← DG.part_cl (ct z), hz, e]
      exact (dv z).eq
    let w := Γ.mk a g (DG.joint_of_deg i da)
    have cw := (Γ.cycle_iff w).mpr c
    exact ⟨⟨_,((Γ.deg_iff w).mpr da).cl cw⟩,Subtype.ext <| Γ.ext fun x =>
      (edgeΓ_cl w cw x).trans (e x)⟩

theorem GE.edgeΓ (h : A.GE i) : Function.Bijective (A.edgeΓ.slice i) := by
  refine edgeΓ_slice_bijective fun x a da ba => ?_
  obtain ⟨b,d,rfl⟩ := ba.lift_deg da
  rw [h x (show i-1 < i by omega) d,map_zero]

section Formal
variable (A) (h : ∀ (x : X) a, (A.stalk x).Cycle a)

def classIso : A.Hom A.H where
  at_ x := (A.stalk x).classIso (h x)
  good' g := g.cl (fun z => h z _)

theorem classIso_stalk (x) : A.classIso h x = (A.stalk x).classIso (h x) := rfl

theorem classIso_apply (x a) : A.classIso h x a = (A.stalk x).cl a (h x a) := rfl

theorem bijective_classIso : (A.classIso h).Bijective :=
  fun x => (A.stalk x).bijective_classIso (h x)

theorem classIso_linear (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)] [A.Linear R] :
    (A.classIso h).Linear R :=
  fun x => (A.stalk x).classIso_linear R (h x)

include h in
theorem bijective_edgeΓ : Function.Bijective A.edgeΓ := by
  rw [DG.Hom.bijective_iff_slice]
  refine fun _ => edgeΓ_slice_bijective fun x a _ b => ?_
  obtain ⟨y,rfl⟩ := b
  exact h x y

end Formal

theorem Map.qi_iff_bijective (u : A.Map f B i)
    (h : ∀ x a, (A.stalk x).Cycle a) (k : ∀ y b, (B.stalk y).Cycle b) :
    u.QI ↔ u.Bijective :=
  forall_congr' fun y => (u y).qi_iff_bijective (h _) (k y)

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
