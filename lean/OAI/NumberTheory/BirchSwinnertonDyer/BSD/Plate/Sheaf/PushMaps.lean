module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pull

/-!
# Direct image adjunction
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology

namespace Sheaf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : CMap Y X} {B : Sheaf Y} {x : X} {y : Y}
  {i j k : ℤ} {s t : ∀ y, B.stalk y}
  {R S : Type} [CommRing R] [CommRing S]

variable {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
  {A : Sheaf Z} {h : CMap X Z}

namespace Map

section Adj

variable (h f) (u : A.Map (h.comp f) B i) {a b : ∀ z, A.stalk z}

theorem hovers (g : A.Good (h x) a) : B.Hovers f x (fun y => u y (a (h (f y)))) := by
  have p := (h.tendsto _).comp (f.tendsto_up x)
  constructor
  · exact (p.eventually g.eventually).mono fun _ g => u.good g
  · obtain ⟨b,j,_,e⟩ := g.joint
    exact ⟨_,(j.comp (h.comp f)).map u,(p.eventually e).mono fun _ => congrArg _⟩

private def act (x : X) (a : A.stalk (h x)) : (B.push f).stalk x :=
  B.swab f x (fun y => u y ((A.realize a).choose (h (f y))))

private theorem act_eq (g : A.Good (h x) a) :
    act f h u x (a (h x)) = B.swab f x (fun y => u y (a (h (f y)))) :=
  let w := (A.realize (a (h x))).choose_spec
  swab_congr (((h.tendsto _).comp (f.tendsto_up x)).eventually (w.1.eq g w.2) |>.mono fun _ => congrArg _)

def pushAdj : A.Map h (B.push f) i where
  at_ x := {
    toFun := act f h u x
    map_zero' := by
      refine Eq.trans ?_ swab_zero
      simpa only [Pi.zero_apply,map_zero] using! act_eq f h u (A.good_zero (h x))
    map_add' a b := by
      obtain ⟨s,g,rfl⟩ := A.realize a
      obtain ⟨t,g',rfl⟩ := A.realize b
      rw [act_eq f h u g, act_eq f h u g', ← Pi.add_apply, act_eq f h u (g.add g')]
      simp only [Pi.add_apply,map_add]
      exact (hovers f h u g).swab_add (hovers f h u g')
    map_deg n a d := by
      change ((B.push f).stalk x).Deg (n + i) (act f h u x a)
      obtain ⟨s,g,ds,rfl⟩ := A.realize_deg d
      rw [act_eq f h u g]
      exact deg_swab (fun y => (u y).deg (ds _)) x
    d_map a := by
      change ((B.push f).stalk x).d (act f h u x a) = tw i (act f h u x _)
      obtain ⟨s,g,rfl⟩ := A.realize a
      rw [act_eq f h u g, act_eq f h u g.d, (hovers f h u g).d_swab]
      rw [← swab_tw]
      exact swab_congr (.of_forall fun y => (u y).d_map _)
  }
  good' g := by
    apply (hovers f h u g).swab.congr
    exact ((h.tendsto _).eventually g.eventually).mono fun _ g => (act_eq f h u g).symm


theorem pushAdj_apply (g : A.Good (h x) a) :
    u.pushAdj f h x (a (h x)) = B.swab f x (fun y => u y (a (h (f y)))) :=
  act_eq f h u g

theorem fromPush_pushAdj (y a) :
    B.fromPush f y (u.pushAdj f h (f y) a) = u y a := by
  obtain ⟨s,g,rfl⟩ := A.realize a
  rw [pushAdj_apply f h u g,B.fromPush_swab f (hovers f h u g)]

theorem composeLeft_pushAdj :
    (B.fromPush f).composeLeft (u.pushAdj f h) = u := by
  ext y a
  exact fromPush_pushAdj ..

variable {u}

theorem Semilinear.pushAdj [∀ z, Module R (A.stalk z)] [A.Linear R]
    [∀ y, Module S (B.stalk y)] [B.Linear S]
    {σ : R →+* S} (l : u.Semilinear σ) :
    (u.pushAdj f h).Semilinear σ := by
  intro x r a
  obtain ⟨s,g,rfl⟩ := A.realize a
  rw [pushAdj_apply f h u g, ← Pi.smul_apply, pushAdj_apply f h u (g.smul r),
    ← (hovers f h u g).swab_smul]
  exact swab_congr (.of_forall fun y => l.map_smul y r _)

variable {h f}

theorem push_ext {v w : A.Map h (B.push f) i}
    (e : ∀ y a, B.fromPush f y (v (f y) a) = B.fromPush f y (w (f y) a)) :
    v = w :=
  ext_good fun _ _ g => ((v.good g).fromPush_eq (w.good g)).mpr
    (.of_forall fun y => e y _)

theorem pushAdj_unique (v : A.Map h (B.push f) i) :
    ((B.fromPush f).composeLeft v).pushAdj f h = v :=
  push_ext fun _ _ => fromPush_pushAdj ..

end Adj

variable {D : Sheaf X}

/-- Adjoint for direct image (over identity). -/
abbrev toPush (u : D.Map f B i) : D.Hom (B.push f) i :=
  pushAdj f (.id X) u

theorem fromPush_toPush (u : D.Map f B i) (y a) :
    B.fromPush f y (u.toPush (f y) a) = u y a :=
  fromPush_pushAdj f (.id X) u y a

theorem Semilinear.toPush [∀ x, Module R (D.stalk x)] [D.Linear R]
    [∀ y, Module S (B.stalk y)] [B.Linear S]
    {σ : R →+* S} {u : D.Map f B i} (l : u.Semilinear σ) :
    u.toPush.Semilinear σ :=
  Semilinear.pushAdj f (.id X) l

end Map

theorem joint_swab (j : DG.Joint B.stalk s) :
    DG.Joint (B.push f).stalk (fun x => B.swab f x s) := by
  obtain ⟨t,h⟩ := DG.joint_iff.mp j
  refine DG.joint_iff.mpr ⟨t,fun i hi x => ?_⟩
  by_cases e : B.Hovers f x s
  · rw [e.part_swab, (e.part i).swab_eq_zero]
    exact .of_forall (h i hi)
  · have : B.swab f x s = 0 := (B.pushPre f).germ_of_bad e
    rw [this,map_zero]

variable (B f) {U : Set X}

theorem fromPush_bijective_ΓOn (h : IsOpen U) :
    Function.Bijective ((B.fromPush f).ΓOn (Set.mapsTo_preimage f U)) := by
  constructor
  · intro u v e
    refine Γ.ext fun z => ?_
    rw [←u.pad_coe,←v.pad_coe]
    apply ((u.pad_good h z.property).fromPush_eq (v.pad_good h z.property)).mpr
    filter_upwards [(f.tendsto_up _).eventually (h.eventually_mem z.property)] with y hy
    rw [u.pad_of_mem hy,v.pad_of_mem hy]
    exact DFunLike.congr_fun e ⟨y,hy⟩
  · intro u
    have hov x (hx : x ∈ U) : B.Hovers f x u.pad := hovers_joint
      (((f.tendsto_up _).eventually (h.eventually_mem hx)).mono fun _ hy =>
        u.pad_good (h.preimage f.continuous) hy) u.pad_joint
    refine ⟨(B.push f).ofGoodOn _ _ (fun x hx => (hov x hx).swab) (joint_swab u.pad_joint),
      Γ.ext fun y => ?_⟩
    exact (B.fromPush_swab f (hov _ y.property)).trans (u.pad_coe _)

theorem fromPush_bijective_Γ : Function.Bijective (B.fromPush f).Γ := by
  rw [← (B.res_univ_bijective.of_comp_iff' _)]
  exact (B.fromPush_bijective_ΓOn f isOpen_univ).comp (B.push f).res_univ_bijective

end Sheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
