module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Flexible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.SES

/-!
# Lifting sections when the kernel is flexible

On sets in a cohort, homogeneous sections in the image sheaf can be lifted
provided the kernel in the appropriate degree is flexible there. In particular
this gives exactness of sections with flexible kernel, and closure of flexibility
under extensions and cokernels of monos.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B C : Sheaf X} {P : Set X → Prop} {U V : Set X}

open Set

private theorem clique {I : Type} (r : I → I → Prop) (re : ∀ a, r a a)
    (sy : ∀ a b, r a b → r b a) :
    ∃ S : Set I, (∀ a b : S, r a b) ∧ ∀ a, (∀ b : S, r a b) → a ∈ S := by
  let p (S : Set I) := ∀ a ∈ S, ∀ b ∈ S, r a b
  obtain ⟨S,m⟩ : ∃ S, Maximal p S := by
    apply zorn_subset {S | p S}
    refine fun c s ch => ⟨⋃₀ c, ?_, fun _ h => subset_sUnion_of_mem h⟩
    rintro a ⟨_,h,ha⟩ b ⟨_,k,hb⟩
    rcases ch.total h k with e|e
    · exact s k _ (e ha) _ hb
    · exact s h _ ha _ (e hb)
  refine ⟨S, fun a b => m.1 _ a.property _ b.property, fun a h => ?_⟩
  rw [m.eq_of_subset ?_ (subset_insert a S)]
  · exact mem_insert _ _
  · rintro b (rfl|hb) c (rfl|hc)
    · exact re _
    · exact h ⟨_,hc⟩
    · exact sy _ _ (h ⟨_,hb⟩)
    · exact m.1 _ hb _ hc

/-- Solve stalkwise conditions on a section by patching. The `extend` assumption
is relative: on any admissible subset where a solution exists, any solution on
a smaller admissible set extends. -/
theorem Cohort.solve (c : Cohort P) (pU : P U) (i : ℤ)
    (L : ∀ x, A.stalk x → Prop)
    (loc : ∀ x ∈ U, ∃ O ∈ 𝓝 x, ∃ s, (A.ΓOn (O ∩ U)).Deg i s ∧ ∀ z : ↥(O ∩ U), L z (s z))
    (extend : ∀ S T, P S → P T → T ⊆ U → ∀ h : S ⊆ T,
      (∃ t, (A.ΓOn T).Deg i t ∧ ∀ z : T, L z (t z)) →
      ∀ s, (A.ΓOn S).Deg i s → (∀ z : S, L z (s z)) →
      ∃ t, (A.ΓOn T).Deg i t ∧ (∀ z : T, L z (t z)) ∧ A.resOn h t = s) :
    ∃ s, (A.ΓOn U).Deg i s ∧ ∀ z : U, L z (s z) := by
  choose O o s ds ls using fun z : U => loc z z.property
  obtain ⟨V,cov,sub,h⟩ := c.refine pU O o
  let I := Σ z, {s : A.ΓOn (V z) // (A.ΓOn (V z)).Deg i s ∧ ∀ x : V z, L x (s x)}
  obtain ⟨S,r,m⟩ := clique
    (fun a b : I => ∀ x hx kx, a.2.val ⟨x,hx⟩ = b.2.val ⟨x,kx⟩)
    (fun _ _ _ _ => rfl) (fun _ _ e _ _ _ => (e _ _ _).symm)
  let f (a : S) := a.val.1
  let W := ⋃ a, V (f a)
  obtain ⟨p,g⟩ := h.any f
  obtain ⟨w,dw,e⟩ := g.glue_deg (U:=W) rfl (fun a => a.val.2.val)
    (fun a => a.val.2.property.1) r
  have lw (x : W) : L x (w x) := by
    obtain ⟨a,hx⟩ := mem_iUnion.mp x.property
    rw [show w x = _ from DFunLike.congr_fun (e a) ⟨x,hx⟩]
    exact a.val.2.property.2 ⟨x,hx⟩
  have cov' : U ⊆ W := by
    rw [cov]
    apply iUnion_subset
    intro z
    have vu := (subset_iUnion V z).trans cov.symm.subset
    have sub' := subset_inter (sub z) vu
    obtain ⟨t,dt,lt,et⟩ := extend (W ∩ V z) _ (c.inter p (h.each z)) (h.each z)
      vu inter_subset_right ⟨_,(A.resOn sub').deg₀ (ds z), fun x => ls z ⟨x,sub' x.property⟩⟩
      _ ((A.resOn inter_subset_left).deg₀ dw) (fun x => lw ⟨x,x.property.1⟩)
    let a : I := ⟨z,t,dt,lt⟩
    have ha : a ∈ S := m a (by
      intro b x hx kx
      have xw : x ∈ W := mem_iUnion.mpr ⟨b,kx⟩
      have e₁ := DFunLike.congr_fun et ⟨x,xw,hx⟩
      have e₂ := DFunLike.congr_fun (e b) ⟨x,kx⟩
      exact e₁.trans e₂)
    exact subset_iUnion (fun a => V (f a)) ⟨a,ha⟩
  exact ⟨_, (A.resOn cov').deg₀ dw, fun z => lw ⟨z,cov' z.property⟩⟩

namespace ExactHom

variable {u : A.Hom B i} {v : B.Hom C j} {k l m : ℤ}

/-- Adjust a lift on a larger set to agree with prescribed lift on smaller set. -/
theorem adjust (e : ExactHom u v) (hu : u.Injective)
    (ha : FlexibleAt P A k) (pU : P U) (h : U ⊆ V)
    (el : k + i = l) {s t} (ds : (B.ΓOn U).Deg l s) (dt : (B.ΓOn V).Deg l t)
    (eq : v.on U s = C.resOn h (v.on V t)) :
    ∃ t', (B.ΓOn V).Deg l t' ∧ v.on V t' = v.on V t ∧ B.resOn h t' = s := by
  have d := ds.sub ((B.resOn h).deg₀ dt)
  obtain ⟨a,da,ea⟩ := (u.on U).lift_deg d ((e.on hu U _).mp (by
    rw [map_sub,eq]; exact sub_self _))
  obtain ⟨b,db,rfl⟩ := ha.resOn pU h a (da.cast (by omega))
  refine ⟨u.on V b + t, (((u.on V).deg db).cast el).add dt, ?_, ?_⟩
  · rw [map_add, (e.on hu V _).mpr ⟨_,rfl⟩, zero_add]
  · rw [map_add]
    exact (eq_sub_iff_add_eq.mp ea)

/-- Lift a homogeneous section in the range. -/
theorem lift_deg (e : ExactHom u v) (hu : u.Injective)
    (c : Cohort P) (ha : FlexibleAt P A k) (pU : P U)
    (el : k + i = l) (em : l + j = m)
    {t} (dt : (C.ΓOn U).Deg m t)
    (im : ∀ z : U, ∃ b, v z b = t z) :
    ∃ s, (B.ΓOn U).Deg l s ∧ v.on U s = t := by
  let L (x) (b : B.stalk x) := v x b = t.pad x
  refine (c.solve pU l L ?_ ?_).imp (fun s hs =>
    ⟨hs.1,Γ.ext fun z => (hs.2 z).trans (t.pad_coe z)⟩)
  · intro x hx
    obtain ⟨b,db,eb⟩ := (v x).lift_deg ((Γ.deg_iff t).mp dt ⟨x,hx⟩) (im ⟨x,hx⟩)
    obtain ⟨V,o,h,s,ds,rfl⟩ := B.realize_open_deg (db.cast (show m-j=l by omega))
    have eq : v.on V s ⟨x,h⟩ = t ⟨x,hx⟩ := eb
    have O := inter_mem (o.mem_nhds h) (eq_local eq)
    refine ⟨_, O, _, (B.resOn (inter_subset_left.trans inter_subset_left)).deg₀ ds, fun z => ?_⟩
    exact (z.property.1.2 z.property.1.1 z.property.2).trans
      (t.pad_of_mem z.property.2).symm
  · rintro S T p _ _ h ⟨w,dw,hw⟩ s ds hs
    obtain ⟨r,dr,er,g⟩ := e.adjust hu ha p h el ds dw (Γ.ext fun z =>
      (hs z).trans (hw ⟨z,h z.property⟩).symm)
    exact ⟨r, dr, fun z => (DFunLike.congr_fun er z).trans (hw z), g⟩

theorem lift_deg_Γ (e : ExactHom u v) (hu : u.Injective)
    (c : Cohort P) (ha : FlexibleAt P A k)
    (el : k + i = l) (em : l + j = m)
    {t} (dt : C.Γ.Deg m t)
    (im : ∀ x, ∃ b, v x b = t x) :
    ∃ s, B.Γ.Deg l s ∧ v.Γ s = t := by
  obtain ⟨s,ds,hs⟩ := e.lift_deg hu c ha c.univ el em ((C.res _).deg₀ dt)
    (fun z => im z)
  obtain ⟨w,dw,rfl⟩ := (B.res _).lift_deg ds (B.res_univ_bijective.2 s)
  exact ⟨w,dw.cast (sub_zero _), C.res_univ_bijective.1 hs⟩

theorem flexibleAt_right (e : ExactHom u v) (hu : u.Injective)
    (c : Cohort P) (ha : FlexibleAt P A k) (hb : FlexibleAt P B l)
    (el : k + i = l) (em : l + j = m)
    (im : ∀ x y, (C.stalk x).Deg m y → ∃ b, v x b = y) :
    FlexibleAt P C m := by
  refine hb.transfer v em (fun U p => ⟨U,p,fun _ h => h,fun t dt => ?_⟩)
  obtain ⟨s,_,hs⟩ := e.lift_deg hu c ha p el em dt
    (fun z => im z _ ((Γ.deg_iff t).mp dt z))
  exact ⟨s,hs⟩

theorem flexibleAt_middle (e : ExactHom u v) (hu : u.Injective)
    (c : Cohort P) (ha : FlexibleAt P A k) (hc : FlexibleAt P C m)
    (el : k + i = l) (em : l + j = m)
    (im : ∀ x y, (C.stalk x).Deg m y → ∃ b, v x b = y) :
    FlexibleAt P B l := by
  apply flexibleAt_of_lift
  intro U p s ds
  obtain ⟨r,dr,er⟩ := hc.resOn p (subset_univ U) _ (((v.on U).deg ds).cast em)
  obtain ⟨t,dt,rfl⟩ := e.lift_deg hu c ha c.univ el em dr
    (fun z => im z _ ((Γ.deg_iff r).mp dr z))
  obtain ⟨w,_,_,ew⟩ := e.adjust hu ha p (subset_univ U) el ds dt er.symm
  obtain ⟨w,rfl⟩ := B.res_univ_bijective.2 w
  exact ⟨w,ew⟩

theorem surjective_on (e : ExactHom u v) (hu : u.Injective) (hv : v.Surjective)
    (c : Cohort P) (ha : Flexible P A) (pU : P U) :
    Function.Surjective (v.on U) := by
  refine DG.Hom.surjective_of_deg _ (fun m t dt => ?_)
  obtain ⟨s,_,g⟩ := e.lift_deg hu c (ha.deg (m-j-i)) pU rfl (by omega) dt
    (fun z => hv z _)
  exact ⟨s,g⟩

theorem surjective_Γ (e : ExactHom u v) (hu : u.Injective) (hv : v.Surjective)
    (c : Cohort P) (ha : Flexible P A) :
    Function.Surjective v.Γ := by
  refine DG.Hom.surjective_of_deg _ (fun m t dt => ?_)
  obtain ⟨s,_,g⟩ := e.lift_deg_Γ hu c (ha.deg (m-j-i)) rfl (by omega) dt
    (fun x => hv x _)
  exact ⟨s,g⟩

theorem flexible_right (e : ExactHom u v) (hu : u.Injective) (hv : v.Surjective)
    (c : Cohort P) (ha : Flexible P A) (hb : Flexible P B) :
    Flexible P C :=
  flexible_iff.mpr fun m =>
    e.flexibleAt_right hu c (ha.deg (m-j-i)) (hb.deg _) rfl (by omega) (fun x y _ => hv x y)

theorem flexible_middle (e : ExactHom u v) (hu : u.Injective) (hv : v.Surjective)
    (c : Cohort P) (ha : Flexible P A) (hc : Flexible P C) :
    Flexible P B :=
  flexible_iff.mpr fun l =>
    e.flexibleAt_middle hu c (ha.deg (l-i)) (hc.deg _) (by omega) rfl (fun x y _ => hv x y)

end ExactHom

namespace SES
variable {u : A.Hom B} {v : B.Hom C} (s : SES u v)
include s

theorem on (c : Cohort P) (ha : Flexible P A) (pU : P U) :
    DG.SES (u.on U) (v.on U) :=
  s.on_of_surjective _ (s.exact.surjective_on s.injective s.surjective c ha pU)

theorem Γ (c : Cohort P) (ha : Flexible P A) :
    DG.SES u.Γ v.Γ :=
  s.Γ_of_surjective (s.exact.surjective_Γ s.injective s.surjective c ha)

theorem flexible_right (c : Cohort P) (ha : Flexible P A) (hb : Flexible P B) :
    Flexible P C := s.exact.flexible_right s.injective s.surjective c ha hb

theorem flexible_middle (c : Cohort P) (ha : Flexible P A) (hc : Flexible P C) :
    Flexible P B := s.exact.flexible_middle s.injective s.surjective c ha hc

end SES

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
