module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.BundleScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Patch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.DoublePatch.Drawn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Affine

/-!
# Double patch projection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

namespace DoublePatch

variable {X Z : QP ℚ} {q : X ⟶ Z} {ℓ : X ⟶ Plane} {j : X ⟶ X}
variable {C : Type 1} [Category.{0} C]

def Keeps (G : C ⥤ VB X) (E : C ⥤ VB Z) : Prop :=
  ∀ ⦃a b c : C⦄ ⦃f : a ⟶ b⦄ ⦃g : b ⟶ c⦄, VB.Short (G.map f) (G.map g) →
    VB.Short (E.map f) (E.map g)

def Link (G H K : C ⥤ VB X) : Prop :=
  ∃ (f : G ⟶ H) (g : H ⟶ K), ∀ i, VB.Short (f.app i) (g.app i)

section

private def Rep (G : C ⥤ VB X) (U : C ⥤ Fabric X) : Prop :=
  Nonempty (G ⋙ VB.toFabric X ≅ U)

variable {G H K : C ⥤ VB X} {U V W : C ⥤ Fabric X}

namespace Rep

private theorem exists_of (U : C ⥤ Fabric X) (h : ∀ i, (U.obj i).Ribbon) : ∃ G, Rep G U :=
  ⟨_,⟨VB.fabricRibbons U h⟩⟩

private theorem basic (G : C ⥤ VB X) : Rep G (G ⋙ VB.toFabric X) :=
  ⟨Iso.refl _⟩

open Functor

private theorem pull (h : Rep G U) (p : Z ⟶ X) :
    Rep (G ⋙ VB.pulling p) (U ⋙ pulling p) :=
  have ⟨e⟩ := h
  ⟨isoWhiskerLeft G (VB.fabricPullNat p) ≪≫ isoWhiskerRight e (pulling p)⟩

private theorem twist (h : Rep G U) (s : Scale X) :
    Rep (G ⋙ VB.twisting s) (U ⋙ twisting s) :=
  have ⟨e⟩ := h
  ⟨isoWhiskerRight e (twisting s)⟩

private theorem next {s : Scale X} (h : Rep (G ⋙ VB.twisting s) U)
    (t) {r} (e : r = s*t) :
    Rep (G ⋙ VB.twisting r) (U ⋙ twisting t) := by
  subst r
  obtain ⟨j⟩ := h.twist t
  exact ⟨isoWhiskerRight (isoWhiskerLeft G (VB.twistingMul s t)) (VB.toFabric X) ≪≫ j⟩

private theorem nextFlip {s : Scale X} (h : Rep (G ⋙ VB.twisting s) U)
    (t) (ht : t.pull j = t) {r} (e : r = s*t) :
    Rep (G ⋙ VB.twisting r ⋙ VB.pulling j)
      ((U ⋙ pulling j) ⋙ twisting t) := by
  subst r
  have p := (h.pull j).twist t
  obtain ⟨z⟩ := p
  have c : VB.twisting t ⋙ VB.pulling j = VB.pulling j ⋙ VB.twisting t := by
    rw [VB.twisting_pull,ht]
  let i : VB.twisting (s*t) ⋙ VB.pulling j ≅
      VB.twisting s ⋙ VB.pulling j ⋙ VB.twisting t :=
    isoWhiskerRight (VB.twistingMul s t) (VB.pulling j) ≪≫
    isoWhiskerLeft _ (eqToIso c)
  exact ⟨isoWhiskerRight (isoWhiskerLeft G i) (VB.toFabric X) ≪≫ z⟩

private theorem ses (h : Rep G U)
    {a b c : C} {f : a ⟶ b} {g : b ⟶ c} :
    VB.Short (G.map f) (G.map g) ↔ Short (U.map f) (U.map g) :=
  have ⟨e⟩ := h
  VB.short_fabric.symm.trans (clean_short
    (clean_iso (e.app _).hom) (clean_iso (e.app _).hom) (clean_iso (e.app _).hom)
    (e.hom.naturality f) (e.hom.naturality g))

private theorem through (e : G ⋙ VB.toFabric X ≅ U) (e' : H ⋙ VB.toFabric X ≅ V)
    (t : U ⟶ V) :
    ∃ s : G ⟶ H, ∀ i, (s.app i).fabric ≫ e'.hom.app i = e.hom.app i ≫ t.app i := by
  let r := e.hom ≫ t ≫ e'.inv
  refine ⟨⟨fun i ↦ VB.Hom.ofFabric (r.app i),
    fun _ _ f ↦ (VB.toFabric X).map_injective (r.naturality f)⟩,fun i ↦ ?_⟩
  change (e.hom.app i ≫ t.app i ≫ e'.inv.app i) ≫ _ = _
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id_app,Category.comp_id]

private theorem link (s : Stitch U V W) (a : Rep G U) (b : Rep H V) (c : Rep K W) :
    Link G H K := by
  obtain ⟨f,g,h⟩ := s
  obtain ⟨i⟩ := a
  obtain ⟨j⟩ := b
  obtain ⟨k⟩ := c
  obtain ⟨f,r⟩ := through i j f
  obtain ⟨g,r'⟩ := through j k g
  exact ⟨f,g,fun m ↦ VB.short_fabric.mp ((clean_short
    (clean_iso (i.app _).hom) (clean_iso (j.app _).hom) (clean_iso (k.app _).hom)
    (r m) (r' m)).mpr (h m))⟩

end Rep

private theorem Link.keeps {G₀ : C ⥤ VB X} (h : Link G H K)
    (i : Keeps G₀ H) (j : Keeps G₀ K) : Keeps G₀ G := by
  obtain ⟨f,g,h⟩ := h
  intro a b c r t s
  apply VB.short_fabric.mp
  let f' := Functor.whiskerRight f (VB.toFabric X)
  let g' := Functor.whiskerRight g (VB.toFabric X)
  exact short_of_ladder (VB.short_fabric.mpr (i s)) (VB.short_fabric.mpr (j s))
    (VB.short_fabric.mpr (h a)) (VB.short_fabric.mpr (h b)) (VB.short_fabric.mpr (h c))
    (f'.naturality r) (f'.naturality t) (g'.naturality r) (g'.naturality t)

private theorem represent_base {d : DoublePatch q ℓ j} (r : ∀ i, (U.obj i).Ribbon)
    (h : ∀ i, d.High (U.obj i))
    (s : ∀ ⦃a b c : C⦄ ⦃f : a ⟶ b⦄ ⦃g : b ⟶ c⦄, VB.Short (G.map f) (G.map g) →
      Short (U.map f) (U.map g)) :
    ∃ E, Keeps G E ∧ Rep E (U ⋙ baseFun q) := by
  obtain ⟨E,p⟩ := Rep.exists_of (U ⋙ baseFun q) (fun i ↦ (h i).base_ribbon (r i))
  exact ⟨E,fun _ _ _ _ _ k ↦ p.ses.mpr (((h _).push_short (s k) (h _).co).polish),p⟩

private theorem high_pair (d : DoublePatch q ℓ j) {F : Fabric X} (r : F.Ribbon) :
    ∀ᶠ n : ℕ in atTop, d.High (F.twist (twistLine ℓ ^ n)) ∧
      d.High (upper ℓ (F.twist (twistLine ℓ ^ n))) := by
  have h := d.ultimately_high r.pack.co
  filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h] with n hn hn'
  have e : F.twist (twistLine ℓ ^ (n+1)) = upper ℓ (F.twist (twistLine ℓ ^ n)) := by
    rw [pow_succ]
    exact Fabric.ext rfl .rfl .rfl (heq_of_eq (funext fun _ ↦ funext fun _ ↦
      propext (F.valid_twist_mul _ _ _ _)))
  exact ⟨hn,e ▸ hn'⟩

end

/-- The two projection sequences, already twisted. -/
theorem bind (d : DoublePatch q ℓ j) [Finite C] (G : C ⥤ VB X) :
    ∃ (m : ℤ) (E E' : C ⥤ VB Z) (K : C ⥤ VB X),
      Keeps G E ∧ Keeps G E' ∧ Keeps G K ∧
      Link K
        (E ⋙ VB.pulling q ⋙ VB.twisting (twistLine ℓ ^ m))
        (G ⋙ VB.twisting (twistLine ℓ)) ∧
      Link
        (E' ⋙ VB.pulling q ⋙ VB.twisting (twistLine ℓ ^ (m - 1)))
        K (G ⋙ VB.twisting (twistLine ℓ)⁻¹ ⋙ VB.pulling j) := by
  let l := twistLine ℓ
  obtain ⟨n,h⟩ := (eventually_all.mpr fun i ↦ d.high_pair (G.obj i).ribbon).exists
  let s := l ^ n
  let m : ℤ := -(n:ℤ)
  let t := l ^ m
  have e (a) : a = s * a * t := by
    have : t = s⁻¹ := by simp [t,s,m]
    rw [this,mul_comm s a,mul_assoc,mul_inv_cancel,mul_one]
  let V := G ⋙ VB.toFabric X ⋙ twisting s
  let U := V ⋙ twisting l
  have r i : (V.obj i).Ribbon := (G.obj i).ribbon.twist s
  obtain ⟨M,r',k,p⟩ := d.stitches V fun i ↦ d.drawn (r i) (h i).1 (h i).2
  obtain ⟨E',ke',repE'⟩ := represent_base (G := G) (U := V) r (fun i ↦ (h i).1)
    (fun _ _ _ _ _ w ↦ (VB.short_fabric.mpr w).twist s)
  obtain ⟨E,ke,repE⟩ := represent_base (G := G) (U := U) (fun i ↦ (r i).twist l) (fun i ↦ (h i).2)
    (fun _ _ _ _ _ w ↦ ((VB.short_fabric.mpr w).twist s).twist l)
  obtain ⟨K,repK⟩ := Rep.exists_of (M ⋙ twisting t) (fun i ↦ (r' i).twist t)
  have v : Rep (G ⋙ VB.twisting s) V := (Rep.basic G).twist s
  have link : Link K (E ⋙ VB.pulling q ⋙ VB.twisting t) (G ⋙ VB.twisting l) :=
    Rep.link (k.twist t) repK ((repE.pull q).twist t)
      ((v.next l rfl).next t (e l))
  refine ⟨m,E,E',K,ke,ke',link.keeps (fun _ _ _ _ _ w ↦ ((ke w).pull q).twist t)
    (fun _ _ _ _ _ w ↦ w.twist l),link,?_⟩
  have ht : Scale.pull j t = t := by
    change Scale.pull j (l ^ m) = l ^ m
    have : Scale.pull j l = l := by
      change twistLine (j ≫ ℓ) = twistLine ℓ
      rw [d.flip_ℓ]
    rw [Scale.pull_zpow,this]
  have e' : l ^ (m - 1) = l⁻¹ * t := by rw [zpow_sub,zpow_one,mul_comm]
  exact Rep.link (p.twist t)
    (((repE'.pull q).twist l⁻¹).next t e') repK
    ((v.next l⁻¹ rfl).nextFlip t ht (e l⁻¹))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.DoublePatch
