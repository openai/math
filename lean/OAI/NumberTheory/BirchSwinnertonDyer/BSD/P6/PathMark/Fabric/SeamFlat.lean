module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.View.Seam
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Flatness of global sections over a base chart
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X Z : QP ℚ} {F G H : Fabric X}
  {q : X ⟶ Z} {ℓ : X ⟶ Plane} {j : X ⟶ X}
  {c : Z.space.AffChart} {x : X.space.All}

private theorem flat_prod {A M N : Type} [CommRing A]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    [Module.Flat A M] [Module.Flat A N] : Module.Flat A (M × N) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro U V _ _ _ _ l hl x y h
  apply (TensorProduct.prodRight A A U M N).injective
  have t {P : Type} [AddCommGroup P] [Module A P] [Module.Flat A P]
      (p : M × N →ₗ[A] P) : p.lTensor U x = p.lTensor U y := by
    apply Module.Flat.rTensor_preserves_injective_linearMap l hl
    simpa only [LinearMap.rTensor,LinearMap.lTensor,TensorProduct.map_map,
      LinearMap.id_comp,LinearMap.comp_id] using congrArg (p.lTensor V) h
  have e z : TensorProduct.prodRight A A U M N z =
      ((LinearMap.fst A M N).lTensor U z,(LinearMap.snd A M N).lTensor U z) := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul => simp
    | add _ _ i j => simp only [map_add,i,j]; rfl
  rw [e,e,t,t]

private theorem flat_kernel {A M N P : Type} [CommRing A]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module A M] [Module A N] [Module A P]
    [Module.Flat A N] [Module.Flat A P] (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (s : SES f g) : Module.Flat A M := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro U V _ _ _ _ l hl x y h
  apply g.lTensor_injective_of_exact_of_flat s.surj f s.inj s.exact
  apply Module.Flat.rTensor_preserves_injective_linearMap l hl
  simpa only [LinearMap.rTensor,LinearMap.lTensor,TensorProduct.map_map,
    LinearMap.id_comp,LinearMap.comp_id] using congrArg (f.lTensor V) h

private theorem flat_pair {A B : Type} [CommRing A] [CommRing B]
    {r : A →+* B} {t e : B}
    (h : Function.Bijective (pairing r t e)) : r.Flat := by
  let := r.toAlgebra
  let l : Polynomial A →ₗ[A] B := (Polynomial.aeval t).toLinearMap
  let p := l.coprod (e • l)
  have i := LinearEquiv.ofBijective p h
  exact Module.Flat.of_linearEquiv i.symm

private theorem pack_flat {d : X.space.AffChart}
    (h : F.Pack) {m : d.MapsTo q.hom c} (hm : m.map.Flat) :
    letI := Module.compHom (F.Sect d) m.map
    Module.Flat c.S (F.Sect d) := by
  let := m.map.toAlgebra
  let := Module.compHom (F.Sect d) m.map
  have : IsScalarTower c.S d.S (F.Sect d) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat c.S d.S := hm
  have := h.projective d
  exact Module.Flat.trans c.S d.S (F.Sect d)

open AlgebraicGeometry in
private theorem away_flat {d : X.space.AffChart}
    {m : d.MapsTo q.hom c} (hm : m.map.Flat) (t : d.S) : (m.away t).map.Flat := by
  have u := d.mapsTo_id.away t
  have fu : u.map.Flat := u.ringProp (@Flat) (by simp; infer_instance)
  change (u.comp m).map.Flat
  rw [u.map_comp m]
  exact hm.comp fu

private theorem flat_cover {d e b : X.space.AffChart}
    (m : d.MapsTo q.hom c) (n : e.MapsTo q.hom c) (o : b.MapsTo q.hom c)
    (h : F.Pack) (cov : over q c ⊆ d.region ∪ e.region)
    (reg : b.region = d.region ∩ e.region)
    (hm : m.map.Flat) (hn : n.map.Flat) (ho : o.map.Flat)
    (sur : ∀ r, F.On b.region r → ∃ (s : F.Sect d) (t : F.Sect e),
      ∀ x ∈ b.region, s.val x - t.val x = r x) :
    Module.Flat c.S ((F.push q).Sect c) := by
  let := Module.compHom (F.Sect d) m.map
  let := Module.compHom (F.Sect e) n.map
  let := Module.compHom (F.Sect b) o.map
  have k {x} (hx : x ∈ b.region) : x ∈ d.region ∧ x ∈ e.region :=
    show x ∈ d.region ∩ e.region from reg ▸ hx
  let p : (F.push q).Sect c →ₗ[c.S] F.Sect d :=
    { F.localizeAt m with map_smul' := (F.localizeAt m).map_smul' }
  let r : (F.push q).Sect c →ₗ[c.S] F.Sect e :=
    { F.localizeAt n with map_smul' := (F.localizeAt n).map_smul' }
  let D (z : F.Sect d × F.Sect e) : F.Sect b :=
    cut b (fun _ hx ↦ F.sub (z.1.valid (k hx).1) (z.2.valid (k hx).2))
  have E z x (hx : x ∈ b.region) : (D z).val x = z.1.val x - z.2.val x := by
    unfold D
    rw [cut_val _ hx]
    rfl
  let del : (F.Sect d × F.Sect e) →ₗ[c.S] F.Sect b := {
    toFun := D
    map_add' _ _ := Sect.ext fun x hx ↦ by
      simp only [E _ x hx,Sect.val_add,Prod.fst_add,Prod.snd_add,Pi.add_apply]
      abel
    map_smul' a z := Sect.ext fun x hx ↦ by
      rw [E _ x hx]
      change (m.map a • z.1).val x - (n.map a • z.2).val x = (o.map a • D z).val x
      simp only [Sect.val_smul,Pi.smul_apply',←m.value a (k hx).1,←n.value a (k hx).2,
        ←o.value a hx,E _ x hx,smul_sub]
  }
  have : Module.Flat c.S (F.Sect d) := pack_flat h hm
  have : Module.Flat c.S (F.Sect e) := pack_flat h hn
  have : Module.Flat c.S (F.Sect b) := pack_flat h ho
  have : Module.Flat c.S (F.Sect d × F.Sect e) := flat_prod
  refine flat_kernel (p.prod r) del ⟨fun _ _ e ↦ ext_local m n cov (congrArg Prod.fst e)
    (congrArg Prod.snd e), ?_, ?_⟩
  · intro y
    obtain ⟨s,t,j⟩ := sur _ y.on
    exact ⟨(s,t),Sect.ext fun x hx ↦ (E _ x hx).trans (j x hx)⟩
  · rintro ⟨s,t⟩
    constructor
    · intro i
      obtain ⟨l,ip,ir⟩ := glue_local m n cov s t (fun x hx ↦ sub_eq_zero.mp
        ((E (s,t) x (by rwa [reg])).symm.trans (congrArg (fun z ↦ z.val x) i)))
      exact ⟨l,Prod.ext ip ir⟩
    · rintro ⟨y,eq⟩
      rw [←eq]
      refine Sect.ext fun x hx ↦ (E _ x hx).trans ?_
      change (F.localizeAt m y).val x - (F.localizeAt n y).val x = 0
      rw [val_local _ _ (k hx).1,val_local _ _ (k hx).2,sub_self]

namespace View

variable {a : X.space.All → ℂ} {i k : Bool}
  (v : View q ℓ a c i) (w : View q ℓ a c k)

theorem projective (e : i ≠ k) (h : F.Pack)
    (l : v.Reaching F) (l' : w.Reaching F) :
    Module.Projective c.S ((F.push q).Sect c) := by
  have := l.finite e l'
  have := noeth Z c
  have := Module.finitePresentation_of_finite c.S ((F.push q).Sect c)
  have : Module.Flat c.S ((F.push q).Sect c) := by
    have m := flat_pair v.basis
    have r : (v.d.away v.t).region = v.d.region ∩ w.d.region := by
      refine Set.ext fun _ ↦ ⟨fun hx ↦ ?_,fun hx ↦ ?_⟩
      · have k := AffChart.region_mono (v.d.away_le _) hx
        exact ⟨k,(v.ne_t_iff w e k).mp ((v.d.mem_region_away _ _).mp hx)⟩
      · exact (v.d.mem_region_away _ _).mpr ((v.ne_t_iff w e hx.1).mpr hx.2)
    refine flat_cover v.maps w.maps (v.maps.away v.t) h (v.cover w e) r
      m (flat_pair w.basis) (away_flat m v.t) ?_
    rw [r]
    exact fun _ ↦ v.split_seam w e l h.co
  exact Module.Flat.projective_of_finitePresentation

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.View
