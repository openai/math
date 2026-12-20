module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.QC.Free
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rdim

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Euler
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Separates
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Translate

/-! # Invariant vector fields and the Euler boundary. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods DualNumber

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Direction

variable {k : Type} [Field k] {A : AGp (Sp k)} [Smooth A.alg.π] [IsLocallyNoetherian A.alg.X]

abbrev Tang (G : AGp (Sp k)) [Smooth G.alg.π] [IsLocallyNoetherian G.alg.X] :=
  (Tan G.alg.π).sheaf

section
variable {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

def val (v : A.ratLie) (x : A.alg.X.pt R) : A.alg.π.Tangent x :=
  translate (A.mkPt x rfl) (A.extend _ v)


omit [Smooth A.alg.π] [IsLocallyNoetherian A.alg.X] in
lemma val_eq (v : A.ratLie) {s : (Sp k).pt R} (x : A.pt s) :
    val v x.val = translate x (A.extend _ v) := by
  obtain ⟨x,rfl⟩ := x
  rfl

omit [Smooth A.alg.π] [IsLocallyNoetherian A.alg.X] in
lemma val_map (v : A.ratLie)
    {x : A.alg.X.pt R} {y : A.alg.X.pt S}
    (φ : R →+* S) (e : x.map φ = y) :
    A.alg.π.tangentMap φ e (val v x) = val v y := by
  subst y
  have := translate_lieMap φ rfl (A.mkPt x rfl) (A.extend _ v)
  rw [lieMap_extend, ← val_eq] at this
  exact this.symm

def field (v : A.ratLie) : (Tang A).Sections :=
  (Bundle.exists_section (F := Tan _) (val v) (val_map v)).choose

lemma at_field (v : A.ratLie) (x : A.alg.X.pt R) :
    Euler.fieldAt (field v) x = val v x :=
  (Bundle.exists_section (F := Tan _) (val v) (val_map v)).choose_spec x

lemma field_apply (v : A.ratLie) (x : A.alg.X) :
    field v x () = val v (A.alg.X.ptOs x) :=
  (Bundle.eval_ptOs ..).symm.trans (at_field ..)

end

def fieldLin : A.ratLie →ₛₗ[A.alg.π.spSections] (Tang A).Sections where
  toFun := field
  map_add' v w := by
    ext x ⟨⟩
    change _ = field v x () + field w x ()
    simp only [field_apply,val,map_add]
    rfl
  map_smul' r v := by
    ext x ⟨⟩
    change _ = A.alg.π.spStalk x r • field v x ()
    rw [field_apply,field_apply]
    simp only [val, map_smulₛₗ]
    rw [← Scheme.Hom.spCoord_apply]
    rfl

abbrev parameter (k : Type) [Field k] : Sp k[ε] ⟶ Sp k :=
  (thick (Sp.pt (.id k))).hom

def z : A.ratLie →+ Sec A (parameter k) :=
  Sec.ofPt.toAddMonoidHom.comp (A.dualHom _)

omit [Smooth A.alg.π] [IsLocallyNoetherian A.alg.X] in
lemma z_inj : Function.Injective (z (A := A)) :=
  fun _ _ h => dualPt_injective (Sec.ofPt.injective h)

variable {X : Scheme.{0}} {s : X ⟶ Sp k}

private lemma evalE {R : Type} [CommRing R] (y : (Sp k[ε]).pt R) (q : (Sp k).pt R)
    (w : (parameter k).pt y = q) :
    ∃ e : R[ε] →+* R, (∀ a b, e ⟨a,b⟩ = a + y.toRingHom ε * b) ∧
      e.comp (algebraMap R R[ε]) = .id R ∧
      e.comp (mapCoeff q.toRingHom) = y.toRingHom := by
  let L := DualNumber.lift ⟨(AlgHom.id R R, y.toRingHom ε),
    by rw [← map_mul, eps_mul_eps, map_zero], fun _ => Commute.all ..⟩
  have id : L.toRingHom.comp (algebraMap R R[ε]) = .id R :=
    RingHom.ext fun r => L.commutes r
  refine ⟨L.toRingHom, fun a b => by rw [mul_comm]; rfl, id, DualNumber.ringHom_ext ?_ ?_⟩
  · rw [RingHom.comp_assoc, mapCoeff_comp_algebraMap, ← RingHom.comp_assoc, id,
      RingHom.id_comp, ← w]
    simp [parameter,thick]
    change ((Sp.map _).pt y).toRingHom = _
    rw [Sp.map_pt, Sp.toRingHom_pt]
  · simp [L, lift_apply_apply]

lemma motion (v : A.ratLie) (f : X ⟶ Sp k[ε]) (w : f ≫ parameter k = s)
    (t : Sec A s) :
    Euler.Motion (field v) t.hom (t + Sec.pull f w (z v)).hom (f.spCoord ε) := by
  intro R _ _ x
  let q := s.pt x
  let a : Sec A s →+ A.pt q := Sec.atPt x rfl
  obtain ⟨e,he,id,h⟩ := evalE (f.pt x) q (by rw [← Scheme.pt.pt_comp,w])
  have m : (thick q).map e = q := by rw [thick, Scheme.pt.map_map,id, Scheme.pt.map_id]
  rw [Scheme.Hom.eval_spCoord, at_field]
  refine ⟨e,he,?_⟩
  change (Scheme.Hom.Tangent.dualPt (val v (a t).val)).map e = (a _).val
  rw [val_eq, dualPt_translate, ← AGp.val_map _ m, map_add, map_add]
  refine congrArg _ (congrArg₂ (· + ·) (pt.ext ?_) (pt.ext ?_))
  · rw [AGp.val_map,val_liftDual, Scheme.pt.map_map,id, Scheme.pt.map_id]
  · rw [AGp.val_map, AGp.extend, dualPt_lieMap, AGp.val_map, Scheme.pt.map_map,h]
    refine Scheme.pt.ext ?_
    change Sp.map (Sp.pre (x.hom ≫ f)) ≫ _ = x.hom ≫ f ≫ v.dualPt.val.hom
    rw [Sp.map_pre, ← Category.assoc]

open Euler

variable {ι : Type} [Finite ι] (i : A.alg.X ⟶ PSpace ι) {p : ℕ}

lemma obstruct (hp : (p : k) = 0) (h : Separates p A (A.alg.X.pic (L i))) (v : A.ratLie)
    (w : (M i).Sections)
    (e : (proj i).sections w = (df i A.alg.π).sheaf.sections (field v)) :
    v = 0 := by
  rw [← z_inj.eq_iff,map_zero]
  apply h
  · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul k,hp,zero_smul,map_zero]
  · intro Y s f g x y
    have r (t : Sec A s) : delta t (Sec.pull f g (z v)) (A.alg.X.pic (L i)) = 0 := by
      rw [delta, AddMonoidHom.sub_apply, sub_eq_zero,
          Scheme.Hom.picMap_pic, Scheme.Hom.picMap_pic, Y.pic_eq]
      exact invariant i _ _ e (f.regAt_spCoord _) (motion v f g t)
    rw [r,r]

private def edge (n : ℤ) :=
  ((sequence i).conn (i := n) rfl).comp ((df i A.alg.π).sheaf.H n)

variable [RigidTheory] [AVLower]

private lemma surj0 (hp : (p : k) = 0) (av : A.AbVar)
    (h : Separates p A (A.alg.X.pic (L i))) : Function.Surjective (edge i 0) := by
  let α := A.alg.π.spSections
  let := Module.compHom (Tang A).Sections α
  let := (Tang A).scalar α
  let := (T i).sheaf.scalar α
  let := A.alg.π.osc
  let v : A.ratLie →ₗ[k] (Tang A).Sections :=
    ⟨fieldLin.toAddHom, fieldLin.map_smul'⟩
  let g : A.ratLie →ₗ[k] A.alg.X.OH 1 :=
    (sequence i).connLinear α (zero_add 1) ∘ₗ (df i _).sheaf.HLinear α 0 ∘ₗ
      ((Tang A).hZeroLinear α).toLinearMap ∘ₗ v
  suffices Function.Surjective g from fun y => by
    obtain ⟨x,hx⟩ := this y; exact ⟨_,hx⟩
  have := av.projective
  have := IsProjective.isProper A.alg.π
  have : Module.Finite k (A.alg.X.OH 1) := A.alg.X.𝒪.vb_self.fp.finite_H A.alg.π 1
  let o := A.zeroHom.hom (Classical.arbitrary (Sp k))
  have dim : Module.finrank k (A.alg.X.OH 1) = A.dim :=
    (av.h_one o).trans (av.toGood.rdim_eq o)
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim.symm).mp
  apply (injective_iff_map_eq_zero g).mpr
  intro x hx
  obtain ⟨w,hw⟩ := ((sequence i).les.right (zero_add 1)
    ((df i _).sheaf.H 0 ((Tang A).hZero (field x)))).mp hx
  obtain ⟨w,rfl⟩ := (M i).hZero.surjective w
  rw [ModSh.Hom.H_hZero, ModSh.Hom.H_hZero] at hw
  exact obstruct i hp h x w ((T i).sheaf.hZero.injective hw)

private lemma surj1 (hp : (p : k) = 0) (av : A.AbVar)
    (h : Separates p A (A.alg.X.pic (L i))) : Function.Surjective (edge i 1) := by
  intro z
  refine av.generate (edge i 1).range ?_ z
  intro x y
  obtain ⟨t,rfl⟩ := surj0 i hp av h x
  refine ⟨(Tang A).cup (zero_add 1) t y, ?_⟩
  simp only [edge, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [ModSh.Hom.H_cup]
  exact (sequence i).conn_cup (zero_add 1) (zero_add 1) rfl _ _

lemma full (hp : (p : k) = 0) (av : A.AbVar)
    (h : Separates p A (A.alg.X.pic (L i)))
    (van : (L i).toMod.Acyclic) :
    Function.Surjective ((df i A.alg.π).sheaf.H 1) := by
  have ac : (M i).Acyclic := ModSh.acyclic_pi _ (fun _ => van)
  intro y
  obtain ⟨x,hx⟩ := surj1 i hp av h ((sequence i).conn rfl y)
  exact ⟨x, Cx.inj_of_exact_zero ((sequence i).les.right rfl) (ac _ (by decide)) hx⟩

end Direction
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
