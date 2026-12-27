module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Whole.Force
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Whole.Tone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Through
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathAlgebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Curve

/-!
# Fusing two singing paths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open Common TruncPath Plate CategoryTheory
open scoped Common.Analytic TensorProduct

namespace Whole

open Function Cord
local notation "b" => arch (placeQ ())

variable {H : Cord meshQ} {C X Y : QP ℚ}

private theorem pairArc {x x' : X.Seat} {y y' : Y.Seat}
    (p : Arc (x.tip b) (x'.tip b)) (q : Arc (y.tip b) (y'.tip b)) :
    ∃ r : Arc ((QP.prodLift x y).tip b) ((QP.prodLift x' y').tip b),
    send ((X.prodFst Y).pt b).hom rfl rfl r = p ∧
    send ((X.prodSnd Y).pt b).hom rfl rfl r = q := by
  induction p using Quotient.inductionOn with | _ p =>
  induction q using Quotient.inductionOn with | _ q =>
  let e : X.pt b × Y.pt b ≃ₜ (X.prod Y).pt b :=
    (X.space.prodHomeo Y.space b).symm
  refine ⟨.mk ((p.prod q).map e.continuous), ?_, ?_⟩
  · rw [send_rfl]; rfl
  · rw [send_rfl]; rfl


private def onLoop (f : C ⟶ X) {u : C.Seat} {x : X.Seat} (h : u ≫ f = x) :
    Loop (u.tip b) →* Loop (x.tip b) where
  toFun := send (f.pt b).hom (f.tip_eq h b) (f.tip_eq h b)
  map_one' := send_refl ..
  map_mul' _ _ := send_trans (hb:=f.tip_eq h b) ..

private theorem send_smul (f : C ⟶ X) {u v : C.Seat} {x y : X.Seat}
    (h : u ≫ f = x) (k : v ≫ f = y)
    (g : Loop (u.tip b)) (p : Arc (u.tip b) (v.tip b)) :
    send (f.pt b).hom (f.tip_eq h b) (f.tip_eq k b) (g • p) =
      onLoop f h g • send (f.pt b).hom (f.tip_eq h b) (f.tip_eq k b) p :=
  send_trans (f.pt b).hom (f.tip_eq h b) (f.tip_eq h b) (f.tip_eq k b) (Loop.arc g) p

private theorem free_arc {Z : Type} [TopologicalSpace Z] {x y : Z}
    {p : Arc x y} {f g : Loop x}
    (e : f • p = g • p) : f = g := by
  have := congrArg (fun t : Arc x y => t.trans p.symm) e
  simp only [smul_def, Path.Homotopic.Quotient.trans_assoc] at this
  apply Loop.arc.injective
  simpa using this

open AlgebraicGeometry in
private theorem funnel [hX : X.AffCurve] [hY : Y.AffCurve]
    (x x' : X.Seat) (y y' : Y.Seat) :
    ∃ (C : QP ℚ) (_ : C.AffCurve) (u v : C.Seat) (f : C ⟶ X) (g : C ⟶ Y)
      (hu : u ≫ f = x) (hv : v ≫ f = x') (ku : u ≫ g = y) (kv : v ≫ g = y'),
      u ≠ v ∧ ∀ p q, ∃ r,
        send (f.pt b).hom (f.tip_eq hu b) (f.tip_eq hv b) r = p ∧
        send (g.pt b).hom (g.tip_eq ku b) (g.tip_eq kv b) r = q := by
  have : IsAffineHom (X.prod Y).space.scheme.hom :=
    GeoOps.prop_prod @IsAffineHom hX.affine hY.affine
  have := isAffine_of_isAffineHom (X.prod Y).space.scheme.hom
  have : PathConnectedSpace (X.pt b) := curve_pathConnected X.space b
  have : PathConnectedSpace (Y.pt b) := curve_pathConnected Y.space b
  let p : Arc (x.tip b) (x'.tip b) := .mk (PathConnectedSpace.somePath ..)
  let q : Arc (y.tip b) (y'.tip b) := .mk (PathConnectedSpace.somePath ..)
  have hx : Group.FG (Loop (x.tip b)) :=
    inferInstanceAs (Group.FG (Loop (X := X.space.pt b) (x.tip b)))
  have hy : Group.FG (Loop (y.tip b)) :=
    inferInstanceAs (Group.FG (Loop (X := Y.space.pt b) (y.tip b)))
  let P := Loop (x.tip b) × Loop (y.tip b)
  obtain ⟨S,hS,sf⟩ := Group.fg_iff.mp (inferInstance : Group.FG P)
  let w : Option S → P := (Option.elim · 1 Subtype.val)
  have : Finite S := sf
  choose pairs hp hq using fun i => pairArc ((w i).1 • p) ((w i).2 • q)
  obtain ⟨C,hC,u,v,a,au,av,r,ne,hr⟩ := (X.prod Y).throughPaths b _ _ pairs
  let f := a ≫ X.prodFst Y
  let g := a ≫ X.prodSnd Y
  have hu : u ≫ f = x := by unfold f; rw [← Category.assoc,au]; rfl
  have hv : v ≫ f = x' := by unfold f; rw [← Category.assoc,av]; rfl
  have ku : u ≫ g = y := by unfold g; rw [← Category.assoc,au]; rfl
  have kv : v ≫ g = y' := by unfold g; rw [← Category.assoc,av]; rfl
  have ep i : send (f.pt b).hom (f.tip_eq hu b) (f.tip_eq hv b) (r i) = (w i).1 • p := by
    rw [← hp,← hr]
    exact (send_comp (fun _ => rfl) _).symm
  have eq i : send (g.pt b).hom (g.tip_eq ku b) (g.tip_eq kv b) (r i) = (w i).2 • q := by
    rw [← hq,← hr]
    exact (send_comp (fun _ => rfl) _).symm
  have ep0 := (ep none).trans (one_smul _ p)
  have eq0 := (eq none).trans (one_smul _ q)
  let h : Loop (u.tip b) →* P := (onLoop f hu).prod (onLoop g ku)
  have top : (⊤ : Subgroup P) ≤ h.range := by
    rw [← hS, Subgroup.closure_le]
    intro z hz
    let i := some (⟨z,hz⟩ : S)
    obtain ⟨k,hk⟩ := transitive (r none) (r i)
    have l := ep i
    have m := eq i
    rw [← hk,send_smul f hu hv,ep0] at l
    rw [← hk,send_smul g ku kv,eq0] at m
    exact ⟨k,Prod.ext (free_arc l) (free_arc m)⟩
  refine ⟨C,hC,u,v,f,g,hu,hv,ku,kv,ne,fun p' q' => ?_⟩
  obtain ⟨k,rfl⟩ := transitive p p'
  obtain ⟨l,rfl⟩ := transitive q q'
  obtain ⟨j,hj⟩ := show (k,l) ∈ h.range from top (Subgroup.mem_top _)
  have e : onLoop f hu j = k := congrArg Prod.fst hj
  have e' : onLoop g ku j = l := congrArg Prod.snd hj
  exact ⟨j • r none,by rw [send_smul f hu hv,ep0,e],by rw [send_smul g ku kv,eq0,e']⟩

private theorem rise {d : ℕ} {a a' : Prop} (s : Sings (H.twist d) d a) :
    Sings (H.twist (d+1:ℕ)) (d+1) a' := by
  obtain ⟨X,hX,x,x',-,f,hf,sf⟩ := s
  obtain ⟨Y,hY,y,y',-,g,hg,sg⟩ := sings_tate
  obtain ⟨C,hC,u,v,i,j,hu,hv,ku,kv,ne,onto⟩ := funnel x x' y y'
  let A := f ∘ₗ mapTo (i.pt b).hom (i.tip_eq hu b) (i.tip_eq hv b)
  let B := g ∘ₗ mapTo (j.pt b).hom (j.tip_eq ku b) (j.tip_eq kv b)
  let l := (LinearMap.lsmul ℚ H.space).flip.compl₁₂ A B
  have hl : (C.pathQ d u v).PairQ (C.pathQ 1 u v) (H.twist (d+1:ℕ)) l :=
    ((pair_lsmul H).flip.twist d 1 (d+1:ℕ) (by omega)).compl₁₂
      (hf.comp (i.path placeQ d hu hv)) (hg.comp (j.path placeQ 1 ku kv))
  let t := TensorProduct.lift l ∘ₗ duplicate d 1
  refine ⟨C,hC,u,v,fun _ => ne,t,hl.lift.comp (C.path_duplicate placeQ d 1 u v), ?_⟩
  let rg : Arc (y.tip b) (y'.tip b) → ℚ := fun q => g (cls ℚ 1 q)
  have hex : ∃ q, rg q ≠ 0 := by
    by_contra! zero
    have hz : (⊤ : Submodule ℚ (Y.pathQ 1 y y').space) ≤ g.ker := by
      rw [← span_cls, Submodule.span_le]
      rintro _ ⟨q,rfl⟩
      exact zero q
    obtain ⟨q,e,-⟩ := sg (1:ℚ) 0
    exact (one_ne_zero (α:=ℚ)) (e.symm.trans (hz (x:=q) trivial))
  obtain ⟨q,nz⟩ := hex
  let Bq := (rg q • f).prod aug
  have lift : (⊤ : Submodule ℚ (X.pathQ d x x').space) ≤
      (t.prod aug).range.comap Bq := by
    rw [← span_cls, Submodule.span_le]
    rintro _ ⟨p,rfl⟩
    obtain ⟨r,ri,rj⟩ := onto p q
    refine ⟨cls ℚ (d+1) r,Prod.ext ?_ ((aug_cls ..).trans (aug_cls ..).symm)⟩
    change t _ = rg q • _
    unfold t
    rw [LinearMap.comp_apply,duplicate_cls,TensorProduct.lift.tmul]
    change (show ℚ from B (cls ℚ 1 r)) • A (cls ℚ d r) = _
    unfold A B
    rw [LinearMap.comp_apply,LinearMap.comp_apply,mapTo_cls,mapTo_cls,ri,rj]
  intro h c
  obtain ⟨p,hp,ep⟩ := sf ((rg q)⁻¹ • h) c
  obtain ⟨w,ew⟩ := lift (x:=p) trivial
  have hi : t w = rg q • f p := congrArg Prod.fst ew
  rw [hp,smul_inv_smul₀ nz] at hi
  exact ⟨w,hi,(congrArg Prod.snd ew).trans ep⟩

theorem sings_high (E : EC ℚ) {m : ℕ} (hm : 2 ≤ m) :
    Sings (E.qp.cordOne.twist m) m True := by
  induction m, hm using Nat.le_induction with
  | base => exact rise (d:=1) (sings_E E)
  | succ m _ ih => exact rise ih

end Whole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
