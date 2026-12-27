module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Ledger
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.ActDecay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Kindling


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open Raw Recovery P4 _root_.CategoryTheory CategoryTheory

variable {C : Context}

open Limits Common SharedCat

section Regular

variable (D : Sheet C) {v : Place ℚ} {X : ModuleCat.{0} ℤ} {N : FAb}

open Subobject

/- At degree zero every wired local cochain reads as a regular vertex input.
Use generators as in OAI/NumberTheory/BirchSwinnertonDyer/BSD/P3/Raw/Sheet/Emit.lean. -/

attribute [local instance 10] AddCommGroup.toIntModule in
private lemma regular_emit (a : Wheel C (.laur v)) (ha : a.val.face = {a.val.root})
    (f : Paint → (X ⟶ N.obj))
    (hf : ∀ x, (Node.laur v).Label a.val.face (fun p => f p x)) :
    At ((D.wide a.val N).band v) 0 (D.emit a N f) := by
  rw [At.iff_proj]
  refine EW.ext _ _ _ (fun x => ?_)
  rw [comp_zero,← Category.assoc,← At.iff_proj]
  let M := FAb.of (ModuleCat.of ℤ (N.obj → N.obj))
  let proj (y : N.obj) : M ⟶ N := ⟨ModuleCat.ofHom (LinearMap.proj y)⟩
  let g p := proj (f p x)
  have hg : (Node.laur v).Label a.val.face g := (hf x).map proj
  rw [Sheet.gen_emit D a hf]
  have n := D.pulse_of a (id : M.obj) hg
  obtain ⟨F,_,seen⟩ := hg.seen
  have hp : Raw.Pure F a.val :=
    fun i ⟨hi,h⟩ => (h (by simpa [ha] using hi)).elim
  have t : At ((D.wide a.val M).band v) 0 (D.tap a M) :=
    ⟨_,D.kindling_tap ..⟩
  change D.pulse a N (fun p => f p x) = _ at n
  rw [n]
  apply At.pre
  rw [At.iff_image,image_comp,push_le_iff_le_pull]
  exact (At.iff_image.mp t).trans (mapsTo_iff_le_pull.mp (D.depth_act_pure hp hg seen 0))

end Regular

namespace Trial
variable (T : Trial C) (M : T.Rep) (v : T.FinP) {U : Actual C}

open Stars

lemma landing (c : K.obj U ⟶ (T.Local M v).X 0) (x : T.Pencil M (T.low v) U)
    (hx : c ≫ (T.answer M v).f 0 = T.draw M (T.low v) x) :
    T.Near M (T.low v) x := by
  intro i
  let w : Place ℚ := T.low v
  let a := T.chart (T.pt i) w
  let X : Station (.laur w) := T.station M w
  let s := FaceLimit.tip i
  have card : s.val.card = 0+1 := Finset.card_singleton _
  let u := FaceRead.vertices s.val card
  have hu : ∀ k, u k ∈ a.val.face := FaceRead.mem _ _
  let G := T.D.W.obj (X.ambient.X ((0:ℕ):ℤ))
  let r : G ⟶ T.L M (T.pt i) w := X.read T.D a u hu
  have q : (T.answer M v).f 0 ≫ (T.rowParts M w).π i = K.map r :=
    X.eval_proj T.D T.J s card a le_rfl
  have er : r = X.emit T.D a u := Category.comp_id _
  obtain ⟨d,hd⟩ := K.map_surjective (show K.obj U ⟶ K.obj G from c)
  have eq : d ≫ r = x i := by
    apply K.map_injective
    rw [K.map_comp,hd,← q]
    refine (Category.assoc c ((T.answer M v).f 0) ((T.rowParts M w).π i)).symm.trans ?_
    rw [hx]
    exact pack_π (T.rowParts M w) x i
  have ne : w ≠ arch := fun e => T.low_ne v (Subtype.ext e)
  have a₀ : At (T.band M (T.pt i) w) 0 r := by
    rw [er]
    exact regular_emit T.D a rfl _ (X.label_listen a.val.root_mem hu)
  rw [T.level_zero ne,← eq]
  exact a₀.pre d

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {M} {N : T.Rep}

/-- If a wired boundary with parameter U, it's a boundary
after an epi cover of U in actuals. -/
private lemma primitive (a : K.obj U ⟶ (T.Local M v).X 1)
    (ha : a ≫ (T.Local M v).d 1 (1+1) = 0)
    (z : clsHom (T.Local M v) 1 a ha = 0) :
    ∃ (V : Actual C) (p : V ⟶ U) (_ : Epi p) (y : K.obj V ⟶ (T.Local M v).X 0),
      K.map p ≫ a = y ≫ (T.Local M v).d 0 1 := by
  obtain ⟨_,q,hq,b,r⟩ := (clsHom_eq_zero_iff (T.Local M v) 1 0 rfl a ha).mp z
  let L := T.Local M v
  let f := biprod.desc a (-L.d 0 1)
  have term (i) : AdmitsLen (L.X i) :=
    ⟨T.D.W.obj (((T.station M (T.low v)).ambient).X i),⟨.refl _⟩⟩
  have g : AdmitsLen (K.obj U) := ⟨_,⟨.refl _⟩⟩
  obtain ⟨V,⟨e⟩⟩ := AdmitsLen.kernel f (.biprod g (term 0)) (term 1)
  let k := kernel.ι f
  obtain ⟨p,eq⟩ := K.map_surjective (e.hom ≫ k ≫ biprod.fst)
  refine ⟨V,p,?_,e.hom ≫ k ≫ biprod.snd,?_⟩
  · have h : biprod.lift q b ≫ f = 0 := by
      rw [show f = biprod.desc a (-(T.Local M v).d 0 1) from rfl,biprod.lift_desc,
        Preadditive.comp_neg,r,add_neg_cancel]
    exact K.epi_of_epi_map (epi_of_epi_fac (show (kernel.lift f _ h ≫ e.inv) ≫ K.map p = q
      by rw [eq,Category.assoc,e.inv_hom_id_assoc]; unfold k; rw [kernel.lift_ι_assoc,biprod.lift_fst]))
  · have h : biprod.fst ≫ a - biprod.snd ≫ (T.Local M v).d 0 1 = f := by
      apply biprod.hom_ext' <;> simp [f,L]
    rw [eq,Category.assoc,Category.assoc,Category.assoc,Category.assoc,← sub_eq_zero,
      ← Preadditive.comp_sub,← Preadditive.comp_sub,h,show k ≫ f = 0 from kernel.condition _,
      comp_zero]

private lemma native_act (s : T.Standing) (f : M ⟶ N) :
    (T.native M v 1).hom ≫ homologyMap (T.ringAt v f) 1 =
      T.D.PW.map ((f.hom.loc T.atlas.ref (T.low v)).H 1) ≫ (T.native N v 1).hom := by
  have i : Mono (homologyMap (T.answer N v) 1) :=
    (T.atlas.mono_laurentAlpha_iff ..).mp (s.h1 N (T.low v))
  rw [← cancel_mono (homologyMap (T.answer N v) 1),Category.assoc,← homologyMap_comp,
    ← T.answer_map f v,homologyMap_comp,← Category.assoc,Category.assoc (T.D.PW.map _)]
  exact T.atlas.laurentAlpha_naturality T.D T.J _ _ _

variable (e : T.E)

/-- At v, the arc value is the sum of a coboundary from regular vertices
and (minus) the evaluation of a wired local 1-cocycle. -/
def Whistle (z : U ⟶ T.G M e.a) : Prop :=
  ∃ (x : T.Pencil M (T.low v) U) (a : K.obj U ⟶ (T.Local M v).X 1),
    T.Near M (T.low v) x ∧ a ≫ (T.Local M v).d 1 (1+1) = 0 ∧
    K.map (z ≫ T.loc M e.a (T.low v)) =
      K.map (T.diff M (T.low v) x e) - a ≫ (T.answer M v).f 1 ≫ T.edge M (T.low v) e

namespace Measure

variable {T} (m : T.Measure)

lemma cost_zero (s : T.Standing) {n} (eff : m.stamp.Effaces n) :
    n • homologyMap (T.ringAt v m.i) 1 = 0 := by
  rw [← cancel_epi (T.native m.M v 1).hom,Preadditive.comp_nsmul,T.native_act v s m.i,
    ← Preadditive.nsmul_comp,← T.D.PW.map_nsmul]
  have q : n • (m.i.hom.loc T.atlas.ref (T.low v)).H 1 = 0 :=
    eff T.atlas.ref v.val v.property
  rw [q,T.D.PW.map_zero,zero_comp,comp_zero]

lemma clears_whistle (s : T.Standing) {n} (eff : m.stamp.Effaces n)
    (z : U ⟶ T.G m.M e.a) (h : T.Whistle v e z) :
    m.Clears e ((n • 𝟙 U) ≫ z) (T.low v) := by
  obtain ⟨x,a,nx,ha,eq⟩ := h
  let w : Place ℚ := T.low v
  let f := T.ringAt v m.i
  let r := n • 𝟙 U
  let b := K.map r ≫ a ≫ f.f 1
  have hb : b ≫ (T.Local m.B v).d 1 (1+1) = 0 := by
    exact (Category.assoc ..).trans (by rw [cycleHom_map _ _ f a ha, comp_zero])
  have cz : clsHom (T.Local m.B v) 1 b hb = 0 := by
    rw [← comp_clsHom _ _ _ (cycleHom_map _ _ f a ha) (K.map r),
      ← clsHom_homologyMap _ _ a ha]
    unfold r
    rw [K.map_nsmul,K.map_id,Preadditive.nsmul_comp,Category.id_comp,
      ← Preadditive.comp_nsmul,m.cost_zero v s eff,comp_zero]
  obtain ⟨V,p,hp,y,hy⟩ := T.primitive v b hb cz
  obtain ⟨j,hj⟩ := (T.draw_bijective m.B w).2 (y ≫ (T.answer m.B v).f 0)
  let q := p ≫ r
  have sy : K.map q ≫ a ≫ (T.answer m.M v).f 1 ≫ (T.rowMap w m.i).f 1 =
      T.draw m.B w j ≫ (T.Row m.B w).d 0 1 := by
    rw [← comp_f,T.answer_map,comp_f,hj,Category.assoc,(T.answer m.B v).comm]
    rw [show K.map q = _ from K.map_comp p r]
    rw [← Category.assoc y,← hy]
    unfold b
    simp only [Category.assoc]
    rfl
  let x' : T.Pencil m.B w V := fun i => q ≫ T.pencilMap w m.i x i
  refine ⟨V,p,hp,x' - j,fun i => At.sub ((m.at_i (nx i)).pre q)
    (T.landing m.B v y j hj.symm i),?_⟩
  have dd : T.diff m.B w (x' - j) e =
      q ≫ T.diff m.M w x e ≫ T.mapL e.a w m.i - T.diff m.B w j e := by
    rw [T.diff_map,T.diff_pre]
    simp only [x',diff,Pi.sub_apply,Preadditive.sub_comp]
    abel
  rw [dd, Category.assoc r,← Category.assoc z,← Category.assoc p]
  apply K.map_injective
  rw [K.map_comp,K.map_comp _ (T.mapL ..),eq,Preadditive.sub_comp,
    Preadditive.comp_sub,K.map_sub]
  congr 1
  · rw [K.map_comp q,K.map_comp (T.diff ..)]
  · rw [Category.assoc,Category.assoc,← T.row_edge,← T.draw_edge,
      ← Category.assoc (T.draw ..),← sy]
    simp only [Category.assoc]
    rfl

theorem cost_member (s : T.Standing) {n} (eff : m.stamp.Effaces n)
    (he : e.Good) (z : U ⟶ T.G m.M e.a)
    (reg : At (T.band m.M e.a arch) 0 (z ≫ T.loc m.M e.a arch))
    (h : ∀ v, T.Whistle v e z) :
    m.Member e ((n • 𝟙 U) ≫ z) := by
  apply m.member e he
  · rw [Category.assoc]; exact reg.pre _
  intro w hw ne
  cases w with
  | finite v =>
      exact m.clears_whistle ⟨v,hw⟩ e s eff z (h _)
  | _ => exact (ne rfl).elim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Measure
