module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Construct
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Extension
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Extend
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Prime

/-!
# Line laws

Extend a rigidified additive line from an abelian scheme to a smooth
connected-fiber model. The extension evaluates the product of two
frames over any local ring; the operation agrees with the product from
the biextension if the original line was a row of a biextension.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [Flat f] [Mono f]
private lemma rawUnit_surj : Function.Surjective f.rawUnitMap := by
  intro t
  have (y : X) : ∃ a : (X.Os y)ˣ, ∀ x e, f.mapOs' x y e a = t.val x := by
    by_cases h : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨a,ha⟩ := (f.bijective_mapOs_of_flat_mono x).surjective (t.val x)
      have u : IsUnit a := by
        rw [← isUnit_map_iff (f.mapOs x), ha]
        exact (MulEquiv.piUnits t x).isUnit
      exact ⟨u.unit, fun z e => by obtain rfl := f.injective e; exact ha⟩
    · exact ⟨1,fun x e => (h ⟨x,e⟩).elim⟩
  choose s hs using this
  exact ⟨MulEquiv.piUnits.symm s, Units.ext (funext fun x => hs _ x rfl)⟩

lemma lineMap_surjective [IsLocallyNoetherian X] [IsNoetherian Y]
    (reg : ∀ x, IsRegularLocalRing (X.Os x)) : Function.Surjective f.lineMap := by
  intro L
  obtain ⟨P,h⟩ := f.picMap_surjective reg (Y.pic L)
  obtain ⟨M,rfl⟩ := X.pic_surjective P
  change Y.pic (f.lineMap M) = _ at h
  rw [pic_eq, LineBundle.isomorphic_iff] at h
  obtain ⟨u,rfl⟩ := h
  obtain ⟨a,rfl⟩ := rawUnit_surj f u
  refine ⟨X.principalLine a * M, ?_⟩
  rw [map_mul,lineMap_principalLine]
  rfl

end AlgebraicGeometry.Scheme.Hom

namespace OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {k : Type} [CommRing k] {A D : AGp (Sp k)}
  (P : Biext D A) (y : D.ratPt)
  {S : Scheme} {G : AGp S} {j : Sp k ⟶ S} (c : Cart j A G)

/-- An extension of a row of a biextension to the model. -/
structure RowLaw where
  L : G.alg.X.Line
  one : G.zeroHom.hom.lineMap L = 1
  base : c.alg.hom.lineMap L = Depot.cut P.L y
  r {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} : G.pt s → G.pt s → Ink R
  move {R T : Type} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
    {s : S.pt R} {t : S.pt T} (φ : R →+* T) (h : s.map φ = t) (a b : G.pt s) :
    r (G.map φ h a) (G.map φ h b) =
      tr L φ (a+b).val - tr L φ a.val - tr L φ b.val + Ink.map φ (r a b)
  agree {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (a b : A.pt s) :
    r (c.pt rfl a) (c.pt rfl b) = P.r (D.ratMap s y) a b

namespace RowLaw

open FrameEval

private lemma comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Line) :
    (f ≫ g).lineMap L = f.lineMap (g.lineMap L) := by rw [Scheme.Hom.comp_lineMap]; rfl

private lemma line [AlgebraicGeometry.IsNoetherian (Sp k)] [AlgebraicGeometry.IsNoetherian S]
    (reg : ∀ s, IsRegularLocalRing (S.Os s)) [Flat j] [Mono j]
    (sm : Smooth G.alg.π) :
    ∃ L, G.zeroHom.hom.lineMap L = 1 ∧ c.alg.hom.lineMap L = Depot.cut P.L y := by
  have : Flat c.alg.hom :=
    MorphismProperty.of_isPullback (P := @Flat) c.alg.pb.flip inferInstance
  have := c.alg.pb.mono_fst_of_mono
  obtain ⟨L,h⟩ := c.alg.hom.lineMap_surjective (fun x => (G.alg.π.smoothAt x).regular)
    (Depot.cut P.L y)
  refine ⟨L / (0 : G ⟶ G).alg.hom.lineMap L, ?_, ?_⟩
  · rw [map_div, ← comp, zeroHom_eq, ← Sec.map_hom, map_zero, div_self']
  · rw [map_div, ← comp, ← c.comm_zero c, comp, h]
    suffices (0 : A ⟶ A).alg.hom.lineMap (Depot.cut P.L y) = 1 by rw [this,div_one]
    refine tr_ext ?_
    intros
    rw [tr_one, tr_pull, alg_val, Depot.tr_cut]
    simp

lemma pic_cut : A.alg.X.pic (Depot.cut P.L y) = P.pic.swap.row (Sec.ofRat y) := by
  have e := P.pic_cut y (Sec.res _ (Sec.ofRat y)) (Sec.identity A) (by rfl)
  rw [Sec.identity_hom,Scheme.Hom.id_picMap, ← P.pic.eval_swap] at e
  exact e

private def diff (L : G.alg.X.Line) : (G.prod G).alg.X.Line :=
  (G.fst G + G.snd G).alg.hom.lineMap L /
    (G.fst G).alg.hom.lineMap L / (G.snd G).alg.hom.lineMap L

private lemma diff_pic (L : G.alg.X.Line) :
    (G.prod G).alg.X.pic (diff L) =
      (G.fst G + G.snd G).alg.hom.picMap (G.alg.X.pic L) -
      (G.fst G).alg.hom.picMap (G.alg.X.pic L) -
      (G.snd G).alg.hom.picMap (G.alg.X.pic L) := rfl

private lemma diff_cut [IsLocallyNoetherian (Sp k)] :
    (A.prod A).alg.X.pic (diff (Depot.cut P.L y)) = 0 := by
  have h (f : A.prod A ⟶ A) : f.alg.hom = (Sec.map f (Sec.identity _)).hom := by
    rw [Sec.map_hom,Sec.identity_hom, Category.id_comp]
  rw [diff_pic, pic_cut,h,h (A.fst A),h (A.snd A),
    Bi.picMap_row, Bi.picMap_row, Bi.picMap_row,
    Sec.map_addHom, P.isBi.swap.add_left]
  abel

variable {P y c}

private lemma diff_frame [IsLocallyNoetherian (Sp k)] (det : (c.prod c).Detects)
    (L : G.alg.X.Line) (one : G.zeroHom.hom.lineMap L = 1)
    (base : c.alg.hom.lineMap L = Depot.cut P.L y) :
    ∃ u : (G.prod G).alg.X.Rawˣ, (diff L).Reg u.val := by
  have h : (G.prod G).alg.X.pic (diff L) = 0 := by
    apply det
    · rw [map_zero]
      change (A.prod A).alg.X.pic ((c.prod c).alg.hom.lineMap (diff L)) = _
      rw [diff,map_div,map_div,← comp,← comp,← comp,
        ← (c.comm_fst c).add (c.comm_snd c), ← c.comm_fst c, ← c.comm_snd c,
        comp,comp,comp,base]
      exact diff_cut ..
    · have e : G.origin (G.alg.X.pic L) = 0 := by
        change S.pic (G.zeroHom.hom.lineMap L) = _
        rw [one,Scheme.pic_one]
      rw [map_zero,diff_pic,map_sub,map_sub,origin_pull,origin_pull,origin_pull,e,sub_self,sub_self]
  obtain ⟨u,hu⟩ := ((Scheme.pic_eq_zero _).mp h).symm
  rw [mul_one] at hu
  exact ⟨u,hu ▸ LineBundle.reg_principal _ u⟩

variable {R T : Type} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
  {s : S.pt R} {t : S.pt T}

private def shift (u : (G.prod G).alg.X.Rawˣ) (a b : G.pt s) : Ink R :=
  shade (pairPt a b).val u - shade (pairPt (0 : G.pt s) (0 : G.pt s)).val u

variable {L : G.alg.X.Line} (one : G.zeroHom.hom.lineMap L = 1)
    {u : (G.prod G).alg.X.Rawˣ}
include one

private lemma shift_move (reg : (diff L).Reg u.val) (φ : R →+* T) (h : s.map φ = t) (a b : G.pt s) :
    shift u (G.map φ h a) (G.map φ h b) =
      tr L φ (a+b).val - tr L φ a.val - tr L φ b.val + Ink.map φ (shift u a b) := by
  have key (a b : G.pt s) :
      shade (pairPt (G.map φ h a) (G.map φ h b)).val u =
        tr L φ (a+b).val - tr L φ a.val - tr L φ b.val +
          Ink.map φ (shade (pairPt a b).val u) := by
    rw [← map_pairPt,val_map,FrameEval.move φ (reg _),diff,tr_div,tr_div,
      tr_pull,tr_pull,tr_pull,alg_val,alg_val,alg_val]
    simp
  have z := key 0 0
  rw [map_zero,add_zero,← zeroHom_val, ← tr_pull,one,tr_one,sub_self,sub_self,zero_add] at z
  rw [shift,key,z,shift,map_sub,add_sub_assoc]

omit one

variable (P y c)

theorem exists_law [AlgebraicGeometry.IsNoetherian (Sp k)] [IsIntegral (Sp k)]
    [AlgebraicGeometry.IsNoetherian S] [IsIntegral S]
    (reg : ∀ s, IsRegularLocalRing (S.Os s)) [Flat j] [Mono j]
    [RigidTheory] (av : A.AbVar) (good : G.Good) :
    Nonempty (RowLaw P y c) := by
  obtain ⟨L,o,b⟩ := line P y c reg good.smooth
  obtain ⟨u,hu⟩ := diff_frame ((c.prod c).detects_vertical reg (good.prod good)) L o b
  refine ⟨L,o,b,shift u,shift_move o hu,?_⟩
  intro _ _ _ s x z
  refine sub_eq_zero.mp (solidFamily_abVar.lock2 av av
    (fun a b => shift u (c.pt rfl a) (c.pt rfl b) - P.r (D.ratMap _ y) a b)
    x z (by simp [shift]) ?_)
  intro _ _ _ _ _ _ s t φ h a d
  have hj : (j.pt s).map φ = j.pt t := by rw [← Scheme.pt.pt_map, h]
  have trc (a : A.pt s) : tr L φ (c.pt rfl a).val = gap P.L φ (D.ratMap _ y) a := by
    rw [← Depot.tr_cut, ← b,tr_pull]
    rfl
  rw [c.pt_map rfl rfl _ _ hj, c.pt_map rfl rfl _ _ hj, shift_move o hu,
    ← map_add, trc,trc,trc, ← map_ratMap φ h y, P.move_r,map_sub,
    add_sub_add_left_eq_sub]

variable {P y c} (J : RowLaw P y c)

lemma tr_zero (φ : R →+* T) : tr J.L φ (0 : G.pt s).val = 0 := by
  rw [← zeroHom_val, ← tr_pull,J.one,tr_one]

lemma origin : G.origin (G.alg.X.pic J.L) = 0 := by
  change S.pic (G.zeroHom.hom.lineMap J.L) = 0
  rw [J.one,Scheme.pic_one]

lemma class_base : c.alg.hom.picMap (G.alg.X.pic J.L) = P.pic.swap.row (Sec.ofRat y) := by
  rw [← pic_cut, ← J.base]
  rfl

end RowLaw
end OAI.NumberTheory.Transcendence.AGp
