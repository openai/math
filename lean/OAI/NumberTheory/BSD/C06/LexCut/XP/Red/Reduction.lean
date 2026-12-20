module

public import OAI.NumberTheory.BSD.C06.LexCut.XP.Red.API
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Red.Spec
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C06.Lex.Length
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Core
public import OAI.NumberTheory.BSD.C06.XP.Stage
import OAI.NumberTheory.BSD.Central.Point.TensorCuts
import OAI.NumberTheory.BSD.C06.LexCut.XP.Box
import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.C06.XP.Grid
import OAI.NumberTheory.BSD.C06.XP.GridDefs
import OAI.NumberTheory.BSD.C06.LexCut.Length
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C06.LexCut.XP.PointAux
import OAI.NumberTheory.BSD.C06.LexCut.GridSite
import OAI.NumberTheory.BSD.C06.XP.MarkInduction

/-!
## Cylinder existence from grid data

In the absence of tensor flatness, we still obtain a cut: it suffices that on
the grid the right factors are proper (vol-multiplying spectators) and good.
No goodness of the left cut is needed.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing Module Kalg
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.LexMod.OnGrid₂
noncomputable section

open RankCircuits.EC (Geo)
open AG ShaFiniteness Stage CylAux

variable {E : Geo} {C : Stage} [C.Tensor]
variable {I J K : Scope} {F : LexMod (widthChart E I) C} {G : LexMod (widthChart E J) C}
  {H : LexMod (widthChart E K) C}
variable {L R : Set Width} (b : OnGrid₂ L R F G H) (X : F.Cut)
variable (h : FParts₂ I J K) (l : IsGrid I L) (r : IsGrid J R)
variable {U V U' V' : Width}

section

/-- Cylinder candidate on probes. -/
private def candidate (hu : U ∈ L) (hv : V ∈ R) : (H.eval (U + V)).Cut :=
  (b.iso U V hu hv).hom.comap (X.eval U ⊗ₛ ⊤)

private theorem comap_candidate
    (hu : U ∈ L) (hv : V ∈ R) (hu' : U' ∈ L) (hv' : V' ∈ R)
    {s t} (hs : s ∈ marks E (U' - U)) (ht : t ∈ marks E (V' - V)) :
    (H.act (U + V) (U' + V') (s * t)).comap (b.candidate X hu' hv') =
      (b.iso U V hu hv).hom.comap
        ((F.act U U' s ⊗ₕ G.act V V' t).comap (X.eval U' ⊗ₛ ⊤)) := by
  rw [candidate, ← Obj.Hom.comp_comap, ← Obj.Hom.comp_comap,
    b.naturality _ _ hu hv _ _ hu' hv' s t hs ht]

variable [MarkAPI]

include h l r in
private theorem map_candidate
    (hu : U ∈ L) (hv : V ∈ R) (hu' : U' ∈ L) (hv' : V' ∈ R)
    (s) (hs : s ∈ marks E (U' + V' - (U + V))) :
    (H.act (U + V) (U' + V') s).map (b.candidate X hu hv) ≤ b.candidate X hu' hv' := by
  rw [add_sub_add_comm] at hs
  refine h.marks_induction ((l.valid hu').sub (l.valid hu))
    ((r.valid hv').sub (r.valid hv)) s hs ?_ ?_
  · intro a c ha hc
    rw [Obj.Hom.gc _ _ _, b.comap_candidate X hu hv hu' hv' ha hc, candidate]
    exact Obj.Hom.comap_mono _
      ((Obj.Hom.gc _ _ _).mp (Obj.Hom.map_tens_le_tens (X.act_map_le ..) le_top))
  · intro a c _ _ ha hc
    rw [H.act_add]
    exact Obj.Hom.add_map_le ha hc

variable [EncodeAPI] [stage.GradeAPI] [LexLength] [C.Strict]
variable (prop : ∀ V ∈ R, Proper (G.eval V)) (good : ∀ V ∈ R, G.Good V)

include h l r prop good

private theorem step (hu : U ∈ L) (hv : V ∈ R) (a : Axis) (ha : a ∈ K) :
    ∃ U' V', ∃ (hu' : U' ∈ L) (hv' : V' ∈ R), U' + V' = U + V + 2 • a.sq ∧
      (H.act (U + V) (U' + V') (markZ E a ^ 2)).comap (b.candidate X hu' hv') ⊓
      (H.act (U + V) (U' + V') (markX E a)).comap (b.candidate X hu' hv') ≤
        b.candidate X hu hv := by
  have hz : markZ E a ^ 2 ∈ marks E (2 • a.sq) := pow_mem_sections (markZ_mem ..) _
  have hx : markX E a ∈ marks E (2 • a.sq) := markX_mem ..
  have hz' (W : Width) : markZ E a ^ 2 ∈ marks E (W + 2 • a.sq - W) := by
    rw [add_sub_cancel_left]
    exact hz
  have hx' (W : Width) : markX E a ∈ marks E (W + 2 • a.sq - W) := by
    rw [add_sub_cancel_left]
    exact hx
  have h1 (W : Width) : 1 ∈ marks E (W - W) := by rw [sub_self]; exact one_mem_sections ..
  rcases (h.mem a).mp ha with i | i
  · have hu' := l.step hu i
    refine ⟨_, _, hu', hv, add_right_comm .., ?_⟩
    rw [← mul_one (markZ E a ^ 2), ← mul_one (markX E a),
      b.comap_candidate X hu hv hu' hv (hz' U) (h1 V),
      b.comap_candidate X hu hv hu' hv (hx' U) (h1 V),
      ← Obj.Hom.comap_inf, G.act_one, pull_left _ _ _ (prop V hv), candidate]
    refine Obj.Hom.comap_mono _ (Obj.Cut.tens_mono ?_ le_rfl)
    intro x hxx
    exact X.mem_of_pencil (l.valid hu) (l.valid hu') rfl hz hx
      ((markZX_noBase E a).pow_left _) hxx.1 hxx.2
  · have hv' := r.step hv i
    refine ⟨_, _, hu, hv', (add_assoc ..).symm, ?_⟩
    rw [← one_mul (markZ E a ^ 2), ← one_mul (markX E a),
      b.comap_candidate X hu hv hu hv' (h1 U) (hz' V),
      b.comap_candidate X hu hv hu hv' (h1 U) (hx' V),
      ← Obj.Hom.comap_inf, F.act_one, pull_right (prop _ hv) (prop _ hv')
        (prop _ (r.step hv' i)) ((good V hv).short_step i), candidate]

variable [Curve.CoordAPI] [Curve.ThetaAPI] [stage.SetupAPI] [LexCogenAPI] [LexSiteAPI]

/-- There is a global cut evaluating to the expected cylinder on the grids. -/
private theorem exists_cylinder :
    ∃ Y : H.Cut, ∀ U V (hu : U ∈ L) (hv : V ∈ R),
      (b.iso U V hu hv).hom.map (Y.eval (U + V)) = X.eval U ⊗ₛ ⊤ := by
  let B (p : L × R) : Width := p.1.1 + p.2.1
  have := l.nonempty.to_subtype
  have := r.nonempty.to_subtype
  obtain ⟨Y, hY⟩ := Cut.exists_of_steps B inferInstance
    (fun p => h.addGoodWidthIn (l.valid p.1.2) (r.valid p.2.2))
    (fun p => b.candidate X p.1.2 p.2.2)
    (fun p q => b.map_candidate X h l r p.1.2 p.2.2 q.1.2 q.2.2)
    (fun p a ha => by
      obtain ⟨_, _, hu, hv, hs⟩ := b.step X h l r prop good p.1.2 p.2.2 a ha
      exact ⟨(⟨_, hu⟩, ⟨_, hv⟩), hs⟩)
  refine ⟨Y, fun U V hu hv => ?_⟩
  have hy : Y.eval (U + V) = b.candidate X hu hv := hY (⟨_, hu⟩, ⟨_, hv⟩)
  rw [hy, candidate, Obj.Hom.map_comap_of_surjective (b.iso ..).surjective]

end

section

private theorem split_diag (h : FParts₂ I J K) {D} (hd : DiagonalWidthIn K D) :
    ∃ s t, DiagonalWidthIn I s ∧ DiagonalWidthIn J t ∧ s + t = D :=
  ⟨_, _, hd.restrict _, hd.restrict _, h.add_restrict_diag hd.2 (fun _ _ => hd.off)⟩

private theorem diagAffine_of_mul
    {f g k : Width → ℝ} (h : FParts₂ I J K)
    (hf : DiagAffine I U f) (hg : DiagAffine J V g)
    (e : ∀ {s t}, DiagonalWidthIn I s → DiagonalWidthIn J t →
      k (U + s + (V + t)) = f (U + s) * g (V + t)) :
    DiagAffine K (U + V) k := by
  intro d hd i hi
  obtain ⟨s, t, hs, ht, rfl⟩ := split_diag h hd
  rw [add_add_add_comm, e hs ht]
  rcases (h.mem i).mp hi with ha | ha
  · have a := DiagonalWidthIn.step ha
    rw [add_right_comm _ _ (2 • i.sq), add_right_comm _ (V + t),
      add_assoc U s (2 • i.sq), add_assoc U _ (2 • i.sq),
      e (hs.add a) ht, e ((hs.add a).add a) ht]
    simp only [← add_assoc]
    rw [← mul_assoc, hf hs i ha, add_mul]
  · have a := DiagonalWidthIn.step ha
    rw [add_assoc _ _ (2 • i.sq), add_assoc (U + s) _ (2 • i.sq),
      add_assoc V, add_assoc V,
      e hs (ht.add a), e hs ((ht.add a).add a)]
    simp only [← add_assoc]
    rw [mul_left_comm, hg ht i ha, mul_add]

end

/-! To handle the opposite cylinder as well, reverse the data. -/

private def revIso (hu : U ∈ L) (hv : V ∈ R) {W} (e : W = U + V) :
    H.eval W ≅ₒ G.eval V ⊗ₒ F.eval U :=
  e.symm ▸ (b.iso U V hu hv).trans (Obj.braid ..)

private theorem revNat (hu : U ∈ L) (hv : V ∈ R) (hu' : U' ∈ L) (hv' : V' ∈ R)
    {W W'} (e : W = U + V) (e' : W' = U' + V')
    {s t} (hs : s ∈ marks E (U' - U)) (ht : t ∈ marks E (V' - V)) :
    (b.revIso hu' hv' e').hom ∘ₒ H.act W W' (t * s) =
      G.act V V' t ⊗ₕ F.act U U' s ∘ₒ (b.revIso hu hv e).hom := by
  subst W W'
  change (Obj.braid _ _).hom ∘ₒ (b.iso _ _ hu' hv').hom ∘ₒ H.act _ _ (t * s) =
    G.act _ _ t ⊗ₕ F.act _ _ s ∘ₒ (Obj.braid _ _).hom ∘ₒ (b.iso _ _ hu hv).hom
  rw [mul_comm, b.naturality _ _ hu hv _ _ hu' hv' s t hs ht,
    ← Obj.Hom.assoc, Obj.braid_nat]
  rfl

private def rev : OnGrid₂ R L G F H where
  iso _ _ hv hu := b.revIso hu hv (add_comm ..)
  naturality _ _ hv hu _ _ hv' hu' _ _ ht hs := b.revNat hu hv hu' hv' _ _ hs ht

private theorem rev_map (hu : U ∈ L) (hv : V ∈ R) {W} (e : W = U + V)
    (x : (F.eval U).Cut) (y : (G.eval V).Cut) (Z : H.Cut)
    (h : (b.revIso hu hv e).hom.map (Z.eval W) = y ⊗ₛ x) :
    (b.iso U V hu hv).hom.map (Z.eval (U + V)) = x ⊗ₛ y := by
  subst W
  apply (Obj.braid _ _).cut.injective
  change (Obj.braid _ _).hom.map _ = (Obj.braid _ _).hom.map _
  rw [Obj.map_braid_tens, ← Obj.Hom.comp_map]
  exact h

/-- A domain suitable as the spectator: good and proper, and closed under
diagonal width increments. Unlike `IsGrid`, does not assert nonemptiness. -/
private structure Spectator (F : LexMod (widthChart E I) C) (L : Set Width) : Prop where
  good : ∀ U ∈ L, F.Good U
  proper : ∀ U ∈ L, Proper (F.eval U)
  diag : ∀ {U s}, U ∈ L → DiagonalWidthIn I s → U + s ∈ L

private theorem Spectator.grid (h : Spectator F L) (ne : L.Nonempty) : IsGrid I L where
  nonempty := ne
  valid _ hu := (h.good _ hu).valid
  step _ _ hu hi := h.diag hu (.step hi)

variable [MarkAPI] [EncodeAPI] [stage.GradeAPI] [LexLength] [C.Strict]
variable [Curve.CoordAPI] [Curve.ThetaAPI] [stage.SetupAPI] [LexCogenAPI] [LexSiteAPI]
variable (left : Spectator F L) (right : Spectator G R)
include h left right
open HeckeWeil.AR

/-- Cylinder existence and goodness. -/
private theorem exists_left :
    ∃ Y : H.Cut, ∀ U V (hu : U ∈ L) (hv : V ∈ R),
      (X.Good U → Y.Good (U + V)) ∧
      (b.iso U V hu hv).hom.map (Y.eval (U + V)) = X.eval U ⊗ₛ ⊤ := by
  by_cases ne : L.Nonempty ∧ R.Nonempty; swap
  · exact ⟨⊥, fun _ _ hu hv => False.elim (ne ⟨⟨_, hu⟩, ⟨_, hv⟩⟩)⟩
  obtain ⟨Y, hy⟩ := b.exists_cylinder X h (left.grid ne.1) (right.grid ne.2)
    right.proper right.good
  refine ⟨Y, fun U V hu hv => ⟨fun hx => ?_, hy U V hu hv⟩⟩
  have hg := right.good V hv
  refine Y.good_of_diagAffine (h.addGoodWidthIn hx.valid hg.valid) ?_
  refine diagAffine_of_mul h hx.diagAffine_len hg.diagAffine ?_
  intro s t hs ht
  have hu' := left.diag hu hs
  have hv' := right.diag hv ht
  rw [← Obj.Hom.len_map_of_injective (b.iso _ _ hu' hv').injective,
    hy _ _ hu' hv', (right.proper _ hv').len]

/-- Cylinder existence and goodness (right). -/
private theorem exists_right (X : G.Cut) :
    ∃ Y : H.Cut, ∀ U V (hu : U ∈ L) (hv : V ∈ R),
      (X.Good V → Y.Good (U + V)) ∧
      (b.iso U V hu hv).hom.map (Y.eval (U + V)) = ⊤ ⊗ₛ X.eval V := by
  obtain ⟨Y, hy⟩ := b.rev.exists_left X h.swap right left
  refine ⟨Y, fun U V hu hv => ?_⟩
  obtain ⟨g, e⟩ := hy V U hv hu
  rw [add_comm] at g
  exact ⟨g, b.rev_map hu hv (add_comm ..) _ _ _ e⟩

end
end OAI.NumberTheory.BSD.LexMod.OnGrid₂

/-!
## Reduced grids

First set up transport for split bundles along comparison isos abstractly,
then apply to reductions on probes, giving the grid data used above.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD

namespace AC.Point
open Obj

variable {A : AC} [A.Tensor] (P : A.Point)
variable {B L R B' L' R' : A.Bundle}
variable (e : B ≅ᵦ L ⊗ᵦ R) (e' : B' ≅ᵦ L' ⊗ᵦ R')
variable {X Y Z X' Y' Z' : P.D.Obj}
variable (x : P.obj B ≅ₒ X) (y : P.obj L ≅ₒ Y) (z : P.obj R ≅ₒ Z)
variable (x' : P.obj B' ≅ₒ X') (y' : P.obj L' ≅ₒ Y') (z' : P.obj R' ≅ₒ Z')

private def pair : P.obj B ≅ₒ P.obj L ⊗ₒ P.obj R :=
  (P.mapIso e).trans (P.tensIso L R)

/-- Split after comparison. -/
private def pairTo : X ≅ₒ Y ⊗ₒ Z :=
  x.symm.trans ((P.pair e).trans (y.tens z))

private theorem pairTo_nat {f : B ⟶ᵦ B'} {g : L ⟶ᵦ L'} {h : R ⟶ᵦ R'}
    {i : X ⟶ₒ X'} {j : Y ⟶ₒ Y'} {k : Z ⟶ₒ Z'}
    (hn : e'.hom.comp f = (g ⊗ₕᵦ h).comp e.hom)
    (hi : Sq x.hom x'.hom (P.map f) i)
    (hj : Sq y.hom y'.hom (P.map g) j)
    (hk : Sq z.hom z'.hom (P.map h) k) :
    (P.pairTo e' x' y' z').hom ∘ₒ i = j ⊗ₕ k ∘ₒ (P.pairTo e x y z).hom := by
  have sq : Sq (P.map e.hom) (P.map e'.hom) (P.map f) (P.map (g ⊗ₕᵦ h)) :=
    ⟨by rw [← P.map_comp, hn, P.map_comp]⟩
  have sq' : Sq (P.tensIso L R).hom (P.tensIso L' R').hom
      (P.map (g ⊗ₕᵦ h)) (P.map g ⊗ₕ P.map h) :=
    ⟨P.tensIso_nat ..⟩
  exact (hi.vinv.vert ((sq.vert sq').vert (hj.tens hk))).w

private theorem pairTo_map (W : (P.obj B).Cut) :
    (P.pairTo e x y z).hom.map (x.hom.map W) =
      (y.hom ⊗ₕ z.hom).map ((P.pair e).hom.map W) := by
  change (_ ∘ₒ x.symm.hom).map _ = _
  rw [Hom.comp_map, Iso.symm_hom_map]
  exact Hom.comp_map ..

/-- Turn a computation on reduced modules into one through comparison. -/
private theorem cancel_pairTo {U : Y.Cut} {V : Z.Cut} {W : X.Cut}
    (h : (P.pairTo e x y z).hom.map W = U ⊗ₛ V) :
    (P.pair e).hom.map (x.hom.comap W) = y.hom.comap U ⊗ₛ z.hom.comap V := by
  apply (y.tens z).cut.injective
  change (y.hom ⊗ₕ z.hom).map _ = (y.hom ⊗ₕ z.hom).map _
  rw [← P.pairTo_map e x y z, Hom.map_comap_of_surjective x.surjective,
    h, Hom.map_tens, Hom.map_comap_of_surjective y.surjective,
    Hom.map_comap_of_surjective z.surjective]

/-- Specialization transports through comparison. -/
private theorem pairTo_spec {U : L.Cut} {V : R.Cut} {W : B.Cut}
    (hs : e.fiber.hom.map W = U ⊗ₛ V) :
    (P.pairTo e x y z).hom.map (x.hom.map (P.spec B W)) =
      y.hom.map (P.spec L U) ⊗ₛ z.hom.map (P.spec R V) := by
  rw [P.pairTo_map, pair, Iso.trans_hom, Hom.comp_map,
    P.mapIso_map_spec, hs, P.map_spec_tens, Hom.map_tens]

end AC.Point

open AG
open RankCircuits.EC (Geo)

namespace BLex

variable {A : AC} [A.Tensor] {E : Geo} {I J K : Scope}

section
variable [LexRedAPI]

private theorem spectator (F : BLex (widthChart E I) A) (P : A.Point) :
    LexMod.OnGrid₂.Spectator (F.red P) {U | F.Good U} where
  good _ hu := F.good_red P hu
  proper _ hu := LexMod.CylAux.proper_iso (F.compareIso P hu).symm
    (P.maskVol_obj _).right
  diag hu hs := LexMod.Good.add_diag hu hs

private theorem compareSq (F : BLex (widthChart E I) A) (P : A.Point)
    {U U'} (hu : F.Good U) (hu' : F.Good U') (s : MarkVal) :
    Sq (F.compareIso P hu).hom (F.compareIso P hu').hom (P.map (F.act U U' s))
      ((F.red P).act U U' s) :=
  ⟨F.compare_map P _ _ _⟩

end

namespace XP₂

variable [stage.GradeAPI]
  [LexMod.XPAPI] [LexMod.XPStageAPI]
variable {F : BLex (widthChart E I) A} {G : BLex (widthChart E J) A}
  {H : BLex (widthChart E K) A}
variable (b : IsBox₂ F G H) (P : A.Point) (h : FParts₂ I J K)

include b h in
/-- Bundle goodness on split grid. -/
private theorem gp {U V} (hu : F.Good U) (hv : G.Good V) : H.Good (U + V) :=
  b.over.good h hu hv

variable [EncodeAPI] [LexRedAPI]

/-- Reduced product structure on the good grid. -/
private def redGrid :
    LexMod.OnGrid₂ {U | F.Good U} {V | G.Good V}
      (F.red P) (G.red P) (H.red P) where
  iso U V (hu : F.Good U) (hv : G.Good V) :=
    P.pairTo (b.split h U V hu.valid hv.valid) (H.compareIso P (b.gp h hu hv))
      (F.compareIso P hu) (G.compareIso P hv)
  naturality U V (hu : F.Good U) (hv : G.Good V)
      U' V' (hu' : F.Good U') (hv' : G.Good V')
      s t hs ht :=
    P.pairTo_nat (b.split h U V hu.valid hv.valid) (b.split h U' V' hu'.valid hv'.valid)
      _ _ _ _ _ _
      (b.split_naturality h U V hu.valid hv.valid U' V' hu'.valid hv'.valid s t hs ht)
      (H.compareSq P _ _ _) (F.compareSq P _ _ _) (G.compareSq P _ _ _)

private theorem compare_redGrid
    {U V} (hu : F.Good U) (hv : G.Good V)
    {X : ((F.red P).eval U).Cut} {Y : ((G.red P).eval V).Cut}
    {Z : ((H.red P).eval (U + V)).Cut}
    (e : ((b.redGrid P h).iso U V hu hv).hom.map Z = X ⊗ₛ Y) :
    (b.pointSplit P h U V hu.valid hv.valid).hom.map
      ((H.compareEval P (U + V)).comap Z) =
        (F.compareEval P U).comap X ⊗ₛ (G.compareEval P V).comap Y :=
  P.cancel_pairTo (b.split h U V hu.valid hv.valid) (H.compareIso P (b.gp h hu hv))
    (F.compareIso P hu) (G.compareIso P hv) e

private theorem redGrid_spec
    {U V} (hu : F.Good U) (hv : G.Good V)
    {X : F.gen.Cut} {Y : G.gen.Cut} {Z : H.gen.Cut}
    (e : (b.gen.split h U V hu.valid hv.valid).hom.map (Z.eval (U + V)) =
      X.eval U ⊗ₛ Y.eval V) :
    ((b.redGrid P h).iso U V hu hv).hom.map (H.evalSpec P Z (U + V)) =
      F.evalSpec P X U ⊗ₛ G.evalSpec P Y V :=
  P.pairTo_spec (b.split h U V hu.valid hv.valid) (H.compareIso P (b.gp h hu hv))
    (F.compareIso P hu) (G.compareIso P hv) e

section
variable [LexCutXP] [P.D.TensorFlat]

/-- Once upgraded, cut products specialize. -/
private theorem specializes_cut
    (r : LexMod.IsBox₂ (F.red P) (G.red P) (H.red P))
    (hr : ∀ U V (hu : F.Good U) (hv : G.Good V),
      r.split h U V hu.valid hv.valid = (b.redGrid P h).iso U V hu hv)
    {X : F.gen.Cut} {X' : (F.red P).Cut}
    {Y : G.gen.Cut} {Y' : (G.red P).Cut}
    {U V} (hx : F.Specializes P X X' U) (hy : G.Specializes P Y Y' V) :
    H.Specializes P (b.gen.cut X Y) (r.cut X' Y') (U + V) := by
  refine H.specializes_of_red P (b.gp h hx.good hy.good) ?_ ?_
  · exact ((r.cutOK_of_box h).subXP X' Y').good h hx.good_red hy.good_red
  · intro D hd
    obtain ⟨s, t, hs, ht, rfl⟩ := LexMod.OnGrid₂.split_diag h hd
    rw [add_add_add_comm]
    have ha := hx.add_diag hs
    have hb := hy.add_diag ht
    apply (r.split h _ _ ha.valid hb.valid).cut.injective
    change (r.split ..).hom.map _ = (r.split ..).hom.map _
    rw [r.cut_split, hr _ _ ha.good hb.good, ← ha.eval, ← hb.eval]
    exact b.redGrid_spec P h ha.good hb.good (b.gen.cut_split h _ _ X Y)

end
end XP₂
end BLex

variable [LexRedAPI] [stage.SetupAPI] [EncodeAPI]
  [LexMod.XPStageAPI] [LexMod.XPAPI]

public theorem specBoxProof [stage.GradeAPI] [LexMod.XPUpgradeAPI]
    [LexCutXP] : SpecBoxAPI where
  extends_two := by
    intro E I J K A _ P _ F G H b h X Y U V hx hv
    have dl := (F.spectator P).grid ⟨_, hx.good⟩
    have dr := (G.spectator P).grid ⟨_, hv⟩
    let r := (b.redGrid P h).upgrade h dl dr (fun _ => Obj.flat _) (fun _ => Obj.flat _)
    have hr := (b.redGrid P h).upgrade_split h dl dr (fun _ => Obj.flat _) (fun _ => Obj.flat _)
    exact ⟨_, _, b.specializes_cut P h r hr hx (G.specializes_top P hv),
      ⟨(b.gen.cutOK_of_box h).cylXP X⟩, ⟨(r.cutOK_of_box h).cylXP Y⟩⟩

public theorem redCylProof [MarkAPI] [LexLength]
    [Curve.CoordAPI] [Curve.ThetaAPI] [LexCogenAPI] [LexSiteAPI] : RedCylAPI where
  left := by
    intro _ A _ E I J K F G H b P X h
    obtain ⟨Y, hy⟩ := (b.redGrid P h).exists_left X h (F.spectator P) (G.spectator P)
    refine ⟨Y, fun hu hv => ⟨(hy _ _ hu hv).1, ?_⟩⟩
    have z := b.compare_redGrid P h hu hv (hy _ _ hu hv).2
    rw [Obj.Hom.comap_top] at z
    exact z
  right := by
    intro _ A _ E I J K F G H b P X h
    obtain ⟨Y, hy⟩ := (b.redGrid P h).exists_right h (F.spectator P) (G.spectator P) X
    refine ⟨Y, fun hu hv => ⟨(hy _ _ hu hv).1, ?_⟩⟩
    have z := b.compare_redGrid P h hu hv (hy _ _ hu hv).2
    rw [Obj.Hom.comap_top] at z
    exact z

end OAI.NumberTheory.BSD
