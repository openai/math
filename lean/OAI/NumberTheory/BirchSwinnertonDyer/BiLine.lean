module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BiLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CodeEffective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSpace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RigidMorphism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual

/-!
# Comparing presentations of lines and biextensions

Spec lines are presented on frames; fpqc descent gives the corresponding
internal LineBundle. Spec biextensions thus lift (on the nose).
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common

open CategoryTheory BSDSpec.Abelian

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {G H G' H' : GS R} {f : R →+* S} {g : R →+* T}

namespace LineBundle

@[instance_reducible]
def spec (M : LineBundle G.space) : Line G.spec where
  E := M.Total
  map := M.mapTotal
  model a := by
    obtain ⟨m⟩ := (M.frames.bc a).representable
    exact ⟨m.obj, m.equiv, fun i hi x => congrArg (·.left) (m.naturality i hi x)⟩
  pt := TotalRaw.point
  pt_map _ _ _ := rfl
  map_smul i h r x := mapTotal_smul x i h r
  pt_smul _ _ := rfl
  torsor x y h := by
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    change a = b at h
    subst b
    refine ⟨x.ratio y, congrArg (TotalRaw.mk a) (x.ratio_smul y), fun r e => ?_⟩
    have hy : r • y = x := (TotalRaw.mk.inj e).2.eq
    exact (x.eq_ratio_iff y r).mpr hy
  lifts _ x := M.framesFpqcEpi x

/-- Equivariant identification of total spaces. -/
def Models (M : LineBundle G.space) (L : Line G.spec) : Prop :=
  Nonempty (L.Morphism M.spec (𝟙 _))

lemma models_spec (M : LineBundle G.space) : M.Models M.spec :=
  ⟨fun _ x => x, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end LineBundle
end BSD.Common

namespace BSDSpec.Abelian.Line
open CategoryTheory BSD.Common

variable {R S : Type} [CommRing R] [CommRing S] {A : Points R}
variable (L : Line A)

@[instance_reducible]
def space : Sch R where
  pt := L.E
  map := L.map
  representable := by
    obtain ⟨X,e,h⟩ := L.model (.id R)
    exact ⟨X,e,fun i hi x => by ext1; exact h i hi x⟩

namespace Morphism
variable {L} {M : Line A} (m : L.Morphism M (𝟙 _))

lemma pt (f : R →+* S) (x) : M.pt (m.app f x) = L.pt x := m.pt_app f x

lemma bijective (f : R →+* S) : Function.Bijective (m.app f) := by
  let u : L.space ⟶ M.space := ⟨m.app,m.naturality⟩
  have : Mono u := (Sch.mono_iff_app u).mpr fun {_} _ g x y e => by
    change m.app _ _ = m.app _ _ at e
    obtain ⟨r, hr⟩ := (L.torsor x y (by rw [← m.pt, ← m.pt, e])).exists
    have : r = 1 := (M.torsor _ _ rfl).unique
       (show r • m.app g y = _ by rw [← m.app_smul, hr, e]) (one_smul ..)
    rw [← hr, this, one_smul]
  have : Sch.FpqcEpi u := by
    intro _ _ g y
    obtain ⟨_,_,i,h,x,hx⟩ := L.lifts _ (M.pt y)
    obtain ⟨r,e⟩ := (M.torsor (M.map i rfl y) (m.app _ x) (by rw [m.pt, hx, M.pt_map])).exists
    exact ⟨_,_,i,h,r • x,(m.app_smul ..).trans e⟩
  exact (Sch.isIso_iff_app u).mp this.isIso_of_mono f

def equiv (f : R →+* S) : L.E f ≃ M.E f := .ofBijective _ (m.bijective f)

lemma app_symm (f : R →+* S) (y) : m.app f ((m.equiv f).symm y) = y :=
  (m.equiv f).apply_symm_apply _

def inv : M.Morphism L (𝟙 _) where
  app f := (m.equiv f).symm
  pt_app _ _ := by rw [← m.pt, app_symm]; rfl
  app_smul _ _ _ := (m.bijective _).1 (by rw [m.app_smul, app_symm, app_symm])
  naturality _ _ _ := (m.bijective _).1 (by rw [m.naturality, app_symm, app_symm])

end Morphism

variable {G : GS R} (N : Line G.spec)

@[instance_reducible]
def ctx : Ctx G.space where
  obj p := {s : N.E p.ι // N.pt s = p.x}
  map i s := ⟨N.map i.φ i.base.w s, by rw [N.pt_map,s.prop]; exact i.comm⟩
  map_id s := Subtype.ext (N.space.map_id s.val)
  map_map i j s := Subtype.ext (N.space.map_map ..)
  cover p := by
    obtain ⟨_,_,i,h,x,hx⟩ := N.lifts _ p.x
    exact ⟨_,p.to (.of i),h,⟨x,hx⟩⟩

variable {p q : G.space.Arg}

lemma tor (s t : N.ctx p) : ∃! r : pˣ, r • t.val = s.val :=
  N.torsor _ _ (s.prop.trans t.prop.symm)

def ratio (s t : N.ctx p) : pˣ := (N.tor s t).exists.choose

lemma ratio_smul (s t : N.ctx p) : N.ratio s t • t.val = s.val :=
  (N.tor s t).exists.choose_spec

def code : N.ctx.Code where
  app := N.ratio
  cocycle s t u := (N.tor s u).unique (by rw [mul_smul, ratio_smul, ratio_smul]) (N.ratio_smul ..)
  naturality i s t := (N.tor _ _).unique (N.ratio_smul ..) (by
    exact (N.map_smul i.φ i.base.w _ _).symm.trans (by rw [ratio_smul]; rfl))

def frame {M : LineBundle G.space} (v : N.ctx.Recipe M) {f : R →+* S} (s : N.E f) : M.Total f :=
  ⟨N.pt s, v.app (a := .of (N.pt s)) ⟨s,rfl⟩⟩

lemma frame_eq {M : LineBundle G.space} (v : N.ctx.Recipe M) (s : N.ctx p) :
    N.frame v s.val = ⟨p.x, v.app s⟩ := by
  suffices ∀ {S : Type} [CommRing S] {f : R →+* S} (x : G.pt f)
    (s : N.E f) (e : N.pt s = x), N.frame v s = ⟨x, v.app (a := .of x) ⟨s,e⟩⟩
      from this _ _ s.prop
  rintro _ _ _ x s rfl
  rfl

lemma exists_models : ∃ M : LineBundle G.space, M.Models N := by
  obtain ⟨M,v,hv⟩ := N.code.effective
  refine ⟨M, fun _ => N.frame v, fun _ _ => rfl, ?_, ?_⟩
  · intro _ _ _ r s
    let p : G.space.Arg := .of (N.pt s)
    let x : N.ctx p := ⟨r • s, N.pt_smul ..⟩
    let y : N.ctx p := ⟨s,rfl⟩
    have : v.weight.app x y = r := by rw [hv]; exact (N.tor x y).unique (N.ratio_smul ..) rfl
    rw [show _ = _ from N.frame_eq v x]
    exact congrArg (LineBundle.TotalRaw.mk _) ((this ▸ v.weight_smul x y).symm)
  · intro _ _ _ _ _ _ i h s
    let p : G.space.Arg := .of (N.pt s)
    let q : G.space.Arg := .of (N.pt (N.map i h s))
    let j : p ⟶ q := Sch.Arg.hom i h (N.pt_map i h s).symm
    symm
    refine (LineBundle.Total.mapTo_eq (N.frame v s) i h j.comm).symm.trans ?_
    exact congrArg (LineBundle.TotalRaw.mk _) (v.naturality j ⟨s,rfl⟩)

end BSDSpec.Abelian.Line

namespace BSD.Common
open CategoryTheory BSDSpec.Abelian

namespace FrameGrid.Side

variable {E I J : Type} [AddCommGroup J] {idx : E → I} {proj : E → J}
variable (s : Side idx proj)

@[instance_reducible]
def spec : BiLine.Side idx proj :=
  ⟨s.add, s.zero, s.neg, s.idx_add, s.idx_zero, s.idx_neg, s.assoc, s.comm,
   s.add_zero, s.add_neg, s.proj_add⟩

@[instance_reducible]
def ofSpec (t : BiLine.Side idx proj) : Side idx proj :=
  ⟨t.add, t.zero, t.neg, t.index_add, t.index_zero, t.index_neg, t.assoc, t.comm,
   t.add_zero, t.add_neg, t.proj_add⟩

lemma spec_mul : s.spec.mul = s.mul := by
  funext n x
  let y := s.coord (idx x) x
  have h (m : ℕ) : (fun z => s.spec.add z x)^[m] (s.spec.zero (idx x)) = (m • y).val := by
    induction m with
    | zero => rw [zero_smul]; rfl
    | succ m ih =>
      have : y.val = x := by simp [y, coord]
      rw [Function.iterate_succ_apply', ih, succ_nsmul, val_add, this]
      rfl
  unfold BiLine.Side.mul
  rw [h]
  change (if n < 0 then s.neg _ else _) = (n • y).val
  rw [← natCast_zsmul]
  split
  · rw [Int.natCast_natAbs, abs_of_neg (by assumption), neg_smul, ← val_neg, neg_neg]
  · rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]

lemma spec_sum {ι : Type} [Fintype ι] : s.spec.sum (ι := ι) = s.sum := by
  classical
  funext i x
  unfold BiLine.Side.sum sum
  have e := List.sum_toFinset (fun j => s.coord i (x j)) (Finset.nodup_toList Finset.univ)
  rw [Finset.toList_toFinset] at e
  rw [e]
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, ih, List.map_cons, List.sum_cons]
    by_cases h : idx (x j) = i
    · have : (s.coord i (x j)).val = x j := by rw [coord, _root_.dite_eq_left h]
      rw [_root_.ite_eq_left h,val_add,this]; rfl
    · have : s.coord i (x j) = 0 := by rw [coord,_root_.dite_eq_right h]
      rw [_root_.ite_eq_right h,this,zero_add]

end FrameGrid.Side

namespace Biext
variable {R S : Type} [CommRing R] [CommRing S] {G H G' H' : GS R}

@[instance_reducible]
def spec (P : Biext G H) : BiLine G.spec H.spec where
  E f := (P.obj f).E
  map := P.map
  model a := by
    obtain ⟨m⟩ := (P.space.bc a).representable
    exact ⟨m.obj, m.equiv, fun i h x => congrArg (·.left) (m.naturality i h x)⟩
  pt := P.proj.app _
  pt_map := P.proj.naturality
  map_smul := P.map_smul
  pt_smul _ _ := Prod.ext ((P.obj _).fst_smul ..) ((P.obj _).snd_smul ..)
  torsor _ _ h := (P.obj _).torsor (congrArg Prod.fst h) (congrArg Prod.snd h)
  lifts f x := by
    obtain ⟨_,_,i,h,y,e⟩ := P.line.framesFpqcEpi x
    obtain ⟨w,rfl⟩ := P.frame.surjective y
    exact ⟨_,_,i,h,w,(P.point_frame w).symm.trans e⟩
  h f := (P.obj f).h.spec
  v f := (P.obj f).v.spec
  interchange f := (P.obj f).interchange
  smul_h f := (P.obj f).smul_h
  smul_v f := (P.obj f).smul_v
  map_h := P.map_h
  map_v := P.map_v

lemma models_spec (P : Biext G H) : P.line.Models (G := G.prod H) P.spec.toLine :=
  ⟨fun _ => P.frame,fun _ => P.point_frame,fun _ => P.frame_smul,P.frame_map⟩

lemma spec_flip (P : Biext G H) : P.flip.spec = P.spec.flip := rfl

lemma spec_bc (P : Biext G H) (i : R →+* S) : (P.bc i).spec = P.spec.bc i := rfl

lemma spec_surjective : Function.Surjective (spec (G := G) (H := H)) := by
  intro P
  obtain ⟨L,⟨m⟩⟩ := P.toLine.exists_models (G := G.prod H)
  exact ⟨{
    obj := fun f => {
      E := P.E f
      fst := P.fst
      snd := P.snd
      h := .ofSpec (P.h f)
      v := .ofSpec (P.v f)
      interchange := P.interchange f
      fst_smul := fun _ _ => congrArg Prod.fst (P.pt_smul ..)
      snd_smul := fun _ _ => congrArg Prod.snd (P.pt_smul ..)
      torsor := fun h k => P.torsor _ _ (Prod.ext h k)
      smul_h := P.smul_h f
      smul_v := P.smul_v f }
    map := P.map
    fst_map := fun _ _ _ => congrArg Prod.fst (P.pt_map ..)
    snd_map := fun _ _ _ => congrArg Prod.snd (P.pt_map ..)
    map_h := P.map_h
    map_v := P.map_v
    line := L
    frame := m.equiv _
    point_frame := m.pt _
    frame_smul := m.app_smul _
    frame_map := m.naturality }, rfl⟩

section
variable {P : Biext G H} {Q : Biext G' H'} {u : G ⟶ G'} {v : H ⟶ H'}

@[instance_reducible]
def Morphism.spec (m : P.Morphism Q u v) : P.spec.Morphism Q.spec u.spec v.spec := {m with}

@[instance_reducible]
def Morphism.ofSpec (m : P.spec.Morphism Q.spec u.spec v.spec) : P.Morphism Q u v := {m with}
end

variable {K : Type} [Field K]
section
variable {A B C D : GS K} [A.IsAV] [B.IsAV] [D.IsAV]

lemma spec_isAdjoint (P : Biext A B) (Q : Biext C D) (u : A ⟶ C) (v : D ⟶ B) :
    P.spec.IsAdjoint Q.spec u.spec v.spec ↔ P.IsAdjoint Q u v := by
  rw [isAdjoint_iff]
  change _ ↔ GS.prodPull (𝟙 _) v P.line.cl = GS.prodPull u (𝟙 _) Q.line.cl
  constructor
  · rintro ⟨M,h,k⟩
    obtain ⟨R,rfl⟩ := spec_surjective M
    have a : Nonempty (R.Morphism P (𝟙 _) v) := h.map Morphism.ofSpec
    have b : Nonempty (R.Morphism Q u (𝟙 _)) := k.map Morphism.ofSpec
    exact (morphism_iff.mp a).symm.trans (morphism_iff.mp b)
  · intro e
    obtain ⟨R,h⟩ := P.exists_pull (𝟙 _) v
    exact ⟨R.spec, h.map Morphism.spec,
      (morphism_iff.mpr ((morphism_iff.mp h).trans e)).map Morphism.spec⟩

lemma spec_symmetric (P : Biext A B) (u : A ⟶ B) :
    P.spec.Symmetric u.spec ↔ P.IsAdjoint P.flip u u :=
  spec_isAdjoint P P.flip u u

end

variable {A B : AV K} (P : Biext A.toGS B.toGS)

lemma spec_universal : P.spec.Universal ↔ P.Universal := by
  constructor
  · intro h L _ i C D Q f
    obtain ⟨g,e,u⟩ := h i C.spec_isAV D.spec_isAV Q.spec f.spec
    obtain ⟨g,rfl⟩ := GS.spec_surjective (Y := (B.bc i).toGS) g
    exact ⟨g,(spec_isAdjoint ..).mp e,fun g' h => GS.spec_injective
      (u _ ((spec_isAdjoint ..).mpr h))⟩
  · intro h L _ i X Y hX hY Q f
    let C := hX.av
    let D := hY.av
    obtain ⟨Q,rfl⟩ := spec_surjective (G := C.toGS) (H := D.toGS) Q
    obtain ⟨f,rfl⟩ := GS.spec_surjective (X := (A.bc i).toGS) (Y := C.toGS) f
    obtain ⟨g,e,u⟩ := h i Q f
    refine ⟨g.spec,(spec_isAdjoint ..).mpr e,fun g' h => ?_⟩
    obtain ⟨g',rfl⟩ := GS.spec_surjective (X := D.toGS) (Y := (B.bc i).toGS) g'
    exact congrArg GS.NatHom.spec (u _ ((spec_isAdjoint ..).mp h))

lemma spec_isDuality : P.spec.IsDuality ↔ P.IsDuality :=
  and_congr P.spec_universal P.flip.spec_universal

end Biext
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
