module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Family
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Projection

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation.Family

open Plane BFlag

variable {S T X : Scheme.{0}} {k : Type} [Field k] {d : ℕ} {M : Family S d}

structure Paints (M : Family S d) (o : T ⟶ S) (p : X ⟶ Plane T) (i : X ⟶ M.X) : Prop where
  square : i ≫ M.p = p ≫ map o
  good : M.ink.pull o = 1
  cover : IsCover d p
  roots (b j) : ∃ σ, σ ≫ p = corner T b ∧ (σ ≫ i).rawMap M.u = o.rawMap (M.a b j)

namespace Paints

variable {o : T ⟶ S} {p : X ⟶ Plane T} {i : X ⟶ M.X} (h : M.Paints o p i)
include h

lemma flag_eq : flag p = M.F.pull i := (pull_flag _ _ h.square).symm

lemma over : i ≫ M.s = (p ≫ π T) ≫ o := by
  rw [s, ← Category.assoc, h.square, Category.assoc, (sq o).w, Category.assoc]

def flagMark : BFlag X :=
  { flag p with
    mark := fun b j => i.rawMap (M.mark b j)
    reg_mark := fun b j x hz => by
      have hz' : IsUnit (M.F.z (i x)) := by
        change IsUnit ((flag p).z x) at hz
        rwa [h.flag_eq,pull_z,Scheme.Hom.rawMap_apply,isUnit_map_iff] at hz
      have := (M.reg_mark b j (i x) hz').pull i x
      rw [← line_comp, h.over, line_comp, ← Gauge.pull_L, h.good, Gauge.one_L, map_one] at this
      erw [div_self']
      exact this }

lemma painted : M.Painted h.flagMark i := by
  exact ⟨congrArg BFlag.Hx h.flag_eq, congrArg BFlag.H h.flag_eq,
    congrArg BFlag.x h.flag_eq, congrArg BFlag.y h.flag_eq, congrArg BFlag.w h.flag_eq,
    fun _ _ => rfl⟩

lemma split : h.flagMark.Split (p ≫ π T) d := by
  refine { toOver := { h.cover.over M.two with }
           hx_eq := rfl
           split := ?_ }
  intro b j
  obtain ⟨σ,w,r⟩ := h.roots b j
  obtain ⟨τ,w',r',mark⟩ := M.roots b j
  have e : σ ≫ i = o ≫ τ := by
    apply M.casts.ext
    · rw [Category.assoc, h.square, Category.assoc, w', ← Category.assoc, w, corner_map]
    · rw [r, raw_comp, r']
  refine ⟨σ,by rw [← Category.assoc,w,corner_π], ?_, ?_, fun j' => ?_⟩
  · change σ.rawMap (p.rawMap _) = _
    rw [← raw_comp,w,corner_x]
  · change σ.rawMap ((flag p).axis b) = _
    rw [flag,pull_axis,← raw_comp,w,corner_axis]
  · rw [h.painted.mark,← raw_comp,e,raw_comp,mark]
    split
    · rw [← Gauge.pull_t,h.good,Gauge.one_t]
    · exact map_zero _

end Paints

lemma painted_bc (M : Family S d) (o : T ⟶ S) (good : M.ink.pull o = 1) :
    ∃ (X : Scheme) (i : X ⟶ M.X) (s : X ⟶ T) (F : BFlag X),
      IsPullback i s M.s o ∧ IsProper s ∧ F.Split s d ∧ M.Painted F i := by
  let p := pullback.snd M.p (map o)
  let i := pullback.fst M.p (map o)
  have pb : IsPullback i p M.p (map o) := .of_hasPullback ..
  have h : M.Paints o p i := by
    refine ⟨pb.w, good, M.cover.pull pb, fun b j => ?_⟩
    obtain ⟨σ,w,r,_⟩ := M.roots b j
    obtain ⟨τ,e,h⟩ := pb.exists_lift (o ≫ σ) (corner T b)
      (by rw [Category.assoc,w,corner_map])
    exact ⟨τ,h,by rw [e,raw_comp,r]⟩
  exact ⟨_,i,p ≫ π T,h.flagMark, pb.paste_vert (sq o), h.cover.proper, h.split,h.painted⟩

namespace Attaches

variable {U : Sheet k d} {o : Sp k ⟶ S} {i : U.X ⟶ M.X} (h : M.Attaches o U i)
include h

lemma paints : M.Paints o U.p i where
  square := h.square
  good := h.good
  cover := U.cover
  roots b j := by
    obtain ⟨σ,w,r⟩ := U.roots b j
    exact ⟨σ,w,by rw [raw_comp,h.u,r,h.a]⟩

abbrev panel : Panel k d where
  X := U.X
  π := U.s
  F := h.paints.flagMark
  surface := {
    toSplit := h.paints.split
    projective := U.cover.projective
    ample := U.cover.ample
    integral := U.integral
    integral_D := U.integral_D
    dim := U.cover.dim_two U.pos
    dim_D := U.cover.dim_D U.pos }

lemma painted : M.Painted h.panel.F i := h.paints.painted

lemma comp (Z : Sheet k d) (ν : Z.X ⟶ U.X)
    (w : ν ≫ U.p = Z.p) (ea : U.a = Z.a) (eu : ν.rawMap U.u = Z.u) :
    M.Attaches o Z (ν ≫ i) where
  square := by rw [Category.assoc,h.square,← Category.assoc,w]
  good := h.good
  u := by rw [raw_comp,h.u,eu]
  a b j := by rw [h.a,ea]

lemma flag {Z : Sheet k d} {ν : Z.X ⟶ U.X} (h' : M.Attaches o Z (ν ≫ i)) :
    h.panel.F.pull ν = h'.panel.F := (h.painted.pull ν).unique h'.painted

end Attaches
end Deformation.Family
end OAI.AlgebraicGeometry.FunctionFieldBSD
