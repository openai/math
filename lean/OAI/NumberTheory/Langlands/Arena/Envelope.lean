module

public import OAI.NumberTheory.Langlands.Arena.PolarTensor
import OAI.NumberTheory.Langlands.PTensor.HTensorCompare
import OAI.NumberTheory.Langlands.HTensor.HTensorPair
import OAI.NumberTheory.Langlands.HTensor.HTensorSlice

/-!
# Transporting a crystal by density
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena

open Hyper

variable {A : Arena} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : A.JHom} {tr : A →L[ℂ] ℂ}

/-- Input to construct a Hilbert completion: comparison single map with
candidates for bounded multiplication, grading, integration and real structure.
No identities need be rechecked. -/
structure Envelope (j : A.JHom) (tr : A →L[ℂ] ℂ)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  i : A →L[ℂ] E
  dense : DenseRange i
  mono : Function.Injective i
  scale : ℂˣ → E →L[ℂ] E
  mul : E →L[ℂ] E →L[ℂ] E
  op : E →L⋆[ℂ] E
  vol : E →L[ℂ] ℂ
  scale_i (t x) : scale t (i x) = i (A.gr.scale t x)
  mul_i (x y) : mul (i x) (i y) = i (x*y)
  op_i (x) : op (i x) = i (j x)
  vol_i (x) : vol (i x) = tr x

namespace Envelope

variable (p : Envelope j tr E)

def gr : CGrade E where
  height := A.gr.height
  scale := p.scale
  generates P closed hom add x := by
    refine p.dense.induction_on x closed fun x => ?_
    induction x using A.gr.induction with
    | homog d x h h' hx =>
      exact hom d _ h h' fun t => by rw [p.scale_i,hx,map_smul]
    | add _ _ hx hy =>
      rw [map_add]
      exact add _ _ hx hy

lemma pres : A.gr.Pres p.gr p.i := CGrade.pres_of_eq p.scale_i

@[elab_as_elim]
lemma ind {d} (x) (hx : p.gr.Homog d x) {P : E → Prop}
    (closed : IsClosed {x | P x}) (map : ∀ x, A.gr.Homog d x → P (p.i x)) : P x :=
  dense_homog p.dense p.pres hx closed map

variable [CompleteSpace E]

def arena : Arena where
  V := E
  gr := p.gr
  one := p.i 1
  mul := p.mul
  one_mul' x := p.dense.induction_on x (isClosed_eq (by fun_prop) continuous_id)
    fun x => by rw [p.mul_i,one_mul]
  mul_one' x := p.dense.induction_on x (isClosed_eq (by fun_prop) continuous_id)
    fun x => by rw [p.mul_i,mul_one]
  assoc' x y z := by
    refine p.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
    refine p.dense.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
    refine p.dense.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun z => ?_
    simp [p.mul_i,mul_assoc]
  homog_one' := p.pres A.homog_one
  mult' t x y := by
    change p.scale t _ = p.mul (p.scale t x) (p.scale t y)
    refine p.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
    refine p.dense.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
    simp [p.mul_i,p.scale_i,A.mult]
  comm' {_ _ x y} hx hy := by
    refine p.ind x hx (isClosed_eq (by fun_prop) (by fun_prop)) fun x hx => ?_
    refine p.ind y hy (isClosed_eq (by fun_prop) (by fun_prop)) fun y hy => ?_
    rw [p.mul_i,p.mul_i,A.comm hx hy,map_smul]

def jHom : p.arena.JHom where
  L := p.op
  one' := by change p.op (p.i 1) = p.i 1; rw [p.op_i,map_one]
  mul' x y := by
    change p.op (p.mul x y) = p.mul (p.op x) (p.op y)
    refine p.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
    refine p.dense.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
    simp [p.mul_i,p.op_i]
  pres d x hx := by
    change p.gr.Homog d (p.op x)
    refine p.ind x hx ((p.gr.isClosed d).preimage p.op.continuous) fun x hx => ?_
    rw [p.op_i]
    exact p.pres (j.homog hx)

/-- Complete the crystal. -/
def crystal : A.Crystal j tr where
  toArena := p.arena
  ip := inner ℂ (E := E)
  norm_sq := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (E := E)
  symm := InnerProductSpace.conj_inner_symm (𝕜 := ℂ) (E := E)
  add := InnerProductSpace.add_left (𝕜 := ℂ) (E := E)
  smul := InnerProductSpace.smul_left (𝕜 := ℂ) (E := E)
  i := ⟨p.i,rfl,fun x y => (p.mul_i x y).symm,p.pres⟩
  mono := p.mono
  dense := p.dense
  op := p.jHom
  op_i := p.op_i
  vol := p.vol
  vol_i := p.vol_i

def ident : p.crystal ≃ₗᵢ[ℂ] E := LinearIsometryEquiv.refl ℂ E
lemma ident_i (x) : p.ident (p.crystal.i x) = p.i x := rfl

end Envelope

namespace Hil

open scoped HTensor
variable (G : Hil)

/-- When the arena already is Hilbert. -/
def clear (j : G.toArena.JHom) (t : G →L[ℂ] ℂ) : G.toArena.Crystal j t where
  toHil := G
  i := SHom.id _
  mono := Function.injective_id
  dense := denseRange_id
  op := j
  op_i _ := rfl
  vol := t
  vol_i _ := rfl

/-- Boundedness of amplified multiplication against any other Hilbert Arena. -/
def Supports :=
  ∀ B : Hil, ∃ m : G ⊗₂[ℂ] B →L[ℂ] G ⊗₂[ℂ] B →L[ℂ] G ⊗₂[ℂ] B,
    ∀ x y z w, m (x ⊗₂ₜ[ℂ] y) (z ⊗₂ₜ[ℂ] w) = (x*z) ⊗₂ₜ[ℂ] (y*w)

variable {G}

private lemma signed (h : G.Supports) (B : Hil) :
    ∃ m : G ⊗₂[ℂ] B →L[ℂ] G ⊗₂[ℂ] B →L[ℂ] G ⊗₂[ℂ] B,
      ∀ ⦃d y⦄, B.gr.Homog d y → ∀ x z w,
        m (x ⊗₂ₜ[ℂ] y) (z ⊗₂ₜ[ℂ] w) = (x * G.bend d z) ⊗₂ₜ[ℂ] (y*w) := by
  obtain ⟨m, hm⟩ := h B
  refine ⟨∑ d ∈ B.gr.degrees, m.bilinearComp (HTensor.map (.id _ _) (B.gr.proj d))
    (HTensor.map (G.bend d).L (.id _ _)),?_⟩
  intro d y hy x z w
  by_cases hd : d ∈ B.gr.degrees
  · rw [sum_apply,sum_apply,
      Finset.sum_eq_single_of_mem d hd]
    · simp [hy.proj_self,hm]
    · intro i _ hi
      simp [hy.proj,hi]
  · simp [hy.zero hd]

variable (G) (D : A.Crystal j tr)
local notation "X" => G ⊗₂[ℂ] D
local notation "T" => G.toArena.tensor A

private def inc : T →L[ℂ] X :=
  (PTensor.toHilbert.comp (PTensor.map (.id _ _) D.i.L)).comp
    (G.tensEquiv A).symm.toLinearIsometry.toContinuousLinearMap

private lemma inc_box (x y) : inc G D (box x y) = x ⊗₂ₜ[ℂ] D.i y := by
  simp [inc]

private lemma mono_inc : Function.Injective (inc G D) :=
  ((PTensor.toHilbert_injective ℂ G D).comp
    (PTensor.injective_map_right G (f := D.i.L) D.mono)).comp (G.tensEquiv A).symm.injective

private lemma dense_inc : DenseRange (inc G D) := by
  suffices ∀ x, x ∈ (inc G D).range.topologicalClosure from this
  intro x
  induction x with
  | closed => exact Submodule.isClosed_topologicalClosure _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | tmul x y =>
    refine D.dense.induction_on y ((Submodule.isClosed_topologicalClosure _).preimage
      (HTensor.tmul ℂ x).continuous) fun y => ?_
    exact Submodule.le_topologicalClosure _ ⟨_,inc_box G D x y⟩

private lemma extend_mul (h : G.Supports) :
    ∃ m : X →L[ℂ] X →L[ℂ] X, ∀ x y, m (inc G D x) (inc G D y) = inc G D (x*y) := by
  obtain ⟨m, hm⟩ := signed h D.toHil
  refine ⟨m, fun x y => ?_⟩
  induction x using G.box_induction A with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy,add_mul]
  | box i d x v _ hv =>
    induction y using G.tensor_induction A with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy,mul_add]
    | box =>
      rw [inc_box,inc_box,box_mul hv,inc_box,map_mul D.i]
      exact hm (D.i.homog hv) _ _ _

variable (k : G.toArena.JHom) (t : G →L[ℂ] ℂ)

private def build (h : G.Supports) : Envelope (tensMap k j) (weave t tr) X where
  i := inc G D
  mono := mono_inc G D
  dense := dense_inc G D
  mul := (extend_mul G D h).choose
  mul_i := (extend_mul G D h).choose_spec
  scale z := HTensor.map (G.gr.scale z) (D.gr.scale z)
  op := HTensor.mapStar k.L D.op.L
  vol := D.vol.comp (HTensor.sliceLeft t)
  scale_i z x := by
    induction x using G.tensor_induction A with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy]
    | box => rw [inc_box,HTensor.map_tmul,D.i.scale,scale_box,inc_box]
  op_i x := by
    have := map_continuous (tensMap k j)
    induction x using G.tensor_induction A with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy]
    | box => simp [inc_box,D.op_i]
  vol_i x := by
    induction x using G.tensor_induction A with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp only [map_add,hx,hy]
    | box => simp [inc_box,D.vol_i,weave_box]

theorem link (h : G.Supports) :
    ∃ F, Nonempty (Crystal.Bridge (G.clear k t) D F) := by
  let p := build G D k t h
  refine ⟨p.crystal, ⟨p.ident, ?_⟩⟩
  intro x y
  exact (p.ident_i _).trans (inc_box G D x y)

end Hil
end OAI.NumberTheory.Langlands.Arena
