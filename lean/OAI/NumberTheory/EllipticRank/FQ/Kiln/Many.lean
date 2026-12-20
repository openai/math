module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Stamp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape
  FQ.Input.reg FQ.Input.many
open scoped OAI.NumberTheory.EllipticRank.FQ
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open Classical

namespace Batch

variable {I : Obj.{0}}

@[internal] def vault (z : Input) : Obj.{1} :=
  ★[F := z.f](Σ a, Bundle F.C.tokens a)

@[internal] def wrap (x : Batch a) : vault z := ★(⟨_,x⟩)

universe u in
def ifRight {A B : Type u} (x : A) (y : B) : A :=
  if h : B = A then cast h y else x

@[simp] theorem if_right {A : Type*} (x y : A) : ifRight x y = y := by simp [ifRight]

@[internal] def gather (v : I ⟶ᵢ vault z) (x : Batch a) : Batch a :=
  ★(if _ : Finite I then
      let := Fintype.ofFinite I
      ifRight x (Bundle.pi (fun i => (v i).2))
    else x)

variable [sm : z.G.Small I] {w : I → z.sig.Wire}

@[internal] def many (x : ∀ i, Batch (w i)) : Batch (pi w) :=
  gather (opack fun i => (x i).wrap) (pad _)

attribute [local legal] plot_push_index

@[legal] theorem legal_gather :
    Legal (fun (I : Obj.{0}) (a : z.Reg) (v : I ⟶ᵢ vault z) (x : Batch a) => gather v x) := by
  legal_intro P I hI a ha v hv x hx
  have hI' : Plot (fun p => (I p : (fixed (Type 0)).El)) :=
    (plot_internal _).mpr (Plot.internal (A := fixed (Type 0)) hI)
  legal

@[legal] theorem legal_many : Legal (fun (I : Obj.{0}) [z.G.Small I] => @many z I) := by
  legal_intro P I hI sm hsm w hw x hx
  have hp := Plot.app (Plot.app z.legal_many.plot hI) hsm
  have hp := Plot.app hp hw
  have hpad := Plot.app (@legal_pad z).plot hp
  have hv : Plot (fun p => opack fun i => (x p i).wrap) := by legal
  exact Plot.app (Plot.app (Plot.app (Plot.app legal_gather.plot hI) hp) hv) hpad

variable {x : ∀ i, Batch (w i)} (hw : Legal w) (hx : Legal x)
include hw hx

theorem project_many (i : I) : (many x).Project (x i) (eval w i) := by
  obtain ⟨w,a0,rfl⟩ := z.unpack hw
  obtain ⟨x,e,rfl⟩ := hx.sections
  std_named [pw := z.packs (z.reg w a0)]
  obtain ⟨fin,rfl⟩ := pw
  let := Fintype.ofFinite I
  rw [dite_eq_left fin,if_right]; simp
  exact (Ctx.Project.proj _ i).comp (.of_reindex (Bundle.piView x))

theorem depth_many {d} (nn : 0 ≤ d) (le : ∀ i, (x i).depth ≤ d) :
    (many x).depth ≤ d := by
  obtain ⟨w,a0,rfl⟩ := z.unpack hw
  obtain ⟨x,e,rfl⟩ := hx.sections
  std_named [pw := z.packs (z.reg w a0)] with nn le
  obtain ⟨fin,rfl⟩ := pw
  let := Fintype.ofFinite I
  rw [dite_eq_left fin]; simp
  exact (dmax_le ..).mpr ⟨nn,fun i => ((dmax_le ..).mp (le i.1)).2 i.2⟩

theorem many_ready (h : ∀ i, (x i).Ready) : (many x).Ready := by
  have := sm.finite
  let c := opack fun i => (x i).stage
  have r : ∀ i, Stage.Sound (c i) := fun i => by
    rw [opack_apply (by legal)]; exact h _
  apply (Stage.Sound.pi r).project
  unfold c
  obtain ⟨w,a0,rfl⟩ := z.unpack hw
  obtain ⟨x,e,rfl⟩ := hx.sections
  std_named [pw := z.packs (z.reg w a0)]
  obtain ⟨fin,rfl⟩ := pw
  let := Fintype.ofFinite I
  rw [dite_eq_left fin,if_right]; simp
  exact ⟨_,.of_reindex (Bundle.piView x).symm⟩

open HX

/-- Small product gives product of zones: projections and length. -/
theorem sale_many (ω : Oracle.Eye) (h : ∀ i, (x i).Ready) :
    (many x).sale ω (many_ready hw hx h) = Zone.pi (fun i => (x i).sale ω (h i)) := by
  apply Zone.eq_of_le_of_dim_ge
  · rw [Zone.le_iff]; intro p hp
    rw [Zone.mem_pi]
    intro i
    rw [← (project_many hw hx i).image ω (many_ready hw hx h)]
    exact Zone.act_mem_image _ hp
  have := sm.finite
  rw [Zone.dim_pi (fun i => (x i).sale ω (h i))]
  let r := opack fun i => (x i).stage.rateRead
  have g : ∀ i, Reads z ω (r i) ((x i).sale ω (h i)).dim := fun i => by
    rw [opack_apply (by legal)]; exact dim_reads ..
  refine le_of_eq ((reads_sum _ g).eq (dim_reads ..) on_true ?_)
  unfold r
  obtain ⟨w,a0,rfl⟩ := z.unpack hw
  obtain ⟨x,e,rfl⟩ := hx.sections
  std_named [F := z.f, pw := z.packs (z.reg w a0)]
  obtain ⟨fin,rfl⟩ := pw
  let := Fintype.ofFinite I
  rw [dite_eq_left fin,if_right]; simp
  exact fun t => (Fintype.sum_sigma (fun i : Σ j, (x j).ctx.I =>
    (F.reader.table t).rate ((x i.1).ctx.slot i.2))).symm

theorem zone_many (h : ∀ i, (x i).Ready) :
    (many x).zone (many_ready hw hx h) = Zone.pi (fun i => (x i).zone (h i)) :=
  sale_many hw hx _ h
