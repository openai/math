module
public import OAI.NumberTheory.EllipticRank.Flux.Fork

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

namespace Port
variable {b} (w : b.Port) {A B : Wire}
attribute [local instance] wire_small

variable {f : p.V ⟶ₕ p.V}

abbrev pair := Little.prod cell cell
abbrev left := Little.fst cell cell
abbrev right := Little.snd cell cell

/-- Pointer reading identity on left and `f` on right. -/
def plot (f : p.V ⟶ₕ p.V) := fork (eye p) ((eye p).comp f)

@[legal] theorem legal_plot : Legal (plot (p:=p)) := by unfold plot; legal

theorem carries (h : Mobile f) : Passable (plot f) :=
  fork_passable sight (sight.comp h)

/-- Compiled graph: trace of the plot. -/
def graph (f : p.V ⟶ₕ p.V) (h : Mobile f) :=
  w.trace pair _ (carries h)

@[legal] theorem legal_graph : Legal w.graph := by unfold graph; legal

variable (h : Mobile f)

private theorem mono (a : Little.Arr pair cell)
    (k : w.graph f h ⊓ (w.act a).ker = ⊥) :
    ((w.act a).comp (w.graph f h).inc).Injective := by
  rw [Hom.injective_iff]
  intro x hx
  apply (w.graph f h).inc_injective
  rw [Hom.apply_zero, ← Sub.mem_bot, ← k]
  rw [Hom.comp_apply] at hx
  exact Sub.mem_inf.mpr ⟨Sub.inc_mem _ _,Hom.mem_ker.mpr hx⟩

/-- Left projection bijective by `faithful` and `onto_cell`. -/
theorem chart : ((w.act left).comp (w.graph f h).inc).Bijective := by
  have e : (run p left).comp (plot f) = eye p := fork_fst ..
  constructor
  · refine w.mono h left (w.faithful (carries h) left (Moves.id p.base)
      (by rw [e,Hom.comp_id]) ?_)
    have k : (Hom.id p.V).Injective := Hom.injective_iff.mpr (by simp)
    change activateScale.Tiny (Hom.id p.V).ker.dim.val
    rw [k.ker, Sub.dim_bot]
    xrtrop
  · rw [← Hom.range_eq_top_iff, Hom.range, Hom.image_comp]
    change (w.act left).image (w.graph f h).inc.range = ⊤
    rw [Sub.inc_range]
    exact w.onto_cell (carries h) left e

/-- Compiled operator: invert the left projection from compiled graph,
 then project right. -/
def compile (f : p.V ⟶ₕ p.V) (h : Mobile f) : w.stone ⟶ₕ w.stone :=
  ((w.act right).comp (w.graph f h).inc).comp (Hom.inv _ (w.chart h))

@[legal] theorem legal_compile : Legal w.compile := by unfold compile; legal

/-- Tiny kernel of `f` gives injectivity of right projection by `faithful`. -/
theorem compile_inj (t : activateScale.Tiny f.ker.dim.val) : (w.compile f h).Injective :=
  (w.mono h right (w.faithful (carries h) right h (fork_snd ..) t)).comp
    (Hom.inv_bijective _).1

theorem at_graph {y : (w.room pair).El ⊤} (hy : y ∈ₕ w.graph f h) :
    w.compile f h (w.act left y) = w.act right y := by
  rw [← (w.graph f h).inc_range] at hy
  obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
  rw [compile, ← Hom.comp_apply (w.act left), Hom.comp_apply, Hom.inv_apply,Hom.comp_apply]

/-- Read an application of compiled `f` on any trace.
  If raw matrices read `g` and `f.comp g` on the pointer, use `project` for the
  pair of matrices to land in compiled graph. -/
theorem compute {F : Pointer p A} (k : Passable F)
    {y : (w.room A).El ⊤} (hy : y ∈ₕ w.trace A F k)
    (a c : Little.Arr A cell) {g : p.V ⟶ₕ p.V} (m : Mobile g)
    (u : (run p a).comp F = (eye p).comp g)
    (v : (run p c).comp F = (eye p).comp (f.comp g)) :
    w.compile f h (w.act a y) = w.act c y := by
  have e : (run p (Little.pair a c)).comp F = (plot f).comp g := by
    apply fork_ext <;> rw [← Hom.comp_assoc, ← engine_comp,plot, ← Hom.comp_assoc]
    · rw [Little.fst_pair,u,fork_fst]
    · rw [Little.snd_pair,v,fork_snd,Hom.comp_assoc]
  have j := w.project k (carries h) _ m e
  have t := w.at_graph h (Sub.leAt_iff.mp (LeAt.of_le j) (Hom.mem_image.mpr ⟨_,hy,rfl⟩))
  rwa [← Hom.comp_apply (w.act left), ← Hom.comp_apply (w.act right),
    ← w.act_comp, ← w.act_comp,left,right, Little.fst_pair,Little.snd_pair] at t
