module
public import OAI.NumberTheory.EllipticRank.Flux.Vertical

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

/-- Map from stock to its power for a Little wire. -/
abbrev Pointer (p : Job m) (A : Wire) := p.V ⟶ₕ p.V.pow A.ix

/-- Pointer is a move. -/
abbrev Passable {p : Job m} {A : Wire} (F : Pointer p A) :=
  Moves p.base (p.deck A.ix) F

/-- Stock endomorphism is a move. -/
abbrev Mobile {p : Job m} (f : p.V ⟶ₕ p.V) := Moves p.base p.base f

abbrev dot : cell.ix := std ()

/-- Identity pointer (using one-cell wire). -/
abbrev eye (p : Job m) : Pointer p cell := Hom.single (fun _ => p.V) dot
abbrev back (p : Job m) : p.V.pow cell.ix ⟶ₕ p.V := Hom.eval _ dot

theorem sight : Passable (eye p) := Moves.single ..

theorem back_eye : (back p).comp (eye p) = Hom.id p.V := by ext; simp (disch := licit) [eye, back]

/-- Activation observer. -/
abbrev scope (z : Input) [Regime z] : Obs z.G where
  q := activateScale
  le := by xrtrop

instance scope_small (A : Wire) : (scope z).q.Small A.ix := A.small.mono (show compileScale ≤ activateScale by trop)

theorem spy {X : m.C.Obj} {U V : X.Sub} :
    U ⊆[scope z] V ↔ activateScale.Tiny (U.leak V).val := by
  rw [Sub.leAt_iff_vanish, Obs.vanish_iff]
  simp

variable {F : Pointer p A} {f : p.V ⟶ₕ p.V}
variable {u : p.V.Sector} {x : p.V.El (scope z)}

theorem guided (g : Guarded u) (h : Mobile f) :
    u.lo ⊆[scope z] f.preimage u.lo := by
  have e := g h
  rw [Sector.totalLeak_image, Sector.totalLeak, Sector.lo_preimage] at e
  rw [spy]
  xrtrop only [e,u.lo.leak_nonneg (f.preimage u.lo),u.hi.leak_nonneg (u.preimage f).hi]

theorem safe (g : Guarded u) (h : Mobile f) (hx : x ∈ₕ u.lo) : f x ∈ₕ u.lo :=
  Hom.mem_preimage.mp (Sub.leAt_iff.mp (guided g h) hx)

/-- At activation observation, a passable pointer respects the low cut
  (into its power) for any guarded pair, e.g. north and south. -/
theorem travels (g : Guarded u) (h : Passable F) (hx : x ∈ₕ u.lo) :
    F x ∈ₕ u.lo.pow A.ix := by
  rw [Sub.pow,Sub.mem_pi]
  exact fun i => by
    simpa using safe g ((Moves.eval p.base i).comp h) hx

theorem run_safe (a : Little.Arr A B) {V : p.V.Sub} {s : Obs z.G} {y : (p.V.pow A.ix).El s}
    (hy : y ∈ₕ V.pow A.ix) : run p a y ∈ₕ V.pow B.ix := by
  rw [← V.inc_range,← Hom.pow_range] at *
  obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
  rw [← Hom.comp_apply]
  unfold run Little.run
  rw [← Hom.actZ_natural, Hom.comp_apply]
  exact Hom.mem_range.mpr ⟨_,rfl⟩

/-- At activation observation, mobile endomorphism with tiny kernel
lands in the guarded low cut only on that cut (by dimension). -/
theorem return_of_ker (g : Guarded u) (h : Mobile f)
    (t : activateScale.Tiny f.ker.dim.val) (hx : f x ∈ₕ u.lo) : x ∈ₕ u.lo := by
  refine (Sub.leAt_iff (U := f.preimage u.lo)).mp ?_ (Hom.mem_preimage.mpr hx)
  have r := (f.image ⊤).dim_le_add_leak u.lo
  rw [Hom.leak_image,Sub.top_leak] at r
  change f.range.dim ≤ _ at r
  have k := spy.mp (guided g h)
  have l := (f.preimage u.lo).leak_nonneg u.lo
  rw [spy]
  rw [Sub.leak, inf_comm] at k
  rw [Sub.leak] at l ⊢
  xrtrop only [r,k,l,t,f.dim_ker_add_range]

theorem sole (i : cell.ix) : i = dot := by
  change (i : fixed Unit) = std ()
  standardize
  rfl

theorem eye_back : (eye p).comp (back p) = Hom.id _ := by
  ext x i
  rw [sole i]
  simp (disch := licit) [eye,back]

variable (b)

/-- Track of a passable pointer. A tight pair coding the range:
at activation observation, track low is the image of north low modulo
powered south low (`direct`, `unpack`). -/
def track (A : Wire) (F : Pointer p A) :=
  (b.n.image F ⊔ b.s.pow A.ix) ⊓ b.n.pow A.ix

@[legal] theorem legal_track (A : Wire) : Legal (track b A) := by unfold track; legal

/-- Track is tight by splicing. -/
theorem treads (h : Passable F) : b.Tight (track b A F) := by
  refine ⟨le_inf le_sup_right (Sector.pow_mono b.le), inf_le_right, Crisp.inf ?_ b.tight_n.2.2⟩
  have s : Moves (p.deck cell.ix) (p.deck A.ix) (F.comp (back p)) :=
    h.comp (Moves.eval _ dot)
  have e : b.n.image F = (b.n.pow cell.ix).image (F.comp (back p)) := by
    ext1 <;> simp (disch := licit) [Hom.image_comp,back,Sub.pow,Hom.image_eval_pi]
  rw [e]
  exact ((b.splice s).crisp b.tight_n.2.2 b.tight_s.2.2).2

theorem direct (h : Passable F) (hx : x ∈ₕ b.n.lo) :
    F x ∈ₕ (track b A F).lo :=
  Sub.mem_inf.mpr ⟨Sub.mem_sup.mpr
    ⟨_,Hom.mem_image.mpr ⟨_,hx,rfl⟩, 0, Sub.zero_mem _,add_zero _⟩, travels b.guarded_n h hx⟩

theorem unpack {y : (p.V.pow A.ix).El (scope z)} (hy : y ∈ₕ (track b A F).lo) :
    ∃ x, x ∈ₕ b.n.lo ∧ ∃ u, u ∈ₕ b.s.lo.pow A.ix ∧ F x + u = y := by
  obtain ⟨_,h,hu⟩ := Sub.mem_sup.mp (Sub.mem_inf.mp hy).1
  obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp h
  exact ⟨x,hx,hu⟩
