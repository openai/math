module
public import OAI.NumberTheory.EllipticRank.Flux.Track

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

variable {F : Pointer p A} {H : Pointer p B} {f : p.V ⟶ₕ p.V}

/-- Compiled track in the room. -/
def trace (A : Wire) (F : Pointer p A) (_ : Passable F) :=
  w.post A (track b A F)

@[legal] theorem legal_trace (A : Wire) : Legal (w.trace A) := by
  let k x (_ : b.Tight x) := w.post A x
  have lk : Legal k := w.legal_post A
  change Legal (fun F h => k _ (treads b h))
  legal

/-- An intertwining diagram with raw matrix `a` implies
  trace inclusion under compiled `a`.
  Prove corresponding low-cut inclusion at activation observation,
  then `receive` it. -/
theorem project (h : Passable F) (k : Passable H)
    (a : Little.Arr A B) (g : Mobile f) (e : (run p a).comp F = H.comp f) :
    (w.act a).image (w.trace A F h) ≤ w.trace B H k := by
  have t := treads b k
  rw [trace, w.post_image a (treads b h)]
  refine w.receive B (io a (treads b h)).1 t (spy.mp ?_)
  have incl := Sub.leAt_iff.mp (LeAt.of_le (s := scope z) t.1.1)
  rw [Sub.leAt_iff]
  intro y hy
  obtain ⟨_, v,u,hu,rfl⟩ := Sub.mem_sup.mp hy
  obtain ⟨_, r, rfl⟩ := Hom.mem_image.mp v
  obtain ⟨x,hx,s,hs,rfl⟩ := unpack b r
  rw [Hom.apply_add,← Hom.comp_apply, e,Hom.comp_apply]
  exact Sub.add_mem _ (Sub.add_mem _ (direct b k (safe b.guarded_n g hx))
    (incl (run_safe a hs))) (incl hu)

/-- If raw `a` reads identity on pointer, compiled `a`
  reads from trace onto stone. -/
theorem onto_cell (h : Passable F)
    (a : Little.Arr A cell) (e : (run p a).comp F = eye p) :
    (w.act a).image (w.trace A F h) = ⊤ := by
  rw [trace,w.post_image a (treads b h), ← top_le_iff, ← w.post_n cell]
  refine w.receive cell b.tight_n (io a (treads b h)).1 (spy.mp ?_)
  rw [Sub.leAt_iff]
  intro y hy
  rw [Sector.lo_pow,Sub.pow,Sub.mem_pi] at hy
  have x : back p y ∈ₕ b.n.lo := hy dot
  exact Sub.mem_sup.mpr ⟨y,Hom.mem_image.mpr ⟨_,direct b h x,by
    rw [← Hom.comp_apply,e,← Hom.comp_apply,eye_back,Hom.id_apply]⟩,0,
    Sub.zero_mem _,add_zero _⟩

/-- If raw `a` reads a mobile with tiny kernel,
  compiled `a` injective on trace.
  Indeed if the low-cut output lands in powered south low at activation observation,
  it must have come from there (`return_of_ker`). So kernel-accounting length is zero. -/
theorem faithful (h : Passable F)
    (a : Little.Arr A cell) (g : Mobile f) (e : (run p a).comp F = (eye p).comp f)
    (t : activateScale.Tiny f.ker.dim.val) :
    w.trace A F h ⊓ (w.act a).ker = ⊥ := by
  rw [← Sub.dim_eq_zero]
  refine le_antisymm ?_ (Sub.dim_nonneg _)
  rw [trace,w.dim_kernel a (treads b h)]
  refine le_trans (b.tight_s.absorb (io a (treads b h)).2 (spy.mp ?_)) b.length_s.le
  rw [Sub.leAt_iff]
  intro y hy
  obtain ⟨r,v⟩ := Sub.mem_inf.mp hy
  obtain ⟨x,_,u,hu,rfl⟩ := unpack b r
  have j := (b.s.lo.pow cell.ix).sub_mem (Hom.mem_preimage.mp v) (run_safe a hu)
  rw [Hom.apply_add,add_sub_cancel_right, ← Hom.comp_apply,e,Hom.comp_apply,
      Sub.pow, eye, Hom.single_mem_pi] at j
  exact Sub.add_mem _ (travels b.guarded_s h (return_of_ker b.guarded_s g t j)) hu

/-- Reading a compiled track witnesses a joint cell value. -/
theorem sample (h : Passable F) (a : Little.Arr A cell) (e : (run p a).comp F = eye p)
    (x : w.stone.El ⊤) : ∃ y, y ∈ₕ w.trace A F h ∧ w.act a y = x :=
  Hom.mem_image.mp (by rw [w.onto_cell h a e]; exact Sub.mem_top)
