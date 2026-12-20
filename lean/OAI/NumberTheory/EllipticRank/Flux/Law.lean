module
public import OAI.NumberTheory.EllipticRank.Flux.Compile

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

variable {f g : p.V ⟶ₕ p.V}

theorem readout (h : Mobile f) {F : Pointer p A} {k : Passable F}
    {y : (w.room A).El ⊤} (hy : y ∈ₕ w.trace A F k)
    {a c : Little.Arr A cell}
    (u : (run p a).comp F = eye p)
    (v : (run p c).comp F = (eye p).comp f) :
    w.compile f h (w.act a y) = w.act c y :=
  w.compute h k hy a c (Moves.id _) (by rw [u,Hom.comp_id]) (by rw [v, Hom.comp_id])

theorem compile_id : w.compile _ (Moves.id p.base) = Hom.id _ := by
  apply Hom.ext
  intro x
  have e : (run p (Little.id _)).comp (eye p) = eye p := by rw [engine_id, Hom.id_comp]
  obtain ⟨y,hy,rfl⟩ := w.sample sight _ e x
  rw [Hom.id_apply]
  exact w.readout _ hy e (by rw [e,Hom.comp_id])

theorem compile_zero : w.compile _ (Moves.zero p.base p.base) = 0 := by
  apply Hom.ext
  intro x
  have e : (run p (Little.id _)).comp (eye p) = eye p := by rw [engine_id, Hom.id_comp]
  obtain ⟨y,hy,rfl⟩ := w.sample sight _ e x
  rw [w.readout _ hy e (c := 0), act_zero,Hom.zero_apply,Hom.zero_apply]
  rw [engine_zero]
  apply Hom.ext; simp

private theorem triple (h : Mobile f) (k : Mobile g) :
    ∃ (A : Wire) (F : Pointer p A), Passable F ∧
      ∃ a c q : Little.Arr A cell, (run p a).comp F = eye p ∧
        (run p c).comp F = (eye p).comp f ∧ (run p q).comp F = (eye p).comp g := by
  refine ⟨Little.prod pair cell,_,fork_passable (carries h) (sight.comp k),
    left.comp (Little.fst ..),right.comp (Little.fst ..),Little.snd ..,
    ?_,?_, fork_snd ..⟩
  · rw [engine_comp, Hom.comp_assoc, fork_fst]; exact fork_fst ..
  · rw [engine_comp, Hom.comp_assoc, fork_fst]; exact fork_snd ..

/-- Read id, `f`, `g` on one pointer; add readout matrices for `f+g`. -/
theorem compile_add (h : Mobile f) (k : Mobile g) :
    w.compile _ (h.add k) = w.compile f h + w.compile g k := by
  obtain ⟨A,F,t,a,c,q,e,u,v⟩ := triple h k
  apply Hom.ext
  intro x
  obtain ⟨y,hy,rfl⟩ := w.sample t a e x
  rw [Hom.add_apply,w.readout h hy e u,w.readout k hy e v,
    ← Hom.add_apply, ← act_add]
  apply w.readout _ hy e
  rw [engine_add]
  apply Hom.ext
  intro z
  rw [Hom.comp_apply,Hom.add_apply,
    ← Hom.comp_apply, ← Hom.comp_apply (run p q), u, v]
  simp

/-- Read id, `g`, `f.comp g` together. -/
theorem compile_comp (h : Mobile f) (k : Mobile g) :
    w.compile _ (h.comp k) = (w.compile f h).comp (w.compile g k) := by
  obtain ⟨A,F,t,a,c,q,e,u,v⟩ := triple k (h.comp k)
  apply Hom.ext
  intro x
  obtain ⟨y,hy,rfl⟩ := w.sample t a e x
  rw [w.readout _ hy e v, Hom.comp_apply, w.readout k hy e u, w.compute h t hy c q k u v]

theorem stone_double : (Hom.id w.stone + Hom.id w.stone).Injective := by
  rw [← w.compile_id, ← compile_add]
  apply compile_inj
  rw [p.double.ker, Sub.dim_bot]
  xrtrop

theorem compile_congr (h : Mobile f) (k : Mobile g) (e : f = g) :
    w.compile f h = w.compile g k := by subst g; rfl
