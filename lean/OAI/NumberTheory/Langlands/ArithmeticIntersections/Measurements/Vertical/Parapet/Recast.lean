module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Stencil.Masking
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldRename

/-!
Changing masks by old-kit extension and new fresh names.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {τ : ℝ} {J : Type} [Fintype J]
open Oscillator

private lemma patch {ι α : Type} [Fintype ι] (S : Finset α) (e f : ι ↪ α)
    (he : ∀ i, e i ∉ S) (hf : ∀ i, f i ∉ S) :
    ∃ σ : Equiv.Perm α, (∀ x ∈ S, σ x = x) ∧ ∀ i, σ (e i) = f i := by
  classical
  have k (s : Finset ι) : ∃ σ : Equiv.Perm α, (∀ x ∈ S, σ x = x) ∧
      ∀ i ∈ s, σ (e i) = f i := by
    induction s using Finset.induction with
    | empty => exact ⟨Equiv.refl α,fun _ _ => rfl, by simp⟩
    | insert i s h ih =>
      obtain ⟨σ,o,k⟩ := ih
      refine ⟨σ.trans (Equiv.swap (σ (e i)) (f i)), fun x hx => ?_,fun j hj => ?_⟩
      · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne,o _ hx]
        · exact σ.injective.ne (ne_of_mem_of_not_mem hx (he i))
        · rw [o _ hx]; exact ne_of_mem_of_not_mem hx (hf i)
      · rw [Equiv.trans_apply]
        rcases Finset.mem_insert.mp hj with rfl|g
        · exact Equiv.swap_apply_left ..
        have d := ne_of_mem_of_not_mem g h
        rw [Equiv.swap_apply_of_ne_of_ne,k _ g]
        exacts [σ.injective.ne (e.injective.ne d), by rw [k _ g]; exact f.injective.ne d]
  simpa using k Finset.univ

variable {f : Loom J}

lemma respin [Engine] [Nontrivial N] (hv : w ≤ v) (C : Cloth w f) (B : Cloth v f) (hs : C.span = B.span) :
    ∃ σ : Perms Ω, w.Fixes σ ∧
      (∀ j, Raw.rename σ (C.x j) = B.x j) ∧
      (C.over 0).rename σ ≤ B.over 0 ∧ C.fee =ᶠ[D.U] B.fee := by
  classical
  let S (n) := (w.k n).osc.dom
  let vrt n := (∀ j, C.name n j ∉ S n) ∧ (∀ j, B.name n j ∉ S n)
  have aux (n) : ∃ σ : Equiv.Perm Var, (vrt n → (w.k n).Fixes σ) ∧
      ∀ j, σ (C.name n j) = B.name n j := by
    by_cases h : vrt n
    · obtain ⟨σ,k,o⟩ := patch _ _ _ h.1 h.2
      exact ⟨σ, fun _ => k,o⟩
    · obtain ⟨σ,_,o⟩ := patch ∅ (C.name n) (B.name n) (by simp) (by simp)
      exact ⟨σ,fun k => (h k).elim,o⟩
  choose σ k o using aux
  have g : w.Fixes σ := by
    filter_upwards [C.fresh,B.fresh,World.sub hv] with n h h' le
    exact k n ⟨h,fun j m => h' j (le.osc.dom m)⟩
  have e n : (C.pad n).rename (σ n) = B.pad n := by
    unfold Cloth.pad
    rw [hs]
    exact Pad.ext (by ext j; exact o n j) rfl rfl rfl
  refine ⟨σ,g,?_,?_,?_⟩
  · intro j
    ext n l : 2
    simp [Raw.rename,Cloth.x,o]
  · filter_upwards [World.sub hv,g.k_eq,B.pad_fresh] with n le h hf
    change Kit.Sub (((C.over 0).k n).rename _) _
    change (w.k n).rename _ = _ at h
    rw [Cloth.over_k_zero,Cloth.over_k_zero,Pad.rename_over,h,e]
    exact (le.trans Kit.sub_union_left).union hf.sub_over
  · filter_upwards [C.pad_good] with n hg
    rw [Cloth.fee,Cloth.fee,← e,hg.cost_rename]

lemma Clause.Late.recast [Engine] {s : Clause} {m} {X Y : Raw p Ls}
    (h : s.Late w a m X) {σ} (hv : w.rename σ ≤ v) (e : ∀ᶠ n in D.U, Raw.rename σ X n = Y n) :
    s.Late v a m Y := by
  refine Clause.Late.extend ?_ hv
  intro f hf ε k
  obtain ⟨b,low⟩ := h _ hf _ k
  refine ⟨b,(low.rename σ).subset_eventually (e.mono fun n e => ?_)⟩
  rw [Stage.varStep,Stage.varStep,Stage.step,Stage.step,Set.image_singleton,
    Offer.rename_step,← e]
  exact le_rfl

lemma Stencil.Ready.recast [Engine] [Nontrivial N] {s : Stencil}
    {X} {T : Rig w a s.rack} (h : s.Ready X T)
    (hv : w ≤ v) (B : Cloth v s.rack.loom) (hs : T.c.span = B.span) :
    s.Ready (a := a) X ⟨B,T.m⟩ ∧ T.c.fee =ᶠ[D.U] B.fee := by
  obtain ⟨σ,g,x,k,f⟩ := respin hv T.c B hs
  refine ⟨⟨h.input.up hv,⟨h.rig.fast, fun j => (h.rig.late j).recast k
    (Eventually.of_forall (congrFun (x j)))⟩,h.late.recast k ?_⟩,f⟩
  simp only [Stencil.tail,map_sub,map_sum,x]
  exact (g.raw (h.input.live 0).isOpen).mono fun _ e => congrArg (· - _) e

lemma same_span (C : Cloth w f) (v : World D) : ∃ B : Cloth v f, C.span = B.span :=
  let ⟨B⟩ := Cloth.nonempty v C.good
  ⟨{ B with span := C.span, grows := C.grows },rfl⟩

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
