module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Drip
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat
import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Splitting fat rows on masks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Cache Pelican DG _root_.CategoryTheory Filter


variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}

section
variable {C : Type} [SmallCategory C] [Preadditive C]

structure Spray (Ω : M) (r : Row M C) : Prop where
  wave : Mask.Add r.cash
  supported (a) : r.cash (a ⊓ Ω) = r.cash a
  drip (a : M) : ∃ f, Drip r a f

theorem Spray.transport {r s : Row M C} (h : Spray Ω r) (i : r ≅ s) : Spray Ω s := by
  have : IsIso i.hom.src := (Row.srcIso i).isIso_hom
  refine ⟨⟨?_,?_⟩, ?_, ?_⟩
  · rw [← cancel_epi i.hom.src, ← i.hom.comm, h.wave.bot, Limits.zero_comp, Limits.comp_zero]
  · intro x y d
    rw [← cancel_epi i.hom.src, Preadditive.comp_add,
      ← i.hom.comm, ← i.hom.comm, ← i.hom.comm, h.wave.add d, Preadditive.add_comp]
  · intro a
    rw [← cancel_epi i.hom.src, ← i.hom.comm, ← i.hom.comm, h.supported]
  · intro a
    obtain ⟨f, e⟩ := h.drip a
    refine ⟨i.inv.tgt ≫ f ≫ i.hom.tgt, fun b => ?_⟩
    rw [i.inv.comm_assoc, ← Category.assoc _ f, e, i.hom.comm,
      ← Category.assoc, ← Row.comp_src, i.inv_hom_id, Row.id_src, Category.id_comp]
end

open scoped Ac in
theorem spray_rich {L : Metal} {r : Row M L.C.Obj} (h : Rich Ω L r) : Spray Ω r := by
  obtain ⟨H,k,_,q,_,c,⟨_,_,a⟩,⟨i⟩⟩ := h
  refine Spray.transport ?_ i
  let F := (Mint.mk L k).up
  have : F.Additive := by
    exact (show ∀ u : Mint H, u.up.Additive from fun _ => inferInstance) _
  have w : Mask.Add q.cash := a.toContrib.add
  refine ⟨w.comp F.mapAddHom, fun b => ?_, fun b => ?_⟩
  · rw [inf_comm]
    exact congrArg F.map (a.supp b)
  · have d : Drip q b (projector q.cash b) := by intro x; rw [inf_comm]; exact a.seq_projector b x
    exact ⟨_, d.map F⟩

variable {D : DGCat.{0}} {s : Scanner D} {r : Row M D.Obj}

theorem thorough_fat (g : s.Good) (h : s.Fat Ω r) : Thorough r := by
  intro f k e
  let q : Row M D.Obj := ⟨r.src, r.tgt, fun a => r.cash a ≫ k⟩
  let F : r ⟶ q := ⟨𝟙 _, f, fun a => (e a).trans (Category.id_comp _).symm⟩
  let K : r ⟶ q := ⟨𝟙 _, k, fun a => (Category.id_comp _).symm⟩
  exact congrArg Row.Hom.tgt (g.row_ext (q := q) h h.warm.2 F K rfl)

theorem spray_fat (g : s.Good) (h : s.Fat Ω r)
    (add : ∀ᶠ t in s.high, (s.read t).Additive) :
    Spray Ω r := by
  have w := h.warm
  have test := g.faithful w.1 w.2
  refine ⟨⟨test _ _ ?_, fun {x y} d => test _ _ ?_⟩, fun a =>
    test _ _ (h.mono fun _ k => (spray_rich k).supported a), fun b => ?_⟩
  · filter_upwards [h, add] with t ht a
    rw [Functor.map_zero]
    exact (spray_rich ht).wave.bot
  · filter_upwards [h, add] with t ht a
    rw [Functor.map_add]
    exact (spray_rich ht).wave.add d
  · let q : Row M D.Obj := ⟨r.src, r.tgt, fun a => r.cash (a ⊓ b)⟩
    obtain ⟨f, e⟩ := (g.extend (r := r) (q := q) (𝟙 _) h w.2 (by
      filter_upwards [h] with t ht
      obtain ⟨k, hk⟩ := (spray_rich ht).drip b
      exact ⟨⟨𝟙 _, k, fun a => (hk a).trans (Category.id_comp _).symm⟩,
        ((s.read t).map_id _).symm⟩)).exists
    refine ⟨f.tgt, fun a => ?_⟩
    rw [f.comm, e]
    exact Category.id_comp _

theorem taps_fat (g : s.Good) (h : s.Fat Ω r)
    (add : ∀ᶠ t in s.high, (s.read t).Additive) :
    ∃ t, Taps Ω r t := by
  have k := spray_fat g h add
  choose t d using k.drip
  exact ⟨t, (thorough_fat g h).taps k.wave k.supported d⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
