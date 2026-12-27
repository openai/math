module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ThinDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ThinImpl

/-!
# Raw push for thin maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y V W : Land} {f : Y ⟶ X}
  {A : Box X} {B B' B'' : Box Y} {e : (pull f A).raw B} {x : X.Pt}

namespace RawCart

theorem exists_coords (k : RawCart f e) (hf : Thin f)
    (b : ∀ y, f y = x → B.stalk y) :
    ∃ t, ∀ y p, k.closed.coord y p t = b y p := by
  exact exists_coords_impl hf k b

theorem peek_bij (k : RawCart f e) (hf : Thin f) (x) :
    Function.Bijective (k.closed.peek x) :=
  ⟨k.uc_injective hf.uc x, fun t ↦
    let ⟨s,h⟩ := k.exists_coords hf (fun y p ↦ fan.coord y p t)
    ⟨s,fan.ext h⟩⟩

theorem epic_thin (k : RawCart f e) (hf : Thin f) :
    e.Epic := by
  intro y b
  obtain ⟨t,h⟩ := (k.peek_bij hf (f y)).2 (fan.ins f B.stalk y b)
  exact ⟨t,(congrArg (fan.coord y rfl) h).trans (fan.coord_ins_same ..)⟩

theorem bij_thin (k : RawCart f e) (hf : Thin f) (i : Function.Injective f) :
    e.Bij := by
  intro y
  refine ⟨fun _ _ h ↦ (k.peek_bij hf (f y)).1 (fan.ext ?_),k.epic_thin hf y⟩
  intro z p
  obtain rfl := i p
  exact h

end RawCart

theorem rawCart_thin_iff (hf : Thin f) (d : e.Closed 0) :
    RawCart f e ↔ ∀ x, Function.Bijective (d.peek x) :=
  ⟨fun k ↦ k.peek_bij hf, rawCart_of_peek hf.uc d⟩

theorem RawCart.bc_thin (k : RawCart f e) (hf : Thin f)
    {a : W ⟶ Y} {g : W ⟶ V} {b : V ⟶ X}
    (pb : PB a g f b) :
    RawCart g (shiftRawCart pb.w e) := by
  have hg := hf.bc pb
  have d := k.closed.shiftRawCart pb.w
  refine (rawCart_thin_iff hg d).mpr (fun v ↦ ⟨?_,?_⟩)
  · intro s t h
    refine (k.peek_bij hf (b v)).1 (fan.ext (fun y p ↦ ?_))
    obtain ⟨w,rfl,q⟩ := pb.exists_pt y v p
    rw [k.closed.peek_coord,k.closed.peek_coord,
      ← k.closed.coord_shift pb.w w q p, ← k.closed.coord_shift pb.w w q p]
    exact congrArg (fan.coord w q) h
  · refine fan.single_ind hg.fin
      (fun v t ↦ t ∈ Set.range (d.peek v))
      (fun _ ↦ ⟨0,map_zero _⟩) ?_ ?_ v
    · rintro _ _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨s+t,map_add ..⟩
    intro w t
    obtain ⟨s,r⟩ := (k.peek_bij hf _).2 (fan.ins f B.stalk (a w) t)
    refine ⟨A.castStalk (pb.apply w) s,fan.ext (fun z q ↦ ?_)⟩
    have p : f (a z) = b (g w) := by rw [pb.apply,q]
    rw [d.peek_coord,k.closed.coord_shift pb.w z q p,k.closed.coord_cast,← k.closed.peek_coord,r]
    by_cases h : z = w
    · subst z; rw [fan.coord_ins_same,fan.coord_ins_same]
    · rw [fan.coord_ins_ne (fun e ↦ h (pb.pt_ext e q)),fan.coord_ins_ne h]

variable (hf : Thin f)
include hf

theorem exists_pushCoord (b : ∀ y, f y = x → B.stalk y) :
    ∃ t, ∀ y p, pushCoord f B y p t = b y p :=
  (cartPush f B).exists_coords hf b

-- Compare the analogous leftMap lemmas in Left.
theorem pushMap_mem_range (u : B.raw B') (t : (push f B').stalk x) :
    t ∈ Set.range (pushMap f u x) ↔
      ∀ y p, pushCoord f B' y p t ∈ Set.range (u y) := by
  constructor
  · rintro ⟨_,rfl⟩ y p
    rw [pushCoord_map]
    exact Set.mem_range_self _
  · intro h
    choose a ha using h
    obtain ⟨s,r⟩ := exists_pushCoord hf a
    exact ⟨s,pushCoord_ext hf.uc fun _ _ ↦ by rw [pushCoord_map,r,ha]⟩

namespace RawMap

variable {u : B.raw B'} {v : B'.raw B''}

theorem Epic.pushMap_thin (h : u.Epic) :
    (pushMap f u).Epic :=
  fun _ _ ↦ (pushMap_mem_range hf ..).mpr (fun _ _ ↦ h _ _)

theorem Exact.pushMap_thin (h : u.Exact v) :
    (Box.pushMap f u).Exact (Box.pushMap f v) := by
  intro x t
  rw [pushMap_mem_range hf]
  constructor
  · intro e y p
    exact (h y _).mp (by rw [← pushCoord_map,e,map_zero])
  · intro e
    exact pushCoord_zero hf.uc _ (fun y p ↦ by rw [pushCoord_map]; exact (h y _).mpr (e y p))

theorem SES.pushMap_thin (h : u.SES v) :
    (Box.pushMap f u).SES (Box.pushMap f v) where
  left := h.left.pushMap f
  right := h.right.pushMap f
  monic := h.monic.pushMap f
  exact := h.exact.pushMap_thin hf
  epic := h.epic.pushMap_thin hf

end RawMap

omit hf in
theorem push_empty (c : UC f) (h : x ∉ Set.range f)
    (t : (push f B).stalk x) : t = 0 :=
  pushCoord_zero c t fun y p ↦ (h ⟨y,p⟩).elim

omit hf in
theorem bij_pushUnit_at (c : UC f) (i : Function.Injective f)
    (A : Box X) (y) :
    Function.Bijective (pushUnit f A (f y)) := by
  have r (t) : pushCoord f (pull f A) y rfl (pushUnit f A (f y) t) = t :=
    pushCoord_unit f A y rfl t
  refine ⟨Function.LeftInverse.injective r, fun t ↦
    ⟨pushCoord f (pull f A) y rfl t, pushCoord_ext c (fun z p ↦ ?_)⟩⟩
  obtain rfl := i p
  exact r _

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
