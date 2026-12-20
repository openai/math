module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.CalibrationSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Extension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.ConditionMap
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Units

/-!
# Lifting local conditions through an extension

A calibrated valuation, by taking its kernel over the local condition,
gives us a short exact sequence of Selmer complexes.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

/-- One-place data: exact sequence on points plus valuation on lifts. -/
structure Band {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (i : X →+ Y) (p : Y →+ Z) (v : X →+ ℤ) (D : AddSubgroup Z) where
  inj : Function.Injective i
  exact : Function.Exact i p
  surj : Function.Surjective p
  onto : Function.Surjective v
  t : Y → ℤ
  add (a b : Y) : p a ∈ D → p b ∈ D → t (a + b) = t a + t b
  toric (x : X) : t (i x) = v x

namespace Band
variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {i : X →+ Y} {p : Y →+ Z} {v : X →+ ℤ} {D : AddSubgroup Z} (b : Band i p v D)

lemma zero : b.t 0 = 0 := by rw [← map_zero i, b.toric, map_zero]

def strip : AddSubgroup Y where
  carrier := {y | p y ∈ D ∧ b.t y = 0}
  zero_mem' := ⟨by rw [map_zero]; exact D.zero_mem, b.zero⟩
  add_mem' hx hy :=
    ⟨by rw [map_add]; exact D.add_mem hx.1 hy.1,
     by rw [b.add _ _ hx.1 hy.1, hx.2, hy.2, add_zero]⟩
  neg_mem' {x} hx := by
    have h : p (-x) ∈ D := by rw [map_neg]; exact D.neg_mem hx.1
    have e := b.add (-x) x h hx.1
    rw [neg_add_cancel,b.zero,hx.2,add_zero] at e
    exact ⟨h,e.symm⟩

include b in
lemma pi_zero (x : X) : p (i x) = 0 := (b.exact _).mpr ⟨_,rfl⟩

lemma mem_iff (x : X) : i x ∈ b.strip ↔ x ∈ v.ker := by
  change p (i x) ∈ D ∧ b.t (i x) = 0 ↔ v x = 0
  rw [b.pi_zero, and_iff_right D.zero_mem, b.toric]

lemma lower (y : Y) (hy : p y ∈ D) :
    ∃ x, y - i x ∈ b.strip ∧ v x = b.t y := by
  obtain ⟨x,hx⟩ := b.onto (b.t y)
  have h : p (y - i x) ∈ D := by rw [map_sub,b.pi_zero,sub_zero]; exact hy
  have e := b.add (y - i x) (i x) h (by rw [b.pi_zero]; exact D.zero_mem)
  rw [sub_add_cancel,b.toric,hx] at e
  exact ⟨x, ⟨h, add_right_cancel (e.symm.trans (zero_add _).symm)⟩, hx⟩

lemma ses :
    let f (x : v.ker) : b.strip := ⟨i x, (b.mem_iff _).mpr x.property⟩
    let g (y : b.strip) : D := ⟨p y, y.property.1⟩
    Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  intro f g
  refine ⟨fun _ _ h => Subtype.ext (b.inj (congrArg (fun y : b.strip => y.val) h)), ?_, ?_⟩
  · rintro ⟨y,hy⟩
    rw [Subtype.ext_iff]
    change p y = 0 ↔ _
    rw [b.exact]
    exact ⟨by rintro ⟨x,rfl⟩; exact ⟨⟨x,(b.mem_iff _).mp hy⟩,rfl⟩,
      fun ⟨x,h⟩ => ⟨x.val,congrArg Subtype.val h⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := b.surj z
    obtain ⟨x,h,_⟩ := b.lower y hz
    exact ⟨⟨_,h⟩,Subtype.ext (by change p (_-_) = _; rw [map_sub,b.pi_zero,sub_zero])⟩

end Band
end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Calibration
open Sel La

variable {p : ℕ} [Fact p.Prime] {f : Family (Line.win p)}
  {h : f.Aη.ratPt →+ f.Dη.ratPt →+ ℚ}
  {C : Condition f.A} {B : Biext f.A f.D} {y : f.D.ratPt}
  {E : Depot.Skein B.flip y}
  (b : Calibration f h C E)

def geo (v : Bool) : Band (E.i.pt _) (E.p.pt _) (ordG p v) (C.geo v) :=
  ⟨E.seq.inj _, E.seq.exact _, E.seq.surj _, surjective_ordG p v,
    b.val v, b.add v, b.toric v⟩

def ar (v : Bool) : Band (E.i.pt _) (E.p.pt _) (ord p v) (C.ar v) where
  inj := E.seq.inj _
  exact := E.seq.exact _
  surj := E.seq.surj _
  onto := surjective_ord p v
  t x := b.val v (E.G.map _ (tip_map_cL p v) x)
  add x z hx hz := by
    rw [map_add, b.add]
    · rw [E.p.naturality]
      exact C.base_mem v hx
    · rw [E.p.naturality]
      exact C.base_mem v hz
  toric x := by
    rw [← E.i.naturality]
    exact ((b.geo v).toric _).trans (ordG_base p v _)

abbrev condition : Condition E.G where
  ar v := (b.ar v).strip
  geo v := (b.geo v).strip
  base_mem v _ hx := ⟨by rw [E.p.naturality]; exact C.base_mem v hx.1, hx.2⟩
  frob_mem v x hx := ⟨by rw [E.p.naturality]; exact C.frob_mem v hx.1,
    (b.frob v x hx.1).trans hx.2⟩

lemma exact : Condition.Exact (units p) b.condition C E.i E.p where
  ar := E.seq.pocket
  geo := E.seq.pocketG
  pf := ⟨fun v _ hx => ((b.ar v).mem_iff _).mpr hx,
    fun v _ hx => ((b.geo v).mem_iff _).mpr hx⟩
  pg := ⟨fun _ _ hx => hx.1, fun _ _ hx => hx.1⟩
  ar_exact v := (b.ar v).ses
  geo_exact v := (b.geo v).ses

lemma local_lifts (x : E.G.ratPt) (hx : C.loc (E.p.pt _ x) = 0) :
    ∃ u : ∀ v, (GM p).pt (tip p v),
      (∀ v, E.G.ratMap (tip p v) x - E.i.pt _ (u v) ∈ b.condition.ar v) ∧
        h (f.ratA (E.p.pt _ x)) (f.ratD y) = ((∑ v, ord p v (u v) : ℤ) : ℚ) := by
  have m := (C.loc_eq_zero_iff _).mp hx
  choose u hu hv using fun v => (b.ar v).lower (E.G.ratMap _ x)
    (by rw [AGp.pt_ratMap]; exact m v)
  refine ⟨u,hu,?_⟩
  rw [← b.height x hx]
  simp_rw [hv, ar, AGp.map_ratMap]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Calibration
