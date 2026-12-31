module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LatPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalRaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-!
Bounded lattice pairs. Closed under all LMS operations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

open Filter
open scoped Ac Topology
noncomputable section

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place}


variable {A C : ∀ i, (R i).Bundle} {B D : S.Bundle}

def InBounds (x : ∀ i, (v i).Lat (A i)) (a b : ℝ) : Prop :=
  ∀ i, (v i).scalarLat (A i) a ≤ x i ∧ x i ≤ (v i).scalarLat (A i) b

/-- Paired lattices with uniform scalar bounds on the left. -/
structure BoundPair (br : PlaceBridge p v w) (q : Bridge p A B)
    (x : ∀ i, (v i).Lat (A i)) (y : w.Lat B) : Prop where
  latPair : br.LatPair q x y
  bounds : ∃ a b, InBounds x a b

variable {br : PlaceBridge p v w} {q : Bridge p A B} {r : Bridge p C D}
  {x x' : ∀ i, (v i).Lat (A i)} {y y' : w.Lat B}
  {z : ∀ i, (v i).Lat (C i)} {t : w.Lat D}

theorem InBounds.weaken {a b c d} (h : InBounds x a b) (ha : c ≤ a) (hb : b ≤ d) :
    InBounds x c d :=
  fun i => ⟨(shift_mono le_rfl ha).trans (h i).1, (h i).2.trans (shift_mono le_rfl hb)⟩

namespace BoundPair

theorem both (h : br.BoundPair q x y) (k : br.BoundPair r z t) :
    ∃ a b, InBounds x a b ∧ InBounds z a b := by
  obtain ⟨a,b,h⟩ := h.bounds
  obtain ⟨c,d,k⟩ := k.bounds
  exact ⟨_, _, h.weaken (min_le_left ..) (le_max_left ..), k.weaken (min_le_right ..) (le_max_right ..)⟩

theorem zero : br.BoundPair q (fun _ => 0) 0 :=
  ⟨br.zero q, 0, 0, fun _ => by simp [Place.Lat.scalarLat_eq]⟩

theorem shift (h : br.BoundPair q x y) (u) :
    br.BoundPair q (fun i => shift (x i) u) (shift y u) := by
  obtain ⟨a,b,hb⟩ := h.bounds
  refine ⟨h.latPair.move u, a+u, b+u, fun i => ?_⟩
  rw [Place.Lat.scalarLat_eq, Place.Lat.scalarLat_eq, ← shift_shift, ← shift_shift]
  exact ⟨shift_mono (hb i).1 le_rfl, shift_mono (hb i).2 le_rfl⟩

theorem tensor (h : br.BoundPair q x y) (k : br.BoundPair r z t) :
    br.BoundPair (q.tensor r) (fun i => (x i).tensor (z i)) (y.tensor t) := by
  obtain ⟨a,b,hb,kb⟩ := h.both k
  refine ⟨h.latPair.tensor k.latPair, a+a, b+b, fun i => ?_⟩
  rw [← Place.Lat.scalar_tensor, ← Place.Lat.scalar_tensor]
  exact ⟨Place.Lat.tensor_mono (hb i).1 (kb i).1, Place.Lat.tensor_mono (hb i).2 (kb i).2⟩

private theorem symm_pair {X : ∀ i, Form (A i).gen} {Y : Form B.gen}
    {d : Bridge p (fun i => (X i).rep) Y.rep}
    (h : q.GenMor d (fun _ => aid _) (aid _)) :
    d.GenMor q (fun _ => aid _) (aid _) :=
  h.inverse (.of_forall fun _ => ⟨Mor.aid_seq _,Mor.aid_seq _⟩)
    (Mor.aid_seq _) (Mor.aid_seq _)

private theorem bip_bounded {R : Arith} {v : R.Place} {A B : R.Bundle} (s) :
    v.scalarLat (A.bip B) s = (v.scalarLat A s).bip (v.scalarLat B s) := by
  simp [Place.Lat.scalarLat_eq, Place.Lat.bip_shift]

theorem bip (h : br.BoundPair q x y) (k : br.BoundPair r z t) :
    br.BoundPair (q.bip r) (fun i => (x i).bip (z i)) (y.bip t) := by
  obtain ⟨a,b,hb,kb⟩ := h.both k
  refine ⟨?_, a,b, fun i => ?_⟩
  · -- As for Bridge.FormPair.tensor.
    obtain ⟨d,hd⟩ := h.latPair
    obtain ⟨e,he⟩ := k.latPair
    have j := (symm_pair hd).bip_map (symm_pair he)
    simp only [_root_.OAI.NumberTheory.Langlands.bip.map_aid] at j
    have l := Bridge.GenMor.form_pair (b := d.bip e) (c := q.bip r)
      (f := fun _ => .refl _) (g := .refl _) j
    simp only [Form.reframe_refl, ← Bundle.bip_form, Form.form_rep] at l
    exact l
  · rw [bip_bounded, bip_bounded]
    exact ⟨Form.bip_mono (hb i).1 (kb i).1, Form.bip_mono (hb i).2 (kb i).2⟩

private theorem actBound {R : Arith} {v : R.Place} {A C : R.Bundle}
    (e : IsoA A.inB C.inB) (a) :
    v.scalarLat C a = Place.Lat.act e (v.scalarLat A a) := by
  simp [Place.Lat.scalarLat_eq, Place.Lat.act_shift]

theorem act (h : br.BoundPair q x y)
    (e : ∀ i, IsoA (A i).inB (C i).inB) (d : IsoA B.inB D.inB)
    (hd : q.mor r (fun i => (e i).hom) = d.hom) :
    br.BoundPair r (fun i => Place.Lat.act (e i) (x i)) (Place.Lat.act d y) := by
  obtain ⟨a,b,hb⟩ := h.bounds
  refine ⟨?_, a,b, fun i => ?_⟩
  · have l := q.GenMor_mor r (fun i => (e i).hom)
    rw [hd] at l
    exact h.latPair.formPair.reframe (f := fun i => (R i).gen.iso (e i)) (g := S.gen.iso d) l
  · rw [actBound (e i) a, actBound (e i) b]
    exact ⟨Place.Lat.act_mono _ (hb i).1, Place.Lat.act_mono _ (hb i).2⟩

variable [GoodModelAPI]

/-- Standard way to generate all bounded pairs. -/
theorem grow (a b) (X : ∀ i, Sb ((v i).reduce a b (A i).obj)) :
    br.BoundPair q (fun i => (v i).grow a b (A i) (X i))
      (w.grow a b B (br.win q a b X)) :=
  ⟨br.grow q a b X, min a b, b, fun i => ⟨(v i).grow_lower _ _ _ _, (v i).grow_upper _ _ _ _⟩⟩

theorem grow_form (h : br.BoundPair q x y) {a b} (h' : InBounds x a b) :
    ∃ X, x = (fun i => (v i).grow a b (A i) (X i)) ∧
      y = w.grow a b B (br.win q a b X) := by
  replace h' := h'.weaken (min_le_left a b) le_rfl
  let e := fun i => (v i).growEquiv a b (A i)
  let X := fun i => (e i).symm ⟨x i, h' i⟩
  have eq : x = (fun i => (v i).grow a b (A i) (X i)) := funext fun i =>
    (congrArg Subtype.val ((e i).apply_symm_apply ⟨x i, h' i⟩)).symm
  refine ⟨X, eq, h.latPair.unique ?_⟩
  conv => arg 3; rw [eq]
  exact br.grow q a b X

theorem exists_grow (h : br.BoundPair q x y) :
    ∃ a b X, x = (fun i => (v i).grow a b (A i) (X i)) ∧
      y = w.grow a b B (br.win q a b X) := by
  obtain ⟨a,b,h'⟩ := h.bounds
  exact ⟨a,b,h.grow_form h'⟩

theorem sup (h : br.BoundPair q x y) (k : br.BoundPair q x' y') :
    br.BoundPair q (fun i => x i ⊔ x' i) (y ⊔ y') := by
  obtain ⟨a,b,hb,kb⟩ := h.both k
  obtain ⟨X,rfl,rfl⟩ := h.grow_form hb
  obtain ⟨Y,rfl,rfl⟩ := k.grow_form kb
  simpa only [Place.grow_sup, win_sup] using
    grow (br := br) (q := q) a b (fun i => X i ⊔ Y i)

theorem inf (h : br.BoundPair q x y) (k : br.BoundPair q x' y') :
    br.BoundPair q (fun i => x i ⊓ x' i) (y ⊓ y') := by
  obtain ⟨a,b,hb,kb⟩ := h.both k
  obtain ⟨X,rfl,rfl⟩ := h.grow_form hb
  obtain ⟨Y,rfl,rfl⟩ := k.grow_form kb
  simpa only [Place.grow_inf, win_inf] using
    grow (br := br) (q := q) a b (fun i => X i ⊓ Y i)

end BoundPair
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
