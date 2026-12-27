module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Fare.Fare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gear.Direct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Cog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Bluster
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl

/-!
# Price proofs

The scalar prices on seats and single steps are thus wheel prices:
restriction, paid activation sections, pin sections. Identify the
dressings (`Uses`); the maps are restrictions so this suffices.

At a step, the unary voice and direct prices extend to spectators by
peeling. Here we identify the cells and verify the peeling hypotheses:
the scalar and hot laminate gauges have been chosen for exactly these
peelings, while section peeling is part of the ribbon theory.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Fare

open _root_.CategoryTheory CategoryTheory Log P2 P3.Stars Gear Backdrop

variable {C : Context} {ι : Type} {u : ι → ℝ}
variable {D : ι → Backdrop C} {x : ι → ℝ}

/-- This family of dressings is given by these frozen wheels. -/
private structure Uses (u : ι → ℝ) (M : ι → Dress C) (w : ι → Wheel C) : Prop where
  eqn : M = (fun i => (w i).gear)
  frozen : Wheel.Frozen u w

section
variable {M N : ι → Dress C} {w v : ι → Wheel C}

private theorem Uses.like (m : Uses u M w) (e : ∀ i, N i = M i) : Uses u N w :=
  ⟨(funext e).trans m.eqn, m.frozen⟩

private theorem Uses.rate (m : Uses u M w) : Rate C u (fun i => (M i).raw) := by
  rw [m.eqn]
  have p := Wheel.good m.frozen m.frozen (fun _ => .refl _)
  simp_rw [(m.frozen.valid _).gear.res_id] at p
  exact p

private theorem Uses.price (m : Uses u M w) (n : Uses u N v)
    (h : ∀ i, (w i).Warp (v i)) :
    Price u (fun i => res (M i) (N i)) := by
  rw [m.eqn, n.eqn]
  exact (aCold C).map_good (Wheel.good m.frozen n.frozen h)

private theorem Uses.lift (m : Uses u M w) (n : Uses u N v)
    (h : ∀ i, (w i).Warp (v i))
    {T : ι → Set ℝ} (p : ∀ i, (w i).Pay (v i) (T i)) :
    Lift u (fun i => (v i).foot ∪ T i) (fun i => res (M i) (N i)) := by
  rw [m.eqn, n.eqn]
  obtain ⟨g, a, b⟩ := Wheel.paid m.frozen n.frozen h p
  exact ⟨fun i => (payQ C).map (g i), (aCold C).map_good b,
    fun i => ((payQ C).map_comp ..).symm.trans
      ((congrArg _ (a i).2).trans ((payQ C).map_id _)),
    fun i _ _ => (C.mem_inBlockQ _).mpr ((a i).1 ..)⟩

private theorem Uses.thin (m : Uses u M w) (n : Uses u N v)
    (h : ∀ i, (w i).Warp (v i))
    (p : ∀ i, (w i).Pay (v i) ∅) :
    Price u (fun i => res (M i) (N i)) ∧
      Lift u (fun i => (v i).foot) (fun i => res (M i) (N i)) :=
  ⟨m.price n h, by simpa only [Set.union_empty] using m.lift n h p⟩

private theorem Uses.pin (m : Uses u M w) (n : Uses u N v)
    (h : ∀ i, (w i).Warp (v i)) (p : ∀ i, (w i).Pin (v i)) :
    Price u (fun i => res (M i) (N i)) ∧
      Lift u (fun i => (v i).foot) (fun i => res (M i) (N i)) := by
  refine ⟨m.price n h, ?_⟩
  rw [m.eqn, n.eqn]
  obtain ⟨g, a, b⟩ := Wheel.pinned m.frozen n.frozen h p (cold C) (cold_good_of_zero C _)
  exact ⟨g, b, fun i => (a i).2, fun i => (a i).1⟩

end

private theorem tablet (d : Frozen u D) {a} (h : Seat.Frozen C u a) (j) :
    Uses u (fun i => (D i).tab (a i) j) (fun i => (D i).cog (a i) j) :=
  ⟨funext fun _ => tab_formula .., d.cog h j⟩

private theorem flipped (d : Frozen u D) {A} (h : Plate.Frozen C u A)
    (e : ∀ i, (A i).face = {x i}) (j) :
    Uses u (fun i => (D i).baseFloor j (single (x i) ((A i).slab (x i))))
      (fun i => (D i).cog (.placed (A i)) j) :=
  (tablet d h.seat j).like (fun i => (D i).base_one _ (e i) j)

private theorem one (d : Frozen u D) (hx : ∀ i, x i ∈ C.model.axes)
    {I : ι → Slab} (h : (Set.range I).Finite) (j) :
    Uses u (fun i => (D i).baseFloor j (single (x i) (I i)))
      (fun i => (D i).cog (.placed (.single (x i) (I i))) j) :=
  flipped d (.single _ hx h) (fun _ => rfl) j

private theorem song (D : Backdrop C) (Y : Primary) {p : Packet} (hp : Here C p.face) :
    Song Y p.slab.hi p.root (D.baseFloor Y.height p) (D.hot Y p) := by
  refine ⟨D.foot_block p hp, ?_⟩
  intro W i k
  obtain ⟨_, _, h⟩ := k.anchor Y.height
  exact ⟨⟨_, _, _, h.root, h.ward_top, h.baseFloor _ h.base_stamp, h.hot _ h.base_stamp Y⟩⟩

private abbrev songbook (D : ι → Backdrop C) (x : ι → ℝ) (Y : Primary) (c : ℝ) (i) :=
  (D i).deed Y (Aster.single (x i)) c

private abbrev vignette (D : ι → Backdrop C) (x : ι → ℝ) (Y : Primary) (c : ℝ) (i) :=
  (songbook D x Y c i).crop C {x i}

section
variable (d : Frozen u D) (hx : ∀ i, x i ∈ C.model.axes) (Y : Primary)
include d hx

private theorem ctrl (c) : Ribbon.Ctrl C u (songbook D x Y c) :=
  (d.chill_single hx).ctrl.prim Y (.const ..)

private theorem bearing (c i) :
    Rotor.Bearing C (x i) ((D i).base (x i)) (Rotor.solo Y c) (vignette D x Y c i) where
  valid := ((ctrl d hx Y c).valid i).crop _
  root := rfl
  base := Ribbon.base_crop_mem _ _ rfl
  scale := d.scale i _
  coeff := rfl
  axes := by
    rw [vignette, Ribbon.axes_crop]
    · exact Set.inter_subset_right
    · exact (Finset.coe_singleton _).subset

private theorem more (c i) :
    Ribbon.More C (vignette D x Y c i) ((D i).box.trim {x i}ᶜ) (songbook D x Y c i) where
  src := (bearing d hx Y c i).valid
  plain := (D i).isPlain.trim _
  disjoint := ((D i).rim_disjoint _).mono_left (bearing d hx Y c i).axes
  star := rfl
  coeff := rfl
  scale := rfl
  base z := by
    by_cases e : z = x i
    · simp [vignette, e]
    · simp [vignette, e]

include Y in
private theorem rim_price : Rate C u (fun i => ((D i).rim (x i)).raw) :=
  (ctrl d hx Y 0).good_specs (more d hx Y 0)

private theorem hot_price (I) :
    Rate C u (fun i => ((D i).hot Y (single (x i) I)).raw) :=
  Knot.Label.good (fun i => ((D i).hot_unis (hx i) Y I).label)
    (Rotor.good_slot u hx _ _ (d.base x)) (rim_price d hx Y)

private theorem hdr_price (I) {P : ι → Pool C} (h : ∀ i, Free (P i) ((D i).foot {x i})) :
    Knot.Tame (cold C) (.basic u) (fun i => (P i).hdr ((D i).anthem Y (single (x i) I))) := by
  have vis : Rotor.Visible I.hi (I.pack Y.height) := ⟨_, I.bottom_hi, Y.height, le_rfl⟩
  have ok (i) : Here C (single (x i) I).face := show Here C {x i} by simpa [Here] using hx i
  exact Rotor.tame_hdr Y u (d.base x) vis P
    (fun i => (D i).cool_unis (hx i) _ I)
    (fun i => (D i).hot_unis (hx i) Y I)
    (fun _ => rfl) (fun i => ((D i).rim_union _).subset) (rim_price d hx Y)
    (fun i => song (D i) Y (ok i)) (fun i => (D i).hdr_anthem Y (ok i) (h i))


end

open Filter

public theorem menu (d : Frozen u D) : Menu u D where
  tab h j := (tablet d h j).rate
  dial a b h j k le := (tablet d a j).price (tablet d b k) (fun i => (D i).warp (h i) le)
  act a b h j p P f :=
    (tablet d a.seat j).lift (tablet d b.seat j) (T := fun i => (P i).active)
      (fun i => (D i).warp (h i) le_rfl) (fun i => (D i).paid_pay (p i) (f i))
  rise {A} {_} a e r s j := by
    have ans := (tablet d a.seat j).pin (tablet e a.seat j)
      (fun i => rise_warp (a := .placed (A i)) (r i) (s i) _)
      (fun i => rise_pin (a := .placed (A i)) (s i) _)
    exact ⟨ans.1, ans.2⟩
  flip a e j :=
    ⟨(tablet d a.seat j).price (flipped d a e j) (fun _ => .refl _),
      (flipped d a e j).price (tablet d a.seat j) (fun _ => .refl _)⟩
  step hx h j := (one d hx h j).rate
  lower {x} {I} hx h j k le := by
    have ans := (one d hx h j).thin (one d hx h k)
      (fun i => (D i).warp (le_refl (Seat.placed (.single (x i) (I i)))) le)
      (fun i => (D i).thin_pay (.placed (.single (x i) (I i))) j k)
    exact ⟨ans.1, ans.2⟩
  hot := hot_price d
  hdr := hdr_price d
  direct {x} hx Y I := by
    let v : Place ℚ := .infinite ()
    have make (c : ℝ) := Rotor.direct (bearing d hx Y c) (d.base x) (more d hx Y c)
      (ctrl d hx Y c) v (I.pack Y.height)
    obtain ⟨t, ht, lo, hi⟩ :=
      ((eventually_ge_atTop 0).and ((make I.lo).and (make I.hi))).exists
    refine ⟨Finsupp.single v t, Finsupp.single_nonneg.mpr ht, lo.1, hi.1, ?_⟩
    obtain ⟨q, paid⟩ := hi.2 _ _
      (fun i => (D i).hot_unis (hx i) Y I)
      (fun i => (D i).cuff_peel Y (hx i) I _)
    exact ⟨fun i => (q i).f, fun i => (q i).g, paid.goodF, paid.goodG,
      fun i => (q i).triangle, fun i => (q i).sec⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Fare
