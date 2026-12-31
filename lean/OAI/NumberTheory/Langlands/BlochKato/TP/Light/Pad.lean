module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Wheel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Clear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Submodule

/-!
# Light: film on padded rectangles

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


open Pad Fusion

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {B : Chart (Pole K)} {v : Aspect B} {W : Cost (Pole K) → Submodule E.R A}

/-- Film on a pair of arithmetic axes with an aspect. -/
def pad (R : Rates K) (v : Aspect B) (W : Cost (Pole K) → Submodule E.R A)
    (x y : ℕ) : Film K E A (Cost (Pole K)) where
  x := (poi x).toAddMonoidHom
  y := (poi y).toAddMonoidHom
  w := W
  z := R.catalog.seam W x y
  u := v.side x
  v := v.side y
  f := v.rest {.inl x, .inl y}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
/-- As in `Catalog.Submodule`, change lattice in the seated sharpness condition. -/
theorem clear_mounted {c : Catalog (Profile K) (Pole K)}
    (h : c.Clear (fun d => (W d).toAddSubgroup) E.dime v) :
    c.Clear W E.coin v := by
  intro i hi d hd
  have k := h i hi d hd
  constructor
  · intro _ _ _ g le
    apply Submodule.toAddSubgroup_injective
    rw [Catalog.inf_toAddSubgroup,Catalog.z_toAddSubgroup,Catalog.z_toAddSubgroup]
    exact k.pull g le
  · intro _ _ _ _ _ _ g r x y
    rw [Point.coin,Catalog.z_toAddSubgroup]
    exact k.lower g r x y
  · intro _ _ _ _ _ _ g r
    rw [Point.coin,Catalog.z_toAddSubgroup]
    exact k.upper g r
  · intro _ _ _ _ _ _ g r x y
    rw [Point.coin,Catalog.z_toAddSubgroup]
    exact k.high g r x y
  · intro _ _ _ _ _ g a b c x y
    rw [← Submodule.toAddSubgroup_le,Submodule.sup_toAddSubgroup,
      Catalog.z_toAddSubgroup,Catalog.z_toAddSubgroup,Catalog.z_toAddSubgroup]
    exact k.guard g a b c x y

private lemma pad_seat (R : Rates K) (v : Aspect B) (W : Cost (Pole K) → Submodule E.R A)
    (i : Bool ↪ ℕ) :
    (pad R v W (i false) (i true)).cut = seat i := by
  funext a
  conv_rhs =>
    rw [show a = Pi.single false (a false) + Pi.single true (a true) from by
      funext u; cases u <;> simp, map_add, seat_single, seat_single]
  rfl

private lemma row_bool (i : Bool ↪ ℕ) : row i = {.inl (i false), .inl (i true)} := by
  ext
  simp [mem_row,eq_comm]

private theorem pad_pair (hw : B.width = Pole.width)
    (h : v.Solid (E.gauge A) (fun d => (W d).toAddSubgroup))
    (c : R.catalog.pulse.Clear W E.coin v)
    (i : Bool ↪ ℕ) (hx : v.active (.inl (i false))) (hy : v.active (.inl (i true))) :
    (pad R v W (i false) (i true)).Lit R := by
  apply Film.Wheel.lit
  have ok (d) : E.Tidy (W d).toAddSubgroup := h.ok d
  let p := pad R v W (i false) (i true)
  have ff : p.f = v.rest (row i) := by rw [row_bool]; rfl
  have cc : p.cut = seat i := pad_seat R v W i
  change p.Wheel R
  refine {
    clear := Studio.RR.clear_of_stone (ok 0).stone
    u_cut := fun d a => ?_
    v_cut := fun d a => ?_
    f_cut := fun d a => ?_
    f_nonneg := fun d => h.nonneg _ d
    meet := fun ab d => ?_
    small := fun d => ?_
    length := fun d => ?_
    read := fun F d _ => R.catalog.le_seam W
    sharp := fun e x y => ?_
  }
  · rw [cc]
    change v.wide (.inl (i false)) _ = _
    rw [h.toValid.wide_sub, gw_seat, hw]
    rfl
  · rw [cc]
    change v.wide (.inl (i true)) _ = _
    rw [h.toValid.wide_sub, gw_seat, hw]
    rfl
  · rw [cc,ff,h.toValid.sub (on_seat ..)]
  · rw [cc]
    apply Submodule.toAddSubgroup_injective
    change (W _).toAddSubgroup ⊓ (W _).toAddSubgroup = _
    rw [← h.meet,meet_disjoint]
    · rfl
    · rw [← seat_inf,ab,map_zero]
  · refine ⟨(ok d).stone.submodule (ok d).compact, ?_⟩
    rw [← E.size_submodule]
    exact (ok d).finite
  · rw [← E.size_submodule]
    change (E.gauge A).d (W d).toAddSubgroup = _
    rw [h.length, h.toValid.vol_pair hx hy (i.injective.ne (by decide)),
      mul_assoc, mul_comm (v.rest _ d)]
    rfl
  · rw [cc,ff]
    have has : v.Has (row i) := by intro _ hm; rw [row_bool] at hm; simp at hm; rcases hm with rfl|rfl <;> assumption
    have zero : v.Zeroed (row i) e := by
      intro _ hm
      rw [row_bool] at hm
      simp at hm
      rcases hm with rfl|rfl
      · exact x
      · exact y
    have z := funext fun F => funext fun a => R.catalog.pulse.z_seat W i F e a
    have ln : (E.coin : Submodule E.R A → ℝ) = fun N => (E.length N).toReal := by
      funext N
      rw [← E.size_submodule]
      rfl
    have s := c i has e zero
    unfold Catalog.Seated at s
    dsimp only at s
    rw [z,ln] at s
    exact s

theorem lit_pad (hw : B.width = Pole.width)
    (h : v.Solid (E.gauge A) (fun d => (W d).toAddSubgroup))
    (c : R.catalog.pulse.Clear W E.coin v)
    {x y} (ne : x ≠ y) (hx : v.active (.inl x)) (hy : v.active (.inl y)) :
    (pad R v W x y).Lit R :=
  pad_pair hw h c ⟨fun i => if i then y else x, by
    intro i j
    cases i <;> cases j <;> simp [ne,ne.symm]⟩ hx hy

/-- Restrict to pulse guards if needed. -/
theorem clear_pulse {L : Type} [CompleteLattice L] {W : Cost (Pole K) → L} {len}
    (c : R.catalog.Clear W len v) : R.catalog.pulse.Clear W len v :=
  fun i hi d hd => sharp_pulse (c i hi d hd)

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
