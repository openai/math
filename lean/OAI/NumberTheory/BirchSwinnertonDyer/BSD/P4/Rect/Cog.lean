module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.LaminateAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gear.WheelPrice

/-!
# The wheels underneath

Identify scalar laminate gauges at plates and literal single steps with
the wheel gauges. Maneuvers of dials are wheel warps, so we can read off
the price bounds from the tensor arguments. Also record the peelings
of a single step at both scalar and primary gears.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open Log P2 SharedCat Gear

namespace Slab
variable {I J : Slab} {j k : ℕ}

theorem pack_le (h : I ≤ J) (le : k ≤ j) : J.pack k ≤ I.pack j := by
  change k • J.leg ≤ j • I.leg
  exact (nsmul_le_nsmul_left J.leg_nonneg le).trans (nsmul_le_nsmul_right (leg_anti h) j)

theorem len (I : Slab) :
    Real.exp I.hi - Real.exp I.bottom = max 0 (Real.exp I.hi - Real.exp I.lo) := by
  rcases le_total I.hi I.lo with h|h
  · rw [bottom, min_eq_right h, sub_self, max_eq_left]
    exact sub_nonpos.mpr (Real.exp_le_exp.mpr h)
  · rw [I.bottom_eq h, max_eq_right]
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr h)

theorem long {d : Pole} (pos : 0 < d.width)
    (h : d.width < Real.exp I.hi - Real.exp I.lo) :
    Rotor.Long d (I.pack 1) := by
  refine ⟨pos, _, _, 1, I.bottom_hi, rfl, ?_⟩
  rw [Nat.cast_one, one_mul, I.len]
  exact h.trans_le (le_max_right ..)

theorem short {d : Pole}
    (h : j * max 0 (Real.exp I.hi - Real.exp I.lo) < d.width) :
    Rotor.Short d (I.pack j) :=
  ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)) h,
    _, _, j, I.bottom_hi, rfl, by rwa [I.len]⟩

end Slab

namespace Backdrop

variable {C : Context} (D : Backdrop C)

theorem cool_formula (j p) : D.baseFloor j p = D.cool j p := by
  rw [baseFloor, load_base]
  exact Laminate.load.base_eq D j p

theorem hot_formula (Y p) : D.hot Y p = D.heated Y p := by
  rw [hot, load_hot]
  exact Laminate.load.hot_eq D Y p

abbrev cog (a : Seat) (j : ℕ) := D.meter j a.face a.slab

theorem cog_valid {a : Seat} (h : Here C a.face) (j) : (D.cog a j).Valid :=
  D.meter_valid j h _

theorem tab_formula (a j) : D.tab a j = (D.cog a j).gear := by
  cases a with
  | blank => symm; exact Wheel.gear_plain rfl
  | placed A => exact D.cool_formula j (.cell A)

theorem base_unis (x I j) :
    D.baseFloor j (unis x I) = D.tab (.placed (.single x I)) j := by
  rw [cool_formula, tab_formula]
  exact D.cool_single ..

theorem base_one (A : Plate) {x} (h : A.face = {x}) (j) :
    D.baseFloor j (unis x (A.slab x)) = D.baseFloor j (.cell A) := by
  rw [base_unis, tab_formula, cool_formula]
  refine Wheel.gear_eq (v := D.meter j A.face A.slab) rfl h.symm ?_
  intro y hy
  obtain rfl : y = x := Finset.mem_singleton.mp hy
  rfl

variable {x : ℝ}

theorem hot_unis (hx : x ∈ C.model.axes) (Y I) :
    Dress.Split (copper C Y x I (D.base x)) (D.rim x) (D.hot Y (unis x I)) := by
  rw [hot_formula, heated_single]
  exact D.solder_split Y hx I

theorem cool_unis (hx : x ∈ C.model.axes) (j I) :
    Dress.Split (Rotor.slot C x (D.base x) 1 (I.pack j)) (D.rim x)
      (D.baseFloor j (unis x I)) := by
  rw [cool_formula]
  refine (D.cool_single _ x I).symm ▸ ?_
  have v := D.meter_valid j (f := {x}) (by simpa [Here]) (fun _ => I)
  have k := v.split {x}
  rw [v.trim_slot (Finset.mem_singleton_self x), Wheel.gear_plain] at k
  · exact k
  · ext y; simp [meter]


section
variable {a b : Seat} {j k : ℕ}

theorem warp (h : a ≤ b) (le : k ≤ j) :
    (D.cog a j).Warp (D.cog b k) :=
  ⟨h.1, fun _ hx => Slab.pack_le (h.2 _ hx) le, le_rfl, fun _ _ => rfl⟩

theorem thin_pay (a j k) : (D.cog a j).Pay (D.cog a k) ∅ :=
  ⟨Set.empty_subset _, by simp, rfl, fun _ hx n => (n hx).elim⟩

theorem supply (P : Pool C) : P.active.Infinite :=
  Set.infinite_range_of_injective (Subtype.val_injective.comp P.axis.injective)

theorem paid_pay {A B : Plate} (h : D.PaidFresh j A B) {P : Pool C}
    (d : Free P (D.foot B.face)) :
    (D.cog (.placed A) j).Pay (D.cog (.placed B) j) P.active :=
  ⟨P.active_subset, d.symm, rfl, fun _ hx n =>
    ⟨Slab.short (h _ hx n), supply P⟩⟩

variable {D} {E : Backdrop C}

theorem rise_warp (r : D ≤ E) (s : D.SameOff E a.face) (j) :
    (D.cog a j).Warp (E.cog a j) :=
  ⟨le_rfl, fun _ _ => le_rfl, r, s.off⟩

theorem rise_pin (s : D.SameOff E a.face) (j) :
    (D.cog a j).Pin (E.cog a j) :=
  ⟨rfl, fun _ _ => rfl, s.pin⟩

end


theorem Frozen.cog {ι : Type} {u : ι → ℝ} {D : ι → Backdrop C} (h : Frozen u D)
    {a : ι → Seat} (ha : Seat.Frozen C u a) (j) :
    Wheel.Frozen u (fun i => (D i).cog (a i) j) where
  valid i := (D i).cog_valid (ha.here i) j
  card := (ha.card.add h.card).of_le' (fun i => by
    have n := Set.ncard_union_le ((a i).face : Set ℝ) (D i).live
    rw [Set.ncard_coe_finset] at n
    rw [abs_of_nonneg (by positivity), ← Nat.cast_add, Nat.cast_le]
    exact n)
  base := h.range
  cut := let ⟨_, f, r⟩ := ha.range; ⟨_, f.image (Slab.pack · j), fun i x hx => ⟨_, r i x hx, rfl⟩⟩


end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
