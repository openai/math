module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

/-!
# Powers of a fabric

Direct sums for coefficient spaces. Finite index: slots commute with powers;
transfer regularity, CRT and bounds coordinatewise.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric

open DC Function

variable {R D : Type} [Ring R] [PartialOrder D] (F : Fabric R D)
  (ι : Type)

/-- Product with pointwise filtration. -/
abbrev pow : Fabric R D where
  A := .pi (fun _ : ι => F.A)
  w d := {
    space := {
      carrier := { x | ∀ i, x i ∈ (F.w d).space }
      add_mem' := fun hx hy i => (F.w d).space.add_mem (hx i) (hy i)
      zero_mem' := fun _ => (F.w d).space.zero_mem
      smul_mem' := fun _ _ hx i => (F.w d).space.smul_mem _ (hx i)
    }
    d_mem := fun hx i => (F.w d).d_mem (hx i)
    p_mem := fun _ _ hx i => (F.w d).p_mem _ (hx i)
  }
  mono := fun _ _ h _ hx i => F.mono h (hx i)

theorem pow_mem_w (d : D) (x : (F.pow ι).A) :
    x ∈ ((F.pow ι).w d).space ↔ ∀ i, x i ∈ (F.w d).space :=
  Iff.rfl

theorem Pos.pow {F : Fabric R D} (h : F.Pos) : (F.pow ι).Pos :=
  fun n hn x => funext fun i => h n hn (x i)

def powProj (i : ι) : (F.pow ι).A ⟶d F.A :=
  DC.eval (fun _ => F.A) i

theorem powProj_f (i : ι) (x : (F.pow ι).A) : (F.powProj ι i).f x = x i := rfl

open Classical in
def powIncl (i : ι) : F.A ⟶d (F.pow ι).A :=
  DC.piLift fun j => if j = i then F.A.id else 0

theorem powIncl_f (i j : ι) [Decidable (j = i)] (x : F.A) :
    (F.powIncl ι i).f x j = if j = i then x else 0 := by
  unfold powIncl
  rw [DC.piLift_f]
  split_ifs <;> rfl

theorem pow_ext {x y : (F.pow ι).A} (h : ∀ i, x i = y i) : x = y := funext h

theorem powIncl_sum [Fintype ι] (x : (F.pow ι).A) :
    ∑ i : ι, (F.powIncl ι i).f (x i) = x := by
  classical
  apply F.pow_ext
  intro i
  change (F.powProj ι i).f (∑ j : ι, (F.powIncl ι j).f (x j)) = _
  rw [map_sum]
  simp [powProj_f, powIncl_f]

variable [AddCommGroup D]

theorem powProj_carries (i : ι) :
    (F.pow ι).Carries F (F.powProj ι i) 0 := by
  intro d
  rw [add_zero]
  exact fun _ hx => hx i

theorem powIncl_carries (i : ι) :
    F.Carries (F.pow ι) (F.powIncl ι i) 0 := by
  classical
  intro d
  rw [add_zero]
  intro x hx j
  rw [powIncl_f]
  split
  · exact hx
  · exact zero_mem _

variable [IsOrderedAddMonoid D]

def powEval (K d) (i : ι) : (F.pow ι).slot K d ⟶d F.slot K d :=
  (F.powProj_carries ι i).map K (add_zero d).le

theorem powEval_rf (K d) (i : ι) (x : ((F.pow ι).w d).space) :
    (F.powEval ι K d i).f (((F.pow ι).rf K d).f x) =
      (F.rf K d).f ⟨x.val i, x.2 i⟩ := rfl

def powSlot (K d) : (F.pow ι).slot K d ⟶d DC.pi (fun _ : ι => F.slot K d) :=
  DC.piLift (F.powEval ι K d)

theorem powSlot_f (K d) (x : (F.pow ι).slot K d) (i : ι) :
    (F.powSlot ι K d).f x i = (F.powEval ι K d i).f x := rfl

variable [Finite ι]

theorem pow_mem_den (K d) (x : (F.pow ι).A) :
    x ∈ ((F.pow ι).den K d).space ↔ ∀ i, x i ∈ (F.den K d).space := by
  let := Fintype.ofFinite ι
  constructor
  · exact fun hx i => (F.powProj_carries ι i).den K (add_zero d).le hx
  · intro h
    rw [← powIncl_sum _ _ x]
    exact Submodule.sum_mem _ fun i _ => (F.powIncl_carries ι i).den K (add_zero d).le (h i)

theorem powSlot_bij (K d) : Bijective (F.powSlot ι K d).f := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := (F.pow ι).rf_surj K d x
    rw [rf_zero, pow_mem_den]
    intro hx i
    exact (F.rf_zero K d ⟨x.val i, x.2 i⟩).mp (congrFun hx i)
  · intro y
    choose x hx using fun i => F.rf_surj K d (y i)
    exact ⟨((F.pow ι).rf K d).f ⟨fun i => x i, fun i => (x i).prop⟩, funext hx⟩

theorem powEval_ext {K d} {x y : (F.pow ι).slot K d}
    (h : ∀ i, (F.powEval ι K d i).f x = (F.powEval ι K d i).f y) : x = y :=
  (F.powSlot_bij ι K d).1 (funext h)

theorem powEval_surj (K d) (y : ι → F.slot K d) :
    ∃ x, ∀ i, (F.powEval ι K d i).f x = y i := by
  obtain ⟨x,h⟩ := (F.powSlot_bij ι K d).2 y
  exact ⟨x,congrFun h⟩

variable {F} {K L : Set D} {c d e : D}

theorem To.pow (h : F.To K d L e) : (F.pow ι).To K d L e :=
  ⟨fun _ hx i => h.w (hx i),
    fun x hx => (F.pow_mem_den ι L e x).mpr fun i =>
      h.den ((F.pow_mem_den ι K d x).mp hx i)⟩

theorem To.powEval (h : F.To K d L e) (x : (F.pow ι).slot K d) (i : ι) :
    (F.powEval ι L e i).f ((h.pow ι).map.f x) = h.map.f ((F.powEval ι K d i).f x) := by
  obtain ⟨x,rfl⟩ := (F.pow ι).rf_surj K d x
  rfl

theorem powEval_up (h : d ≤ e) (x : (F.pow ι).slot K d) (i : ι) :
    (F.powEval ι K e i).f (((F.pow ι).up K h).f x) =
      (F.up K h).f ((F.powEval ι K d i).f x) :=
  (F.to_up K h).powEval ι x i

theorem powEval_res (h : K ⊆ L) (x : (F.pow ι).slot K d) (i : ι) :
    (F.powEval ι L d i).f (((F.pow ι).res h d).f x) =
      (F.res h d).f ((F.powEval ι K d i).f x) :=
  (F.to_res h d).powEval ι x i

theorem Monic.pow (h : F.Monic K c) : (F.pow ι).Monic K c where
  nonneg := h.nonneg
  inj d _ _ he := by
    apply F.powEval_ext
    intro i
    apply h.inj d
    rw [← powEval_up, ← powEval_up, he]

theorem Reg.pow (h : F.Reg K) : (F.pow ι).Reg K :=
  fun _ hc _ hL hn => (h hc hL hn).pow ι

theorem Guard.pow (h : F.Guard K c) : (F.pow ι).Guard K c :=
  ⟨h.nonneg, fun d _ hx => (F.pow_mem_den ι K _ _).mpr fun i => h.le d (hx i)⟩

theorem CRT.pow {a b} (h : F.CRT a b) : (F.pow ι).CRT a b where
  left := h.left
  right := h.right
  inf d := by
    refine le_antisymm ?_ <| le_inf
      ((F.pow ι).mono (le_add_of_nonneg_right h.left))
      ((F.pow ι).mono (le_add_of_nonneg_right h.right))
    exact fun _ hx i => (h.inf d).le ⟨hx.1 i,hx.2 i⟩
  sup d := by
    rw [← den_singleton _ h.right, ← den_insert _ h.left]
    exact le_antisymm ((F.pow ι).den_le_w ..)
      (by simpa only [add_zero] using (h.guard.pow ι).le d)

/-- Vanishing transfers to powers. -/
theorem pow_slot_van {t} (h : (F.slot K d).Van t) : ((F.pow ι).slot K d).Van t := by
  rw [((F.powSlot ι K d).quasi_of_bijective (F.powSlot_bij ι K d)).van_iff, DC.van_iff]
  intro x hp hx
  choose y hy using fun i => ((F.slot K d).van_iff t).mp h (x i) (congrFun hp i) (congrFun hx i)
  exact ⟨y,funext hy⟩

theorem pow_w_van {t} (h : (F.w d).cx.Van t) : ((F.pow ι).w d).cx.Van t := by
  rw [((F.rf ∅ d).quasi_of_bijective (F.rf_empty_bij d)).van_iff] at h
  rw [(((F.pow ι).rf ∅ d).quasi_of_bijective ((F.pow ι).rf_empty_bij d)).van_iff]
  exact pow_slot_van ι h

end Studio.Fabric
end OAI.NumberTheory.Langlands.BlochKato.TP
