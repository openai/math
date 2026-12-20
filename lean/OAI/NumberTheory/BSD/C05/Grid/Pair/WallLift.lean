module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Pos
public import OAI.NumberTheory.BSD.C05.Grid.Pair.WidthLift
public import OAI.NumberTheory.BSD.C05.QEmb.Exp

/-!
# Transport of walls

`w.push e` along a `DEmb`, with thickness multiplier `w.ratio e`.
`p.lift e` for `DWallPos`, incorporating this multiplier.
`s.joinPos p q` sum of lifted wall exponents along a split.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05

set_option maxSynthPendingDepth 2 -- DWallPos addition

variable {ι κ σ τ : Bool → Type}
variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)] [∀ b, Finite (τ b)]

namespace DWall

def push (w : DWall ι) (e : DEmb ι κ) : DWall κ :=
  ⟨w.1, w.2.push (e w.1)⟩

theorem push_mk (b) (u : Wall (ι b)) (e : DEmb ι κ) :
    (mk b u).push e = mk b (u.push (e b)) := rfl

theorem push_fst (w : DWall ι) (e : DEmb ι κ) : (w.push e).1 = w.1 := rfl

theorem push_injective (e : DEmb ι κ) : Function.Injective (fun w : DWall ι => w.push e) := by
  rintro ⟨b, u⟩ ⟨c, v⟩ h
  simp only [push_mk] at h
  have hbc : b = c := congrArg fst h
  subst c
  simpa using h

@[simp] theorem push_inj (e : DEmb ι κ) {w v : DWall ι} : w.push e = v.push e ↔ w = v :=
  (push_injective e).eq_iff

def pushEmb (e : DEmb ι κ) : DWall ι ↪ DWall κ :=
  ⟨_, push_injective e⟩

@[simp] theorem pushEmb_apply (e : DEmb ι κ) (w : DWall ι) :
    pushEmb e w = w.push e := rfl

@[simp] theorem push_id (w : DWall ι) : w.push (.id _) = w :=
  congrArg (mk w.1) (Wall.push_id w.2)

theorem push_push (w : DWall ι) (d : DEmb ι κ) (e : DEmb κ σ) :
    (w.push d).push e = w.push (e.comp d) :=
  congrArg (mk w.1) (Wall.push_push ..)

theorem push_pad (w : DWall ι) (i : DInc ι κ) : w.push i.toEmb = w.pad i :=
  congrArg (mk w.1) (Wall.push_pad ..)

@[simp] theorem push_symm (w : DWall ι) (e : DIso ι κ) :
    (w.push e.toEmb).push e.symm.toEmb = w := by
  rw [push_push, ← DIso.comp_toEmb, DIso.symm_comp, DIso.id_toEmb, push_id]

@[simp] theorem push_symm' (w : DWall κ) (e : DIso ι κ) :
    (w.push e.symm.toEmb).push e.toEmb = w := by
  rw [push_push, ← DIso.comp_toEmb, DIso.comp_symm, DIso.id_toEmb, push_id]

theorem push_surjective (e : DIso ι κ) :
    Function.Surjective (fun w : DWall ι => w.push e.toEmb) :=
  fun w => ⟨_, push_symm' w e⟩

theorem Alt.push {w v : DWall ι} (h : w.Alt v) (e : DEmb ι κ) :
    (w.push e).Alt (v.push e) := by
  cases h
  simpa [push_mk]

@[simp] theorem push_alt_push (e : DEmb ι κ) {w v : DWall ι} :
    (w.push e).Alt (v.push e) ↔ w.Alt v := by
  refine ⟨fun h => ?_, fun h => h.push e⟩
  rcases w with ⟨b, u⟩
  rcases v with ⟨c, v⟩
  have hbc : b = c := h.fst
  subst c
  simpa [push_mk] using h

/-- Thickness multiplier. -/
def ratio (w : DWall ι) (e : DEmb ι κ) : ℚ :=
  w.2.ratio (e w.1)

theorem ratio_mk (b) (u : Wall (ι b)) (e : DEmb ι κ) :
    (mk b u).ratio e = u.ratio (e b) := rfl

theorem ratio_pos (w : DWall ι) (e : DEmb ι κ) : 0 < w.ratio e :=
  Wall.ratio_pos ..

theorem ratio_cast_pos (w : DWall ι) (e : DEmb ι κ) : 0 < (w.ratio e : ℝ) :=
  Rat.cast_pos.mpr (ratio_pos ..)

@[simp] theorem ratio_id (w : DWall ι) : w.ratio (.id _) = 1 :=
  Wall.ratio_id _

@[simp] theorem ratio_pad (w : DWall ι) (i : DInc ι κ) : w.ratio i.toEmb = 1 :=
  Wall.ratio_pad ..

theorem Alt.ratio_eq {w v : DWall ι} (h : w.Alt v) (e : DEmb ι κ) :
    w.ratio e = v.ratio e := by
  cases h with
  | mk h => exact h.ratio_eq _

theorem ratio_comp (w : DWall ι) (e : DEmb κ σ) (d : DEmb ι κ) :
    w.ratio (e.comp d) = w.ratio d * (w.push d).ratio e :=
  Wall.ratio_comp ..

theorem ratio_mul_symm (w : DWall ι) (e : DIso ι κ) :
    w.ratio e.toEmb * (w.push e.toEmb).ratio e.symm.toEmb = 1 := by
  rw [← ratio_comp, ← DIso.comp_toEmb, DIso.symm_comp, DIso.id_toEmb, ratio_id]

theorem lift_cost (w : DWall ι) (e : DEmb ι κ) :
    w.cost.lift e = (w.ratio e : ℝ) • (w.push e).cost := by
  rcases w with ⟨b, u⟩
  rw [cost_mk, DWidth.lift_single, Wall.lift_sq, push_mk, ratio_mk,
    cost_mk, DWidth.single_smul]

theorem lift_smul_cost (w : DWall ι) (t : ℝ) (e : DEmb ι κ) :
    (t • w.cost).lift e = (t * w.ratio e) • (w.push e).cost := by
  rw [DWidth.lift_smul, lift_cost, mul_smul]

end DWall

namespace DWallPos

def lift (p : DWallPos ι) (e : DEmb ι κ) : DWallPos κ :=
  fun b => WallPos.lift (e b) (p b)

@[simp] theorem lift_apply (p : DWallPos ι) (e : DEmb ι κ) (b : Bool) :
    lift p e b = WallPos.lift (e b) (p b) := rfl

@[simp] theorem lift_zero (i : DEmb ι κ) : (0 : DWallPos ι).lift i = 0 :=
  funext fun _ => map_zero _

@[simp] theorem lift_add (p q : DWallPos ι) (i : DEmb ι κ) :
    (p + q).lift i = p.lift i + q.lift i :=
  funext fun b => map_add (WallPos.lift (i b)) (p b) (q b)

theorem lift_id (p : DWallPos ι) : p.lift (.id _) = p :=
  funext fun _ => WallPos.lift_id _

theorem lift_lift (p : DWallPos ι) (i : DEmb ι κ) (j : DEmb κ σ) :
    (p.lift i).lift j = p.lift (j.comp i) :=
  funext fun _ => WallPos.lift_lift ..

theorem lift_single (b : Bool) (p : WallPos (ι b) ℝ) (i : DEmb ι κ) :
    (single b p).lift i = single b (WallPos.lift (i b) p) := by
  funext c
  by_cases h : c = b
  · subst c; simp
  · simp [h]

theorem lift_injective (i : DEmb ι κ) : Function.Injective (fun p : DWallPos ι => p.lift i) :=
  fun _ _ h => funext fun b => WallPos.lift_injective (i b) (congrFun h b)

theorem lift_le_lift (p q : DWallPos ι) (i : DEmb ι κ) : p.lift i ≤ q.lift i ↔ p ≤ q :=
  forall_congr' fun _ => WallPos.lift_le_lift ..

theorem weight_lift (p : DWallPos ι) (i : DEmb ι κ) :
    (p.lift i).weight = p.weight.lift i :=
  funext fun _ => WallPos.weight_lift ..

theorem lift_pad (p : DWallPos ι) (i : DInc ι κ) :
    p.lift i.toEmb = p.pad i :=
  funext fun _ => WallPos.lift_pad ..

@[simp] theorem lift_symm (p : DWallPos ι) (e : DIso ι κ) :
    (p.lift e.toEmb).lift e.symm.toEmb = p := by
  rw [lift_lift, ← DIso.comp_toEmb, DIso.symm_comp, DIso.id_toEmb, lift_id]

@[simp] theorem lift_symm' (p : DWallPos κ) (e : DIso ι κ) :
    (p.lift e.symm.toEmb).lift e.toEmb = p := by
  rw [lift_lift, ← DIso.comp_toEmb, DIso.comp_symm, DIso.id_toEmb, lift_id]

theorem coeff_lift (p : DWallPos ι) (e : DEmb ι κ) (w : DWall ι) :
    (p.lift e).coeff (w.push e) = p.coeff w * w.ratio e :=
  WallExp.lift_apply ..

theorem coeff_lift_out (p : DWallPos ι) {e : DEmb ι κ} {w : DWall κ}
    (h : w ∉ Set.range (DWall.pushEmb e)) :
    (p.lift e).coeff w = 0 := by
  rcases w with ⟨b, u⟩
  have hn : u ∉ Set.range (Wall.pushEmb (e b)) := by
    rintro ⟨v, rfl⟩
    exact h ⟨⟨b, v⟩, rfl⟩
  exact WallExp.lift_of_notMem _ hn

end DWallPos

theorem DWall.lift_single (w : DWall ι) (t) (e : DEmb ι κ) :
    (w.single t).lift e = (w.push e).single (t * w.ratio e) := by
  rcases le_total t 0 with ht|ht
  · rw [single_of_nonpos _ ht, single_of_nonpos _
      (mul_nonpos_of_nonpos_of_nonneg ht (ratio_cast_pos w e).le), DWallPos.lift_zero]
  · rw [single_def _ ht, DWallPos.lift_single, WallPos.lift_single,
      single_def _ (mul_nonneg ht (ratio_cast_pos w e).le)]
    rfl

namespace DIso

variable (s : DIso (DSum ι κ) σ)

def joinPos (s : DIso (DSum ι κ) σ) (p : DWallPos ι) (q : DWallPos κ) : DWallPos σ :=
  p.lift s.left + q.lift s.right

theorem weight_joinPos (p : DWallPos ι) (q : DWallPos κ) :
    (s.joinPos p q).weight = s.joinWidth p.weight q.weight := by
  simp [joinPos, DWallPos.weight_lift, joinWidth]

theorem joinPos_zero (p : DWallPos ι) : s.joinPos p 0 = p.lift s.left := by
  simp [joinPos]

theorem zero_joinPos (q : DWallPos κ) : s.joinPos 0 q = q.lift s.right := by
  simp [joinPos]

theorem joinPos_add (p p' : DWallPos ι) (q q' : DWallPos κ) :
    s.joinPos (p + p') (q + q') = s.joinPos p q + s.joinPos p' q' := by
  simp only [joinPos, DWallPos.lift_add]
  rw [add_add_add_comm]

end DIso
end OAI.NumberTheory.BSD.C05
