module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Extra

/-!
# Raising requests and tasks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

namespace Extra

open MPoly MvPolynomial

variable {μ : Type}

lemma sum_nz {f g : Poly μ} (h : f + g ≠ 0) : over f + over g ≠ 0 := by
  rw [← map_add]; exact nz h

lemma req (I) {x y : Term μ} (h : Req x y) : Req (x.map (embed I)) (y.map (embed I)) := by
  cases h
  all_goals simp only [Term.map, Term.map_fan, rib, cell, marks, embed, map_add, raise_atom, extend_add,
    up_charge, map_mul, over_C, up_spot, over_X, point_up, map_sub, up_cell]
  case mono e _ => exact .mono (Base.extend_mono e le_rfl) _
  case meet p q t =>
    simpa [← Base.extend_inf] using Req.meet (p.extend I) (q.extend I) (raise t)
  case drop a b => exact .drop _ _ (good a) b
  case add a b c => exact .add _ _ (good a) b c
  case mul a b c => exact .mul _ _ (good a) (good b) c
  case scalar a b c => exact .scalar _ _ a b c
  case marker a => exact .marker _ _ _ a
  case edge hc _ hf hn _ _ hr hd _ _ len same =>
    exact .edge _ hc (good hf) (by rw [plug_some]; exact nz hn) hr hd len same
  case ribbon hu hv _ hd _ _ hk => exact .ribbon _ _ (good hu) (good hv) hd hk
  case mesh hu hv hn _ hr s => exact .mesh _ _ _ (good hu) (good hv) (sum_nz hn) hr s

def bigger (s : SplitSpec μ) : SplitSpec (Option μ) where
  u := over s.u
  v := over s.v
  r := s.r
  d := s.d
  hu := good s.hu
  hv := good s.hv
  hn := sum_nz s.hn
  pos := s.pos

lemma toll (s : SplitSpec μ) : up s.toll = (bigger s).toll := by
  unfold SplitSpec.toll
  simp only [bigger, height]
  refine Prod.ext rfl (funext ?_)
  rintro (_|i)
  · simp [fee]; rfl
  · simp [fee, SplitSpec.step]

lemma cell_above (s : SplitSpec μ) (i) : above (s.cell i) = (bigger s).cell i := by
  refine Prod.ext (toll s) ?_
  change raise (_ + _) = _
  rw [map_add, raise_atom, raise_atom]; rfl

lemma press_above (f : Poly μ) (r) : above (press f r) = press (over f) r :=
  Prod.ext (map_zero up) (raise_atom f r)

lemma post_above (p : Base μ) : above (post p) = post (up p) :=
  Prod.ext rfl (map_zero raise)

def task : Task μ → Task (Option μ)
  | .token a => .token (factor a)
  | .translate i r h => .translate (some i) r h
  | .dial s k => .dial (bigger s) k

lemma weight (d : Task μ) : (task d).weight = d.weight := by cases d <;> rfl

lemma aim_single (z : Stamp μ) :
    (Aim.single z).map above = Aim.single (above z) := rfl

lemma aim (d : Task μ) : d.aim.map above = (task d).aim := by
  cases d with
  | token => rw [Task.aim, aim_single, press_above]; rfl
  | translate => rw [Task.aim, aim_single, post_above, point_up]; rfl
  | dial s k =>
    simp only [task, Task.aim, Aim.map, SplitSpec.aim, Function.comp_def, cell_above,
      press_above, SplitSpec.x, map_add]
    rfl

end Extra
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
