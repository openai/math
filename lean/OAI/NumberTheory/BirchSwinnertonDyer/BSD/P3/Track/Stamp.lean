module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tracks.TracksAPI

/-!
Stamps for approximation on one axis. Combination of ordinary p-pole
change and compact seam to reserve axis. The sector pin on the latter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track

open P2 SharedCat RefinedPole
variable {I : Type} {p : Nat.Primes} {n : ℕ}

/-- Stamps: usually p-primary pole and compact seam (see `Good`). -/
abbrev Stamp := Cut Pole × Cut Seam

def pin : Cut Pole →+ Stamp where
  toFun a := (a,0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (zero_add _).symm

def tab : Cut Seam →+ Stamp where
  toFun s := (0,s)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (zero_add _).symm rfl

theorem pin_tab (x : Stamp) : pin x.1 + tab x.2 = x := Prod.ext (add_zero _) (zero_add _)

def weight : Stamp →+ ℝ where
  toFun x := mass x.1.val + mass x.2.val
  map_zero' := by simp
  map_add' _ _ := by simp; abel

def stamp (i : I) : Stamp →+ Cut (Root I) where
  toFun x := unaryCut (some i) x.1 + seamCut (some i) none x.2
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp; abel)

@[simp] theorem weight_pin (a) : weight (pin a) = mass a.val := by simp [weight, pin]
@[simp] theorem weight_tab (s) : weight (tab s) = mass s.val := by simp [weight, tab]

theorem stamp_def (i : I) (x) : stamp i x =
    unaryCut (some i) x.1 + seamCut (some i) none x.2 := rfl

theorem stamp_pin (i : I) (a) : stamp i (pin a) = unaryCut (some i) a :=
  Subtype.ext (by simp [stamp_def, pin])

theorem stamp_tab (i : I) (s) : stamp i (tab s) = seamCut (some i) none s :=
  Subtype.ext (by simp [stamp_def, tab])

@[simp] theorem shape_stamp [Finite I] (i : I) (x) :
    shapeZ (stamp i x).val = bar i (weight x) := by simp [stamp_def, weight]

theorem weight_nn (x) : 0 ≤ weight x :=
  add_nonneg (map_nonneg _ x.1.property) (map_nonneg _ x.2.property)

theorem fits_stamp [Finite I] (i : I) (x) : Fits (shapeZ (stamp i x).val) := by
  rw [shape_stamp]
  exact fits_bar i (weight_nn _)

def Local (p : Nat.Primes) (q : Cut Pole) := localPart p q.val = q.val
def Away (p : Nat.Primes) (q : Cut Pole) := localPart p q.val = 0

structure Active (p : Nat.Primes) (x : Stamp) : Prop where
  loc : Local p x.1
  compact : x.2.val.Compact

variable {a b : ℝ} {x y : Stamp} {q u : Cut Pole}

theorem Local.active (h : Local p q) : Active p (pin q) :=
  ⟨h, by change (0 : Seam).Compact; simp⟩

@[simp] theorem local_zero : Local p 0 := map_zero _
@[simp] theorem active_zero : Active p 0 := local_zero.active

theorem Local.add (h : Local p q) (k : Local p u) : Local p (q + u) := by
  unfold Local at *
  simp [h, k]

theorem active_tab {s : Cut Seam} (p) (h : s.val.Compact) : Active p (tab s) :=
  ⟨local_zero, h⟩

theorem Active.add (hx : Active p x) (hy : Active p y) : Active p (x + y) :=
  ⟨hx.loc.add hy.loc, hx.compact.add hy.compact⟩

theorem Local.apart (h : Local p q) (k : Away p u) : apart q.val u.val := by
  rw [Pole.apart_iff q.property u.property]
  ext x
  have h' := congrArg (fun A : Pole => A x) h
  have k' := congrArg (fun A : Pole => A x) k
  simp only [localPart_apply] at h' k'
  change q.val x ⊓ u.val x = 0
  split at h'
  · rename_i hx
    rw [_root_.ite_eq_left hx] at k'
    rw [k']
    exact inf_eq_right.mpr (q.property x)
  · rw [← h']
    exact inf_eq_left.mpr (u.property x)

def basePin (v : Place ℚ) (a : ℝ) : Cut Pole :=
  ⟨max a 0 • Pole.atBase v, smul_nonneg (le_max_right ..) (Pole.atBase_nonneg _)⟩

theorem mass_basePin (v : Place ℚ) (ha : 0 ≤ a) : mass (basePin v a).val = a := by
  change (max a 0 • Pole.atBase v).width = _
  rw [Pole.width_smul, Pole.width_atBase, mul_one, max_eq_left ha]

def wet (p : Nat.Primes) (a : ℝ) := basePin (.finite p) a
def dry (a : ℝ) := basePin (.infinite default) a

theorem wet_val (p) (ha : 0 ≤ a) : (wet p a).val = a • Pole.atBase (.finite p) := by
  simp [wet, basePin, ha]

theorem mass_wet (p) (ha : 0 ≤ a) : mass (wet p a).val = a := mass_basePin _ ha
theorem mass_dry (ha : 0 ≤ a) : mass (dry a).val = a := mass_basePin _ ha

theorem local_wet (p) (a) : Local p (wet p a) := by
  unfold Local
  ext x
  simp [localPart_apply, wet, basePin, Pole.atBase_apply]
  exact fun h k => (h k).elim

theorem away_dry (p a) : Away p (dry a) := by
  unfold Away
  ext x
  cases x <;> simp [localPart_apply, dry, basePin]
  exact fun h => Or.inr (by simp [Pole.atBase_inl, h])

/-- Rule with increments also added to the guard. -/
inductive Rule : Cut (Plain I) → Cut (Plain I) → Cut (Plain I) → Prop where
  | aug {x y g} (h : FrameRule x y g) (a b) : Rule (x + a) (y + b) (g + a + b)

theorem Rule.of {x y g : Cut (Plain I)} (h : FrameRule x y g) : Rule x y g := by
  simpa using Rule.aug h 0 0

def sector (b : ℝ) (B : PhaseBlock p n) : Cut Pole :=
  ⟨max b 0 • Pole.sector (.finite p) B.places,
    smul_nonneg (le_max_right ..) (Pole.sector_nonneg _ _)⟩

theorem sector_le (b : ℝ) (B : PhaseBlock p n) : sector b B ≤ wet p b :=
  smul_le_smul_of_nonneg_left (Pole.sector_le (.finite p) B.places) (le_max_right b 0)

theorem sector_val (hb : 0 ≤ b) (B : PhaseBlock p n) :
    (sector b B).val = b • Pole.sector (.finite p) B.places := by simp [sector, hb]

theorem sector_isPin (b : ℝ) (B : PhaseBlock p n) : (sector b B).val.IsPin := by
  intro z
  simp [sector, Pole.sector_off]

def wedge (b : ℝ) (B : PhaseBlock p n) : Cut (Root I) := unaryCut none (sector b B)

@[simp] theorem shape_wedge [Finite I] (b) (B : PhaseBlock p n) :
    shapeZ (wedge (I := I) b B).val = 0 := shapeZ_none _

abbrev Close (b : ℝ) (B : PhaseBlock p n) (f : Duration p) (x : Stamp) (ε : ℝ) :=
  Tracks b B f x.1.val x.2.val ε

structure Good (p : Nat.Primes) (a : ℝ) (x : Stamp) : Prop where
  active : Active p x
  eq : weight x = a

variable {B : PhaseBlock p n} {f : Duration p} {ε : ℝ}

theorem good (h : Close b B f x ε) : Good p (mass f) x :=
  ⟨⟨h.pin, h.compact⟩, h.mass_eq⟩

private theorem compare_rule (i : I) {c : Cut Seam} {u : Cut Pole}
    (h : Guards (.ofSeam (x.2.val + c.val).transpose) (.ofX (sector b B).val)
      (u.val - x.1.val)) :
    Rule (stamp i (tab c + x)) (wedge b B) (stamp i (pin u)) := by
  have he : x.1 ≤ u := (sub_nonneg.mp h.nonneg : x.1.val ≤ u.val)
  have hr : FrameRule (stamp i (tab (x.2 + c))) (wedge b B)
      (stamp i (pin (Cut.diff he))) := by
    rw [stamp_pin, stamp_tab, ← seamCut_rev]
    exact .costPin (by simp) ((Seam.costPin_pole ..).mpr
      ⟨(sector b B).property, sector_isPin b B, h⟩)
  have h' := Rule.aug hr (stamp i (pin x.1)) 0
  rw [add_zero, add_zero, ← map_add, ← map_add, ← map_add, Cut.diff_add] at h'
  rw [map_add tab, add_comm _ (tab c), add_assoc,
    add_comm _ (pin _), pin_tab] at h'
  exact h'

open Filter

def CommonLower (b : ℝ) (B : PhaseBlock p n) (d : ℝ) (i : I) (x y : Stamp) : Prop :=
  ∃ t u, Active p t ∧ Good p (weight t + d) u ∧
    Rule (stamp i (t + x)) (wedge b B) (stamp i u) ∧
    Rule (stamp i (t + y)) (wedge b B) (stamp i u)

theorem eventually_lower (hb : 0 ≤ b) (hε : 0 < ε)
    (hx : Close b B f x ε) (hy : Close b B f y ε) (i : I) :
    ∀ᶠ m in atTop, ∀ C : PhaseBlock p m, C.phases ⊆ B.phases →
      CommonLower b C (mass f + 6*ε) i x y := by
  filter_upwards [hx.compare hy hb hε] with m h C hC
  obtain ⟨c, u, hc, hc0, hu, h₁, h₂⟩ := h C hC
  have hf : 0 ≤ mass f := (good hx).eq ▸ weight_nn x
  have hc' : 0 ≤ mass c := map_nonneg _ hc0
  change u - mass c = _ at hu
  have hu0 : 0 ≤ u := by linarith
  refine ⟨tab ⟨c,hc0⟩, pin (wet p u), active_tab p hc,
    ⟨(local_wet ..).active, ?_⟩, compare_rule i ?_, compare_rule i ?_⟩
  · rw [weight_pin, mass_wet _ hu0, weight_tab]
    exact (sub_eq_iff_eq_add'.mp hu)
  · rw [wet_val _ hu0, sector_val hb]; exact h₁
  · rw [wet_val _ hu0, sector_val hb]; exact h₂

theorem mesh_lower {m : ℕ} (hb : 0 ≤ b) (hε : 0 < ε)
    {X : PhaseBlock p n → Stamp} {Y : PhaseBlock p m → Stamp}
    (hx : ∀ B, Close b B f (X B) ε) (hy : ∀ C, Close b C f (Y C) ε) (i : I) :
    ∃ k, ∃ hn : n ≤ k, ∃ hm : m ≤ k, ∀ C : PhaseBlock p k,
      CommonLower b C (mass f + 6*ε) i (X (C.lower hn)) (Y (C.lower hm)) := by
  have h : ∀ᶠ k in atTop, ∀ B : PhaseBlock p (max n m),
      ∀ C : PhaseBlock p k, C.phases ⊆ B.phases →
      CommonLower b C (mass f + 6*ε) i (X (B.lower (le_max_left ..)))
        (Y (B.lower (le_max_right ..))) :=
    eventually_all.mpr fun B => eventually_lower (B := B) hb hε
      (hx _ |>.raise) (hy _ |>.raise) i
  obtain ⟨k,hk,he⟩ := (h.and (eventually_ge_atTop (max n m))).exists
  refine ⟨k, (le_max_left ..).trans he, (le_max_right ..).trans he, fun C => ?_⟩
  simpa using hk _ C (C.phases_lower he)

theorem Good.add (hx : Good p a x) (hy : Good p b y) : Good p (a+b) (x+y) :=
  ⟨hx.active.add hy.active, by rw [map_add, hx.eq, hy.eq]⟩

theorem Good.nn (h : Good p a x) : 0 ≤ a := h.eq ▸ weight_nn x

theorem good_wet (p) (ha : 0 ≤ a) : Good p a (pin (wet p a)) :=
  ⟨(local_wet ..).active, by rw [weight_pin, mass_wet p ha]⟩

/-- Auxiliary stamp (at infinity), not "active". -/
def aux (a : ℝ) : Stamp := pin (dry a)

theorem weight_aux (ha : 0 ≤ a) : weight (aux a) = a :=
  (weight_pin _).trans (mass_dry ha)

def oil (p : Nat.Primes) (q : Cut Pole) : Cut Pole :=
  ⟨localPart p q.val, map_nonneg _ q.property⟩

def husk (u : Cut (RefinedPole p)) : Cut Pole :=
  ⟨u.val.away, (nonneg_iff _ |>.mp u.property).1⟩

theorem away_husk (u : Cut (RefinedPole p)) : Away p (husk u) := localPart_away _

theorem stamp_u (i : I) (q : Cut Pole) :
    stamp i (pin q) = sprout (unaryCut i q) := by
  rw [stamp_pin]
  exact Subtype.ext (Twist.extend_unary free i q.val).symm

theorem close_oil (q : Cut Pole) (b : ℝ) (B : PhaseBlock p n) :
    Close b B (duration p q.val) (pin (oil p q)) 0 := by
  have h : Local p (oil p q) := localPart_localPart _
  simpa [Close, pin, oil] using Tracks.ordinary_local h (oil p q).property b B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
