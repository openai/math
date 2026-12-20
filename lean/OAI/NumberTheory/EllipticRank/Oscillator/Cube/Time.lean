module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Worst
public import OAI.NumberTheory.RankCircuits.Lens.LocalNat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {n : ℕˢ}

theorem fall_total {g : Scale} (m : g.Mod n)
    (f : ℕˢ → g.R) (lf : Legal f)
    (h : ∀ i < n, f (i+1) ≤ f i) : f n ≤ f 0 := by
  rcases eq_or_lt_of_le (show 0 ≤ n by standardize; omega) with rfl|p
  · exact le_rfl
  obtain ⟨i,hi,e⟩ := Legal.nat_step (F:=fun i => -f i) (by legal) p m
  have : 0 ≤ g.res n := by rtrop
  cash [h i hi]

theorem breaths_mod (h : n ≤ breaths) : topS.Mod n := by
  have : (n : ℝˢ) ≤ Q 991 := by unfold Q; exact_mod_cast h
  trop

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}
open Arena.Pt

/-- State update, baking a cube of increments forward. -/
def update (d : ℕˢ) (f : ℕˢ → V.Pt) (x : V.Pt) :=
  bake d fun j => x + f j

variable [Oven V]

@[legal] theorem legal_update : Legal (update (V:=V)) := by unfold update; legal

theorem update_d {f g : ℕˢ → V.Pt} {d : ℕˢ} (a : d ≤ full)
    (lf : Legal f) (lg : Legal g) (e : ∀ j < 2^d, f j = g j)
    (x y : V.Pt) : (update d f x).d (update d g y) ≤ x.d y := by
  unfold update
  exact d_bake a (by legal) (by legal) (fun j hj => by rw [e j hj]; apply d_add_right)

theorem update_congr {f g : ℕˢ → V.Pt} {d : ℕˢ}
    (lf : Legal f) (lg : Legal g) (e : ∀ j < 2^d, f j = g j)
    (x : V.Pt) : update d f x = update d g x :=
  bake_congr (by legal) (by legal) (fun j hj => by rw [e j hj])

theorem update_map (p : V.Aut) {f : ℕˢ → V.Pt} {d : ℕˢ} (lf : Legal f) (x : V.Pt) :
    p (update d f x) = update d (fun i => p (f i)) (p x) := by
  unfold update; rw [spin_bake _ (by legal)]; simp only [p.map_add]

namespace Horn

variable (h : Horn E V)

theorem coat_of (s : Sheet E) (t : ℕˢ → V.Pt) (lt : Legal t)
    (z : t 0 = 0) (step : ∀ i < breaths, t (i+1) =
      update full (fun j => h.chip (stripe s i j)) (t i)) :
    h.coat s = t breaths := by
  obtain ⟨v,lv,o,c,hv⟩ := h.cook s
  have e : ∀ i < breaths, (v (i+1)).d (t (i+1)) ≤ (v i).d (t i) := by
    intro i hi
    rw [← (hv i hi).bake le_rfl,step i hi]
    exact update_d le_rfl (by legal) (by legal) (fun _ _ => rfl) _ _
  have d := fall_total (breaths_mod le_rfl) (fun i => (v i).d (t i)) (by legal) e
  rw [o,z,c,d_self] at d
  exact (d_eq_zero ..).mp (le_antisymm d (d_nonneg ..))

theorem act_coat (p) (s : Sheet E) :
    h.action p (h.coat s) = h.coat (hpush p s) := by
  obtain ⟨t,lt,o,c,ht⟩ := h.cook s
  rw [← c]
  symm
  refine h.coat_of _ (fun i => h.action p (t i)) (by legal) ?_ ?_
  · rw [o,(h.action p).map_zero]
  · intro i hi
    have : t (i+1) = update full (fun j => h.chip (stripe s i j)) (t i) :=
      ((ht i hi).bake le_rfl).symm
    rw [this,update_map _ (by legal)]
    refine update_congr (by legal) (by legal) (fun j hj => ?_) _
    rw [h.act_chip]; congr 1
    standardize with hi hj
    funext ω; simp [hi]

theorem act_voice (p) (s : OnEar E (Ink E)) :
    h.action p (h.voice s) = h.voice (hpush p s) := by
  rw [voice,(h.action p).map_add,h.act_coat,h.act_chip,voice]
  congr 2 <;> standardize <;> rfl
