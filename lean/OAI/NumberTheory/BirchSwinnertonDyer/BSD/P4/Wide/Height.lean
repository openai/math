module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-! Place and pole sizes for growth estimates.

The place-size function `h` itself need not satisfy any conditions.
In applications a finite place gets the size of the rational prime
it lies over.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide

open BSD.Bound

variable {V I J : Type} (h : V → ℝ)

def placeHeight (s : Finset V) : ℝ := ∑ v ∈ s, (1 + |h v|)

def height (a : Pole V) : ℝ := placeHeight h a.support + ∑ v ∈ a.support, |a v|

def SmallSet (u : I → ℝ) (s : I → Finset V) : Prop :=
  Moderate u (fun i => placeHeight h (s i))

def SmallPole (u : I → ℝ) (a : I → Pole V) : Prop :=
  Moderate u (fun i => height h (a i))

variable (s t : Finset V) (a b : Pole V) (v : V)

theorem placeHeight_nonneg : 0 ≤ placeHeight h s :=
  Finset.sum_nonneg (by intros; positivity)
theorem height_nonneg : 0 ≤ height h a :=
  add_nonneg (placeHeight_nonneg ..) (Finset.sum_nonneg (by intros; positivity))

@[simp] theorem placeHeight_empty : placeHeight h ∅ = 0 := by simp [placeHeight]
@[simp] theorem placeHeight_singleton : placeHeight h {v} = 1 + |h v| := by simp [placeHeight]
@[simp] theorem height_zero : height h 0 = 0 := by simp [height]

theorem card_le_placeHeight : s.card ≤ placeHeight h s := by
  simpa [placeHeight] using (Finset.sum_le_sum (s := s) (f := fun _ => (1:ℝ)) (g := fun v => 1+|h v|)
    (by simp))

theorem placeHeight_mono : Monotone (placeHeight h) := fun _ _ e =>
  Finset.sum_le_sum_of_subset_of_nonneg e (by intros; positivity)

theorem abs_le_placeHeight {s : Finset V} {v : V} (e : v ∈ s) :
    |h v| ≤ placeHeight h s :=
  le_trans (by simp) (placeHeight_mono h (Finset.singleton_subset_iff.mpr e))

theorem placeHeight_union [DecidableEq V] :
    placeHeight h (s ∪ t) ≤ placeHeight h s + placeHeight h t := by
  suffices placeHeight h (s ∪ t) + placeHeight h (s ∩ t) = placeHeight h s + placeHeight h t by
    rw [← this]
    exact le_add_of_nonneg_right (placeHeight_nonneg ..)
  exact Finset.sum_union_inter ..

theorem placeHeight_le_height : placeHeight h a.support ≤ height h a :=
  le_add_of_nonneg_right (Finset.sum_nonneg (by intros; positivity))

theorem abs_deg_le_height : |deg a| ≤ height h a :=
  le_trans (Finset.abs_sum_le_sum_abs ..) (le_add_of_nonneg_left (placeHeight_nonneg ..))

theorem abs_le_height : |a v| ≤ height h a := by
  by_cases e : a v = 0
  · simpa [e] using height_nonneg h a
  exact le_trans (Finset.single_le_sum (f := fun v => |a v|) (by simp)
    (Finsupp.mem_support_iff.mpr e)) (le_add_of_nonneg_left (placeHeight_nonneg ..))

theorem height_single (x : ℝ) :
    height h (Finsupp.single v x) ≤ 1+|h v|+|x| := by
  by_cases e : x = 0
  · rw [e,Finsupp.single_zero,height_zero]; positivity
  · simp [height,Finsupp.support_single _ e]

@[simp] theorem height_neg : height h (-a) = height h a := by simp [height]

theorem sum_abs_le (s : Finset V) :
    ∑ v ∈ s, |a v| ≤ ∑ v ∈ a.support, |a v| := by
  classical
  calc
    _ = ∑ v ∈ s ∩ a.support, |a v| := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      simp; grind
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by simp)

theorem height_triangle {c : Pole V} (e : ∀ v, |c v| ≤ |a v| + |b v|) :
    height h c ≤ height h a + height h b := by
  classical
  unfold height
  rw [add_add_add_comm (placeHeight ..) _ (placeHeight ..)]
  apply add_le_add
  · refine le_trans (placeHeight_mono h ?_) (placeHeight_union ..)
    intro v hv
    simp at hv ⊢
    by_contra! hh
    have := e v
    simp [hh,hv] at this
  · refine le_trans ?_ (add_le_add (sum_abs_le a c.support) (sum_abs_le b c.support))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun _ _ => e _)

theorem height_add : height h (a+b) ≤ height h a + height h b :=
  height_triangle h a b (fun _ => abs_add_le ..)

variable {h} {u u' : I → ℝ}

namespace SmallSet

variable {s t : I → Finset V}

theorem moderate (hs : SmallSet h u s) : Moderate u (fun i => placeHeight h (s i)) := hs

theorem const (h : V → ℝ) (u : I → ℝ) (s) : SmallSet h u (fun _ => s) := Moderate.const ..

theorem mono (hs : SmallSet h u s) (e : Poly u' u) : SmallSet h u' s := hs.moderate.mono e

theorem comp (hs : SmallSet h u s) (r : J → I) :
    SmallSet h (fun j => u (r j)) (fun j => s (r j)) := hs.moderate.comp _

theorem subset (hs : SmallSet h u s) (e : ∀ i, t i ⊆ s i) : SmallSet h u t :=
  hs.moderate.of_le' fun _ =>
    (abs_of_nonneg (placeHeight_nonneg ..)).le.trans (placeHeight_mono h (e _))

theorem union [DecidableEq V] (hs : SmallSet h u s) (ht : SmallSet h u t) :
    SmallSet h u (fun i => s i ∪ t i) :=
  (hs.moderate.add ht.moderate).of_le' fun _ =>
    (abs_of_nonneg (placeHeight_nonneg ..)).le.trans (placeHeight_union ..)

theorem card (hs : SmallSet h u s) : Moderate u (fun i => (s i).card) :=
  hs.moderate.of_le' fun _ =>
    (abs_of_nonneg (Nat.cast_nonneg _)).le.trans (card_le_placeHeight ..)

variable {v : I → V}

theorem mem (hs : SmallSet h u s) (e : ∀ i, v i ∈ s i) : Moderate u (fun i => h (v i)) :=
  hs.moderate.of_le' fun _ => abs_le_placeHeight h (e _)

theorem singleton (hv : Moderate u (fun i => h (v i))) : SmallSet h u (fun i => {v i}) :=
  ((Moderate.const _ 1).add hv.abs).congr fun _ => (placeHeight_singleton ..).symm

end SmallSet

namespace SmallPole

variable {a b c : I → Pole V}

theorem moderate (ha : SmallPole h u a) : Moderate u (fun i => height h (a i)) := ha

theorem const (h : V → ℝ) (u : I → ℝ) (a) : SmallPole h u (fun _ => a) := Moderate.const ..

theorem zero (h : V → ℝ) (u : I → ℝ) : SmallPole h u (fun _ => 0) := const ..

theorem mono (ha : SmallPole h u a) (e : Poly u' u) : SmallPole h u' a := ha.moderate.mono e

theorem comp (ha : SmallPole h u a) (r : J → I) :
    SmallPole h (fun j => u (r j)) (fun j => a (r j)) := ha.moderate.comp _

theorem support (ha : SmallPole h u a) : SmallSet h u (fun i => (a i).support) :=
  ha.moderate.of_le' fun _ =>
    (abs_of_nonneg (placeHeight_nonneg ..)).le.trans (placeHeight_le_height ..)

theorem degree (ha : SmallPole h u a) : Moderate u (fun i => deg (a i)) :=
  ha.moderate.of_le' fun _ => abs_deg_le_height ..

theorem eval (ha : SmallPole h u a) (v : I → V) : Moderate u (fun i => a i (v i)) :=
  ha.moderate.of_le' fun _ => abs_le_height ..

theorem congr (ha : SmallPole h u a) (e : ∀ i, a i = b i) : SmallPole h u b := funext e ▸ ha

theorem triangle (ha : SmallPole h u a) (hb : SmallPole h u b)
    (e : ∀ i v, |c i v| ≤ |a i v| + |b i v|) : SmallPole h u c :=
  (ha.moderate.add hb.moderate).of_le' fun _ =>
    (abs_of_nonneg (height_nonneg ..)).le.trans (height_triangle _ _ _ (e _))

theorem sandwich (ha : SmallPole h u a) (hb : SmallPole h u b)
    (hac : ∀ i, a i ≤ c i) (hcb : ∀ i, c i ≤ b i) : SmallPole h u c :=
  ha.triangle hb fun i v => abs_le'.mpr ⟨((hcb i v).trans (le_abs_self _)).trans (by simp),
    ((neg_le_neg (hac i v)).trans (neg_le_abs _)).trans (by simp)⟩

theorem neg (ha : SmallPole h u a) : SmallPole h u (fun i => -a i) :=
  ha.moderate.congr fun _ => (height_neg ..).symm

theorem add (ha : SmallPole h u a) (hb : SmallPole h u b) : SmallPole h u (fun i => a i + b i) :=
  ha.triangle hb fun _ _ => abs_add_le ..

theorem sub (ha : SmallPole h u a) (hb : SmallPole h u b) : SmallPole h u (fun i => a i - b i) :=
  ha.triangle hb fun _ _ => abs_sub ..

theorem piece (ha : SmallPole h u a) (hb : SmallPole h u b)
    (e : ∀ i v, c i v = a i v ∨ c i v = b i v) : SmallPole h u c :=
  ha.triangle hb fun i v => by rcases e i v with h|h <;> rw [h] <;> simp

theorem sup (ha : SmallPole h u a) (hb : SmallPole h u b) : SmallPole h u (fun i => a i ⊔ b i) :=
  ha.piece hb fun _ _ => max_choice ..

theorem inf (ha : SmallPole h u a) (hb : SmallPole h u b) : SmallPole h u (fun i => a i ⊓ b i) :=
  ha.piece hb fun _ _ => min_choice ..

variable {v : I → V} {x : I → ℝ}

theorem single (hv : Moderate u (fun i => h (v i))) (hx : Moderate u x) :
    SmallPole h u (fun i => Finsupp.single (v i) (x i)) :=
  (((Moderate.const _ 1).add hv.abs).add hx.abs).of_le' fun _ =>
    (abs_of_nonneg (height_nonneg ..)).le.trans (height_single ..)

theorem update (ha : SmallPole h u a) (hv : Moderate u (fun i => h (v i))) (hx : Moderate u x) :
    SmallPole h u (fun i => (a i).update (v i) (x i)) :=
  ha.piece (single hv hx) fun i w => by
    by_cases e : w = v i
    · right; simp [e, update_self_apply]
    · left; exact update_of_ne _ _ e

end SmallPole

theorem moderate_finset_sum {α : I → Type} (s : ∀ i, Finset (α i)) (f : ∀ i, α i → ℝ)
    (hs : Moderate u (fun i => (s i).card))
    (hf : Moderate (fun x : Σ i, {x // x ∈ s i} => u x.1) (fun x => f x.1 x.2)) :
    Moderate u (fun i => ∑ x ∈ s i, f i x) := by
  obtain ⟨P,hP⟩ := hf.bound
  refine (hs.mul ((Poly.refl u).abs.growth P).exp).of_le' fun i => ?_
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa using Finset.sum_le_card_nsmul (s i) (fun x => |f i x|) _
    (fun x hx => hP ⟨i,x,hx⟩)

theorem SmallSet.mk {s : I → Finset V} (hs : Moderate u (fun i => (s i).card))
    (hv : Moderate (fun x : Σ i, {v // v ∈ s i} => u x.1) (fun x => h x.2)) :
    SmallSet h u s :=
  moderate_finset_sum _ _ hs ((Moderate.const _ _).add hv.abs)

theorem SmallPole.mk {a : I → Pole V} (hs : SmallSet h u (fun i => (a i).support))
    (hx : Moderate (fun x : Σ i, {v // v ∈ (a i).support} => u x.1) (fun x => a x.1 x.2)) :
    SmallPole h u a :=
  hs.moderate.add (moderate_finset_sum _ _ hs.card hx.abs)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide
