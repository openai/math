module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Perches

/-!

# Profiles

Two filters on lines (real-valued functions), for rapidly growing
resp. falling profiles along any finite list, tending up pointwise
and cofinal in the pointwise order.

For vector pole profiles we use a filter in which

* the total degree tends to infinity at each axis,
* each place pays every toll across two fixed axes.

We supply enough such profiles for both the overall high sections
and the Laurent expansion argument in which the pole at one place
is sent to minus infinity.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open Filter Rect Wide

namespace Climb

variable {I : Type} [LinearOrder I]

lemma arrange (f : I → ℝ) (g : ℝ → ℝ) (B : Finset I) :
    ∃ l : I → ℝ, f ≤ l ∧ ∀ x ∈ B, ∀ y ∈ B, x < y → g (l x) ≤ l y := by
  induction B using Finset.induction_on_max with
  | empty => exact ⟨f, le_rfl, by simp⟩
  | @insert x B h ih =>
    obtain ⟨l, fl, q⟩ := ih
    obtain ⟨u, hu⟩ := (B.finite_toSet.image (g ∘ l)).bddAbove
    refine ⟨Function.update l x (max (f x) u), fun i => ?_, ?_⟩
    · by_cases e : i = x
      · simp [e]
      · simpa [e] using fl i
    · simp only [Finset.mem_insert]
      rintro i (rfl | hi) j (rfl | hj) lt
      · exact (lt_irrefl _ lt).elim
      · exact (lt.not_gt (h j hj)).elim
      · rw [Function.update_self, Function.update_of_ne (h i hi).ne]
        exact le_max_of_le_right (hu ⟨i, hi, rfl⟩)
      · simpa [(h i hi).ne, (h j hj).ne] using q i hi j hj lt

abbrev Board (I : Type) := (I → ℝ) × (ℝ → ℝ) × Finset I

def line (b : Board I) := (arrange b.1 b.2.1 b.2.2).choose

def rise (I : Type) [LinearOrder I] : Filter (I → ℝ) := map line atTop

instance : (rise I).NeBot := by unfold rise; infer_instance

lemma ge (f : I → ℝ) : ∀ᶠ l in rise I, f ≤ l :=
  eventually_map.mpr <| (eventually_ge_atTop ((f, id, ∅) : Board I)).mono fun b hb =>
    hb.1.trans (arrange b.1 b.2.1 b.2.2).choose_spec.1

lemma point (x : I) : Tendsto (· x) (rise I) atTop :=
  tendsto_atTop.mpr fun a => (ge (I := I) fun _ => a).mono fun _ h => h x

lemma pair {x y : I} (h : x < y) {P : ℝ → ℝ → Prop}
    (p : ∀ a, ∀ᶠ b in atTop, P a b) :
    ∀ᶠ l in rise I, P (l x) (l y) := by
  choose g hg using fun a => eventually_atTop.mp (p a)
  exact eventually_map.mpr <|
    (eventually_ge_atTop ((0, g, {x,y}) : Board I)).mono fun b hb =>
      hg _ _ ((hb.2.1 _).trans ((arrange b.1 b.2.1 b.2.2).choose_spec.2
        x (hb.2.2 (by simp)) y (hb.2.2 (by simp)) h))

end Climb

def ascend : Filter Line := Climb.rise ℝ

def descend : Filter Line := Climb.rise ℝᵒᵈ

instance : ascend.NeBot := inferInstanceAs (Climb.rise ℝ).NeBot
instance : descend.NeBot := inferInstanceAs (Climb.rise ℝᵒᵈ).NeBot

lemma asc_ge (f : Line) : ∀ᶠ l in ascend, f ≤ l := Climb.ge f

lemma desc_ge (f : Line) : ∀ᶠ l in descend, f ≤ l := Climb.ge (I := ℝᵒᵈ) f

lemma asc_often {P : Line → Prop} (p : ∀ᶠ l in ascend, P l) : Often P :=
  fun f => ((asc_ge f).and p).exists

lemma desc_often {P : Line → Prop} (p : ∀ᶠ l in descend, P l) : Often P :=
  fun f => ((desc_ge f).and p).exists

lemma asc_pair {x y : ℝ} (h : x < y) {P : ℝ → ℝ → Prop}
    (p : ∀ a, ∀ᶠ b in atTop, P a b) :
    ∀ᶠ l in ascend, P (l x) (l y) := Climb.pair h p

lemma desc_pair {x y : ℝ} (h : x < y) {P : ℝ → ℝ → Prop}
    (p : ∀ a, ∀ᶠ b in atTop, P b a) :
    ∀ᶠ l in descend, P (l x) (l y) :=
  Climb.pair (I := ℝᵒᵈ) (x := y) (y := x) (P := fun a b => P b a) h p

/-! ## Pole filter -/

def swing : Filter Line := ascend ⊔ descend.map (- ·)

lemma swing_toll {x y : ℝ} (h : x < y) (t : Toll) :
    ∀ᶠ l in swing, t (l x) ≤ l y :=
  eventually_sup.mpr ⟨asc_pair h (fun a => eventually_ge_atTop (t a)),
    eventually_map.mpr (desc_pair h (P := fun a b => t (-a) ≤ -b) fun a => by
      obtain ⟨s, hs⟩ := t.low (-a)
      exact (eventually_ge_atTop (-s)).mono fun _ h => (t.mono (neg_le.mp h)).trans hs)⟩

open Classical
variable {p : Cfg}

def pin (v : p.V) (k l : Line) : Staff p :=
  fun x => Finsupp.equivFunOnFinite.symm (fun w => if w = v then k x else l x)

lemma pin_val (v : p.V) (k l : Line) (x w) :
    pin v k l x w = if w = v then k x else l x := by simp [pin]

lemma pin_same (v : p.V) (k l : Line) (x) :
    pin v k l x v = k x := by simp [pin_val]

lemma pin_away {v w : p.V} (h : w ≠ v) (k l : Line) (x) :
    pin v k l x w = l x := by simp [pin_val, h]

lemma pin_bump (v : p.V) {k k' : Line} (h : k ≤ k') (l : Line) (x) :
    Bump v (pin v k l x) (pin v k' l x) where
  le w := by
    rw [pin_val, pin_val]
    split
    · exact h x
    · exact le_rfl
  away h := by rw [pin_away h, pin_away h]

/-- Even with one place fixed, we can raise total degree arbitrarily
by raising poles at all the other places (of which there is ≥ 1). -/
lemma pin_degree (v : p.V) (k : Line) (x c : ℝ) :
    ∀ᶠ l in ascend, c ≤ deg (pin v k l x) := by
  obtain ⟨w, hw⟩ := exists_ne v
  let a := Finsupp.single v (k x) + Finsupp.single w (c - k x)
  refine (asc_ge (fun _ => max 0 (c - k x))).mono fun l hl =>
    (show c ≤ deg a from by simp [a]).trans (deg_mono fun u => ?_)
  have hu := hl x
  by_cases uv : u = v
  · simp [uv, pin_same, a, hw]
  rw [pin_away uv]
  by_cases uw : u = w
  · simpa [uw, a, hw.symm] using (le_max_right _ _).trans hu
  · simpa [a, Ne.symm uv, Ne.symm uw] using (le_max_left _ _).trans hu

/-- Pole filter. -/
def bank (p : Cfg) : Filter (Staff p) :=
  ⨆ v : p.V, swing.bind (fun k => ascend.map (pin v k))

lemma bank_iff {P : Staff p → Prop} :
    (∀ᶠ A in bank p, P A) ↔ ∀ v, ∀ᶠ k in swing, ∀ᶠ l in ascend, P (pin v k l) :=
  eventually_iSup

lemma bank_degree (x c : ℝ) :
    ∀ᶠ A in bank p, c ≤ deg (A x) :=
  bank_iff.mpr fun v => Eventually.of_forall fun k => pin_degree v k x c

lemma bank_toll {x y : ℝ} (h : x < y) (w : p.V) (t : Toll) :
    ∀ᶠ A in bank p, t (A x w) ≤ A y w := by
  have hk := swing_toll h t
  refine bank_iff.mpr fun v => hk.mono fun k h₁ => (eventually_sup.mp hk).1.mono fun l h₂ => ?_
  rw [pin_val, pin_val]
  split
  · exact h₁
  · exact h₂

lemma bank_often {P : Staff p → Prop} (h : ∀ᶠ A in bank p, P A) :
    Often P := by
  intro a
  let v : p.V := Classical.ofNonempty
  obtain ⟨k, hk, e⟩ := asc_often (eventually_sup.mp (bank_iff.mp h v)).1 (fun x => a x v)
  have w : ∀ᶠ l in ascend, ∀ u, (fun x => a x u) ≤ l :=
    eventually_all.mpr fun u => asc_ge _
  obtain ⟨l, hl, q⟩ := (w.and e).exists
  refine ⟨_, fun x u => ?_, q⟩
  rw [pin_val]
  split
  · next huv => rw [huv]; exact hk x
  · exact hl u x

instance : (bank p).NeBot := by
  refine ⟨fun h => ?_⟩
  obtain ⟨_, _, k⟩ := bank_often (p := p) (P := fun _ => False) (by simp [h]) 0
  exact k

lemma bank_pair {P : Staff p → Prop} (h : ∀ᶠ A in bank p, P A) (v : p.V) :
    Often (fun k : Line => Often (fun l : Line =>
      ∃ A B, P A ∧ P B ∧
        (∀ i, Bump v (A i) (B i)) ∧ (∀ i, A i v = -l i) ∧ (∀ i, B i v = k i))) := by
  obtain ⟨hk, hl⟩ := eventually_sup.mp (bank_iff.mp h v)
  refine asc_often (hk.mono fun k ek => desc_often ?_)
  filter_upwards [eventually_map.mp hl, desc_ge (-k)] with l el le
  obtain ⟨t, e₁, e₂⟩ := (el.and ek).exists
  exact ⟨_, _, e₁, e₂, pin_bump v (neg_le.mp le) _, pin_same v _ _, pin_same v _ _⟩

end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
