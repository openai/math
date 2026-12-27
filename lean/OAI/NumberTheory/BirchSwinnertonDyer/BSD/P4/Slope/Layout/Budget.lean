module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Invoice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Savings

/-!

# Paying for profiles

Increasing cutoff profiles and growing total-degree pole profiles
pay all of the finite-layout conditions for high sections and
Laurent bands. We also record payment lemmas for later use on the
auxiliary profiles with negative factors.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope.Layout
open SharedCat Rect P3.Stars Log Category Snake

variable {n : ℕ} {C : Context} {p : Site} {D : Layout C p.cfg n} {Y : Primary}

open Filter Wide

variable (D)

structure Poised (X : Notes) : Prop where
  switch {x y} : x ∈ D.land → y ∈ D.land → x < y →
    (D.T.spoke x y).Switch (X x) (X y)
  free {x y} : x ∈ D.land → y ∈ D.land → x < y →
    ∀ v ∉ Common.Splaces ℚ p.S, (D.T.spoke x y).charge (X x) v = 0

/-- At any fixed face the arbitrary pole-height requirement. -/
lemma afforded (x : ℝ) (c : ℝ) :
    ∀ᶠ A in bank p.cfg, c ≤ deg (account A x) := by
  simpa [account] using bank_degree (p := p.cfg) x c

lemma liquid (X : Notes) :
    ∀ᶠ A in bank p.cfg, D.Rich X A := by
  have e : ∀ᶠ A in bank p.cfg, ∀ s : D.Q.Part,
      (D.ribbon X s).ceil C ≤ deg (account A (faceTop s)) :=
    eventually_all.mpr fun s => afforded _ _
  exact e.mono fun A h => ⟨h⟩

lemma covered (c : Line) :
    ∀ᶠ A in bank p.cfg, D.Covers c A := by
  have e : ∀ᶠ A in bank p.cfg, ∀ s : D.Q.Part,
      (fee C p).High (D.Q.star s) (c (faceTop s)) (A (faceTop s)) :=
    eventually_all.mpr fun s => bank_degree _ _
  exact e.mono fun A h => ⟨h⟩

variable {D}

lemma Poised.payment {X} (h : D.Poised X) {x y} (hx : x ∈ D.land) (hy : y ∈ D.land)
    (lt : x < y) :
    ∀ᶠ A in bank p.cfg,
      ((D.T.spoke x y).switchFee (X x)).pay (account A x) ≤ account A y := by
  let f := (D.T.spoke x y).switchFee (X x)
  have w : ∀ᶠ A in bank p.cfg, ∀ v : p.cfg.V, f v.val (A x v) ≤ A y v :=
    eventually_all.mpr fun v => bank_toll lt v _
  refine w.mono fun A w v => ?_
  change f v (prolong (A x) v) ≤ prolong (A y) v
  by_cases hv : v ∈ Common.Splaces ℚ p.S
  · let u : p.cfg.V := ⟨v, hv⟩
    rw [show v = u.val from rfl, prolong_val, prolong_val]
    exact w u
  · rw [prolong_off _ hv, prolong_off _ hv]
    exact le_of_eq ((Spoke.switchFee_at_zero ..).trans (h.free hx hy lt v hv))

lemma Poised.funds {X} (h : D.Poised X) :
    ∀ᶠ A in bank p.cfg, D.Bill X (account A) := by
  have e : ∀ᶠ A in bank p.cfg, ∀ i, ∀ a : ↥(D.neg i),
      (D.theme i).bar C X a ≤ deg (account A a) :=
    eventually_all.mpr fun i => eventually_all.mpr fun a => afforded _ _
  have f : ∀ᶠ A in bank p.cfg, ∀ x y : ↥D.land, x < y →
      ((D.T.spoke x y).switchFee (X x)).pay (account A x) ≤ account A y :=
    eventually_all.mpr fun x => eventually_all.mpr fun y =>
      eventually_all.mpr fun lt => h.payment x.property y.property lt
  filter_upwards [D.liquid X, e, f] with A pos neg pay
  exact ⟨⟨h.switch, fun hx hy => pay ⟨_, hx⟩ ⟨_, hy⟩⟩, pos.high,
    fun i a ha => neg i ⟨a, ha⟩⟩

/-! ## The rising shape -/

variable (D)

def Up (c : Line) : Prop :=
  ∀ x y : ↥D.land, x < y → (D.T.spoke x y).CanSwitch (c x) (c y)

def Down (c : Line) : Prop :=
  ∀ x y : ↥D.land, x < y → (D.T.spoke x y).CanReverse (c y) (c x)

lemma up : ∀ᶠ c in ascend, D.Up c :=
  eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr fun h =>
    asc_pair h ((D.T.spokeValid x y).switch_eventually)

lemma down : ∀ᶠ c in descend, D.Down c :=
  eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr fun h =>
    desc_pair h (fun a => ((D.T.spokeValid x y).switch_eventually a).mono fun _ h g t ht =>
      have ht' := D.T.pos.le.trans (D.T.support x y t ht).1
      have v := h g t ht
      ⟨(le_mul_of_one_le_left ht.le (Real.one_le_exp ht')).trans v.1,
        (sub_le_self _ ht').trans ((le_add_of_nonneg_right ht').trans v.2)⟩)

lemma scene_le {s t} (h : s ≤ t) : D.Q.star s ≤ D.Q.star t :=
  (D.Q.stars.map (homOfLE h)).le

variable {D} {c : Line} {s t : D.Q.Part}

lemma tip_in (s : D.Q.Part) : faceTop s ∈ D.land :=
  D.on_front (faceTop_mem_block _)

lemma elementary (h : s ≤ t) (e : faceTop s = faceTop t) :
    Elem (D.Q.star s) (D.Q.star t) :=
  ⟨D.scene_le h, e⟩

lemma Up.watch (u : D.Up c) (h : s ≤ t) :
    (D.Q.star s).val.CanSwitch (D.Q.star t).val (c (faceTop s)) (c (faceTop t)) := by
  rcases (faceTop_mono h).eq_or_lt with e | lt
  · exact Aster.canSwitch_same e (le_of_eq (congrArg c e))
  · apply (Aster.canSwitch_uniform _ _).mp
    apply Aster.canSwitch_move lt.ne
    exact u ⟨_, tip_in s⟩ ⟨_, tip_in t⟩ lt

variable (D) in
lemma miss (g : Entry p.S Y) (x z) (v) (hv : v ∉ Common.Splaces ℚ p.S) :
    (D.T.spoke x z).cost Y v = 0 := by
  cases v with
  | infinite => exact (hv p.arch.property).elim
  | finite q =>
    have hq : q ∉ p.S := fun m => hv (Common.SPlace.rat q m).property
    refine Spoke.cost_good Y (g q hq) (le_trans ?_ (p.guard q hq).le)
    have d : (D.T.spoke x z).span < D.T.τ :=
      ((D.T.spokeValid x z).span_lt_iff _ D.T.slow_pos).mpr
        ⟨_, _, sub_lt_self _ D.T.pos, fun _ => D.T.support x z⟩
    exact d.le.trans (D.small.trans span_sq_T₀.le)

lemma Up.plain (u : D.Up c) (y : p.Admits Y) :
    D.Poised (plain Y c) where
  switch hx hz lt := .ins (u ⟨_, hx⟩ ⟨_, hz⟩ lt)
  free _ _ _ := D.miss y.good _ _

lemma cash (h : s ≤ t) :
    ∀ᶠ A in bank p.cfg,
      ((fee C p).fee (D.Q.star s) (D.Q.star t)).pay (A (faceTop s)) ≤ A (faceTop t) := by
  rcases (faceTop_mono h).eq_or_lt with e | lt
  · exact Eventually.of_forall fun A => by rw [(fee C p).free _ _ (elementary h e), Fee.one_pay, e]
  · exact eventually_all.mpr fun v => bank_toll lt v ((fee C p).fee _ _ v)

lemma Up.invoice (u : D.Up c) (y : p.Admits Y) :
    ∀ᶠ A in bank p.cfg, D.Invoice Y c A := by
  have f : ∀ᶠ A in bank p.cfg, ∀ s t, s ≤ t →
      ((fee C p).fee (D.Q.star s) (D.Q.star t)).pay (A (faceTop s)) ≤ A (faceTop t) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun h => cash h
  filter_upwards [(u.plain y).funds, D.covered c, f] with A h high pay
  exact ⟨⟨fun g => ⟨D.scene_le g, u.watch g, high.high _, high.high _, pay _ _ g⟩⟩, h⟩

/-! ## The slab shape -/

lemma flows (h : s ≤ t) :
    ∀ᶠ c in ascend, Flow (D.Q.star s) (D.Q.star t) (c (faceTop s)) (c (faceTop t)) := by
  rcases (faceTop_mono h).eq_or_lt with e | lt
  · exact Eventually.of_forall fun _ => (elementary h e).flow (by rw [e])
  · have clear (u : D.Q.Part) :
        ∀ᶠ c in ascend, Clear 0 (D.Q.star u) (c (faceTop u)) :=
      (Climb.point _).eventually (eventually_clear ..)
    filter_upwards [clear s, clear t, asc_pair lt (eventually_passTail (D.scene_le h))]
      with _ a b p
    exact p.flow a b

lemma passes {l} (b : Brow D.Q l) (h : s ≤ t) :
    ∀ᶠ u in descend, Pass (D.Q.star s) (D.Q.star t) (D.Q.slab s l u) (D.Q.slab t l u) := by
  change ∀ᶠ u in descend, Pass _ _ ⟨l (faceTop s), u (faceTop s)⟩ ⟨l (faceTop t), u (faceTop t)⟩
  rcases (faceTop_mono h).eq_or_lt with e | lt
  · exact Eventually.of_forall fun _ => (elementary h e).pass (by rw [e])
  · exact desc_pair lt fun _ => (b.flow h).prefix_eventually le_rfl

variable (D)
structure Peak (lo mid hi : Line) : Prop where
  low : D.Up lo
  gap : lo ≤ mid
  down : D.Down mid
  more : mid ≤ hi
  top : D.Up hi
  crease : Crease D.Q lo mid

lemma peak : Often fun lo => Often fun mid => ∃ hi, D.Peak lo mid hi := by
  have b : ∀ᶠ l in ascend, Brow D.Q l :=
    (eventually_all.mpr fun s : D.Q.Part => eventually_all.mpr fun t =>
      eventually_all.mpr fun h : s ≤ t => flows h).mono fun _ f => ⟨fun h => f _ _ h⟩
  refine asc_often ((b.and D.up).mono fun lo ⟨b, low⟩ => desc_often ?_)
  have e : ∀ᶠ mid in descend, Crease D.Q lo mid :=
    (eventually_all.mpr fun s : D.Q.Part => eventually_all.mpr fun t =>
      eventually_all.mpr fun h : s ≤ t => passes b h).mono fun _ f => ⟨fun h => f _ _ h⟩
  filter_upwards [e, D.down, desc_ge lo] with mid crease down gap
  obtain ⟨hi, more, top⟩ := asc_often D.up mid
  exact ⟨hi, low, gap, down, more, top, crease⟩

/-! ## Single remaining task: a peak -/

variable {D} {W : D.Traveler} {P : D.desks} {y : p.Admits Y} {m : ℤ}

/-- Once we can handle the individual peak Steps,
we obtain vanishing along the path. -/
theorem paid_off (L : Lock W P y) (w : D.K.Long m)
    (step : ∀ lo mid hi (k : D.Peak lo mid hi),
      Snow 4 (m + 1) (k.crease.pan P)) :
    Snow 5 m P.V := by
  have paid (c) (h : D.Up c) : ∀ᶠ A in bank p.cfg, Paid D.Q P (m+4) c A :=
    (h.invoice y).mono fun _ H => H.paid L w
  refine Register.snow (Q := D.Q) ⟨?_, ?_, ?_⟩ w
  · rintro ⟨c, A⟩
    obtain ⟨c', hc, h⟩ := asc_often D.up c
    obtain ⟨A', ha, e⟩ := bank_often (paid c' h) A
    exact ⟨⟨c', A'⟩, ⟨hc, ha⟩, e⟩
  · intro v k
    obtain ⟨c, hc⟩ := D.up.exists
    obtain ⟨k', le, h⟩ := bank_pair (paid c hc) v k
    exact ⟨k', le, fun l => by obtain ⟨l', le, g⟩ := h l; exact ⟨l', le, c, g⟩⟩
  · intro lo
    obtain ⟨l, hl, h⟩ := D.peak lo
    refine ⟨l, hl, fun mid => ?_⟩
    obtain ⟨u, hu, t, k⟩ := h mid
    exact ⟨u, hu, k.crease, step l u t k⟩

end BSD.P4.Slope.Layout

end OAI.NumberTheory.BirchSwinnertonDyer
