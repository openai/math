module

public import OAI.Geometry.Langlands.EF.Shrink.Motion.Poll
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Toolbox

/-!
# EF Shrink: the two passes

First poll of the toolbox realization: choose a variance-minimizing shear
and mark heavy benches from coarse-node totals, certified by contributions
within the cell labels. Second poll uses the kit's statistics directly.
Concludes the semantic planner realization, modulo the trivalent bounds for
the coarse fields, and size estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion.Setup

open Page Planner

open scoped Classical

-- Nested finite alphabets and bit fields.
set_option synthInstance.maxSize 512

abbrev Test (s : Scale) (u k : ℕ) := Estimate.Tests k (u + s.n^4)

def shear (s : Scale) (u k : ℕ) : Test s u k → Shear s u k :=
  Estimate.shear k _

variable {s : Scale} {u k d : ℕ}

theorem inhabitedTest : Nonempty (Test s u k) :=
  ⟨⟨0, by
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (Nat.succ_pos _)⟩⟩

section Argmin

variable (cost : Test s u k → ℕ)

def low (i : Test s u k) : Prop :=
  (∀ j, cost i ≤ cost j) ∧ (∀ j, cost i = cost j → i ≤ j)


theorem exists_low : ∃ i, low cost i := by
  have : Nonempty (Test s u k) := inhabitedTest
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image cost Finset.univ_nonempty
  let tied := Finset.univ.filter (fun j => cost j = cost i)
  obtain ⟨j, hj, hj'⟩ := tied.exists_min_image id ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, rfl⟩⟩
  have he := (Finset.mem_filter.mp hj).2
  refine ⟨j, fun k => he ▸ ?_, ?_⟩
  · exact hi _ (Finset.mem_univ _)
  · intro k hk
    exact hj' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm.trans he⟩)

def pick := (exists_low cost).choose

theorem low_pick : low cost (pick cost) := (exists_low cost).choose_spec

theorem pick_eq (i) : pick cost = i ↔ low cost i := by
  constructor
  · rintro rfl
    exact low_pick cost
  · intro h
    have h₀ := low_pick cost
    have he : cost (pick cost) = cost i := le_antisymm (h₀.1 _) (h.1 _)
    exact le_antisymm (h₀.2 _ he) (h.2 _ he.symm)

end Argmin

/-- Bank augmented by marks and the chosen test. -/
abbrev middle (S : Schema s d (u+k)) (p : ℕ) : Bank s where
  Γ := (S.bank p).Γ × (S.fib.B → Bool) × Test s u k
  B := (S.bank p).B × (S.fib.B → Bool) × (Test s u k → Bool)
  enc g := ((S.bank p).enc g.1, g.2.1, Poll.indicator g.2.2)
  X := S.X

abbrev I (s : Scale) (u k d : ℕ) := Fin d ⊕ Test s u k

abbrev L (s : Scale) (u k : ℕ) := Test s u k × Face k

abbrev Tag (k : ℕ) := Bool × Face k

variable (S : Schema s d (u+k)) (p : ℕ) (h : ℝ)

def links : Links s (L s u k) :=
  shifts S.fib (fun slot => join (shear s u k slot.1) (0, slot.2))

def report (m : LocalData (Tag k) (L s u k) S.X Unit) (i : I s u k d) : ℕ :=
  if m.1.1 then
    match i with
    | .inl slot => S.width m.2.1.1 slot
    | .inr j =>
      if m.1.2 = 0 then
        ∑ slot, (∑ a, S.width (m.2.2 (j, a)).1 slot)^2
      else 0
  else 0

def threshold (s : Scale) (u k : ℕ) (h : ℝ) : ℝ := h * 2^k * 2^(u + s.n^4)

def grouped (δ : Audit.Claims s (I s u k d)) (b : S.fib.B) (i : Fin d) : ℕ :=
  ∑ n, if bench S.fib n = b then (δ n (.inl i)).toNat else 0

def mark (δ : Audit.Claims s (I s u k d)) (b : S.fib.B) : Bool :=
  decide (∃ i, threshold s u k h ≤ grouped S δ b i)

def cost (δ : Audit.Claims s (I s u k d)) (j : Test s u k) : ℕ :=
  ∑ n, (δ n (.inr j)).toNat

def poll : Poll (S.bank p) (middle S p) (I s u k d) Unit (Tag k) (L s u k) where
  links _ := links S
  tag y n := (y.2.live n, copy S.fib n)
  resolve y δ := (true, (y, mark S h δ, pick (cost δ)), false)
  eligible _ := True
  report := report S
  write m _ := m.2.1.1

/-- Sufficient concrete size estimates. -/
structure Room (s : Scale) (u k d : ℕ) : Prop extends Poll.Room s where
  index : Nat.card (I s u k d) ≤ s.b^3
  link : Nat.card (L s u k) ≤ s.b^3
  tagSize : Nat.card (Tag k) ≤ s.b^3
  payload : s.f * s.b^2 ≤ s.b^100
  expanded : d * (Fintype.card (Face k) * (s.f * s.b^2))^2 ≤ s.b^100

theorem good (room : Room s u k d) (fit : S.Fits (s.b^2))
    (cheap : (poll S p h).step.Cheap (s.tiny 80)) : (poll S p h).step.Good :=
  (poll S p h).good room.toRoom room.index
    (by rw [Nat.card_unique]; exact Nat.two_pow_pos _)
    room.tagSize room.link fit.states fit.states cheap

theorem report_le (room : Room s u k d) (fit : S.Fits (s.b^2)) (m i) :
    report S m i ≤ s.b^100 := by
  unfold report
  split
  · cases i with
    | inl _ => exact (fit.width ..).trans room.payload
    | inr j =>
      simp only
      split
      · refine le_trans ?_ room.expanded
        calc
          _ ≤ ∑ _slot : Fin d, (∑ _a : Face k, s.f * s.b^2)^2 := ?_
          _ = _ := by simp
        refine Finset.sum_le_sum (fun slot _ => Nat.pow_le_pow_left ?_ 2)
        exact Finset.sum_le_sum (fun _ _ => fit.width ..)
      · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem fit_contributions (room : Room s u k d) (fit : S.Fits (s.b^2)) (x c) :
    Audit.fits ((poll S p h).contributions x c) :=
  room.toRoom.fits (fun _ i => report_le S room fit _ i)

/-! ## Decoding sums -/

private theorem sum_active {Z : Type} [AddCommMonoid Z]
    (M : Scene S.fib p d S.P) (g : Cell s → Z)
    (hg : ∀ v, M.rack.live v.1 ≠ true → g v = 0) :
    ∑ v, g v = ∑ x, g (M.loc x) := by
  symm
  exact Fintype.sum_of_injective M.loc M.loc_inj _ _
    (fun v hv => hg v (fun e => hv (M.exists_loc v e))) (fun _ => rfl)

section Values

variable {S p} (x : S.State p)

abbrev contributions :=
  (poll S p h).contributions x (fun _ => ())

abbrev claims :=
  (poll S p h).claims x (fun _ => ())

abbrev calm : Scene S.fib p d S.P :=
  ⟨x.1.2, fun _ => false, 0⟩

def raw :
    Estimate.Raw d k (u + s.n^4) (calm x).Z :=
  fun z i a t => S.width (x.2 ((calm x).loc ((z, t), a))) i

theorem asleep {v : Cell s} (hv : (calm x).rack.live v.1 ≠ true) (i) :
    contributions h x v i = 0 := by
  unfold contributions Poll.contributions
  simp only [poll, report]
  exact ite_eq_right hv

theorem left (z i a t) :
    contributions h x ((calm x).loc ((z, t), a)) (.inl i) =
      raw x z i a t := by
  unfold contributions Poll.contributions
  simp only [poll, report]
  exact ite_eq_left ((calm x).live_loc _)

theorem source (z : (calm x).Z) (t j a) :
    ((links S).src ((calm x).loc ((z, t), 0), j, a)).1 =
      (calm x).loc ((z, t + Estimate.shear k _ j a), a) := by
  let σ := shear s u k j
  change S.fib.twist (join σ (0, a)) (arrange S.fib 0 ((z.1, t), 0)) = _
  rw [← arrange_zero S.fib σ, twist_arrange, arrange_shear]
  simp only [zero_add]
  rfl

theorem right (z t c j) :
    contributions h x ((calm x).loc ((z, t), c)) (.inr j) =
      if c = 0 then
        ∑ i, (∑ a, raw x z i a (t + Estimate.shear k _ j a))^2
      else 0 := by
  unfold contributions Poll.contributions
  have hv : x.1.2.live ((calm x).loc ((z, t), c)).1 = true := (calm x).live_loc _
  simp only [poll, report, Poll.data, hv, ↓reduceIte, Scene.copy_loc]
  split
  · subst c
    simp_rw [source x]
    rfl
  · rfl

theorem value (fit : Audit.fits (contributions h x)) (n i) :
    (claims h x n i).toNat = ∑ r, contributions h x (n, r) i :=
  Audit.claims_toNat fit n i

theorem cost_eq (fit : Audit.fits (contributions h x)) (j) :
    cost (claims h x) j = Estimate.shearScore (raw x) j := by
  let g := fun v => contributions h x v (.inr j)
  have e : cost (claims h x) j = ∑ v, g v := by
    rw [Fintype.sum_prod_type, cost]
    exact Finset.sum_congr rfl (fun n _ => value h x fit n (.inr j))
  rw [e, sum_active S p (calm x) g (fun _ hv => asleep h x hv _)]
  simp only [Fintype.sum_prod_type, g, right, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem grouped_eq (fit : Audit.fits (contributions h x)) (z : (calm x).Z) (i) :
    grouped S (claims h x) z.1 i = ∑ a, ∑ t, raw x z i a t := by
  let g := fun v : Cell s =>
    if bench S.fib v.1 = z.1 then contributions h x v (.inl i) else 0
  have e : grouped S (claims h x) z.1 i = ∑ v, g v := by
    rw [Fintype.sum_prod_type, grouped]
    apply Finset.sum_congr rfl
    intro n _
    rw [value h x fit]
    by_cases hb : bench S.fib n = z.1 <;> simp [g, hb]
  have off (v) (hv : (calm x).rack.live v.1 ≠ true) : g v = 0 := by
    simp [g, asleep h x hv]
  rw [e, sum_active S p (calm x) g off]
  simp only [Fintype.sum_prod_type, g, Scene.bench_loc, left]
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte]
    exact Finset.sum_comm
  · intro z' _ ne
    have hn : z'.1 ≠ z.1 := fun e' => ne (Subtype.ext e')
    simp [hn]
  · simp

theorem mark_eq (fit : Audit.fits (contributions h x)) (z : (calm x).Z) :
    mark S h (claims h x) z.1 = true ↔ Estimate.heavy h (raw x) z := by
  simp only [mark, decide_eq_true_eq, grouped_eq h x fit, threshold, Estimate.heavy]

def marked : S.fib.B → Bool := mark S h (claims h x)

def chosen : Test s u k := pick (cost (claims h x))

def next : (middle S p).State := ((x.1, marked h x, chosen h x), x.2)

theorem warm (room : Room s u k d) (fit : S.Fits (s.b^2)) :
    Warm S h ⟨x.1.2, marked h x, shear s u k (chosen h x)⟩ x.2 := by
  have hf : Audit.fits (contributions h x) := fit_contributions S p h room fit x _
  refine ⟨u + s.n^4, (calm x).Z, inferInstance,
    Equiv.refl ((calm x).Z × Rest s u), raw x, chosen h x, ?_, ?_, ?_⟩
  · intro j'
    rw [← cost_eq h x hf, ← cost_eq h x hf]
    exact (low_pick _).1 j'
  · intro z t i c
    exact congrArg (fun v => S.width (x.2 v) i)
      (arrange_shear S.fib (shear s u k (chosen h x)) ((z.val, t), c))
  · intro z _
    exact mark_eq h x hf z

theorem op (room : Room s u k d) (fit : S.Fits (s.b^2)) (F) :
    (poll S p h).step.op F x = F (next h x) := by
  rw [(poll S p h).op F x (fit_contributions S p h room fit x)]
  -- Unique choice array.
  rw [Finset.sum_eq_single (fun _ => ())]
  · rw [ite_eq_left]
    · rfl
    · exact ⟨rfl, fun _ => trivial⟩
  · exact fun _ _ ne => False.elim (ne (Subsingleton.elim ..))
  · simp

end Values

end Motion.Setup

/-! ## Main poll -/


namespace Motion

open Page Planner

open scoped Classical

-- Nested finite alphabets.
set_option synthInstance.maxSize 512

variable {s : Scale} {d k r d' u p : ℕ} {A C : Type}
variable [Fintype A] [Fintype C] {S : Schema s d (u+k)}

namespace Main

/-- Scene of an intermediate coarse state. -/
def scene (S : Schema s d (u+k)) (p) (y : (Setup.middle S p).Γ) :
    Scene S.fib p d S.P :=
  ⟨y.1.2, y.2.1, Setup.shear s u k y.2.2⟩

def tally (δ : Audit.Claims s Stat) : Tally :=
  fun i => ∑ n, (δ n i).toNat

variable (K : Kit S p r d' A C) (B : ℕ)

def poll : Poll (Setup.middle S p) (K.target.bank p) Stat C (Patch d k r) (Probe d k r) where
  links y := (scene S p y).gather r
  tag y := (scene S p y).patch r
  resolve y δ :=
    let t := tally δ
    (decide (t.Accept B (s.exp y.1.1)),
      (t.adjust y.1.1, K.floor (scene S p y) t.place), t.place)
  eligible m := K.legal (m.1, m.2.2)
  report m := K.stat (m.1, m.2.2)
  write m b := (b, m.1, m.2.2)

theorem op (room : Poll.Room s) (small : ∀ m i, K.stat m i ≤ s.b^100)
    (F) (x : (Setup.middle S p).State) :
    (poll K B).step.op F x =
      K.act (scene S p x.1) x.2 B x.1.1.1 F := by
  have fits (c) : Audit.fits ((poll K B).contributions x c) :=
    room.fits (fun v i => small ((scene S p x.1).memo r x.2 c v) i)
  rw [(poll K B).op F x fits]
  unfold Kit.act
  refine Finset.sum_congr rfl (fun c _ => ?_)
  let j := x.1.1.1
  let M := scene S p x.1
  let t := tally ((poll K B).claims x c)
  have e : t = K.total M x.2 c := by
    funext i
    rw [Kit.total, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun n _ => Audit.claims_toNat (fits c) n i)
  have valid : (poll K B).Valid x c ↔ K.Pass M x.2 c B j := by
    change decide (t.Accept B (s.exp j)) = true ∧
      (∀ v, K.legal (M.memo r x.2 c v)) ↔ _
    rw [decide_eq_true_eq, e, Kit.Pass, and_comm]
  have dest : (poll K B).dest x c = K.next M x.2 c j := by
    let build (a : Tally) : K.target.State p :=
      ((a.adjust j, K.floor M a.place), fun v => (a.place, M.memo r x.2 c v))
    exact congrArg build e
  rw [valid, dest]

end Main

/-- Room used for both polls. -/
structure Room (s : Scale) (u k d r : ℕ) : Prop extends setup : Setup.Room s u k d where
  stat : Nat.card Stat ≤ s.b^3
  patch : Nat.card (Patch d k r) ≤ s.b^3
  probe : Nat.card (Probe d k r) ≤ s.b^3

theorem Kit.realized (K : Kit S p r d' A C) (B : ℕ) (h : ℝ)
    (room : Room s u k d r) (fit : S.Fits (s.b^2)) (fit' : K.target.Fits (s.b^2))
    (hc : Fintype.card C ≤ 2^(s.b^2)) (small : ∀ m i, K.stat m i ≤ s.b^100)
    (cheap₁ : (Setup.poll S p h).step.Cheap (s.tiny 80))
    (cheap₂ : (Main.poll K B).step.Cheap (s.tiny 80)) :
    K.Realized B h := by
  have g₁ := Setup.good S p h room.setup fit cheap₁
  have g₂ := (Main.poll K B).good room.setup.toRoom room.stat
    (by rwa [Nat.card_eq_fintype_card]) room.patch room.probe fit.states fit'.states cheap₂
  refine ⟨_, Script.comp (.step _ g₁) (.step _ g₂), ?_⟩
  intro j floor x
  let state : S.State p := ((j, floor), x)
  refine ⟨_, _, Setup.warm h state room.setup fit, fun F => ?_⟩
  exact (Setup.op h state room.setup fit ((Main.poll K B).step.op F)).trans
    (Main.op K B room.setup.toRoom small F _)

end Motion

end OAI.Geometry.Langlands.EF.Shrink
