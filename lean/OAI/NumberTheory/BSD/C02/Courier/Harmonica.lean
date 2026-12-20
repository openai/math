module

public import OAI.NumberTheory.BSD.C02.Courier.Bands
public import OAI.NumberTheory.BSD.C02.Courier.Settles
public import OAI.NumberTheory.BSD.C02.Timbre.Spec
public import OAI.NumberTheory.BSD.C02.Chime.API

/-!
# Pricing probes with affine thresholds

For the arena we need, in addition to single local tests, a test
with an affine depth profile. We construct it in `Bell` as a cash
limit of products of constant tests on a fine horizontal mesh. Upper
approximations mean such a product enforces *all* the constant
thresholds; its excess over them is controlled by the charge. To
pass exactness through the limit, pass absorption of fixed tests,
not inequalities inside varying models.

We attach all leaf records, so these constructions take place
regardless of any outside availability (“held” hypotheses). This
doesn't change intended costs because when a test is placed we
ensure the signals are held at the center. This cash-limit strategy
lets us use exact multisets of tests and exact convexity without
further refinement limits at the arena level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open RankCircuits Spectrum Bell Timbre Set Filter Topology

lemma Bell.buy_prod {p : Nat.Primes} {A : Type}
    [CommRing A] [Algebra (Cp p) A] {b : Bell p A}
    {ι : Type*} {s : Finset ι} {f : ι → Bell p A} {r : ι → ℝ}
    (h : ∀ i ∈ s, b * f i ≤ b * cash (r i)) :
    b * ∏ i ∈ s, f i ≤ b * cash (∑ i ∈ s, r i) := by
  rw [le_mul_cash_iff, mul_assoc, ← Finset.sum_neg_distrib, cash_sum,
    ← Finset.prod_mul_distrib]
  exact Absorbs.prod fun i hi => by rw [Absorbs, ← mul_assoc, ← le_mul_cash_iff]; exact h i hi

namespace Courier.Concert

-- Cache often-used typeclass paths.
abbrev sigRing (p : Nat.Primes) (α : Type) : CommRing (α → Cp p) := inferInstance
abbrev sigAdd (p : Nat.Primes) (α : Type) : AddCommGroup (α → Cp p) := inferInstance
abbrev sigAlg (p : Nat.Primes) (α : Type) : Algebra (Cp p) (α → Cp p) := inferInstance
abbrev sigMod (p : Nat.Primes) (α : Type) : Module (Cp p) (α → Cp p) := inferInstance
attribute [local instance 2000] sigRing sigAdd sigAlg sigMod

abbrev spot (x : ℝ) : Base := Scene.xy x 0
abbrev Wd (p : Nat.Primes) := Word scene (Cp p)
abbrev Probe (p : Nat.Primes) := ATest scene (Cp p)
abbrev ListP (p : Nat.Primes) (α : Type) := Multiset (Probe p α)
abbrev Sound (p : Nat.Primes) (α : Type) := Bell p (α → Cp p)

lemma spot_zero : spot 0 = 0 := rfl
lemma spot_add (x y : ℝ) : spot (x+y) = spot x + spot y := by
  simp [spot, Scene.xy, ← WithLp.toLp_add]
lemma spot_sub (x y : ℝ) : spot (x-y) = spot x - spot y := by
  rw [eq_sub_iff_add_eq, ← spot_add, sub_add_cancel]

variable {p : Nat.Primes} {α β : Type}

abbrev song (w : Wd p α) := Term.ofWord id w

lemma song_map (w : Wd p α) (f : β → α) :
    song (w.map f) = (song w).map (pullAlg _ f) := by
  rw [song, Term.ofWord_map, song, Term.map_ofWord]
  rfl

/-- Record each leaf. -/
def rack (x : ℝ) : Wd p α → Sound p α
| .leaf a => record p a (loc (spot x))
| .add v w | .mul v w => rack x v * rack x w
| .cut _ _ _ w => rack x w

lemma pull_rack (f : β → α) (x : ℝ) (w : Wd p α) :
    pull p f (rack x w) = rack x (w.map f) := by
  induction w <;> simp only [rack, Word.map, pull_record, map_mul, *]

lemma slide_rack (d x : ℝ) (w : Wd p α) :
    slide (spot d) (rack x w) = rack (x + d) w := by
  induction w <;> simp only [rack, map_mul, slide_record, shift_loc, spot_add, *]

lemma absorbs_rack {b : Sound p α} {x : ℝ} {w : Wd p α}
    {P : (α → Cp p) → Prop} (hw : w.All P)
    (h : ∀ f, P f → b.Absorbs (record p f (scene.core x))) :
    b.Absorbs (rack x w) := by
  induction w with
  | leaf => exact h _ hw
  | add _ _ i j | mul _ _ i j => exact (i hw.1).mul (j hw.2)
  | cut _ _ _ _ i => exact i hw

section
variable [Finite α]

lemma stock_rack (x : ℝ) (w : Wd p α) : (rack x w).Stock := by
  induction w with
  | leaf => exact stock_record ..
  | add _ _ i j | mul _ _ i j => exact i.mul j
  | cut _ _ _ _ i => exact i

lemma upper_rack [Chime.API] (x : ℝ) (w : Wd p α) : (rack x w).Upper := by
  induction w with
  | leaf => exact upper_record ..
  | add _ _ i j | mul _ _ i j => exact i.mul j
  | cut _ _ _ _ i => exact i

lemma live_of_record {b : Sound p α} {x : Base} {f : α → Cp p}
    (h : b.Absorbs (record p f (loc x))) : b.Live x f := by
  obtain ⟨r,hr⟩ := (Set.finite_range (fun a => ‖f a‖)).bddAbove
  refine ⟨-r, h.mono (tap_le_record p _ _ _ _ (fun _ _ => id) ?_)⟩
  intro i
  rw [neg_neg]
  exact (hr (mem_range_self i)).trans (by linarith [Real.add_one_le_exp r])

lemma song_live {b : Sound p α} {x : ℝ} {w : Wd p α} (h : b.Absorbs (rack x w)) :
    (song w).All (b.Live (spot x)) := by
  induction w with
  | leaf => exact live_of_record h
  | add v w i j | mul v w i j =>
    exact ⟨i (h.mono (le_mul_of_one_le_right' (stock_rack x w).pos)),
      j (h.mono (le_mul_of_one_le_left' (stock_rack x v).pos))⟩
  | cut _ _ _ _ i => exact i h

end

abbrev seats (t : Probe p α) := rack t.center t.word

private abbrev key (t : Probe p α) := spot t.center

variable [Timbre]

/-- Model clearance of this probe with a specified profile. -/
abbrev tuned (b : Sound p α) (t : Probe p α) (h d : ℝ) : Prop :=
  Clears (model b (spot t.center)) t.F t.U h d
    (play b (spot t.center) (song t.word))

/-- A constant test on a subcell. -/
private def pipe (t : Probe p α) (V : Set t.F.M) (hV : IsCell V) (r : ℝ) :=
  test p (key t) ((song t.word).cut t.F V hV) r

omit [Timbre] in
private lemma avoids {t : Probe p α} {V : Set t.F.M} (h : V ⊆ t.U) : 0 ∉ V := by
  obtain ⟨j, hj⟩ := t.window.bounded
  exact fun hv => j.pos.not_gt (by exact (hj (h hv)).1)

private lemma tuned_iff [Finite α] {b : Sound p α} {t : Probe p α}
    (hs : b.Absorbs (seats t)) (h d : ℝ) :
    tuned b t h d ↔
      ∀ V : Set t.F.M, V ⊆ t.U → ∀ (hV : IsCell V) (r),
        (∀ q ∈ V, r ≤ h + d*q.fst) → b.Absorbs (pipe t V hV r) :=
  forall_congr' fun _ => forall_congr' fun sub => forall_congr' fun hv =>
    forall_congr' fun _ => forall_congr' fun _ =>
      (absorbs_test_cut_iff (song_live hs) _ hv (avoids sub) _).symm

private abbrev size (n : ℕ) : ℝ := 1 / (n+1:ℝ)

private def mesh (t : Probe p α) (n : ℕ) :
    Bands t.F t.window.bounded.choose (size n) := Bands.seq _ _ n

private def topPipe (t : Probe p α) (n : ℕ) (j : Band) :=
  pipe t _ (t.window.cell.inter (t.F.slab_cell j)) (topTest (size n) t.h t.d j)

private def top (t : Probe p α) (n : ℕ) :=
  seats t * ∏ j ∈ (mesh t n).t, topPipe t n j

private lemma pull_topPipe (f : β → α) (t : Probe p α) (n j) :
    pull p f (topPipe t n j) = topPipe (t.pull f) n j := by
  unfold topPipe pipe pull
  rw [send_test, Term.map, ← song_map]
  rfl

private lemma slide_topPipe (d : ℝ) (t : Probe p α) (n j) :
    slide (spot d) (topPipe t n j) = topPipe (t.shift d) n j := by
  unfold topPipe pipe key
  rw [slide_test, ← spot_add]
  rfl

private lemma pull_top (f : β → α) (t : Probe p α) (n) :
    pull p f (top t n) = top (t.pull f) n := by
  simp only [top, seats, map_mul, pull_rack, map_prod, pull_topPipe]
  rfl

private lemma slide_top (d : ℝ) (t : Probe p α) (n) :
    slide (spot d) (top t n) = top (t.shift d) n := by
  simp only [top, seats, map_mul, slide_rack, map_prod, slide_topPipe]
  rfl

private lemma mix_top {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (t : Probe p α) (h d : ℝ) (n : ℕ) :
    Mix s (top t n) (top {t with h, d} n)
      (top {t with h := (1-s)*t.h + s*h, d := (1-s)*t.d + s*d} n) := by
  have δ : 0 ≤ size n := by unfold size; positivity
  refine (Mix.refl (seats t)).mul (Mix.prod fun j _ => ?_)
  have k := mix_test p
    ((song t.word).cut t.F _ (t.window.cell.inter (t.F.slab_cell j)))
    hs (key t) (key t) (topTest_mix δ hs t.h t.d h d j)
  rw [← add_smul, sub_add_cancel, one_smul] at k
  exact k

variable [Finite α] {b : Sound p α} {t : Probe p α}

private lemma top_seats (t : Probe p α) (n) : (top t n).Absorbs (seats t) :=
  (stock_rack ..).absorbs.mul_right _

private lemma top_absorbs {n : ℕ} {j} (hj : j ∈ (mesh t n).t) :
    (top t n).Absorbs (topPipe t n j) := by
  classical
  rw [top, ← Finset.mul_prod_erase _ _ hj, ← mul_assoc]
  apply Absorbs.mul_right
  apply test_twice
  exact song_live (stock_rack ..).absorbs

private lemma stock_top (t : Probe p α) (n) : (top t n).Stock := by
  have p : 1 ≤ top t n := one_le_mul (stock_rack ..).pos
    (Finset.one_le_prod fun _ _ => test_pos ..)
  exact ⟨p, ((top_seats t n).mul (Absorbs.prod fun _ hj => top_absorbs hj)).eq p⟩

private lemma tuned_top (t : Probe p α) (n) : tuned (top t n) t t.h t.d := by
  refine (mesh t n).clears t.window.cell t.window.bounded.choose_spec fun j hj => ?_
  exact (absorbs_test_cut_iff (song_live (top_seats t n)) _
    (t.window.cell.inter (t.F.slab_cell j)) (avoids inter_subset_left) _).mp
    (top_absorbs hj)

/-- Price to lift precisely from one profile to another. -/
@[expose]
def raise (t : Probe p α) (a c : ℝ) := t.F.mass t.U * a + t.F.moment t.U * c

private def toll (t : Probe p α) (a c : ℝ) (n : ℕ) :=
  raise t a c + (2 * (|t.d| + |t.d-c|) * t.F.mass t.U) * size n

omit [Timbre] [Finite α] in
private lemma tendsto_toll (t : Probe p α) (a c) :
    Tendsto (toll t a c) atTop (𝓝 (raise t a c)) := by
  have lim : Tendsto size atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  unfold toll
  simpa only [mul_zero, add_zero] using
    (lim.const_mul (2 * (|t.d| + |t.d-c|) * t.F.mass t.U)).const_add (raise t a c)

private lemma buy_top (hs : b.Absorbs (seats t))
    {a c : ℝ} (nn : ∀ q ∈ t.U, 0 ≤ a+c*q.fst)
    (h : tuned b t (t.h-a) (t.d-c)) (n) :
    b * top t n ≤ b * cash (toll t a c n) := by
  have δ : 0 ≤ size n := by unfold size; positivity
  have le := (mesh t n).charge_le δ t.window t.h t.d a c nn
  rw [top, ← mul_assoc, hs.eq (stock_rack ..).pos]
  refine (buy_prod ?_).trans (mul_le_mul_right (cash_le le) b)
  intro j hj
  exact test_cost (song_live hs) t.F (t.window.cell.inter (t.F.slab_cell j))
    (avoids inter_subset_left)
    (h _ inter_subset_left (t.window.cell.inter (t.F.slab_cell j)) _
      (fun _ hq => (mesh t n).base_le _ _ hj hq.2)) _

private lemma exists_settles_top (t : Probe p α) :
    ∃ a, Settles atTop (top t) a := by
  apply exists_settles
  intro ε hε
  have l : raise t 0 0 < ε := by simpa [raise]
  refine ⟨{n | toll t 0 0 n < ε}, (tendsto_toll ..).eventually (gt_mem_nhds l), ?_⟩
  intro n hn m _
  have k := buy_top (top_seats t m) (a := 0) (c := 0) (by simp)
    (by simpa only [sub_zero] using tuned_top t m) n
  exact (le_mul_of_one_le_left' (stock_top t m).pos).trans
    (k.trans (mul_le_mul_right (cash_le (show toll t 0 0 n < ε from hn).le) _))

/-- The affine-profile test. -/
def chord (t : Probe p α) := (exists_settles_top t).choose

private lemma settles_top (t : Probe p α) :
    Settles atTop (top t) (chord t) := (exists_settles_top t).choose_spec

lemma pull_chord [Finite β] (f : β → α) (t : Probe p α) :
    pull p f (chord t) = chord (t.pull f) :=
  ((settles_top t).send (pullAlg _ f)).eq (settles_top _) (.of_forall (pull_top f t))

lemma slide_chord (d) (t : Probe p α) :
    slide (spot d) (chord t) = chord (t.shift d) :=
  ((settles_top t).slide (spot d)).eq (settles_top _) (.of_forall (slide_top d t))

lemma mix_chord {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (t : Probe p α) (h d : ℝ) :
    Mix s (chord t) (chord {t with h, d})
      (chord {t with h := (1-s)*t.h + s*h, d := (1-s)*t.d + s*d}) :=
  (settles_top t).mix (settles_top _) (settles_top _) (.of_forall (mix_top hs t h d))

lemma stock_chord (t : Probe p α) : (chord t).Stock :=
  (settles_top t).stock (.of_forall (stock_top t))

lemma tuned_of_chord (h : b.Absorbs (chord t)) : tuned b t t.h t.d := by
  have k {a} (ha : ∀ n, (top t n).Absorbs a) : b.Absorbs a :=
    h.trans (stock_chord t).pos
      ((settles_top t).absorbs (Settles.const a) (.of_forall ha))
  rw [tuned_iff (k (top_seats t))]
  intro V sub hv r hr
  exact k fun n => (tuned_iff (top_seats t n) _ _).mp (tuned_top t n) V sub hv r hr

lemma buy_chord (hs : b.Absorbs (seats t))
    {a c : ℝ} (nn : ∀ q ∈ t.U, 0 ≤ a+c*q.fst)
    (h : tuned b t (t.h-a) (t.d-c)) :
    b * chord t ≤ b * cash (raise t a c) :=
  ((Settles.const b).mul (settles_top t)).le
    ((Settles.const b).mul (Settles.cash (tendsto_toll t a c)))
    (.of_forall (buy_top hs nn h))

lemma upper_chord [Chime.API] (t : Probe p α) : (chord t).Upper := by
  obtain ⟨a, ha, h⟩ := Clears.exists_lower
    (model (seats t) (spot t.center)) t.F t.window t.h t.d
    (play (seats t) (spot t.center) (song t.word))
  apply (upper_rack t.center t.word).of_pays
  have s := stock_rack t.center t.word
  refine ⟨raise t a 0, (le_mul_of_one_le_left' s.pos).trans
    (buy_chord s.absorbs (by simp [ha]) ?_)⟩
  rw [sub_zero]
  exact h

/-- Affine-test multiset. -/
def chords (ts : ListP p α) := (ts.map chord).prod

lemma chords_zero : chords (0 : ListP p α) = 1 := by simp [chords]
lemma chords_singleton (t : Probe p α) : chords {t} = chord t := by simp [chords]
lemma chords_add (ts us : ListP p α) :
    chords (ts + us) = chords ts * chords us := by simp [chords]
lemma chords_cons (t : Probe p α) (ts : ListP p α) :
    chords (t ::ₘ ts) = chord t * chords ts := by simp [chords]

lemma chords_pull [Finite β] (ts : ListP p α) (f : β → α) :
    chords (ts.map (ATest.pull f)) = pull p f (chords ts) := by
  induction ts using Multiset.induction_on with
  | empty => simp [chords_zero]
  | cons t ts ih => rw [Multiset.map_cons, chords_cons, chords_cons, map_mul, ih, pull_chord]

lemma chords_shift (ts : ListP p α) (d) :
    chords (ts.map (ATest.shift d)) = slide (spot d) (chords ts) := by
  induction ts using Multiset.induction_on with
  | empty => simp [chords_zero]
  | cons t ts ih => rw [Multiset.map_cons, chords_cons, chords_cons, map_mul, ih, slide_chord]

lemma mix_chords {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    {ts us ws : ListP p α} (h : ATest.Mix s ts us ws) :
    Mix s (chords ts) (chords us) (chords ws) := by
  induction h with
  | refl => exact .refl _
  | add _ _ i j => rw [chords_add, chords_add, chords_add]; exact i.mul j
  | test => simp only [chords_singleton]; exact mix_chord hs _ _ _

lemma stock_chords (ts : ListP p α) : (chords ts).Stock := by
  induction ts using Multiset.induction_on with
  | empty => rw [chords_zero]; exact stock_one
  | cons t ts ih => rw [chords_cons]; exact (stock_chord t).mul ih

lemma upper_chords [Chime.API] (ts : ListP p α) : (chords ts).Upper := by
  induction ts using Multiset.induction_on with
  | empty => rw [chords_zero]; exact upper_one
  | cons t ts ih => rw [chords_cons]; exact (upper_chord t).mul ih

lemma chords_absorbs {ts : ListP p α} (ht : t ∈ ts) :
    (chords ts).Absorbs (chord t) := by
  obtain ⟨_, rfl⟩ := Multiset.exists_cons_of_mem ht
  rw [chords_cons]
  exact (stock_chord t).absorbs.mul_right _

end Courier.Concert
end OAI.NumberTheory.BSD.C02
