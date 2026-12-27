module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Gaps


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open P3.Stars P4

section

open Real
variable (s : Scene)

def tiers := ⌈log (s.g.T ^ 2) / log 2⌉₊

lemma tiers_lb : s.g.T ^ 2 ≤ 2 ^ s.tiers := by
  have p : 0 < s.g.T := s.g.pos
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow 2,
    ← div_le_iff₀ (log_pos (by norm_num))]
  exact Nat.le_ceil _

lemma tiers_ub : 2 ^ s.tiers ≤ 2 * s.g.T ^ 2 := by
  have p : 0 < s.g.T := s.g.pos
  have h : 0 ≤ log (s.g.T ^ 2) / log 2 :=
    div_nonneg (log_nonneg (one_le_pow₀ s.g.one_le)) (log_nonneg (by norm_num))
  have l : (s.tiers : ℝ) - 1 ≤ _ := sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one h).le
  rw [le_div_iff₀ (log_pos (by norm_num))] at l
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_pow, Real.log_mul (by positivity) (by positivity)]
  linarith

def groups (k m : ℕ) := if m ≤ s.tiers then 2^m else k

lemma counts {B : ℝ} (b : 0 ≤ B) {k : ℕ} (h : (k:ℝ) ≤ B * pace s.g.T) (m) :
    (s.groups k m : ℝ) ≤ (1 + B) * 2^m := by
  rw [groups]
  split
  · push_cast; exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right b)
  · next hi =>
    have low : pace s.g.T ≤ 2 ^ m := by
      rw [pace,abs_of_pos s.g.pos]
      have : 2 ^ s.tiers ≤ (2:ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (le_of_not_ge hi)
      nlinarith [s.tiers_lb,s.g.large]
    exact h.trans (mul_le_mul (by linarith) low (pace_pos _).le (by positivity))

end

namespace Path.Watch

variable {s : Scene} {k : ℕ} {p : Page} {w : s.Path k}
  (t : w.Watch p)

def dy (m n : ℕ) : Fin (2^m) :=
  ((s.line p).cover (pow_pos (by decide) m) (t.line n)).choose

lemma pos (m n : ℕ) : t.tick n ∈ ((s.line p).part (t.dy m n)).set :=
  ((s.line p).cover (pow_pos (by decide) m) (t.line n)).choose_spec

def color (m n : ℕ) : ℕ :=
  if m ≤ s.tiers then t.dy m (n+2) else n

lemma color_mono (m) : Monotone (t.color m) := by
  intro a b h
  unfold color
  split
  · exact (s.line p).stays (t.pos ..) (t.pos ..) (t.mono (by omega))
  · exact h

lemma color_lt (m) {n} (h : n < k-1) :
    t.color m n < s.groups (k-1) m := by
  rw [color,groups]; split
  · exact Fin.isLt _
  · exact h

lemma hit (m b) : ∃ n, k-1 ≤ n ∨ b ≤ t.color m n := ⟨k-1,.inl le_rfl⟩

def start (m b) := Nat.find (t.hit m b)

lemma reaches {m b n} : t.start m b ≤ n ↔ k-1 ≤ n ∨ b ≤ t.color m n :=
  ⟨fun h => (Nat.find_spec (t.hit m b)).imp
    (fun l => l.trans h) (fun l => l.trans (t.color_mono _ h)),Nat.find_min' (t.hit m b)⟩

def rep (m n : ℕ) := t.start m (t.color m n)

lemma le (m n : ℕ) : t.rep m n ≤ n :=
  t.reaches.mpr (.inr le_rfl)

lemma equal (m) {n} (h : n ≤ k-1) : t.color m (t.rep m n) = t.color m n :=
  (t.color_mono _ (t.le ..)).antisymm
    ((t.reaches.mp le_rfl).elim (fun e => t.color_mono _ (h.trans e)) id)

lemma last {m} (gt : s.tiers < m) {n} (h : n ≤ k-1) : t.rep m n = n := by
  simpa [color,gt.not_ge] using t.equal m h

lemma cap (m b) : t.start m b ≤ k-1 := t.reaches.mpr (.inl le_rfl)

lemma start_mono (m) : Monotone (t.start m) :=
  fun _ _ le => t.reaches.mpr ((t.reaches.mp le_rfl).imp_right (le.trans ·))

lemma aligns (m) {x y} (e : t.color (m+1) x = t.color (m+1) y) :
    t.color m x = t.color m y := by
  by_cases lo : m+1 ≤ s.tiers
  · rw [color,color, _root_.ite_eq_left lo,_root_.ite_eq_left lo] at e
    have ey : t.dy (m+1) (x+2) = t.dy (m+1) (y+2) := Fin.ext e
    obtain ⟨i,h,-⟩ := (s.line p).parent (pow_succ 2 m) (t.dy (m+1) (y+2))
    have x' := t.pos (m+1) (x+2)
    rw [ey] at x'
    have u := (s.line p).unique (t.pos ..) (h x')
    have v := (s.line p).unique (t.pos ..) (h (t.pos ..))
    simp [color,show m ≤ s.tiers by omega,u,v]
  · rw [color,color, _root_.ite_eq_right lo,_root_.ite_eq_right lo] at e
    rw [e]

lemma nests (m) {n} (h : n ≤ k-1) : t.rep m (t.rep (m+1) n) = t.rep m n :=
  congrArg (t.start m) (t.aligns m (t.equal _ h))

lemma sum (m) {R : Type*} [Ring R] (f g : ℕ → R) :
    ∑ n ∈ Finset.range (k-1), (f n - f (n+1)) * g (t.rep m n) =
      ∑ b ∈ Finset.range (s.groups (k-1) m),
        (f (t.start m b) - f (t.start m (b+1))) * g (t.start m b) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ hn =>
    Finset.mem_range.mpr (t.color_lt m (Finset.mem_range.mp hn)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have tel : ∑ n ∈ Finset.Ico (t.start m b) (t.start m (b+1)), (f n - f (n+1)) =
      f (t.start m b) - f (t.start m (b+1)) := by
    rw [Finset.sum_Ico_eq_sub _ (t.start_mono m (Nat.le_succ b)),Finset.sum_range_sub',Finset.sum_range_sub']
    abel
  rw [← tel,Finset.sum_mul]
  have h (n) : n ∈ Finset.Ico (t.start m b) (t.start m (b+1)) ↔
      n ∈ Finset.range (k-1) ∧ t.color m n = b := by
    rw [Finset.mem_Ico,Finset.mem_range, ← not_le,t.reaches,t.reaches]
    omega
  exact Finset.sum_congr (by ext; rw [Finset.mem_filter,h]) (fun n hx => by rw [rep,((h n).mp hx).2])

def compare (m n : ℕ) : s.Belt where
  lo := t.tick (t.rep m n + 2)
  hi := t.tick (n+2)
  lower := (t.range _).1
  upper := (t.range _).2
  le := t.mono (Nat.add_le_add_right (t.le m n) _)

def stamp {A : s.Region} (sub : A.set ⊆ (w.trace p).set)
    (m n : ℕ) : Booth.Stamp A where
  i := w.r (n+2)
  r := w.r (t.rep m n + 2)
  belt := t.compare m n
  wi := sub.trans (w.wet ..)
  wr := sub.trans (w.wet ..)
  left := sub.trans (t.include_tick _ _ ⟨(t.compare _ _).le,le_rfl⟩)
  right := sub.trans (t.include_tick _ _ ⟨le_rfl,(t.compare _ _).le⟩)

lemma narrow {m} (lo : m ≤ s.tiers) {n} (lt : n ≤ k-1) :
    (t.compare m n).width ≤ s.g.T / 2^m := by
  have e : t.dy m (t.rep m n + 2) = t.dy m (n+2) :=
    Fin.ext (by simpa [color,lo] using t.equal m lt)
  let u := (s.line p).part (t.dy m (n+2))
  have r : (t.compare m n).width ≤ u.width :=
    sub_le_sub (u.bound (t.pos ..)).2 (u.bound (by dsimp only [u]; rw [← e]; exact t.pos ..)).1
  refine r.trans ?_
  rw [Strip.width_part,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by linarith [s.width p,s.g.pos]) (by positivity)

lemma decay {m} (lo : m ≤ s.tiers) {n} (lt : n ≤ k-1) :
    (t.compare m n).δ ≤ 14000000 * (1/2)^(m+1) := by
  have b : s.g.T⁻¹ ≤ (2*s.g.T)/2^m := by
    rw [← one_div, div_le_div_iff₀ s.g.pos (by positivity),one_mul,mul_assoc,← sq]
    exact (pow_le_pow_right₀ (by norm_num) lo).trans s.tiers_ub
  apply le_of_mul_le_mul_left _ s.g.pos
  calc
    _ ≤ 1000000 * (3 * s.g.T⁻¹ + (t.compare m n).width) := (t.compare m n).excess
    _ ≤ 1000000 * (3 * ((2*s.g.T)/2^m) + s.g.T/2^m) := by
      gcongr
      exact t.narrow lo lt
    _ = _ := by rw [pow_succ,one_div,inv_pow]; ring

end Path.Watch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
