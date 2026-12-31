module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Bar

/-!
# Alias calculus

Every sequence here is along-home. A sequence of bar coefficients
aliases a sequence of signal coefficients if their costs/sizes are
acceptable and after realization the two agree up to acceptable
complex error at depth p. Depth-p error means even after division
by η^p the error is affordable.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter

structure Ledger (D : Hub) where
  book : Subring (ℕ → D.R)
  proper {x} (h : x ∈ book) : ∀ᶠ k in home.f, Proper D k (x k)
  germ {x y} : x ∈ book → x =ᶠ[home.f] y → y ∈ book
  wheel {i} : Wheel i → (fun k => (i k : D.R)) ∈ book
  eta (k : ℕ) : D.Rˣ
  entry : (fun k => (eta k).val) ∈ book
  invert : (fun k => (eta k)⁻¹.val) ∈ book
  cheap : home.N 0.82 (fun k => ‖D.active (eta k)‖)
  sane : home.M 0.835 (fun k => ‖D.active ((eta k)⁻¹).val‖)

variable {D : Hub} (L : Ledger D)

abbrev Room (x : ℕ → ℂ) := Budget (home.scale 0.813) x

lemma Room.pow {x} (h : Room x) (n : ℕ) : Room (fun k => x k ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

structure Small (x : ℕ → D.R) : Prop where
  known : x ∈ L.book
  room : Room (fun k => D.active (x k))

namespace Small

lemma zero : Small L (fun _ => 0) := ⟨L.book.zero_mem,.const _⟩
lemma one : Small L (fun _ => 1) := ⟨L.book.one_mem,.const _⟩
lemma eta : Small L (fun k => (L.eta k).val) := ⟨L.entry,L.cheap.m⟩

lemma wheel {i} (h : Wheel i) : Small L (fun k => (i k : D.R)) where
  known := L.wheel h
  room := by
    change home.M 0.813 (fun k => ‖D.active (i k)‖)
    simp only [map_natCast, Complex.norm_natCast]
    exact (Run.M.self.weaken (by norm_num : (0.812:ℝ) ≤ 0.813)).lower
      (h.mono fun _ a => ⟨by positivity,a⟩)

variable {L} {x y : ℕ → D.R}

lemma add (h : Small L x) (e : Small L y) : Small L (fun k => x k + y k) :=
  ⟨L.book.add_mem h.known e.known, by simp only [map_add]; exact h.room.add e.room⟩

lemma neg (h : Small L x) : Small L (fun k => -x k) :=
  ⟨L.book.neg_mem h.known, by simp only [map_neg]; exact h.room.neg⟩

lemma mul (h : Small L x) (e : Small L y) : Small L (fun k => x k * y k) :=
  ⟨L.book.mul_mem h.known e.known, by simp only [map_mul]; exact h.room.mul e.room⟩

lemma congr (h : Small L x) (e : x =ᶠ[home.f] y) : Small L y :=
  ⟨L.germ h.known e,h.room.congr (e.mono fun _ a => congrArg _ a)⟩

end Small

namespace Ledger

/-- Depth unit. -/
abbrev tick (p : ℕ) (k : ℕ) := L.eta k ^ p

abbrev rate (k) := D.active (L.eta k).val
abbrev back (k) := D.active (L.eta k)⁻¹.val

lemma tick_small (p) : Small L (fun k => (L.tick p k).val) := by
  induction p with
  | zero => simp only [tick,pow_zero,Units.val_one]; exact .one _
  | succ p ih => simp only [tick,pow_succ]; exact ih.mul (.eta _)

lemma untick (p) : (fun k => (L.tick p k)⁻¹.val) ∈ L.book := by
  simp only [tick,←inv_pow,Units.val_pow_eq_pow_val]
  exact L.book.pow_mem L.invert p

lemma room : Room L.rate := (Small.eta L).room

lemma pay (p) (k) : L.rate k ^ p * L.back k ^ p = 1 := by
  rw [← mul_pow,rate,back,← map_mul,Units.mul_inv,map_one,one_pow]

end Ledger

def Error (p : ℕ) (x : ℕ → ℂ) := Room (fun k => L.back k ^ p * x k)

namespace Error

lemma zero (p) : Error L p (fun _ => 0) := by
  simp only [Error,mul_zero]; exact .const _

variable {p q : ℕ}

lemma tick : Error L p (fun k => D.active (L.tick p k).val) :=
  (Budget.const 1).congr (.of_forall fun k => by
    dsimp only [Ledger.tick]
    rw [Units.val_pow_eq_pow_val,map_pow]
    exact ((mul_comm ..).trans (L.pay ..)).symm)

lemma of_N {x} (h : home.N 0.835 (fun k => ‖x k‖)) : Error L p x := by
  change home.M 0.813 (fun k => ‖L.back k ^ p * x k‖)
  simp only [norm_mul,norm_pow]
  exact ((L.sane.pow p).mn h).m

variable {L} {x y : ℕ → ℂ}

lemma add (h : Error L p x) (g : Error L p y) : Error L p (fun k => x k + y k) := by
  simp only [Error,mul_add]
  exact Budget.add h g

lemma neg (h : Error L p x) : Error L p (fun k => -x k) := by
  simp only [Error,mul_neg]
  exact Budget.neg h

lemma mul (h : Error L p x) (g : Room y) : Error L p (fun k => x k * y k) := by
  simp only [Error,← mul_assoc]
  exact Budget.mul h g

lemma congr (h : Error L p x) (e : x =ᶠ[home.f] y) : Error L p y :=
  Budget.congr h (e.mono fun _ a => congrArg _ a)

lemma weaken (h : Error L q x) (l : p ≤ q) : Error L p x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ((Room.pow L.room d).mul h).congr (.of_forall fun k => ?_)
  beta_reduce
  rw [add_comm p d,pow_add,mul_assoc,←mul_assoc,L.pay,one_mul]

lemma room (h : Error L p x) : Room x := by
  simpa only [Error,pow_zero,one_mul] using h.weaken (Nat.zero_le p)

lemma tiny (h : Error L 1 x) : home.N 0.82 (fun k => ‖x k‖) := by
  have m : home.M 0.813 (fun k => ‖L.back k * x k‖) := by
    unfold Error at h
    simp only [pow_one] at h; exact h
  refine (L.cheap.nm (m.weaken (by norm_num))).congr (.of_forall fun k => ?_)
  have a : L.rate k * L.back k = 1 := by simpa using L.pay 1 k
  change ‖L.rate k‖ * _ = _
  rw [←norm_mul,←mul_assoc,a,one_mul]

end Error

/-- Alias at depth p. -/
structure Alias (p : ℕ) (X : ∀ k, Bar D k) (s : ∀ k, Sig D k) : Prop where
  known : Small L (fun k => (X k).2)
  word : ∀ᶠ k in home.f, (X k).1 = (s k).1
  error : Error L p (fun k => actual D k (X k) - (s k).2)

/-- Pure tone. -/
abbrev Ledger.pitch (L : Ledger D) (p k : ℕ) : Bar D k := (0, (L.tick p k).val)

/-- Error extracted at depth p. -/
abbrev Ledger.part (L : Ledger D) (p : ℕ) {k} (X : Bar D k) :=
  (L.tick p k)⁻¹.val * X.2

variable {L} {p : ℕ}

lemma Ledger.cast_part (L : Ledger D) (p) {k} (X : Bar D k) (h : X.1 = 0) :
    doubled D k (L.part p X) * L.pitch p k = X := by
  apply Prod.ext
  · exact (mul_zero _).trans h.symm
  · change (_ * X.2) * (L.tick p k).val = _
    rw [mul_comm,← mul_assoc,Units.mul_inv,one_mul]

namespace Alias

variable {X Y : ∀ k, Bar D k} {s t : ∀ k, Sig D k}

lemma room (h : Alias L p X s) : Room (fun k => (s k).2) :=
  (h.known.room.sub h.error.room).congr (.of_forall fun k =>
    sub_sub_cancel (actual D k (X k)) _)

lemma build (hx : (fun k => (X k).2) ∈ L.book)
    (hw : ∀ᶠ k in home.f, (X k).1 = (s k).1)
    (he : Error L p (fun k => actual D k (X k) - (s k).2))
    (hr : Room (fun k => (s k).2)) :
    Alias L p X s :=
  ⟨⟨hx,(he.room.add hr).congr (.of_forall fun _ => sub_add_cancel ..)⟩,hw,he⟩

lemma hit (h : Small L (fun k => (X k).2)) :
    Alias L p X (fun k => strike D k (X k)) :=
  ⟨h,.of_forall fun _ => rfl,(Error.zero ..).congr (.of_forall fun _ => (sub_self _).symm)⟩

lemma doubled {x} (h : Small L x) :
    Alias L p (fun k => Pit.doubled D k (x k)) (fun k => signed D k (x k)) :=
  hit h

lemma zero : Alias L p (fun _ => 0) (fun _ => 0) := by
  simpa only [map_zero] using (doubled (p := p) (Small.zero L))

lemma one : Alias L p (fun _ => 1) (fun _ => 1) := by
  simpa only [map_one] using (doubled (p := p) (Small.one L))

lemma wheel {i} (h : Wheel i) :
    Alias L p (fun k => i k) (fun k => i k) := by
  simpa only [map_natCast] using (doubled (p := p) (Small.wheel L h))

lemma pitch (L : Ledger D) : Alias L p (L.pitch p) (fun _ => 0) :=
  ⟨L.tick_small p,.of_forall fun _ => rfl,
    (Error.tick L).congr (.of_forall fun _ => (sub_zero _).symm)⟩

lemma congr (h : Alias L p X s)
    (e : ∀ᶠ k in home.f, X k = Y k) (d : ∀ᶠ k in home.f, s k = t k) :
    Alias L p Y t :=
  ⟨h.known.congr (e.mono fun _ a => congrArg _ a),
    (h.word.and (e.and d)).mono (fun _ ⟨w,b,c⟩ => by rw [←b,←c]; exact w),
    h.error.congr ((e.and d).mono fun _ ⟨b,c⟩ => by beta_reduce; rw [b,c])⟩

lemma signal (h : Alias L p X s) (e : ∀ᶠ k in home.f, s k = t k) :
    Alias L p X t :=
  h.congr (.of_forall fun _ => rfl) e

lemma add (h : Alias L p X s) (g : Alias L p Y t) :
    Alias L p (fun k => X k + Y k) (fun k => s k + t k) :=
  ⟨h.known.add g.known,
    (h.word.and g.word).mono (fun _ ⟨a,b⟩ => congrArg₂ (· + ·) a b),
    (h.error.add g.error).congr (.of_forall fun _ => by
      simp only [map_add,Prod.snd_add]; ring)⟩

lemma neg (h : Alias L p X s) : Alias L p (fun k => -X k) (fun k => -s k) :=
  ⟨h.known.neg,h.word.mono (fun _ a => congrArg Neg.neg a),
    h.error.neg.congr (.of_forall fun _ => by simp only [map_neg,Prod.snd_neg]; ring)⟩

lemma sub (h : Alias L p X s) (g : Alias L p Y t) :
    Alias L p (fun k => X k - Y k) (fun k => s k - t k) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

lemma mul (h : Alias L p X s) (g : Alias L p Y t) :
    Alias L p (fun k => X k * Y k) (fun k => s k * t k) :=
  have r : Room (fun k => actual D k (Y k)) := g.known.room
  ⟨h.known.mul g.known,
    (h.word.and g.word).mono (fun _ ⟨a,b⟩ => congrArg₂ (· * ·) a b),
    ((h.error.mul r).add (g.error.mul h.room)).congr (.of_forall fun _ => by
      simp only [map_mul,Prod.snd_mul]; ring)⟩

lemma weaken {q : ℕ} (h : Alias L q X s) (l : p ≤ q) :
    Alias L p X s :=
  ⟨h.known,h.word,h.error.weaken l⟩

lemma sum {I : Type} [Fintype I] {X : I → (k : ℕ) → Bar D k}
    {s : I → (k : ℕ) → Sig D k}
    (h : ∀ i, Alias L p (X i) (s i)) :
    Alias L p (fun k => ∑ i, X i k) (fun k => ∑ i, s i k) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i t a r => simp only [Finset.sum_insert a]; exact (h i).add r

lemma blank (h : Alias L p X (fun _ => 0)) :
    Error L p (fun k => D.active (X k).2) :=
  h.error.congr (.of_forall fun _ => sub_zero _)

lemma part (h : Alias L p X (fun _ => 0)) :
    Small L (fun k => L.part p (X k)) where
  known := L.book.mul_mem (L.untick p) h.known.known
  room :=
    (Budget.congr h.blank (.of_forall fun _ => by
      dsimp only [Ledger.part, Ledger.tick, Ledger.back]
      rw [map_mul, ←inv_pow, Units.val_pow_eq_pow_val, map_pow]))

lemma balances {x : ℕ → D.R}
    (h : Alias L 1 (fun k => Pit.doubled D k (x k) - X k) (fun _ => 0)) :
    ∃ z, Small L z ∧ home.N 0.82 (fun k => ‖D.active (z k)‖) ∧
      ∀ᶠ k in home.f, balance (X k) = D.red k (z k) := by
  refine ⟨_,h.known,h.blank.tiny,h.word.mono fun k a => ?_⟩
  change (X k).1 - _ = D.red k (x k - (X k).2)
  rw [map_sub, show D.red k (x k) = (X k).1 from sub_eq_zero.mp a]

end Alias

abbrev Trail (D : Hub) (m n : ℕ) := ∀ k, Clip m n (Bar D k)
abbrev Path (D : Hub) (m n : ℕ) := ∀ k, Clip m n (Sig D k)

variable {m n l : ℕ}

def Tracks (L : Ledger D) (p) (X : Trail D m n) (s : Path D m n) :=
  ∀ i j, Alias L p (fun k => X k i j) (fun k => s k i j)

/-- Error track. -/
abbrev Blank (L : Ledger D) (p) (X : Trail D m n) :=
  Tracks L p X (fun _ => 0)

def Sound (L : Ledger D) (X : Trail D m n) :=
  ∀ i j, Small L (fun k => (X k i j).2)

lemma Sound.hit {X : Trail D m n} (h : Sound L X) :
    Tracks L p X (fun k => (X k).map (strike D k)) :=
  fun i j => Alias.hit (h i j)

namespace Tracks

variable {X Y : Trail D m n} {s t : Path D m n}

lemma sound (h : Tracks L p X s) : Sound L X :=
  fun i j => (h i j).known

lemma congr (h : Tracks L p X s)
    (e : ∀ᶠ k in home.f, X k = Y k)
    (a : ∀ᶠ k in home.f, s k = t k) :
    Tracks L p Y t :=
  fun i j => (h i j).congr (e.mono fun _ b => by rw [b]) (a.mono fun _ b => by rw [b])

lemma signal (h : Tracks L p X s) (e : ∀ᶠ k in home.f, s k = t k) :
    Tracks L p X t :=
  h.congr (.of_forall fun _ => rfl) e

lemma weaken {q} (h : Tracks L q X s) (a : p ≤ q) :
    Tracks L p X s :=
  fun i j => (h i j).weaken a

lemma crest {x s} (h : Alias L p x s) (n) :
    Tracks L p (fun k => Pit.crest n (x k)) (fun k => Pit.crest n (s k)) := by
  intro i j
  simp only [crest_apply]
  by_cases a : i = j
  · simp only [ite_eq_left a]; exact h
  · simp only [ite_eq_right a]; exact Alias.zero

lemma add (h : Tracks L p X s) (g : Tracks L p Y t) :
    Tracks L p (fun k => X k + Y k) (fun k => s k + t k) :=
  fun i j => (h i j).add (g i j)

lemma sub (h : Tracks L p X s) (g : Tracks L p Y t) :
    Tracks L p (fun k => X k - Y k) (fun k => s k - t k) :=
  fun i j => (h i j).sub (g i j)

lemma mm {Y : Trail D n l} {t} (h : Tracks L p X s) (g : Tracks L p Y t) :
    Tracks L p (fun k => X k * Y k) (fun k => s k * t k) :=
  fun i j => Alias.sum (fun a => (h i a).mul (g a j))

lemma smul {x u} (h : Tracks L p X s) (g : Alias L p x u) :
    Tracks L p (fun k => x k • X k) (fun k => u k • s k) :=
  fun i j => g.mul (h i j)

lemma wheel (h : Tracks L p X s) {i} (w : Wheel i) :
    Tracks L p (fun k => i k • X k) (fun k => i k • s k) := by
  simpa only [Nat.cast_smul_eq_nsmul] using (h.smul (Alias.wheel w))

lemma sum {I : Type} [Fintype I] {X : I → Trail D m n} {s : I → Path D m n}
    (h : ∀ i, Tracks L p (X i) (s i)) :
    Tracks L p (fun k => ∑ i, X i k) (fun k => ∑ i, s i k) := by
  intro a b
  simp only [Matrix.sum_apply]
  exact Alias.sum (fun i => h i a b)

lemma err (h : Tracks L p X s) (g : Tracks L p Y t)
    (e : ∀ᶠ k in home.f, s k = t k) :
    Blank L p (fun k => X k - Y k) :=
  (h.sub g).signal (e.mono fun _ a => sub_eq_zero.mpr a)

end Tracks

namespace Blank

variable {X : Trail D m n}

lemma left {Y : Trail D l m} (h : Blank L p X) (g : Sound L Y) :
    Blank L p (fun k => Y k * X k) :=
  (g.hit.mm h).signal (.of_forall fun _ => Matrix.mul_zero _)

lemma right {Y : Trail D n l} (h : Blank L p X) (g : Sound L Y) :
    Blank L p (fun k => X k * Y k) :=
  (Tracks.mm h g.hit).signal (.of_forall fun _ => Matrix.zero_mul _)

lemma wheel_zero (h : Blank L p X) {i} (w : Wheel i) :
    Blank L p (fun k => i k • X k) :=
  (Tracks.wheel h w).signal (.of_forall fun _ => smul_zero _)

end Blank

/-- Pure kick in column i. -/
def Ledger.spur (L : Ledger D) (p : ℕ) (i : Sq n) (k : ℕ) : Clip n 1 (Bar D k) :=
  Matrix.of fun j _ => if j = i then L.pitch p k else 0

/-- Scaled identity at pure level one. -/
abbrev Ledger.peg (L : Ledger D) (n k : ℕ) :=
  crest n (L.pitch 1 k)

lemma Ledger.peg_spur (L : Ledger D) (i : Sq n) (k) :
    L.peg n k * L.spur 1 i k = L.spur 2 i k := by
  rw [Ledger.peg,crest_mul]
  ext j t : 1
  simp only [Matrix.smul_apply,Ledger.spur, Matrix.of_apply, smul_eq_mul]
  split
  · simp [Ledger.pitch,Ledger.tick,pow_two]
  · exact mul_zero _

lemma Blank.peg : Blank L 1 (L.peg n) :=
  (Tracks.crest (Alias.pitch L) n).signal (.of_forall fun _ => zero_smul _ _)

lemma Blank.spur (i : Sq n) : Blank L p (L.spur p i) := by
  intro j _
  simp only [Ledger.spur, Matrix.of_apply,Matrix.zero_apply]
  by_cases a : j = i
  · simp only [ite_eq_left a]; exact Alias.pitch L
  · simp only [ite_eq_right a]; exact Alias.zero

lemma Blank.decompose {X : Trail D n 1} (h : Blank L p X) :
    ∀ᶠ k in home.f, ∑ i : Sq n, doubled D k (L.part p (X k i sole)) • L.spur p i k = X k := by
  filter_upwards [eventually_all.mpr (fun i => (h i sole).word)] with k hk
  ext j t : 1
  rw [Matrix.sum_apply, Finset.sum_eq_single j]
  · rw [Subsingleton.elim t sole, Matrix.smul_apply,Ledger.spur,Matrix.of_apply,ite_eq_left rfl]
    exact L.cast_part _ _ (hk j)
  · intro i _ ne
    rw [Matrix.smul_apply,Ledger.spur,Matrix.of_apply,ite_eq_right (Ne.symm ne),smul_zero]
  · simp


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
