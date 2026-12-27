module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Clash.Rent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Clash.Grid


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]

namespace Clash

universe d v

variable {t : Stats C} (D : Clash.{d,v} σ t) {n : ℕ}

/-- Fix parameters. -/
structure Setup where
  a : ℝ
  pos : 0 < a
  le : a ≤ 1
  ε : ℝ
  he : 0 < ε
  small : D.price * (ε/a) < D.c₀
  s : Scale
  margin : Fintype.card D.T.d * (4*s.x) ≤ a/2
  src : D.T.Source D.W t.rank s.x ε
  b : Wallet
  use : src.Use.{d,v} D.recovers b
  δ : ℝ
  slender : δ ≤ s.x
  l : ℕ
  mesh : 1 / ((2^l : ℕ):ℝ) < δ/4
  H : ℝ
  Hpos : 0 ≤ H
  often : ∃ᶠ y in D.T.labels, D.c = D.T.N y * (4*a) ∧ δ ≤ src.δ y ∧
    ∀ g : D.T.d → ZMod (2^l), D.h.cost (std _ _) (src.thin y (s.grid 1 g)) ≤ D.T.N y * H
  k : ℕ
  rep : Window → Fin k → Scale
  fits (w : Window) (θ : ℝ) (pos : 0 < θ) (h : w.has θ) :
    ∃ i, (rep w i).Near δ θ

lemma setup [Uncountable I] : Nonempty D.Setup := by
  obtain ⟨N, hn⟩ : ∃ N, ∃ᶠ l in D.T.labels, D.T.N l = N :=
    frequently_countable (Eventually.of_forall (fun _ => ⟨_,rfl⟩)).frequently
  obtain ⟨y,hy,h⟩ := (hn.and_eventually D.lower).exists
  have hN : D.c ≤ N := hy ▸ h.trans (D.beta_le _)
  have pos := D.distinguished.pos.trans_le hN
  let a := (D.c / N)/4
  have ha : 0 < a := div_pos (div_pos D.distinguished.pos pos) (by norm_num)
  have hi : a ≤ 1 := by unfold a; linarith only [(div_le_one pos).mpr hN]
  obtain ⟨ε,he,hε⟩ := exists_between (mul_pos (div_pos D.c₀_pos D.price_pos) ha)
  obtain ⟨s,_,hs⟩ := Scale.between le_rfl
    (lt_min (show 0 < (a/2) / (4*Fintype.card D.T.d + 1) by positivity) zero_lt_one)
    (min_le_right ..)
  have low := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hs).1
  obtain ⟨src,b,u⟩ := D.good.recovery _ s.pos s.le s.rational _ he
  obtain ⟨r,hr⟩ : ∃ r : ℕ, ∃ᶠ y in D.T.labels,
      D.T.N y = N ∧ 1/(r+1 : ℝ) ≤ src.δ y := by
    refine frequently_countable (hn.mono (fun y hy => ?_))
    obtain ⟨r,k⟩ := exists_nat_one_div_lt (src.pos y)
    exact ⟨r,hy,k.le⟩
  let δ := min (1/(r+1 : ℝ)) s.x
  have hd : 0 < δ := lt_min (by positivity) s.pos
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (1/(δ/4)) (show (1:ℝ)<2 by norm_num)
  obtain ⟨k,rep,fits⟩ := Scale.representatives hd
  let f y (g : D.T.d → ZMod (2^l)) := D.h.cost (std _ _) (src.thin y (s.grid 1 g))
  obtain ⟨H,hH⟩ : ∃ H : ℕ, ∃ᶠ y in D.T.labels,
      D.T.N y = N ∧ δ ≤ src.δ y ∧ ∀ g, f y g ≤ N * (H : ℝ) := by
    refine frequently_countable (hr.mono (fun y e => ?_))
    obtain ⟨M,hM⟩ := (Set.finite_range (f y)).bddAbove
    obtain ⟨H,h⟩ := exists_nat_gt (M/N)
    rw [div_lt_iff₀' pos] at h
    exact ⟨H, e.1, (min_le_left ..).trans e.2, fun g => (hM (Set.mem_range_self g)).trans h.le⟩
  refine ⟨a, ha, hi, ε, he, (lt_div_iff₀' D.price_pos).mp ((div_lt_iff₀ ha).mpr hε),
    s, by linarith only [low,s.pos], src, b, u, δ, min_le_right .., l, ?_,
    H, by positivity, hH.mono (fun y e => ?_), k, rep, fits⟩
  · push_cast
    rw [div_lt_iff₀' (by positivity)]
    exact (div_lt_iff₀ (by positivity)).mp hl
  · rw [e.1]
    exact ⟨by dsimp [a]; rw [mul_div_cancel₀ _ (by norm_num), mul_div_cancel₀ _ pos.ne'],e.2⟩

namespace Setup

variable {D} (p : D.Setup)

abbrev Index (i : ℕ) := Fin (p.b.count i) × Fin p.k

variable {i : ℕ}

def window (j : p.Index i) := p.b.window i j.1

def repScale (j : p.Index i) := p.rep (p.window j) j.2

structure Run (n : ℕ) where
  pos : 0 < n
  L : D.T.Tape n
  sel : D.Selected p.a L
  tol (x) : p.δ ≤ p.src.δ (L x)
  height (x) (g : D.T.d → ZMod (2^p.l)) :
    D.h.cost (std _ _) (p.src.thin (L x) (p.s.grid 1 g)) ≤ D.T.N (L x) * p.H
  A : p.src.Actions.{d,v} D.recovers p.b L

lemma run [Uncountable I] (hn : 0 < n) : Nonempty (p.Run n) := by
  obtain ⟨L,h,g⟩ := select p.pos p.often n
  obtain ⟨A⟩ := p.use n hn _ h.inj
  exact ⟨hn,L,h,fun x => (g x).1,fun x => (g x).2,A⟩

abbrev Phase (n : ℕ) := Fin n → D.T.d → ZMod (2^p.l)

def target (j : p.Index i) (g : D.T.d → ZMod (2^p.l)) :=
  ((p.repScale j).mul p.s).grid 0 g

namespace Run

variable {p} (r : p.Run n)

abbrev c := r.L.tray C

def thin (g : p.Phase n) : r.L.Tests D.W.X :=
  fun x => p.src.thin (r.L x) (p.s.grid 1 (g x))

def src (g) := r.L.run (r.thin g)

def tgt (j : p.Index i) (g : p.Phase n) :=
  r.L.stairs D.src (fun x => p.target j (g x))

def out (j : p.Index i) (g : p.Phase n) :=
  r.L.stairs D.tgt (fun x => p.target j (g x))

/-- After sufficient fineness, transport the thresholds on all phases. -/
def Move (i : ℕ) (a : Action.{d,v} D.W.X) : Prop :=
  ∃ (j : p.Index i) (u : p.Phase n), ∀ g,
    Stair.Same r.c a.diagonal (r.src g) (r.tgt j (g+u))

open Real

lemma single (x : Fin n) (j : p.Index i)
    (g g' : D.T.d → ZMod (2^p.l)) :
    let P := p.s.grid 1 g
    let Q := p.target j g'
    let l := r.L x
    ∀ᶠ k in atTop, ∀ a z, r.A.has k a z →
      exp ((p.window j).top-1) ≤ a.slope →
      (∀ b, ∃ b', (P.q b).Nearby (Q.q b') (p.src.δ l) a.slope (z x)) →
      a.diagonal.sends (.of _) (p.src.thin l P) (D.T.patch l Q D.src) := by
  intro P Q l
  have e := eventually_all.mpr (fun b => eventually_all.mpr (fun b' =>
    r.A.transport x (P.q b) (Q.q b') rfl (exp ((p.window j).top-1)) (exp_pos _)))
  refine e.mono (fun k f a z ha floor cells => ?_)
  apply a.sends_many
  intro b
  obtain ⟨b',near⟩ := cells b
  exact ⟨_, f b b' a z ha floor near, D.T.image_le_patch l Q D.src b'⟩

lemma recovers (i : ℕ) (X Y)
    (h : ∀ a, r.Move i a → a.Sends X Y) :
    D.recovers (p.b.B i) X Y := by
  let c (j : p.Index i) := exp ((p.window j).top-1)
  have fine := eventually_all.mpr (fun x => eventually_all.mpr (fun j : p.Index i =>
    eventually_all.mpr (fun g => eventually_all.mpr (fun g' => r.single x j g g'))))
  obtain ⟨k,f⟩ := fine.exists
  apply r.A.recovery i k
  rintro a z ha ⟨m,hm⟩
  obtain ⟨l,hl⟩ := p.fits _ _ a.slope_pos hm
  let j : p.Index i := (m,l)
  have floor : c j ≤ a.slope := (le_log_iff_exp_le a.slope_pos).mp hm.1
  change (p.repScale j).Near _ _ at hl
  choose u ok using (fun x => p.s.translate a.slope_pos hl p.mesh p.slender
    (r.tol x) (z x) (r.A.maps ha x))
  refine h a ⟨j,u,fun g => a.diagonal.stairs (fun x => ?_)⟩
  exact f x j (g x) (g x+u x) a z ha floor (ok x (g x))

lemma projects (j : p.Index i) (g) :
    Stair.Same r.c (straight D.U.proj) (r.tgt j g) (r.out j g) :=
  r.sel.projects _

lemma braid (x : Fin n) (g g' : p.Phase n) (e : ∀ y, y ≠ x → g y = g' y) (j) :
    r.src g (j+1) ≤ r.src g' j :=
  RTests.Tape.braid x (fun y h => by rw [thin, thin, e y h]) _

def rent (n : ℕ) := 1 + log (n : ℝ)

lemma rent_log (hn : 0 < n) : Clash.rent n (log n) = rent n := by
  rw [Clash.rent, exp_neg, exp_log (by positivity), mul_inv_cancel₀ (by positivity)]
  rfl

lemma log_nn (hn : 0 < n) : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)

lemma height_bound (g) :
    D.total r.c n (r.src g) ≤ r.c.n * (n * (p.H + rent n)) := by
  rw [← rent_log r.pos]
  exact D.cost_tape (log_nn r.pos) _ (fun x => r.height x (g x))

def first := ⌈r.L.μ - 2*p.a*n⌉₊

lemma first_pos : 0 < r.first :=
  Nat.ceil_pos.mpr (by linarith only [r.sel.lo,mul_pos p.pos (Nat.cast_pos.mpr r.pos)])

variable {m : ℕ}

lemma room (hm : (m:ℝ) ≤ p.a*n/2) :
    r.first + m ≤ ⌈r.L.μ - p.a/2*n - p.a*n⌉₊ := by
  rw [first, ← Nat.ceil_add_natCast (by linarith only [hm,r.sel.lo,Nat.cast_nonneg (α := ℝ) m])]
  exact Nat.ceil_mono (by linarith only [hm])

lemma room' (hm : (m:ℝ) ≤ p.a*n/2) : r.first + m ≤ n :=
  (r.room hm).trans (Nat.ceil_le.mpr (by
    linarith only [r.sel.hi,mul_pos p.pos (Nat.cast_pos.mpr r.pos)]))

lemma source (g) (hm : (m:ℝ) ≤ p.a*n/2) :
    r.c.n - t.r.size (r.src g (r.first+m)) ≤ r.c.n * ((p.ε*n + √n)/(p.a*n)) := by
  refine r.sel.source (U := r.thin g) r.pos (half_pos p.pos).le
    (fun x => p.s.grid 1 (g x))
    (fun x => (sub_le_sub_left p.margin _).trans (p.s.volume _))
    (fun x => p.src.thin_le _ _ (fun _ => rfl)) ?_ (r.room' hm) (r.room hm)
  intro x
  exact (D.thin_loss p.src p.he.le (r.L x) (p.s.grid 1 (g x)) (fun _ => rfl)).trans
    (le_mul_of_one_le_left p.he.le (r.sel.fit x).width)

lemma target (j : p.Index i) (g) (hm : (m:ℝ) ≤ p.a*n/2) :
    t.e.size (r.out j g (r.first+m)) ≤
      r.c.n * (t.e D.U.quot * exp (-(p.a^2)*n)) :=
  r.sel.target p.le _ (r.room' hm)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right r.first m)))

end Run
end Setup
end Clash
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
