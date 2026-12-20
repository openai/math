module
public import OAI.NumberTheory.HeckeWeil.G.Scene
public import OAI.NumberTheory.HeckeWeil.AR.Height

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Web

namespace Scene

variable {P : Type} {ν : P → ℝ} {F : Frame} {A B : F}
variable {S T V : Scene ν F}

/-- Augmentation coefficients and finite set. -/
structure Spec (ν : P → ℝ) where
  μ : P → ℝ
  pos : 0 ≤ μ
  le : μ ≤ ν
  places : Finset P

/-- Generic and local reference points. -/
structure Query (S : Scene ν F) (A : F) where
  g : S.st.X (S.r A)
  z : ∀ v : P, S.st.Y v (S.r A)
  cg : Center g
  cz (v : P) : Center (z v)

variable (c : Spec ν) (q : Query S A)

lemma Spec.good (S : Scene ν F) (A : F) :
    GoodHeight c.μ S.st.R (S.st.h (A := S.r A)) :=
  S.st.arith.toGoodHeight.restrict c.pos c.le

/-- Optimizer. -/
def opt : S.st.X (S.r A) :=
  hn (aug c.μ S.st.R S.st.h c.places q.z q.g)

/-- Target height so that cost including quadratic penalty
is at most minus half the squared norm. -/
def ask (x : S.st.X (S.r A)) : ℝ :=
  reward c.μ S.st.R c.places q.z q.g x - size x ^ 2

def Bid (x : S.st.X (S.r A)) : Prop := S.st.h x ≤ ↑(ask c q x)

def priceCap : ℝ := size q.g + ∑ v ∈ c.places, c.μ v * size (q.z v)

lemma center_opt : Center (opt c q) := by
  rw [center_iff_len, opt, (c.good S A).hn_len]
  simp [q.cg.len_zero, fun v => (q.cz v).len_zero]

lemma opt_bid : Bid c q (opt c q) :=
  ((c.good S A).hn_value _ _ _).le

lemma opt_cap : size (opt c q) ≤ priceCap c q :=
  (c.good S A).hn_size ..

section

variable {c q} {x : S.st.X (S.r A)}

lemma Bid.dist_sq (h : Bid c q x) :
    dist x (opt c q) ^ 2 ≤ size (opt c q) ^ 2 - size x ^ 2 := by
  have p := WithTop.coe_le_coe.mp
    (((c.good S A).aug_support c.places q.z q.g x).trans h)
  unfold ask at p
  rw [dist_sq_eq, opt]
  linarith

lemma Bid.size_le (h : Bid c q x) : size x ≤ size (opt c q) :=
  le_of_sq_le_sq (sub_nonneg.mp ((sq_nonneg _).trans h.dist_sq)) (size_nonneg _)

lemma Bid.eq (h : Bid c q x) (hle : size (opt c q) ≤ size x) : x = opt c q := by
  have p := h.dist_sq
  rw [h.size_le.antisymm hle, sub_self] at p
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm p (sq_nonneg _)))

end

def Arrow.send (a : Arrow S T) (q : Query S A) : Query T A where
  g := a.gen.pt q.g
  z v := (a.loc v).pt (q.z v)
  cg := a.gen.center q.cg
  cz v := (a.loc v).center (q.cz v)

variable (a : Arrow S T) {x : S.st.X (S.r A)}

lemma Arrow.charge_eq (hx : Center x) (v) {y} (hy : Center y) :
    charge (T.st.R v) (a.gen.pt x) ((a.loc v).pt y) = charge (S.st.R v) x y := by
  unfold charge rayPair
  congr 1
  funext t
  beta_reduce
  have h := (S.st.center_R v _).mpr (hx.dil t)
  rw [← a.gen.dil_pt hx, ← a.solar v (hx.dil t),
    (a.loc v).size_eq h, (a.loc v).metric h hy]

lemma Arrow.ask_eq (hx : Center x) :
    ask c (a.send q) (a.gen.pt x) = ask c q x := by
  simp only [ask, send, reward]
  simp_rw [a.gen.size_eq hx, a.gen.pair_eq hx q.cg,
    show ∀ v, _ from fun v => a.charge_eq hx v (q.cz v)]

lemma Bid.send {c q} (h : Bid c q x) (hx : Center x) :
    Bid c (a.send q) (a.gen.pt x) := by
  rw [Bid, a.ask_eq _ _ hx]
  exact (a.height hx).trans h

lemma Arrow.priceCap_send : priceCap c (a.send q) = priceCap c q := by
  simp only [priceCap, send, a.gen.size_eq q.cg,
    show ∀ v, _ from fun v => (a.loc v).size_eq (q.cz v)]

lemma Arrow.improves : size (opt c q) ≤ size (opt c (a.send q)) := by
  rw [← a.gen.size_eq (center_opt c q)]
  exact ((opt_bid c q).send a (center_opt ..)).size_le

/-- No further improvement of old queries, if the first n flips
are preserved. -/
def Arrow.Lock (a : Arrow S T) (n : ℕ) : Prop :=
  ∀ {V} (b : Arrow T V), b.Pres n → ∀ (c : Spec ν) {A : F} (q : Query S A),
    size (opt c ((a.trans b).send q)) ≤ size (opt c (a.send q))

variable {a} {n : ℕ}

lemma Arrow.Lock.trans (ha : a.Lock n) {b : Arrow T V} (hb : b.Pres n) : (a.trans b).Lock n :=
  fun _ hc _ _ _ => (ha _ (hb.trans hc) _ _).trans (b.improves ..)

lemma Arrow.Lock.lift (ha : a.Lock n) {b : Arrow T V} (hb : b.Pres n) :
    b.gen.pt (opt c (a.send q)) = opt c ((a.trans b).send q) := by
  apply ((opt_bid ..).send b (center_opt ..)).eq
  rw [b.gen.size_eq (center_opt ..)]
  exact ha _ hb c q

/-- Observations on each register of S. -/
structure Test (S : Scene ν F) where
  A : F
  c : Spec ν
  q : Query S A

/-- Profile of a target, on the old tests. -/
def Arrow.profile (a : Arrow S T) (p : Test S) : ℝ := size (opt p.c (a.send p.q))

-- Universe for attainable profiles
example : Type 1 := Test S → ℝ

end OAI.NumberTheory.HeckeWeil.G.Scene
