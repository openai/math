module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Across
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Credit

/-!
# Strict capacity of a saturated loom
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Real

variable {I J : Finset ℕ} {r i : ℕ} {w u : Windows} {t z : Times}
  {D : Deck} {A C : Pack D}

/-- All positive edges in a box in relative lag space. -/
def Tiny (I : Finset ℕ) (r : ℕ) (w : Windows) (t : Times) (m : ℝ) :=
  ∀ i ∈ I.erase r, ∀ x, 0 < w i x → |x - (t i - t r)| ≤ m

lemma Tiny.lit {m} (h : Tiny I r w t m) (hm : 0 ≤ m) (hi : i ∈ I)
    (hl : Lit r w z i) : |(z i - z r) - (t i - t r)| ≤ m := by
  obtain rfl|ne := eq_or_ne i r
  · simpa
  apply h i (Finset.mem_erase.mpr ⟨ne,hi⟩)
  have k := hl ne
  rwa [thick_leaf ne, mul_pos_iff_of_pos_left (exp_pos _)] at k

lemma thick_scale (A : Pack D) (z : Times) (w : Windows) (hne : i ≠ A.r) :
    exp (-A.refTime z) * thick w A.r z i =
      exp (A.lag z i) * w i (z i - z A.r) := by
  rw [thick_leaf hne, ← mul_assoc, ← exp_add, Pack.lag, neg_add_eq_sub]

lemma Query.scaled {q : Query A J} (le : Thinner J A.r u q.wind)
    (hi : i ∈ J) :
    exp (-A.refTime z) * thick u A.r z i ≤
      Free.thick (A.lag z i) + (q i).fee := by
  obtain rfl|ne := eq_or_ne i A.r
  · rw [thick_root,mul_zero]; exact add_nonneg (Free.thick_nonneg _) (Node.fee_nonneg _)
  rw [thick_scale _ _ _ ne, Pack.lag_eq]
  exact le_trans (mul_le_mul_of_nonneg_left
    (le i (Finset.mem_erase.mpr ⟨ne,hi⟩) _) (exp_pos _).le) (q.height ..)

/-- Strict transport data. -/
structure Relay (C : Pack D) (I : Finset ℕ) (e : Dial D)
    (d : Dial D) (q : Query A J) (t : Times) : Prop where
  ij : I ⊆ J
  face : J ⊆ D.base
  safe : e.Safe C I t
  receiver : d.X q
  budget : d.budget ≤ e.budget + D.η
  drop : D.δ / 2 ≤ C.refTime t - A.refTime t

structure Target (q : Query A J) (t : Times) (m : ℝ) (u : Windows) : Prop where
  le : Thinner J A.r u q.wind
  nonneg : 0 ≤ m
  small : m ≤ D.η
  tiny : Tiny J A.r u t m

structure Hot (C : Pack D) (e : Dial D) (t : Times) (m : ℝ) (W : Loom) : Prop where
  level : W.cap+1 = e.level
  high : ∀ i, ∀ k ≤ W.cap, ∀ x, |x - (t i - t C.r)| ≤ m+m →
    Free.thick (x+C.offset) + D.σ * (k+1) ≤ exp (x+C.offset) * W.w i k x

namespace Relay

variable {q : Query A J} {m : ℝ} {e d : Dial D} {W : Loom}
  (h : Relay C I e d q t)

include h
lemma src : C.r ∈ I := h.safe.possible.root
lemma dst : A.r ∈ J := h.receiver.pack A.root
lemma small : I ⊆ D.base := h.ij.trans h.face

variable (tiny : Target q t m u) (hot : Hot C e t m W)
include h tiny hot

lemma supply :
    ∃ f : ℕ → ℝ, e.Funds I f ∧
      ∀ i ∈ I.erase C.r, ∀ p : ℝ, 0 ≤ p → ∀ k ≤ W.cap,
        f i + p * f C.r ≤ D.σ * (k+1) →
        ∀ w : Windows, w i = W.w i k → Portion C.r w A.r u i p := by
  obtain ⟨f,funds,shift⟩ := credit h.receiver h.ij h.small h.budget h.drop
  refine ⟨_,funds,fun i hi p hp k hk cover w hw z lr li => ?_⟩
  obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hi
  have br := tiny.tiny.lit tiny.nonneg (h.ij h.src) lr
  have bi := tiny.tiny.lit tiny.nonneg (h.ij hi) li
  rw [abs_le] at br bi
  let a := C.refTime z - A.refTime z
  have ha : |a - (C.refTime t - A.refTime t)| ≤ D.η := by
    unfold a Pack.refTime; rw [abs_le]; constructor <;> linarith [tiny.small]
  have net (j) (hj : j ∈ I) :
      exp (-C.refTime z) * thick u A.r z j ≤ Free.thick (C.lag z j) + f j := by
    rw [show -C.refTime z = -a + -A.refTime z by unfold a; ring,
      exp_add,mul_assoc, show C.lag z j = A.lag z j - a by unfold a Pack.lag; ring]
    exact le_trans (mul_le_mul_of_nonneg_left (Query.scaled tiny.le (h.ij hj)) (exp_pos _).le)
      (shift a ha _ _)
  have base := net _ h.src
  rw [Pack.lag_root, Free.thick_vanish (by linarith [C.offset_ub,D.scales]), zero_add] at base
  apply le_of_mul_le_mul_left _ (exp_pos (-C.refTime z))
  rw [mul_add, mul_left_comm _ p,thick_scale _ _ w ne,hw]
  refine le_trans (add_le_add (net i hi) (mul_le_mul_of_nonneg_left base hp)) ?_
  rw [add_assoc, C.lag_eq]
  exact (add_le_add le_rfl cover).trans (hot.high _ _ hk _
    (abs_le.mpr (by constructor <;> linarith)))

lemma across : Across I C.r W.last A.r u := by
  obtain ⟨f,funds,g⟩ := h.supply tiny hot
  intro i hi
  refine g _ hi 1 zero_le_one _ le_rfl ?_ W.last rfl
  obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hi
  rw [one_mul,← Nat.cast_add_one,hot.level]
  exact funds.pair hi h.src ne

lemma share (k : Loom.Key I C.r)
    (hk : k ∈ W.panel I C.r) (excess : e.budget < C.bill I k) :
    Share I C.r (W.prev k) A.r u := by
  obtain ⟨f,funds,g⟩ := h.supply tiny hot
  obtain ⟨p,n,sum,sp⟩ := funds.split h.src excess
  refine ⟨p,n,sum,fun i hi pi => ?_⟩
  obtain ⟨pos,cov⟩ := sp i pi
  refine g _ hi _ (n i) (k i - 1) ((Nat.sub_le ..).trans (hk i hi)) ?_
    (W.prev k) (ite_eq_right pos.ne')
  rwa [← Nat.cast_add_one,Nat.sub_add_cancel pos]

variable {E : Point} {X : Sys E.R Area} {c : Run X D} {α β : WithTop ℝ}
  {x : ambient X I}

/-- Strict transport on a tiny receiver. -/
lemma strict (g : W.Ready c I C.r α) (lock : Lock c C.r J A.r u α β)
    (hx : ∀ k ∈ W.panel I C.r, C.bill I k ≤ e.budget → x ∈ c.ky h.src (W.row k) α) :
    rp X h.ij x ∈ c.ky h.dst u β := by
  let low := {k ∈ W.panel I C.r | C.bill I k ≤ e.budget}
  have part : Segments.Part (W.panel I C.r) low := ⟨fun _ i => i.1,
    fun _ _ k le l => ⟨k,(Pack.bill_mono (Vec.le_iff.mp le)).trans l.2⟩⟩
  exact g.strict h.ij h.face lock ((c.wind_tight q).of tiny.le) part (h.across tiny hot)
    (fun k hk n => h.share tiny hot k hk (lt_of_not_ge (fun j => n ⟨hk,j⟩)))
    (fun k i => hx k i.1 i.2)

end Relay

namespace Pack

variable {e : Dial D} {m : ℝ}

def loom (C : Pack D) (e : Dial D) (t : Times) : Loom where
  w i k := C.oil.spot i (Node.pin D (C.lag t i) k)
  mono i := (C.oil.spot_mono i).comp (Node.pin_mono _ _)
  cap := e.level - 1

lemma loom_cap : (C.loom e t).cap + 1 = e.level :=
  Nat.sub_add_cancel e.level_pos

lemma hot (small : m ≤ D.mesh e.level / 16) : Hot C e t m (C.loom e t) := by
  refine ⟨loom_cap,fun i k hk x hx => ?_⟩
  change _ ≤ _ * C.oil.spot i _ _
  have h : k+1 ≤ e.level := (Nat.add_le_add_right hk 1).trans_eq loom_cap
  rw [C.oil_spot,Node.pin_thick,Nat.cast_add_one]
  rw [lag_eq,add_sub_add_right_eq_sub]
  linarith [D.mesh_anti h]

lemma loom_row (k : Loom.Key I C.r) :
    Thinner I C.r ((C.loom e t).row k) (C.pin I t k).wind := by
  intro i hi
  change _ ≤ C.oil.spot i (C.pin I t k i)
  rw [pin_apply _ _ hi]; exact le_rfl

variable {E : Point} {X : Sys E.R Area} {c : Run X D} {α : WithTop ℝ}

lemma ready (fi : I ⊆ D.base) (h : e.Safe C I t)
    (b : α ≠ ⊤ → e.Baseline) (deep : ↑c.toll ≤ α) :
    (C.loom e t).Ready c I C.r α := by
  refine ⟨fi,fun _ _ => c.spot_short ..,fun fin i hi k hk => ?_,deep⟩
  have hi := Finset.mem_of_mem_erase hi
  refine c.spot_paid ?_ le_rfl
  exact ⟨(Nat.add_le_add_right hk 1).trans_eq (loom_cap.trans (b fin).level),
    fun _ hx => (h.pin_allows hi k hx).pos.le,
    fun _ hx => (h.pin_allows hi k hx).2.trans ((b fin).cap i)⟩

end Pack

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
