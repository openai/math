module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Invoice
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Fuel
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Window

/-!
# Paying for one survival test

Step at cost t. Charge p, q and (if "+" test) crossing-primes,
for total charge ≥ potential drop plus
nuLo × (w − t − small error) × dimension drop.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Reel

variable {W : Coh} [W.Here] (D : Drum W)

/-- Good crossings from high slot B to low slot A,
with total normalized depth at least mass(A)-ε. -/
structure Fare (A B : Box) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  supply : ∃ (P : Finset Nat.Primes) (d : Nat.Primes → ℝ),
    (∀ p ∈ P, p ∈ D.primes ∧ p ≠ D.p ∧ p ≠ D.q) ∧
    (∀ p ∈ P, 0 ≤ d p ∧ Box.Cross p (d p) A B) ∧
    (A.mass - ε) * B.nuLo ≤ ∑ p ∈ P, d p

def waste (B : Box) (ε : ℝ) : ℝ :=
  ε + B.h * (logPrime D.p + logPrime D.q)

/-- Cost of target cut (independent of high slot B). -/
def toll (H : Strip W) (A : Box) (τ : Test) : ℝ :=
  W.cost (D.T (τ.width A.mass)) (τ.target H (D.ink A) (τ.width A.mass))

/-- Passing cut inside slot cut X. -/
def step (H : Strip W) (A B : Box) (w : ℝ) (X : W.G.Back.Cut) (τ : Test) :=
  X ⊓ (D.ev B w).comap (D.tape.pass H (D.ink A) A.mass w τ)

variable {D}

lemma Invoice.pay3 [BackAPI] [BackLocal]
    {S T : W.C.Ob} {f : W.C.Back.Arr} {X Y U : W.G.Back.Cut}
    (hf : f :ₒ S.back ⟶ T.back) (x : W.Regular S X) (y : W.Regular T Y)
    (n : W.Neutral T) (eu : U = X ⊓ (W.Harr f).comap Y)
    {p q : Nat.Primes} {i j : ℝ} (hne : p ≠ q)
    (ip : Invoice S T f X Y U p i) (iq : Invoice S T f X Y U q j)
    (P : Finset Nat.Primes) (hp : p ∉ P) (hq : q ∉ P)
    (z : Nat.Primes → ℝ)
    (charge : ∀ r ∈ P, Invoice S T f X Y U r (z r)) :
    i + (j + ∑ r ∈ P, z r) ≤ W.cost S X - W.cost S U + W.cost T Y := by
  let c r := if r = p then i else if r = q then j else z r
  have pc : c p = i := by simp [c]
  have qc : c q = j := by simp [c, hne.symm]
  have rc : ∀ r ∈ P, z r = c r := fun r hr => by
    simp [c, ne_of_mem_of_not_mem hr hp, ne_of_mem_of_not_mem hr hq]
  rw [←pc, ←qc, Finset.sum_congr rfl rc, ←Finset.sum_insert hq,
    ←Finset.sum_insert (by simp [hne, hp])]
  apply Invoice.pay hf x y n eu
  intro r hr
  simp only [Finset.mem_insert] at hr
  rcases hr with rfl|rfl|hr
  · rwa [pc]
  · rwa [qc]
  rw [←rc _ hr]
  exact charge r hr

namespace Good
variable [BackAPI] (h : D.Good) {A B : Box} {w ε μ : ℝ}
  {H : Strip W} {τ : Test} {X : W.G.Back.Cut}

include h

lemma regular_target (free : ∀ u, 0 ≤ u → W.Free (D.T u) (H u))
    (v : τ.Valid A.mass w) :
    W.Regular (D.T (τ.width A.mass)) (τ.target H (D.ink A) (τ.width A.mass)) := by
  have t := (free _ (v.width A.mass_nonneg)).toRegular
  unfold Test.target
  split
  · exact t.sup (h.regular_ink ..)
  exact t

lemma step_eq :
    let u := τ.width A.mass
    D.step H A B w X τ =
      X ⊓ (W.Harr (D.bev B u ⊚ D.bslice B w τ.a u)).comap (τ.target H (D.ink A) u) := by
  dsimp only
  rwₒ [step, pass, ← Arr.comap_comp, h.read_ev, W.Harr_comp]
  rfl

lemma regular_step (free : ∀ u, 0 ≤ u → W.Free (D.T u) (H u))
    (v : τ.Valid A.mass w) (x : W.Regular (D.S B w) X) :
    W.Regular (D.S B w) (D.step H A B w X τ) := by
  rw [h.step_eq]
  exact x.inf ((h.regular_target free v).comap (by wt) (by wt))

variable [DrumAPI]

lemma test_q {a u} (hu : a + u ≤ w) (B : Box) (Z : W.C.Back.Cut) :
    ((W.place D.q).bredArr (B.lowDepth D.q (w - (a+u)))
      (D.bev B u ⊚ D.bslice B w a u)).map Z = ⊥ := by
  have hd := B.lowDepth_nonneg D.q (w - (a+u))
  rwₒ [bslice, Place.bredArr_comp, Place.bredArr_comp, Arr.map_comp,
    Arr.map_comp, h.del_low h.q_mem hu hd le_rfl]
  simp

lemma test_cross {u} {p} (hp : p ∈ D.primes) {d} (hd : 0 ≤ d) (c : Box.Cross p d A B)
    {Y} (y : W.Regular (D.T u) Y) (i : D.ink A u ≤ Y) (w a) (Z : W.C.Back.Cut) :
    ((W.place p).bredArr d (D.bev B u ⊚ D.bslice B w a u)).map Z ≤
      (W.place p).bar d (D.T u) Y := by
  have : (W.Harr (D.bev A u)).map (W.H (D.S A u)).full ≤ Y :=
    (Arr.map_le_im ..).trans i
  have g := (W.extended p).map_bar hd (by wt) y.toBHost (h.bev_on ..) this
  rwₒ [Place.bar_full] at g
  rwₒ [Place.bredArr_comp, ←h.ev_cross hp hd c, Arr.map_comp, Arr.map_comp]
  exact (Arr.map_mono _ (by wt)).trans g

lemma pay_step [BackLocal] (free : ∀ u, 0 ≤ u → W.Free (D.T u) (H u))
    (fare : D.Fare A B ε) {f} (fuel : D.Fuel H μ B w f)
    (v : τ.Valid A.mass w) (x : W.Regular (D.S B w) X) :
    let U := D.step H A B w X τ
    B.nuLo * (w - D.waste B ε - τ.cost) * (len X - len U) + (f X - f U) ≤
      W.cost (D.S B w) X - W.cost (D.S B w) U + D.toll H A τ := by
  intro U
  let u := τ.width A.mass
  obtain ⟨Q,due,good,passable,total⟩ := fare.supply
  let P := if τ.plus then Q else ∅
  have mp {r} (hr : r ∈ P) : τ.plus ∧ r ∈ Q := by
    by_cases j : τ.plus
    · rw [show P = Q from ite_eq_left j] at hr
      exact ⟨j,hr⟩
    simp [P,j] at hr
  have y := h.regular_target free v
  have ul : U ≤ X := inf_le_left
  have ur := h.regular_step free v x
  refine le_trans ?_ (Invoice.pay3 (by wt) x y (by wt) (U := U) h.step_eq h.ne
    (i := B.lowDepth D.p τ.a * (len X - len U) + (f X - f U)) ?_
    (.full x ur (B.lowDepth_nonneg D.q (w - (τ.a + u))) (by rw [h.test_q v.stop]; exact bot_le))
    P (fun hp => (good _ (mp hp).2).2.1 rfl) (fun hp => (good _ (mp hp).2).2.2 rfl)
    (fun r => due r * (len X - len U)) ?_)
  · have cross : (u - τ.cost - ε) * B.nuLo ≤ ∑ p ∈ P, due p := by
      unfold u Test.width P
      split
      · rw [add_sub_cancel_left]
        exact total
      rw [Finset.sum_empty, sub_self]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr fare.nonneg) B.nuLo_pos.le
    have rate : B.nuLo * (w - D.waste B ε - τ.cost) ≤ B.lowDepth D.p τ.a +
        (B.lowDepth D.q (w - (τ.a + u)) + ∑ p ∈ P, due p) := by
      unfold waste
      linear_combination B.sub_le_lowDepth D.p (s := τ.a) +
        B.sub_le_lowDepth D.q (s := w - (τ.a + u)) + cross
    rw [← Finset.sum_mul]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right rate
      (sub_nonneg.mpr (len_mono ul))) _).trans (by ring_nf; exact le_rfl)
  · obtain ⟨d,G,hd,hg,pass,charge⟩ :=
      fuel.charge v.start (v.width A.mass_nonneg) v.stop x.le ul
    refine ⟨d,G,hd,hg,pass.trans ((W.extended _).bar_mono hd y.toBHost ?_),charge⟩
    unfold Test.target; split
    · exact le_sup_left
    exact le_rfl
  · intro r hr
    have hm := (mp hr).2
    have hd := (passable _ hm).1
    apply Invoice.full x ur hd
    refine h.test_cross (good _ hm).1 hd (passable _ hm).2 y ?_ _ _ _
    rw [Test.target, ite_eq_left (mp hr).1]
    exact le_sup_right

end Good
end OAI.NumberTheory.BSD.RADCOM.C14.Drum
