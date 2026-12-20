module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Wing
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Zip
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.CostProfile
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Cells
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Exhaust

/-!
# Actual to effective width comparisons

This file specifies the input inequalities (`TwoRaw`, `ThreeRaw`,
etc.) in the form proved via sections, and derives the corresponding
clauses of `Sky.Laws`. In particular `iris` and `irisLen` are just
volumes in the numerical interface; they will correspond to capacity
and length of an opposite domain in the section setting.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Filter
open scoped Topology Classical

variable {ι κ : Type} {G : QGroup} {a : ℕ}

/-! ## Numerical views through a probe -/

/-- Slot profiles on the base (reverse of oriented augmenting packets). -/
def fins (G : QGroup) (p : ι → Packet) (i : ι) : Profile G := (star (p i)).profile G

/-- Base shift, effective to actual widths with an augmentation. -/
def paid (B : Edges ι Packet) (p : ι → Packet) : ι → ℝ :=
  B.fee + fun i => (p i).comass

@[simp] lemma fins_zero : fins G (0 : ι → Packet) = 0 := by funext; simp [fins]

@[simp] lemma fins_add (G : QGroup) (p q : ι → Packet) :
    fins G (p+q) = fins G p + fins G q := by funext; simp [fins]

@[simp] lemma fins_vaug (G : QGroup) (p : ι → Packet) :
    fins G (vaug p 0) = vaug (fins G p) 0 := by funext i; cases i <;> simp [fins]

lemma mass_fins (h : G.Full) (p : ι → Packet) (i : ι) :
    (fins G p i).mass = (p i).comass := by rw [fins, Packet.mass_profile _ h, Packet.mass_star]

lemma rev_fins (G : QGroup) (p : ι → Packet) :
    (fun i => (fins G p i).rev) = fun i => (p i).profile G := by
  funext; simp [fins]

lemma paid_more (B : Edges ι Packet) (p q : ι → Packet) :
    paid B (p+q) = paid B p + fun i => (q i).comass := by
  funext; simp [paid, add_assoc]

lemma paid_aug [Fintype ι] (B : Edges ι Packet) (p q : ι → Packet) :
    paid (B.aug p) (vaug q 0) =
      vaug (paid B q + fun i => (p i).comass) (∑ i, (p i).mass) := by
  funext i; cases i
  · simp only [paid, Pi.add_apply, Edges.fee_aug_inl, vaug_inl]
    rw [add_right_comm]
  · simp [paid, Edges.fee_aug_inr]

lemma paid_nonneg [Finite ι] (B : Edges ι Packet) (p : ι → Packet) (i : ι) :
    0 ≤ paid B p i := add_nonneg (B.fee_nonneg i) (p i).comass_nonneg

namespace Sky

variable (S : Sky G a)

/-- Volume on the base with kernel charges. -/
def irisLen [Finite ι] (E : Edges ι (Profile G)) (q : ι → Profile G) (w : ι → ℝ) :=
  S.raw E (w - fun i => (q i).mass)

/-- Augmented volume at probe width t (actual widths). Argument q is
the list of profiles from probe, so capacity on the opposite domain. -/
def iris [Finite ι] (E : Edges ι (Profile G)) (q : ι → Profile G) (w : ι → ℝ) (t : ℝ) :=
  S.raw (E.aug (fun i => (q i).rev)) (vaug w t)

variable [S.Basic]

lemma fins_regular (p : ι → Packet) (i : ι) : S.regular (fins G p i) :=
  Basic.regular_profile _

lemma irisLen_paid [Finite ι] (B : Edges ι Packet) (p : ι → Packet) (k : ι → ℝ) :
    S.irisLen (B.profile G) (fins G p) (k + paid B p) = S.v B k := by
  simp only [irisLen, paid, raw_profile, mass_fins S.full, ← add_assoc, add_sub_cancel_right]

lemma iris_paid [Fintype ι] (B : Edges ι Packet) (p : ι → Packet) (k : ι → ℝ) (t : ℝ) :
    S.iris (B.profile G) (fins G p) (k + paid B p) (t + ∑ i, (p i).mass) =
      S.v (B.aug p) (vaug k t) := by
  rw [iris, rev_fins, paid, ← add_assoc, ← v_aug_eq_raw]

variable [Finite ι] {E : Edges ι (Profile G)} {q : ι → Profile G}

lemma continuous_irisLen (h : E.Lsc) (p : ι → Profile G) :
    Continuous (S.irisLen E p) :=
  (S.continuous_raw h).comp (continuous_id.sub continuous_const)

lemma continuous_iris (h : E.Lsc) (g : ∀ i, S.regular (q i)) (t : ℝ) :
    Continuous (fun w => S.iris E q w t) :=
  (S.continuous_raw (h.aug fun i => (Basic.regular_lsc (g i)).rev)).comp
    (continuous_pi fun | .inl i => continuous_apply i | .inr _ => continuous_const)

lemma mono_iris (h : E.Lsc) (g : ∀ i, S.regular (q i)) (t : ℝ) :
    Monotone (fun w => S.iris E q w t) :=
  fun _ _ le => S.raw_mono (h.aug fun i => (Basic.regular_lsc (g i)).rev)
    (fun | .inl i => le i | .inr _ => le_rfl)

end Sky

/-! ## Passing internal estimates to effective widths -/

namespace Sky
variable (S : Sky G a)

/-- Internal comparison at actual widths. -/
def InternalRaw : Prop :=
  ∀ {ι κ : Type} [Finite ι] [Finite κ]
    {E : Edges (ι ⊕ κ) (Profile G)} {F : Edges ι (Profile G)}
    {q : ι ⊕ κ → Profile G}
    (_ : E.Lsc) (_ : F.Lsc) (_ : ∀ i, S.regular (q i))
    (w : ι ⊕ κ → ℝ) {u : ι → ℝ} (_ : 0 ≤ u)
    {s t : ℝ} (_ : 0 ≤ s) (_ : s ≤ t),
    let E' := E + F.block 0 0
    let w' := w - Sum.elim u 0
    S.iris E q w t - S.iris E' q w' t ≤
      (t-s) * (S.irisLen E q w - S.irisLen E' q w') +
      budget (w ∘ Sum.inl) * S.iris (E.submatrix Sum.inr) (q ∘ Sum.inr) (w ∘ Sum.inr) s

variable [Fintype ι] [Fintype κ]
variable (B : Edges (ι ⊕ κ) Packet) (A : Edges ι Packet)
  (p : ι ⊕ κ → Packet) (k : ι ⊕ κ → ℝ)

private lemma sub_paid (d : ι → ℝ) :
    k + paid B p - Sum.elim (d - A.fee) 0 =
      k - Sum.elim d 0 + paid (B + A.block 0 0) p := by
  funext i
  cases i <;> simp [paid, Edges.fee_block_inl, Edges.fee_block_inr]
  abel

private lemma inr_paid :
    (k + paid B p) ∘ Sum.inr =
      (fun j : κ => k (.inr j) + ∑ i : ι, (B (.inl i) (.inr j)).mass)
      + paid (B.submatrix Sum.inr) (p ∘ Sum.inr) := by
  funext j
  simp [paid, Edges.fee_eq, Fintype.sum_sum_type, add_assoc]

variable [S.Basic] {S}

lemma InternalRaw.internal (h : S.InternalRaw)
      (B : Edges (ι ⊕ κ) Packet) (k : ι ⊕ κ → ℝ) (_hk : ∀ i, 0 < k i)
      (A : Edges ι Packet) (d : ι → ℝ) (hd : A.fee ≤ d)
      (p : ι ⊕ κ → Packet) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t) :
    let B' := B + A.block 0 0
    let k' := k - Sum.elim d 0
    let c := ∑ i : ι, (p (.inl i)).mass
    let w := fun i : ι => k (.inl i) + B.fee (.inl i) + (p (.inl i)).comass
    let E := (B.aug p).submatrix (Sum.map (Sum.inr (α := ι)) id)
    let l := fun j : κ => k (.inr j) + ∑ i : ι, (B (.inl i) (.inr j)).mass
    S.v (B.aug p) (vaug k t) - S.v (B'.aug p) (vaug k' t) ≤
      (t+c-b) * (S.v B k - S.v B' k') +
        budget w * S.v E (vaug l b) := by
  have hc : b + ∑ j : κ, (p (.inr j)).mass ≤ t + ∑ j, (p j).mass := by
    rw [Fintype.sum_sum_type]
    exact add_le_add ht (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Packet.mass_nonneg _))
  have H := h (B.profile_lsc G) (A.profile_lsc G) (S.fins_regular p)
    (k + paid B p) (sub_nonneg.mpr hd)
    (add_nonneg hb (Finset.sum_nonneg fun _ _ => Packet.mass_nonneg _)) hc
  dsimp only at H
  rw [← Edges.profile_zero, ← Edges.profile_block_zero, ← Edges.profile_add, sub_paid,
      iris_paid, iris_paid, irisLen_paid, irisLen_paid,
      ← Edges.profile_submatrix, inr_paid,
      show fins G p ∘ Sum.inr = fins G (p ∘ Sum.inr) by rfl] at H
  intro B' k' c w E l
  have he := S.iris_paid (B.submatrix Sum.inr) (p ∘ Sum.inr) l b
  simp only [Function.comp_apply] at he
  rw [he,
      show (k + paid B p) ∘ Sum.inl = w by funext; simp [paid, w, add_assoc],
      show t + ∑ j, (p j).mass - (b + ∑ j : κ, (p (.inr j)).mass) = t+c-b by
        rw [Fintype.sum_sum_type]; unfold c; abel,
      show (B.submatrix Sum.inr).aug (p ∘ Sum.inr) = E by
        ext i j; cases i <;> cases j <;> rfl] at H
  exact H

end Sky

/-! ## Passing capacity split estimates to probe losses -/

namespace Sky
variable (S : Sky G a)

def irisInc [Finite ι] (E : Edges ι (Profile G)) (w : ι → ℝ)
    (s t : ℝ) (q : ι → Profile G) := S.iris E q w t - S.iris E q w s

/-- Increment comparison at actual widths. -/
def SplitRaw : Prop :=
  ∀ {ι : Type} [Finite ι] {E : Edges ι (Profile G)} (_ : E.Lsc) (w)
    {s t : ℝ} (_ : s ≤ t) {p q r : ι → Profile G}
    (_ : ∀ i, S.regular (p i)) (_ : ∀ i, S.regular (q i)) (_ : ∀ i, S.regular (r i))
    (_ : p ≤ q) (_ : p ≤ r),
    S.irisInc E w s t q + S.irisInc E w s t r ≤
      S.irisInc E w s t p + (t-s) * S.irisLen E (q ⊔ r) w

variable [S.Basic] [Fintype ι]

lemma irisInc_paid (B : Edges ι Packet) (p : ι → Packet) (k : ι → ℝ) (t T : ℝ) :
    S.irisInc (B.profile G) (k + paid B p) (t + ∑ i, (p i).mass) (T + ∑ i, (p i).mass)
      (fins G p) = (T-t) * S.v B k - (S.probeLoss B k p T - S.probeLoss B k p t) := by
  rw [irisInc, iris_paid, iris_paid, probeLoss, probeLoss]
  ring

lemma le_irisInc_add (B : Edges ι Packet) (p q : ι → Packet) (k : ι → ℝ)
    {t : ℝ} (h : (∑ i, (q i).mass) ≤ t) (T : ℝ) :
    let l := k - fun i => (q i).comass
    (T-t) * S.v B l - S.probeLoss B l (p+q) (T-∑ i, (q i).mass) ≤
      S.irisInc (B.profile G) (k + paid B p) (t + ∑ i, (p i).mass) (T + ∑ i, (p i).mass)
        (fins G (p+q)) := by
  intro l
  let c := ∑ i, (q i).mass
  have add x : x + ∑ i, (p i).mass = x - c + ∑ i, ((p+q) i).mass := by
    simp only [Pi.add_apply, Packet.mass_add, Finset.sum_add_distrib, c]; abel
  rw [show k + paid B p = l + paid B (p+q) by rw [paid_more]; unfold l; abel,
      add t, add T, irisInc_paid, sub_sub_sub_cancel_right]
  gcongr
  exact sub_le_self _ (S.probeLoss_nonneg _ _ _ (sub_nonneg.mpr h))

omit [Fintype ι] in
lemma fins_sup (p q r : ι → Packet)
    (hd : ∀ i, Disjoint ((q i).profile G).support ((r i).profile G).support) :
    fins G (p+q) ⊔ fins G (p+r) = fins G (p+q+r) := by
  funext i
  simp only [Pi.sup_apply, fins, Pi.add_apply, Packet.profile_star,
    Packet.profile_add]
  have e (X Y Z : Profile G) : (X+Y) ⊔ (X+Z) = X + (Y ⊔ Z) := by
    ext; simp [max_add_add_left]
  rw [← Profile.rev_sup, e, CellTools.sup_eq_add (hd i), add_assoc]

omit [Fintype ι] in
lemma fins_le_more (G : QGroup) (p q : ι → Packet) :
    fins G p ≤ fins G (p+q) := by
  rw [fins_add]; intro; exact le_self_add

variable {S}

lemma SplitRaw.probeSplit (h : S.SplitRaw) (B : Edges ι Packet) (k : ι → ℝ)
      (p p' p'' : ι → Packet)
      (hdisj : ∀ i, Disjoint ((p' i).profile G).support ((p'' i).profile G).support)
      {t T : ℝ}
      (h' : (∑ i, (p' i).mass) ≤ t) (h'' : (∑ i, (p'' i).mass) ≤ t) (hT : t ≤ T) :
    let u := fun i => (p' i).comass
    let v := fun i => (p'' i).comass
    S.probeLoss B k p T - S.probeLoss B k p t ≤
      S.probeLoss B (k-u) (p+p') (T-∑ i, (p' i).mass) +
      S.probeLoss B (k-v) (p+p'') (T-∑ i, (p'' i).mass) +
      (T-t) * (S.v B k - S.v B (k-u) - S.v B (k-v) + S.v B (k-u-v)) := by
  intro u v
  have H := (add_le_add (S.le_irisInc_add B p p' k h' T)
    (S.le_irisInc_add B p p'' k h'' T)).trans
    (h (B.profile_lsc _) _ (add_le_add hT le_rfl)
      (S.fins_regular _) (S.fins_regular _) (S.fins_regular _)
      (fins_le_more _ _ _) (fins_le_more _ _ _))
  rw [fins_sup _ _ _ hdisj, irisInc_paid, add_sub_add_right_eq_sub,
      show k + paid B p = k-u-v + paid B (p+p'+p'') by
        rw [paid_more, paid_more]; unfold u v; abel,
      irisLen_paid] at H
  linear_combination H

end Sky

/-! ## Passing two-projection estimates to effective widths -/

structure IsTest (P Q : ι → Profile G) : Prop where
  below (i : ι) : (Q i).CompactlyBelow (P i)
  lsc (i : ι) : (Q i).Lsc

lemma exists_tests (P : ι → Profile G) (hp : ∀ i, (P i).Lsc) :
    ∃ Q : ℕ → ι → Profile G, (∀ n, IsTest P (Q n)) ∧
      Tendsto (fun n i => (Q n i).mass) atTop (𝓝 (fun i => (P i).mass)) := by
  choose s hs using fun i => (hp i).exhaust
  refine ⟨fun n i => s i n, fun n => ⟨fun i => (hs i).below n, fun i => (hs i).lsc n⟩, ?_⟩
  exact tendsto_pi_nhds.mpr fun i => Profile.continuous_mass.continuousAt.tendsto.comp (hs i).tendsto

/-- Incoming list at a surviving vertex from a removed vertex `x`. -/
def Edges.out {M : Type} [AddCommMonoid M] [StarAddMonoid M]
    (E : Edges ι M) (x : ι) (i : {j // j ≠ x}) := E x i

namespace Sky

variable (S : Sky G a)

/-- Remove a vertex and charge a vector of incoming slot masses to the
surviving vertices (all in actual widths). -/
def ghost [Finite ι] (E : Edges ι (Profile G)) (w : ι → ℝ)
    (x : ι) (m : {i // i ≠ x} → ℝ) :=
  S.raw (E.erase x) (verase w x - m)

/-- Two projections, tested with inner profiles. -/
def TwoRaw : Prop :=
  ∀ {ι : Type} [Finite ι] {E : Edges ι (Profile G)} (_ : E.Lsc) (w)
    {x z : ι} (_ : x ≠ z) {P Q} (_ : IsTest (E.out x) P) (_ : IsTest (E.out z) Q)
    {s t : ℝ} (_ : 0 ≤ s) (_ : 0 ≤ t),
  S.raw E w - S.raw E (w - atOne x s) ≤
    t * (S.ghost E w z (fun i => (Q i).mass)
      - S.ghost E (w - atOne x s) z (fun i => (Q i).mass)) +
    s * S.ghost E (w - atOne z t) x (fun i => (P i).mass)

variable [S.Basic] [Finite ι]

lemma ghost_tendsto {E : Edges ι (Profile G)} (h : E.Lsc)
    (x : ι) {m : ℕ → {i // i ≠ x} → ℝ}
    (hm : Tendsto m atTop (𝓝 (fun i => (E x i).mass))) (k : ι → ℝ) :
    Tendsto (fun n => S.ghost E (k + E.cost) x (m n))
      atTop (𝓝 (S.vol (E.erase x) (verase k x))) := by
  have e := S.raw_erase E (k + E.cost) x
  rw [add_sub_cancel_right] at e
  rw [← e]
  exact (S.continuous_raw (h.erase x)).continuousAt.tendsto.comp (tendsto_const_nhds.sub hm)

variable {S}

lemma TwoRaw.vol (h : S.TwoRaw) {E : Edges ι (Profile G)} (hE : E.Lsc) (k : ι → ℝ)
    {x z : ι} (hne : x ≠ z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S.vol E k - S.vol E (k - atOne x s) ≤
      t * (S.vol (E.erase z) (verase k z) - S.vol (E.erase z) (verase (k-atOne x s) z)) +
        s * S.vol (E.erase x) (verase (k-atOne z t) x) := by
  obtain ⟨P,hP,hp⟩ := exists_tests (E.out x) (fun i => hE x i)
  obtain ⟨Q,hQ,hq⟩ := exists_tests (E.out z) (fun i => hE z i)
  refine ge_of_tendsto'
    ((((S.ghost_tendsto hE z hq k).sub (S.ghost_tendsto hE z hq _)).const_mul t).add
      ((S.ghost_tendsto hE x hp _).const_mul s)) (fun n => ?_)
  have H := h hE (k+E.cost) hne (hP n) (hQ n) hs ht
  rw [add_sub_right_comm, add_sub_right_comm k, raw_add_cost, raw_add_cost] at H
  exact H

lemma TwoRaw.v (h : S.TwoRaw) (B : Edges ι Packet) (k : ι → ℝ)
    {x z : ι} (hne : x ≠ z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S.v B k - S.v B (k - atOne x s) ≤
      t * (S.v (B.erase z) (verase k z) - S.v (B.erase z) (verase (k-atOne x s) z)) +
        s * S.v (B.erase x) (verase (k-atOne z t) x) :=
  h.vol (B.profile_lsc _) k hne hs ht

lemma TwoRaw.projectTwo (h : S.TwoRaw) (B : Edges ι Packet) (k : ι → ℝ) (x : ι)
      (p : ι → Packet) {s t T : ℝ} (hs : 0 ≤ s) (_ht : 0 ≤ t) (hT : t ≤ T) :
    S.v (B.aug p) (vaug (k + atOne x s) T) - S.v (B.aug p) (vaug k T) ≤
      (T-t) * (S.v B (k + atOne x s) - S.v B k) +
        s * S.v ((B.erase x).aug (verase p x)) (vaug (verase k x) t) := by
  have H := h.v (B.aug p) (vaug (k + atOne x s) T)
    (show Sum.inl x ≠ Sum.inr () by simp) hs (sub_nonneg.mpr hT)
  rw [show vaug (k + atOne x s) T - atOne (.inl x) s = vaug k T by
        funext j; cases j <;> simp [atOne],
      show vaug (k + atOne x s) T - atOne (.inr ()) (T-t) = vaug (k+atOne x s) t by
        funext j; cases j <;> simp [atOne]] at H
  simpa only [v_erase_aug_inr, v_erase_aug_inl, verase_add, verase_atOne, add_zero] using H

end Sky

/-! ## Passing double-probe estimates to effective widths -/

namespace Sky
variable (S : Sky G a)

/-- Excess over the trivial upper bound. -/
def surplus [Finite ι] (E : Edges ι (Profile G)) (q : ι → Profile G)
    (w : ι → ℝ) (t : ℝ) :=
  S.iris E q w t - t * S.irisLen E q w

/-- Double-probe test at actual widths. -/
def DoubleRaw : Prop :=
  ∀ {ι : Type} [Finite ι] {E : Edges ι (Profile G)} {p q Q : ι → Profile G}
    (_ : E.Lsc) (_ : ∀ i, (p i).Lsc) (_ : ∀ i, S.regular (q i))
    (_ : IsTest p Q)
    (w : ι → ℝ) {s t : ℝ} (_ : 0 ≤ s) (_ : 0 ≤ t),
  s * S.surplus E q (w - fun i => (Q i).mass) t ≤
    S.surplus (E.aug (fun i => (p i).rev)) (vaug q 0) (vaug w s) t

variable [S.Basic]

lemma continuous_surplus [Finite ι] {E : Edges ι (Profile G)} (h : E.Lsc)
    {q : ι → Profile G} (g : ∀ i, S.regular (q i)) (t : ℝ) :
    Continuous (fun w => S.surplus E q w t) :=
  (S.continuous_iris h g t).sub (continuous_const.mul (S.continuous_irisLen h _))

lemma surplus_paid [Fintype ι] (B : Edges ι Packet) (p : ι → Packet)
    (k : ι → ℝ) (t : ℝ) :
    S.surplus (B.profile G) (fins G p) (k + paid B p) (t + ∑ i, (p i).mass) =
      S.v (B.aug p) (vaug k t) - (t + ∑ i, (p i).mass) * S.v B k := by
  rw [surplus, iris_paid, irisLen_paid]

variable {S}

lemma DoubleRaw.full (h : S.DoubleRaw) [Finite ι] {E : Edges ι (Profile G)}
    {p q : ι → Profile G} (hE : E.Lsc) (hp : ∀ i, (p i).Lsc) (hq : ∀ i, S.regular (q i))
    (w : ι → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s * S.surplus E q (w - fun i => (p i).mass) t ≤
      S.surplus (E.aug (fun i => (p i).rev)) (vaug q 0) (vaug w s) t := by
  obtain ⟨Q,hQ,H⟩ := exists_tests p hp
  exact le_of_tendsto'
    (((S.continuous_surplus hE hq t).continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := w)).sub H)).const_mul s)
    (fun n => h hE hp hq (hQ n) w hs ht)

lemma DoubleRaw.probeDouble (h : S.DoubleRaw) [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
      (p q : ι → Packet) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let w := s + ∑ i, (p i).mass
    let u := t + ∑ i, (q i).mass
    u * S.v (B.aug p) (vaug k s) + w * S.v (B.aug q) (vaug k t)
        - w * u * S.v B k ≤
      S.v ((B.aug p).aug (vaug q 0)) (vaug (vaug k s) t) := by
  have H := h.full (B.profile_lsc _) (fun i => Basic.regular_lsc (S.fins_regular p i))
    (S.fins_regular q) (k + (paid B q + fun i => (p i).comass))
    (add_nonneg hs (Finset.sum_nonneg (fun i _ => (p i).mass_nonneg) (s := Finset.univ)))
    (add_nonneg ht (Finset.sum_nonneg (fun i _ => (q i).mass_nonneg) (s := Finset.univ)))
  simp only [mass_fins S.full, add_sub_assoc, sub_self, add_zero, rev_fins] at H
  rw [surplus_paid, ← Edges.profile_aug, ← fins_vaug, vaug_add, ← paid_aug] at H
  have U := S.surplus_paid (B.aug p) (vaug q 0) (vaug k s) t
  rw [show (∑ i, (vaug q 0 i).mass) = ∑ i, (q i).mass by simp [Fintype.sum_sum_type]] at U
  rw [U] at H
  dsimp only
  linear_combination H

end Sky

/-! ## Passing the three-vertex estimate to effective widths -/

namespace Sky
variable (S : Sky G a)

/-- Two-vertex volume; parameters `u,b` actual widths of base vertex and probe. -/
def duo (Q : Profile G) (u b : ℝ) :=
  S.iris (ι := Unit) 0 (fun _ => Q) (fun _ => u) b

/-- Three-vertex volume; base edge P goes first to second.
Edges Q,R are oriented from probe. -/
def trio (P Q R : Profile G) (u v b : ℝ) :=
  S.iris (ι := Unit ⊕ Unit) (Edges.aug 0 (fun _ => P))
    (vaug (fun _ => Q) R) (vaug (fun _ => u) v) b

/-- Three-vertex comparison at actual widths, for single slot reduction. -/
def ThreeRaw : Prop :=
  ∀ {P Q R : Profile G} (_ : P.Lsc) (_ : S.regular Q) (_ : S.regular R)
    (u v : ℝ) {b : ℝ} (_ : 0 < b)
    {F N : Profile G} (_ : F.Lsc) (_ : N.Lsc) (_ : P.Rect F N),
    b * (S.trio P Q R u v b - S.trio P Q R (u-F.mass) v b) ≤
      (S.duo Q u b - S.duo Q (u-F.mass) b) * S.duo R (v-N.mass) b

namespace ThreeRaw

variable {S}
private lemma telescope (f g : ℝ → ℝ) (b c : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ d ∈ Set.Icc 0 δ, ∀ u, b * (f u - f (u-d)) ≤ (g u - g (u-d)) * c)
    (u : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    b * (f (u+s) - f u) ≤ (g (u+s) - g u) * c := by
  obtain ⟨n,hn⟩ := exists_nat_gt (s/δ)
  have npos : 0 < (n:ℝ) := (div_nonneg hs hδ.le).trans_lt hn
  let d := s / n
  have hd : d ∈ Set.Icc 0 δ := ⟨div_nonneg hs npos.le,
    (div_le_iff₀ npos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hn.le)⟩
  let U (i : ℕ) := u + i*d
  have H (i : ℕ) : b * (f (U i) - f u) ≤ (g (U i) - g u) * c := by
    induction i with
    | zero => simp [U]
    | succ i ih =>
      have h' := h d hd (U (i+1))
      rw [show U (i+1) - d = U i by unfold U; push_cast; ring] at h'
      linear_combination ih + h'
  rw [← show U n = u+s by simp [U, d, mul_div_cancel₀ _ npos.ne']]
  exact H n

lemma full [S.Basic] (h : S.ThreeRaw)
    {P Q R : Profile G} (hp : P.Lsc) (hq : S.regular Q) (hr : S.regular R)
    (u v : ℝ) {b : ℝ} (hb : 0 < b) {s : ℝ} (hs : 0 ≤ s) :
    b * (S.trio P Q R (u+s) v b - S.trio P Q R u v b) ≤
      (S.duo Q (u+s) b - S.duo Q u b) * S.duo R (v-P.mass) b := by
  obtain ⟨N,hN⟩ := hp.exhaust
  have ht : Tendsto (fun n => S.duo R (v-(N n).mass) b)
      atTop (𝓝 (S.duo R (v-P.mass) b)) :=
    (S.continuous_iris (ι := Unit) Edges.lsc_zero (fun _ => hr) b).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun _ => tendsto_const_nhds.sub
        (Profile.continuous_mass.continuousAt.tendsto.comp hN.tendsto))
  refine ge_of_tendsto' (ht.const_mul _) fun n => ?_
  obtain ⟨δ,hδ,hrect⟩ := (hN.below n).thin_rect hp
  obtain ⟨e,he,step⟩ := CellTools.exists_cell G hδ
  refine telescope (fun x => S.trio P Q R x v b) (fun x => S.duo Q x b) _ _ he
    (fun d hd x => ?_) u hs
  obtain ⟨F,rfl,hF,hthin⟩ := step d hd
  exact h hp hq hr x v hb hF (hN.lsc n) (by simpa using hrect hthin)

private def twoEquiv (x y : ι) (hne : x ≠ y) (hc : ∀ i, i = x ∨ i = y) :
    Unit ⊕ Unit ≃ ι :=
  Equiv.ofBijective (vaug (fun _ => x) y)
    ⟨by rintro (i|i) (j|j) <;> simp [hne, Ne.symm hne],
      fun i => (hc i).elim (fun h => ⟨.inl (),h.symm⟩) (fun h => ⟨.inr (),h.symm⟩)⟩

private def threeEquiv (x y : ι) (hne : x ≠ y) (hc : ∀ i, i = x ∨ i = y) :
    ((Unit ⊕ Unit) ⊕ Unit) ≃ ι ⊕ Unit :=
  Equiv.ofBijective (vaug (vaug (fun _ => .inl x) (.inr ())) (.inl y))
    ⟨by rintro ((i|i)|i) ((j|j)|j) <;> simp [hne, Ne.symm hne],
      fun | .inr _ => ⟨.inl (.inr ()),rfl⟩
          | .inl i => (hc i).elim
            (fun h => ⟨.inl (.inl ()),congrArg Sum.inl h.symm⟩)
            (fun h => ⟨.inr (),congrArg Sum.inl h.symm⟩)⟩

section
variable (S) [S.Basic] [Finite ι]
variable (x y : ι) (hne : x ≠ y) (hc : ∀ i, i = x ∨ i = y)

include hne hc

private lemma raw_duo {E : Edges ι (Profile G)} (h : E.Lsc) (w : ι → ℝ) :
    S.raw E w = S.duo (E y x) (w x) (w y) := by
  rw [← S.raw_reindex h (twoEquiv x y hne hc)]
  unfold duo iris
  congr 1
  · ext i j
    cases i <;> cases j <;> simp [twoEquiv, Edges.rev_flip]
  · funext i; cases i <;> rfl

private lemma raw_trio {E : Edges (ι ⊕ Unit) (Profile G)}
    (h : E.Lsc) (w : ι ⊕ Unit → ℝ) :
    let X := Sum.inl x
    let Y := Sum.inl y
    let Z := Sum.inr ()
    S.raw E w = S.trio (E X Z) (E Y X) (E Y Z) (w X) (w Z) (w Y) := by
  dsimp only
  rw [← S.raw_reindex h (threeEquiv x y hne hc)]
  unfold trio iris
  congr 1
  · apply Edges.ext
    rintro ((i|i)|i) ((j|j)|j) <;> simp [threeEquiv, Edges.rev_flip]
  · funext i; rcases i with ((i|i)|i) <;> rfl

end

section

variable (S) [S.Basic] [Fintype ι]
variable (x y : ι) (hne : x ≠ y) (hc : ∀ i, i = x ∨ i = y)
variable (B : Edges ι Packet) (p : ι → Packet) (k : ι → ℝ) (T : ℝ)
include hne hc

private lemma three_v :
    S.v (B.aug p) (vaug k T) =
      S.trio ((p x).profile G) ((B y x).profile G) ((p y).profile G)
        (k x + paid B p x) (T + ∑ i, (p i).mass) (k y + paid B p y) := by
  rw [v_eq_raw, raw_trio S x y hne hc ((B.aug p).profile_lsc _)]
  simp [paid, Edges.fee_aug_inr]

private lemma two_v :
    S.v B k =
      S.duo ((B y x).profile G) (k x + B.fee x) (k y + B.fee y) := by
  rw [v_eq_raw, raw_duo S x y hne hc (B.profile_lsc _)]
  rfl

private lemma last_v :
    S.v ((B.erase x).aug (verase p x))
        (vaug (verase (k + fun i => (B x i).mass) x) T) =
      S.duo ((p y).profile G) (T + ∑ i, (p i).mass - (p x).mass) (k y + paid B p y) := by
  have hcov : ∀ i : {j // j ≠ x} ⊕ Unit, i = .inr () ∨ i = .inl ⟨y,hne.symm⟩
    | .inr _ => Or.inl rfl
    | .inl i => Or.inr (congrArg _ (Subtype.ext ((hc i).resolve_left i.2)))
  rw [two_v S _ _ (by simp) hcov]
  simp [Edges.fee_erase, Edges.fee_aug_inr, paid,
    ← sum_verase x (fun i => (p i).mass)]
  congr 1 <;> abel

end

lemma three [S.Basic] (h : S.ThreeRaw) [Finite ι] (B : Edges ι Packet) (k : ι → ℝ) (hk : ∀ i, 0 < k i)
      (x y : ι) (hne : x ≠ y) (hcover : ∀ i, i = x ∨ i = y)
      (p : ι → Packet) {s T : ℝ} (hs : 0 ≤ s) (_hT : 0 < T) :
    let k' := k + fun i => (p i).comass
    let k'' := verase (k + fun i => (B x i).mass) x
    k y * (S.v (B.aug p) (vaug (k + atOne x s) T) - S.v (B.aug p) (vaug k T)) ≤
      (S.v B (k' + atOne x s) - S.v B k') *
        S.v ((B.erase x).aug (verase p x)) (vaug k'' T) := by
  let := Fintype.ofFinite ι
  dsimp only
  calc
    _ ≤ (k y + paid B p y) * _ := by
      apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (paid_nonneg ..))
      apply sub_nonneg.mpr
      apply S.v_mono
      rintro (i|i)
      · exact le_add_of_nonneg_right (by simp [atOne]; split <;> simp [hs])
      · exact le_rfl
    _ ≤ _ := by
      have hb := add_pos_of_pos_of_nonneg (hk y) (paid_nonneg B p y)
      have H := h.full (Packet.lsc_profile G (p x))
        (Basic.regular_profile (B y x)) (Basic.regular_profile (p y))
        (k x + paid B p x) (T + ∑ i, (p i).mass) hb hs
      rw [Packet.mass_profile _ S.full] at H
      rw [three_v S x y hne hcover, three_v S x y hne hcover,
          two_v S x y hne hcover, two_v S x y hne hcover, last_v S x y hne hcover]
      simp only [paid, Pi.add_apply, atOne_self, atOne_other hne.symm, add_zero] at H ⊢
      convert H using 1 <;> congr 3 <;> abel

end ThreeRaw
end Sky

/-! ## Assembly of numerical comparisons -/

namespace Sky

variable (S : Sky G a)

theorem laws_raw [S.Basic] [S.ShrinkLaw] [S.Wing] [S.Zip]
    (two : S.TwoRaw) (split : S.SplitRaw) (double : S.DoubleRaw)
    (trio : S.ThreeRaw) (int : S.InternalRaw) : S.Laws := by
  have : S.Layered := S.wing_layered
  exact {
    zeroCenter := S.zip_zeroCenter
    projectTwo := two.projectTwo
    probeSplit := split.probeSplit
    probeDouble := double.probeDouble
    three := trio.three
    internal := int.internal
  }

end Sky

end OAI.NumberTheory.BSD.RADCOM.C09
