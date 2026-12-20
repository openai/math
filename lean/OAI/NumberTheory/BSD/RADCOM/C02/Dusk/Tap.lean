module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Digit

/-! # Tap laws and row feedback -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology
open scoped Classical

variable {S : Scene} {p : Nat.Primes} {A B : Type}
  [CommRing A] [Algebra (Cp p) A] [CommRing B] [Algebra (Cp p) B]


variable {r : Asset S p A} {l : Line S.Site} {x y : A}

lemma Free.push {x : Asset S p A} (h : Free x r) (φ : A →ₐ[Cp p] B) :
    Free (issue φ x) (issue φ r) := by
  simpa only [Free, map_add] using OrderHomClass.monotone (issue φ) h

@[gcongr] lemma issue_mono (φ : A →ₐ[Cp p] B) {x y : Asset S p A}
    (h : x ≤ y) : issue φ x ≤ issue φ y := OrderHomClass.monotone (issue φ) h

namespace State
variable (i : State S p)

abbrev warm : Pair S.Site → Pair S.Site :=
  fun l => ⟨l.site, l.score / i.t⟩

def port (l : Pair S.Site) (x : A) := Aero.port i.price (i.warm l) x

instance (l : Pair S.Site) (x : A) : Token (i.port l x) :=
  token_stock (Aero.stock_port ..)

lemma port_weaken (x : A) {l m} (h : Pair.Fits l m) : i.port l x ≤ i.port m x :=
  Aero.port_fit (u:=i.warm l) (v':=i.warm m) _ ⟨h.1, div_le_div_of_nonneg_right h.2 i.t_pos.le⟩ x

end State

lemma tap_pack (l : Line S.Site) (x : A) :
    tap p l x = pack (fun i => i.port (l i.n) x) := rfl


@[simp] lemma issue_tap (φ : A →ₐ[Cp p] B) (l : Line S.Site) (x : A) :
    issue φ (tap p l x) = tap p l (φ x) := by simp only [tap, issue_pack, Aero.issue_port]

lemma tap_weaken (x : A) {l m : Line S.Site} (h : ∀ᶠ n in atTop, (l n).Fits (m n)) :
    tap p l x ≤ tap p m x :=
  pack_mono (((tendsto_n S p).eventually h).mono fun i hi => i.port_weaken x hi)

lemma tap_flat (x : A) (s : S.Site) {a b} (h : a ≤ b) :
    tap p (flat s a) x ≤ tap p (flat s b) x :=
  tap_weaken x (.of_forall fun _ => ⟨rfl,h⟩)

@[simp] lemma tap_neg (l : Line S.Site) (x : A) : tap p l (-x) = tap p l x := by
  simp only [tap, Aero.port_neg]

lemma tap_add (l : Line S.Site) (x y : A) :
    tap p l (x + y) ≤ tap p l x + tap p l y := by
  rw [tap, tap, tap, ← pack_add]
  refine pack_mono (.of_forall fun i => ?_)
  rw [Aero.port, Aero.port, Aero.port, ← Aero.mint_prod]
  exact Aero.via (Device.tap_add ..)

lemma tap_mul (s : ℕ → S.Site) (a b : ℕ → ℝ) (x y : A) :
    tap p (fun n => ⟨s n, a n + b n⟩) (x * y) ≤
    tap p (fun n => ⟨s n, a n⟩) x + tap p (fun n => ⟨s n, b n⟩) y := by
  rw [tap, tap, tap, ← pack_add]
  refine pack_mono (.of_forall fun i => ?_)
  simp only [Aero.port, add_div, ← Aero.mint_prod]
  exact Aero.via (Device.tap_mul ..)

lemma tap_pow_recover (s : S.Site) (a b : ℝ) (x : A) {k : ℕ} (hk : 0 < k) :
    tap p (flat s a) x ≤
    tap p (flat s (k*a)) (x^k) + tap p (flat s b) x := by
  have hc : Tendsto (fun i => |a / i.t - b / i.t| * k) (dawn S p) (𝓝 0) := by
    simpa using (((tendsto_t_real S p).const_div_atTop a).sub
      ((tendsto_t_real S p).const_div_atTop b)).abs.mul_const (k:ℝ)
  rw [← add_zero (tap p _ (x^k) + _), ← map_zero cash, ← pack_coin_lim hc]
  unfold tap
  rw [← pack_add, ← pack_add]
  refine pack_mono (.of_forall fun i => ?_)
  simp only [Aero.port, flat, mul_div_assoc, ← Aero.mint_prod, ← Aero.mint_bonus]
  exact Aero.via (Device.tap_pow_recover _ _ _ _ _ hk)

variable {α : Type} [Finite α]

lemma State.port_stamp (i : State S p) (l : Pair S.Site) (x : α → Cp p)
    (h : ∀ a, ‖x a‖ ≤ Real.exp (-l.score)) :
    i.port l x ≤ Aero.stamp i.market l.site x := by
  refine Aero.stamp_port fun a ha => ?_
  rw [State.log_w]
  change l.score / i.t + _ ≤ 0
  rw [← add_div]
  apply div_nonpos_of_nonpos_of_nonneg _ i.t_pos.le
  linarith [(Real.log_le_iff_le_exp (norm_pos_iff.mpr ha)).mpr (h a)]


lemma tap_stamp (s : S.Site) {a : ℝ} (x : α → Cp p)
    (h : ∀ i, ‖x i‖ ≤ Real.exp (-a)) :
    tap p (flat s a) x ≤ stamp S p s x :=
  pack_mono (.of_forall fun i => i.port_stamp ⟨s,a⟩ x h)

lemma State.port_const (i : State S p) (l : Pair S.Site) (c : Cp p)
    (h : ‖c‖ ≤ Real.exp (-l.score)) :
    i.port l (algebraMap _ A c) ≤ 0 := by
  have h := i.port_stamp l (fun _ : Unit => c) (fun _ => h)
  have e : Aero.stamp i.market l.site (fun _ : Unit => c) = 0 := by
    rw [← Aero.labels_zero]
    exact Aero.labels_eq (by simp)
  rw [e] at h
  have hh := OrderHomClass.monotone (Aero.issue ((Algebra.ofId (Cp p) A).comp
    (Pi.evalAlgHom (Cp p) (fun _ : Unit => Cp p) ()))) h
  rw [State.port, Aero.issue_port, map_zero] at hh
  exact hh

lemma tap_const (l : Line S.Site) (c : Cp p)
    (h : ∀ᶠ n in atTop, ‖c‖ ≤ Real.exp (-(l n).score)) :
    tap p l (algebraMap _ A c) = 0 := by
  refine le_antisymm ?_ (token_nn _)
  rw [← pack_zero]
  exact pack_mono (((tendsto_n S p).eventually h).mono fun i hi => i.port_const _ c hi)

@[simp] lemma tap_zero (l : Line S.Site) : tap p l (0:A) = 0 := by
  simpa only [map_zero] using tap_const (A:=A) l (0:Cp p) (.of_forall fun _ =>
    by rw [norm_zero]; positivity)

namespace Free

lemma tapAdd (hx : Free (tap p l x) r) (hy : Free (tap p l y) r) :
    Free (tap p l (x+y)) r := (hx.add hy).weaken (tap_add l x y)

lemma tapNeg (hx : Free (tap p l x) r) : Free (tap p l (-x)) r := by
  simpa only [tap_neg]

lemma tapSub (hx : Free (tap p l x) r) (hy : Free (tap p l y) r) :
    Free (tap p l (x-y)) r := by rw [sub_eq_add_neg]; exact hx.tapAdd hy.tapNeg

lemma tapWeaken {m : Line S.Site} (hx : Free (tap p l x) r)
    (h : ∀ᶠ n in atTop, (m n).Fits (l n)) :
    Free (tap p m x) r := hx.weaken (tap_weaken _ h)

lemma flatWeaken {s : S.Site} {a b} (hx : Free (tap p (flat s b) x) r)
    (h : a ≤ b) :
    Free (tap p (flat s a) x) r := hx.weaken (tap_flat _ _ h)

end Free

namespace State
variable (i : State S p) (D : Book S.Site)

def web := D.pairs.image i.warm

def bank (x : A) := Aero.bank i.price (i.web D) x

instance (x : A) : Token (i.bank D x) := token_stock (Aero.stock_bank ..)

lemma port_bank {l m} (h : Pair.Fits l m) (hm : m ∈ D.pairs) (x : A) :
    i.port l x ≤ i.bank D x :=
  (i.port_weaken x h).trans (Aero.port_le_bank (Finset.mem_image_of_mem _ hm))

lemma port_bank_of_mem {l} (h : l ∈ D.pairs) (x : A) : i.port l x ≤ i.bank D x :=
  i.port_bank D ⟨rfl,le_rfl⟩ h x

lemma bank_le {x : A} {r : Aero.Asset i.market A} [Token r]
    (h : ∀ l ∈ D.pairs, i.port l x ≤ r) :
    i.bank D x ≤ r := by
  rw [bank, Aero.bank_sum]
  refine sum_le_token ?_
  rintro ⟨l,hl⟩ _
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hl
  exact h m hm

lemma bank_add (x y : A) :
    i.bank D (x+y) ≤ i.bank D x + i.bank D y := by
  refine i.bank_le _ (fun l h => le_trans ?_
    (add_le_add (i.port_bank_of_mem D h x) (i.port_bank_of_mem D h y)))
  rw [port, port, port, Aero.port, Aero.port, Aero.port, ← Aero.mint_prod]
  exact Aero.via (Device.tap_add ..)

@[simp] lemma issue_bank (φ : A →ₐ[Cp p] B) (x : A) :
    Aero.issue φ (i.bank D x) = i.bank D (φ x) := by
  simp only [bank, Aero.bank_sum, map_sum, Aero.issue_port]


@[simp] lemma bank_neg (x : A) : i.bank D (-x) = i.bank D x := by
  simp only [bank, Aero.bank_sum, Aero.port_neg]

@[simp] lemma bank_zero : i.bank D (0:A) = 0 := by
  refine le_antisymm (i.bank_le _ fun l _ => ?_) (token_nn _)
  simpa only [map_zero] using i.port_const (A:=A) l 0 (by rw [norm_zero]; positivity)

end State

abbrev Web (X : Type) := ℕ → Book X

variable (w : Web S.Site)

def bank (p : Nat.Primes) {A : Type} [CommRing A] [Algebra (Cp p) A]
    (w : Web S.Site) (x : A) : Asset S p A :=
  pack fun i => i.bank (w i.n) x

instance (x : A) : Token (bank p w x) := by unfold bank; infer_instance

@[simp] lemma issue_bank (φ : A →ₐ[Cp p] B) (x : A) :
    issue φ (bank p w x) = bank p w (φ x) := by simp [bank]

@[simp] lemma bank_neg (x : A) : bank p w (-x) = bank p w x := by simp [bank]

@[simp] lemma bank_zero : bank p w (0:A) = 0 := by simp [bank]

lemma bank_add (x y : A) : bank p w (x+y) ≤ bank p w x + bank p w y := by
  rw [bank, bank, bank, ← pack_add]
  exact pack_mono (.of_forall fun i => i.bank_add ..)

lemma tap_bank (x : A) (h : ∀ᶠ n in atTop, ∃ m ∈ (w n).pairs, (l n).Fits m) :
    tap p l x ≤ bank p w x :=
  pack_mono (((tendsto_n S p).eventually h).mono fun i ⟨_,hm,hf⟩ => i.port_bank _ hf hm x)


lemma bank_taps (x : A) {ι : Type*} (s : Finset ι) (f : ι → Line S.Site)
    (h : ∀ᶠ n in atTop, ∀ m ∈ (w n).pairs, ∃ j ∈ s, m.Fits (f j n)) :
    bank p w x ≤ ∑ j ∈ s, tap p (f j) x := by
  simp_rw [tap_pack]
  rw [← pack_sum]
  refine pack_mono (((tendsto_n S p).eventually h).mono fun i hi => ?_)
  refine i.bank_le _ fun m hm => ?_
  obtain ⟨j,hj,hf⟩ := hi m hm
  exact (i.port_weaken x hf).trans (le_token_sum (f:=fun j => i.port (f j i.n) x) hj)

variable {w}

lemma free_bank {ι : Type*} (s : Finset ι) (f : ι → Line S.Site)
    (h : ∀ᶠ n in atTop, ∀ m ∈ (w n).pairs, ∃ j ∈ s, m.Fits (f j n))
    (hx : ∀ j ∈ s, Free (tap p (f j) x) r) :
    Free (bank p w x) r :=
  (free_sum hx).weaken (bank_taps w x s f h)


/-! ## Closing a row -/

open Polynomial

namespace State

variable (i : State S p) (m : Pair S.Site)

/-- Feedback polynomial variable via a row leg. -/
def row (r : Aero.Asset i.market A[X]) : Aero.Asset i.market A :=
  Aero.mint _ (r.dev.row (i.warm m))

lemma run_row (r : Aero.Asset i.market A[X]) (R) :
    Aero.run R (i.row m r) = Aero.run (Device.rowRead R (i.warm m)) r := by
  conv_rhs => rw [← Aero.mint_dev r]
  rw [row, Aero.run_mint, Aero.run_mint]
  exact Device.bill_row ..

lemma row_mono : Monotone (i.row (A:=A) m) :=
  fun _ _ h => Aero.asset_le fun R => by rw [run_row, run_row]; exact Aero.run_le_run _ h

lemma row_coin (r : Aero.Asset i.market A[X]) (c) :
    i.row m (r + Aero.coin c) = i.row m r + Aero.coin c :=
  Aero.asset_ext fun R => by rw [run_row, Aero.run_coin, Aero.run_coin, run_row]

lemma row_mint (D : Device S.Site A[X]) :
    i.row m (Aero.mint _ D) = Aero.mint _ (D.row (i.warm m)) :=
  Aero.asset_ext fun R => by
    rw [run_row, Aero.run_mint, Aero.run_mint]
    exact (Device.bill_row ..).symm


lemma row_issue_add (r : Aero.Asset i.market A) (s : Aero.Asset i.market A[X]) :
    i.row m (Aero.issue CAlgHom r + s) = r + i.row m s := by
  obtain ⟨D,rfl⟩ := Aero.mint_surj _ r
  obtain ⟨E,rfl⟩ := Aero.mint_surj _ s
  rw [Aero.issue_mint, ← Aero.mint_prod, row_mint, row_mint, ← Aero.mint_prod]
  exact Aero.same (Device.row_inject ..)

lemma issue_row (φ : A →ₐ[Cp p] B) (r : Aero.Asset i.market A[X]) :
    Aero.issue φ (i.row m r) = i.row m (Aero.issue (mapAlgHom φ) r) := by
  obtain ⟨D,rfl⟩ := Aero.mint_surj _ r
  rw [row_mint, Aero.issue_mint, Aero.issue_mint, row_mint]
  refine Aero.mint_eq (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl)
  rintro ⟨j,n⟩
  exact (coeff_map (p:=D.val j) φ.toRingHom n).symm

end State

variable (l)

def row : Asset S p A[X] →o Asset S p A :=
  Fog.map (dawn S p) (fun i => i.row (l i.n)) (fun i => i.row_mono _) (fun i => i.row_coin _)

lemma row_pack (r) :
    row (p:=p) (A:=A) l (pack r) = pack (fun i => i.row (l i.n) (r i)) :=
  Fog.map_of ..

lemma row_issue_add (r : Asset S p A) (s : Asset S p A[X]) :
    row l (issue CAlgHom r + s) = r + row l s := by
  induction r using pack_ind
  induction s using pack_ind
  simp only [issue_pack, ← pack_add, row_pack, State.row_issue_add]

lemma issue_row (φ : A →ₐ[Cp p] B) (r : Asset S p A[X]) :
    issue φ (row l r) = row l (issue (mapAlgHom φ) r) := by
  induction r using pack_ind
  simp only [row_pack, issue_pack, State.issue_row]
