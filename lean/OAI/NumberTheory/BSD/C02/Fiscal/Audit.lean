module
public import OAI.NumberTheory.BSD.C02.Fiscal.Path
public import OAI.NumberTheory.BSD.C02.Fiscal.Device
public import OAI.NumberTheory.BSD.C02.Fiscal.Ribbon
import OAI.NumberTheory.BSD.C02.Compare.CombCard
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Audit of a matrix invoice

We book a matrix observation in the archimedean ledger. The QR certificate
permits rebasing on the column leg: we trade the large column entries for
column score adjustments. Then both matrices can be stripped together on
the row leg, up to the row score bound, leaving a wire; this gives
nonnegativity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun
open Filter RankCircuits
open scoped Classical

variable {α β : Type}

lemma SqrtDim.congr {X Y : Ix → Type} (hx : SqrtDim X)
    (h : ∀ d, Nat.card (Y d) = Nat.card (X d)) : SqrtDim Y := by
  unfold SqrtDim; simpa only [h]

lemma SqrtDim.fixed (X : Type) : SqrtDim (fun _ => X) := by
  refine ⟨1, ?_⟩
  filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_cast_t).eventually
    (eventually_ge_atTop (Real.log (Nat.card X)))] with d hd
  exact hd.trans_eq (one_mul _).symm

section

variable {X Y Z : Ix → Type} [∀ d, Fintype (X d)] [∀ d, Fintype (Y d)] [∀ d, Fintype (Z d)]

abbrev Lev (X : Ix → Type) := ∀ d, X d → ℝ

/-- Two legs, each scored. -/
def twin (p q : Site) (A : BeamData α X Y) (u : Lev X) (v : Lev Y) : Ledger α :=
  plate p q A fun d x => u d x.1 + v d x.2

lemma twin_swap (p q : Site) (A : BeamData α X Y) (u : Lev X) (v : Lev Y) :
    twin p q A u v = twin q p (fun d a j i => A d a i j) v u := by
  unfold twin plate
  rw [beam_swap]
  simp only [add_comm (u _ _)]

variable [Finite α] {p q : Site}

lemma twin_left (hx : Thin X) (hz : Thin Z) (hy : Thin Y)
    {A : BeamData α Z Y} {B : BeamData α X Y}
    {u : Lev Z} {w : Lev X} {v : Lev Y} {c : Ix → ℝ}
    (M : ∀ d, X d → Z d → ℂ)
    (hm : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, ∀ i k, Spot d.t (M d i k) (u d k - w d i + c d + ε))
    (he : ∀ᶠ d in tailF, ∀ a i j, B d a i j = ∑ k, M d i k * A d a k j) :
    twin p q B w v ≤ twin p q A u v + bill c := by
  refine beam_edit hx hz hy (fun d i k => glow d.t (w d i - u d k) * M d i k) ?_ ?_
  · intro ε hε
    filter_upwards [hm hε] with d hd i k
    exact ((spot_glow ..).mul (hd i k)).mono (by cash only)
  · filter_upwards [he] with d hd a i j
    rw [hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_mul_mul_comm (glow d.t (_ - _)), ← glow_add, ← add_assoc, sub_add_cancel]

lemma twin_right (hx : Thin X) (hz : Thin Z) (hy : Thin Y)
    {A : BeamData α X Z} {B : BeamData α X Y}
    {u : Lev X} {v : Lev Z} {w : Lev Y} {c : Ix → ℝ}
    (M : ∀ d, Y d → Z d → ℂ)
    (hm : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, ∀ j k, Spot d.t (M d j k) (v d k - w d j + c d + ε))
    (he : ∀ᶠ d in tailF, ∀ a i j, B d a i j = ∑ k, M d j k * A d a i k) :
    twin p q B u w ≤ twin p q A u v + bill c := by
  rw [twin_swap, twin_swap p q]
  exact twin_left hy hz hx M hm (he.mono fun _ hd _ _ _ => hd ..)

lemma twin_score (hx : Thin X) (hy : Thin Y) {A : BeamData α X Y}
    {u w : Lev X} {v : Lev Y} {c : ℝ}
    (h : ∀ᶠ d in tailF, ∀ i, w d i ≤ u d i + c) :
    twin p q A w v ≤ twin p q A u v + coin c := by
  rw [← bill_const]
  refine twin_left hx hx hy (fun _ i k => if i = k then 1 else 0) ?_ (by simp)
  intro ε hε
  filter_upwards [h] with d hd i k
  split
  · subst k; exact (spot_one _).mono (by cash only [hd i, hε])
  · exact spot_zero ..

lemma twin_packed [∀ d, Nonempty (X d)] [Fintype β] (p q : Base) (f : α → β)
    (u : Lev X) (hx : Thin X) (c : Ix → ℝ) :
    twin (loc p) (loc q) (fun d a i (j : X d × β) =>
      if i = j.1 ∧ f a = j.2 then 1 else 0) u (fun d _ => c d) =
    stamp (loc q) f + bill (fun d => pool (dist p q) (u d) + c d) := by
  rw [show (fun d => pool (dist p q) (u d) + c d) = (fun d => pool (dist p q) (u d)) + c from rfl,
    map_add, ← beam_wire p q u hx, ← add_assoc, add_comm (stamp ..), ← token_stamp]
  unfold twin plate beam token kiosk
  rw [← mint_prod, ← mint_scale]
  symm
  apply mint_iso (fun _ => .prodAssoc ..)
  · exact fun _ _ _ _ h => ⟨h.1.1,fun e => Prod.ext (h.1.2 e) (h.2 e)⟩
  · rintro d ⟨⟨i,j⟩,x⟩ a
    simp [glow_add, ite_and, mul_comm]

end

private lemma approx_choice {X : Ix → Type} [∀ d, Nonempty (X d)]
    (r : ∀ d, X d → ℝ → Prop) (hm : ∀ d x, Monotone (r d x))
    (hr : ∀ ⦃ε⦄, 0 < ε → ∀ᶠ d in tailF, ∃ x, r d x ε) :
    ∃ x : ∀ d, X d, ∀ ⦃ε⦄, 0 < ε → ∀ᶠ d in tailF, r d (x d) ε := by
  let S d : Set ℝ := {a | 0 ≤ a ∧ ∃ x, r d x a}
  have h (d : Ix) : ∃ x : X d, ∀ a ∈ S d, r d x (a + (d.t : ℝ)⁻¹) := by
    by_cases hs : (S d).Nonempty
    · obtain ⟨b,⟨_,x,hx⟩,hb⟩ := exists_lt_of_csInf_lt hs
        (show sInf (S d) < sInf (S d) + (d.t : ℝ)⁻¹ by simp)
      exact ⟨x, fun a ha => hm _ _ (hb.le.trans (add_le_add
        (csInf_le ⟨0,fun _ g => g.1⟩ ha) le_rfl)) hx⟩
    · exact ⟨Classical.arbitrary _, fun _ ha => (hs ⟨_,ha⟩).elim⟩
  choose x hx using h
  refine ⟨x,fun ε hε => ?_⟩
  have hhalf := half_pos hε
  filter_upwards [hr hhalf, tendsto_cast_t.inv_tendsto_atTop.eventually_le_const hhalf] with d hd ht
  exact hm _ _ ((add_le_add le_rfl ht).trans_eq (add_halves ε)) (hx d _ ⟨hhalf.le,hd⟩)

namespace Audit

abbrev patchOf {A : Slot} (b : Comb ℂ A) : Patch A b.col := ⟨b.mat,b.inv,b.right,b.left⟩

variable {K : Type} [Field K] (w : Cash K) (σ : Arch K)

abbrev Col (d : Ix) := (w.g d.t).col.carrier
abbrev Row (d : Ix) := (w.h d.t).col.carrier

lemma innerDim : SqrtDim (fun d => w.I d.t) := by
  obtain ⟨C,h⟩ := w.dim_bound
  exact ⟨C,by simpa only [Nat.card_eq_fintype_card] using tendsto_t.eventually h⟩

lemma colDim : SqrtDim (Col w) :=
  (innerDim w).congr fun _ => by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Comb.card_col _

lemma rowDim : SqrtDim (Row w) :=
  ((innerDim w).prod (.fixed w.X)).congr fun d => by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Comb.card_col (w.h d.t)

lemma colThin : Thin (Col w) := (colDim w).thin

lemma rowThin : Thin (Row w) := (rowDim w).thin

def gain : Lev (Col w) := fun d i => w.ell σ d.t i / d.t

lemma gain_bound : ∀ᶠ d in tailF, ∀ i, |gain w σ d i| ≤ w.B := by
  filter_upwards [tendsto_t.eventually (w.ell_bound σ)] with d h i
  rw [gain, abs_div, abs_of_pos (show 0 < (d.t : ℝ) by positivity), div_le_iff₀ (by positivity)]
  exact h i

lemma gain_sum : ∀ᶠ d in tailF, ∑ i, gain w σ d i = 0 := by
  filter_upwards [tendsto_t.eventually (w.qr σ 1 one_pos)] with d h
  unfold gain
  rw [← Finset.sum_div, show ∑ i : Col w d, w.ell σ d.t i = 0 from h.sum_eq_zero, zero_div]

structure Pair (d : Ix) where
  U : Patch (w.I d.t) (w.g d.t).col
  V : Patch (w.g d.t).col (w.g d.t).col

abbrev colMat (d : Ix) : Matrix (w.I d.t) (Col w d) ℂ := (emb σ (w.g d.t)).mat
abbrev tailMat (d : Ix) : Patch (w.I d.t * w.X) (w.h d.t).col :=
  patchOf (embZ (w.h d.t))

structure Fair (d : Ix) (p : Pair w d) (ε : ℝ) : Prop where
  um : ∀ i j, Spot d.t (p.U.mat i j) ε
  ui : ∀ i j, Spot d.t (p.U.inv i j) ε
  vm : ∀ i j, Spot d.t (p.V.mat i j) ε
  vi : ∀ i j, Spot d.t (p.V.inv i j) ε
  tri : p.V.Triangular (w.g d.t).score
  eq : colMat w σ d =
    p.U.mat * Matrix.diagonal (fun i => glow d.t (gain w σ d i)) * p.V.mat

lemma spot_of_small {t : ℕ+} {z : ℂ} {ε : ℝ} (h : ‖z‖ ≤ Real.exp (ε * t)) : Spot t z ε := by
  rw [spot_iff, mul_comm]; exact h

lemma exists_pair : ∃ p : ∀ d, Pair w d, ∀ ⦃ε⦄, 0 < ε →
    ∀ᶠ d in tailF, Fair w σ d (p d) ε := by
  have np (d) : Nonempty (Pair w d) :=
    ⟨⟨patchOf (emb σ (w.g d.t)), patchOf (Comb.diag ℂ _ (fun _ => 0))⟩⟩
  apply approx_choice
  · exact fun _ _ _ _ he h => ⟨fun _ _ => (h.um ..).mono he, fun _ _ => (h.ui ..).mono he,
      fun _ _ => (h.vm ..).mono he, fun _ _ => (h.vi ..).mono he, h.tri, h.eq⟩
  intro ε hε
  filter_upwards [tendsto_t.eventually (w.qr σ _ hε)] with d h
  obtain ⟨U,V,hu,hv,ht,he⟩ := h.factors
  refine ⟨⟨U,V⟩,fun _ _ => spot_of_small (hu.1 ..),fun _ _ => spot_of_small (hu.2 ..),
    fun _ _ => spot_of_small (hv.1 ..),fun _ _ => spot_of_small (hv.2 ..),ht,?_⟩
  simp only [glow, gain, mul_div_cancel₀ _ (show (d.t : ℝ) ≠ 0 by positivity)]
  exact he

def pair := (exists_pair w σ).choose

lemma fair {ε} (hε : 0 < ε) : ∀ᶠ d in tailF, Fair w σ d (pair w σ d) ε :=
  (exists_pair w σ).choose_spec hε

section
variable (d : Ix)

/-- Embedded coefficient. -/
def raw (x : w.X) (i : Col w d) (j : Row w d) := σ (w.coeff d.t x i j)

/-- Rebased coefficient. -/
def clean (x : w.X) (i : Col w d) (j : Row w d) :=
  ∑ k, (pair w σ d).U.mat k i * (tailMat w d).mat (k,x) j

def undo (x : w.X) (i : Col w d) (j : Row w d) :=
  ∑ k, (tailMat w d).inv j (k,x) * (pair w σ d).U.inv i k

abbrev patched {A B : Slot} (p : Patch A B) : Comb ℂ A :=
  ⟨B, p.mat, p.inv, p.right, p.left, fun _ => 0⟩

lemma clean_undo (x y : w.X) (i k : Col w d) :
    ∑ j, clean w σ d x i j * undo w σ d y k j =
      if i = k ∧ x = y then 1 else 0 :=
  Ribbon.val_mul_inv (patched (pair w σ d).U) (patched (tailMat w d)) x y i k

def forward (i k : Col w d) :=
  glow d.t (gain w σ d k) * (pair w σ d).V.mat k i

def backward (i k : Col w d) :=
  glow d.t (-gain w σ d i) * (pair w σ d).V.inv k i

lemma inverse (i k : Col w d) :
    ∑ m, backward w σ d i m * forward w σ d m k = if k = i then 1 else 0 := by
  unfold backward forward
  simp_rw [mul_comm (glow d.t (-_) * _),
    mul_mul_mul_comm (glow d.t (gain ..)), ← Finset.mul_sum]
  rw [← Matrix.mul_apply, Patch.right, Matrix.one_apply]
  by_cases h : k = i
  · subst k; simp [← glow_add]
  · simp [h]

lemma raw_eq (x : w.X) (i : Col w d) (j : Row w d) :
    raw w σ d x i j = ∑ k, colMat w σ d k i * (tailMat w d).mat (k,x) j := by
  simp only [raw, Cash.coeff, map_sum, map_mul, map_intCast]
  rfl

variable {w σ d}

lemma Fair.raw {ε} (h : Fair w σ d (pair w σ d) ε)
    (x : w.X) (i : Col w d) (j : Row w d) :
    Audit.raw w σ d x i j = ∑ k, forward w σ d i k * clean w σ d x k j := by
  rw [raw_eq, h.eq, Matrix.mul_assoc]
  simp_rw [Matrix.mul_apply (M := (pair w σ d).U.mat), Matrix.diagonal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [clean, Finset.mul_sum, forward]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [mul_comm ((pair w σ d).U.mat ..), mul_assoc]

lemma Fair.clean {ε} (h : Fair w σ d (pair w σ d) ε)
    (x : w.X) (i : Col w d) (j : Row w d) :
    Audit.clean w σ d x i j = ∑ k, backward w σ d i k * Audit.raw w σ d x k j := by
  symm
  simp_rw [h.raw, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, inverse]

end

lemma clean_bound {ε} (hε : 0 < ε) :
    ∀ᶠ d in tailF, ∀ x i j, Spot d.t (clean w σ d x i j) ε ∧ Spot d.t (undo w σ d x i j) ε := by
  have ha : 0 < ε / 3 := by positivity
  filter_upwards [fair w σ ha, (innerDim w).thin.bound ha,
    tendsto_t.eventually (w.cheap _ ha)] with d h hd hc x i j
  have hcost : ε / 3 + ε / 3 + vol d.t (w.I d.t) ≤ ε := by cash only [hd]
  constructor
  · exact (spot_sum fun k => (h.um k i).mul (spot_of_small (hc.1 (k,x) j))).mono hcost
  · exact (spot_sum fun k => (spot_of_small (hc.2 j (k,x))).mul (h.ui i k)).mono hcost

lemma raw_bound {ε} (hε : 0 < ε) :
    ∀ᶠ d in tailF, ∀ x i j, Spot d.t (raw w σ d x i j) (w.B + ε) := by
  have ha : 0 < ε / 3 := by positivity
  filter_upwards [clean_bound w σ ha, fair w σ ha, (colThin w).bound ha, gain_bound w σ]
    with d hc h hd hg x i j
  have hf (k) : Spot d.t (forward w σ d i k) (w.B + ε / 3) :=
    ((spot_glow ..).mono ((le_abs_self _).trans (hg k))).mul (h.vm k i)
  rw [h.raw]
  exact (spot_sum fun k => (hf k).mul (hc x k j).1).mono (by cash only [hd])

def colLev (s : ℝ) : Lev (Col w) := fun d i => s * (w.g d.t).score i
def rowLev (s : ℝ) : Lev (Row w) := fun d j => s * (w.h d.t).score j + -(s * w.rent d.t)

/-- Column scores after adding a multiple of the QR log lengths. -/
def adjLev (s z : ℝ) : Lev (Col w) := fun d i => colLev w s d i + z * gain w σ d i

@[simp] lemma adjLev_zero (s) : adjLev w σ s 0 = colLev w s := by
  funext d i; simp [adjLev]

def book (A : BeamData α (Col w) (Row w)) (c s : ℝ) : Ledger α :=
  twin (whereAt c s w.u) (whereAt c s w.v) A (colLev w s) (rowLev w s)

lemma path_book (A : BeamData α (Col w) (Row w)) (c s c' s' r : ℝ) :
    Path r (book w A c s) (book w A c' s') (book w A (blend r c c') (blend r s s')) := by
  unfold book twin
  apply path_plate (whereAt_mix ..) (whereAt_mix ..) (colDim w) (rowDim w) A
    (IsGrid.pair _ _) (IsGrid.pair _ _)
  intro d i
  unfold blend colLev rowLev
  ring

variable (f : α → w.X) (c s : ℝ)

/-- Actual booked invoice. -/
def actual : Ledger α := book w (fun d a => raw w σ d (f a)) c s

/-- Rebased invoice without QR gains. -/
def plain : Ledger α := book w (fun d a => clean w σ d (f a)) c s

def rebased (z : ℝ) : Ledger α :=
  twin (whereAt c s w.u) (whereAt c s w.v) (fun d a => clean w σ d (f a)) (adjLev w σ s z) (rowLev w s)

lemma rebased_zero : rebased w σ f c s 0 = plain w σ f c s := by
  rw [rebased, adjLev_zero]; rfl

lemma path_actual (c' s' r) :
    Path r (actual w σ f c s) (actual w σ f c' s') (actual w σ f (blend r c c') (blend r s s')) :=
  path_book ..

lemma path_plain (c' s' r) :
    Path r (plain w σ f c s) (plain w σ f c' s') (plain w σ f (blend r c c') (blend r s s')) :=
  path_book ..

variable [Finite α]

lemma pre_actual [Finite β] (g : β → α) :
    pre g (actual w σ f c s) = actual w σ (f ∘ g) c s := by
  unfold actual book twin plate beam; rw [pre_mint]; rfl

variable {s}

/-- Rebasing. Edit only the column leg; triangularity keeps this cheap. -/
lemma actual_eq (hs : 0 ≤ s) : actual w σ f c s = rebased w σ f c s 1 := by
  apply le_antisymm
  · apply le_trans _ (show rebased w σ f c s 1 + bill 0 ≤ _ from by simp)
    refine twin_left (colThin w) (colThin w) (rowThin w) (forward w σ) ?_ ?_
    · intro ε hε
      filter_upwards [fair w σ hε] with d h i k
      rcases lt_or_ge ((w.g d.t).score k) ((w.g d.t).score i) with g|g
      · rw [forward, (h.tri k i g).1, mul_zero]
        exact spot_zero ..
      · refine ((spot_glow ..).mul (h.vm k i)).mono ?_
        simp only [adjLev, colLev, Pi.zero_apply]
        cash only [hs,g]
    · exact (fair w σ one_pos).mono fun _ h _ _ _ => h.raw ..
  · apply le_trans _ (show actual w σ f c s + bill 0 ≤ _ from by simp)
    refine twin_left (colThin w) (colThin w) (rowThin w) (backward w σ) ?_ ?_
    · intro ε hε
      filter_upwards [fair w σ hε] with d h i k
      rcases lt_or_ge ((w.g d.t).score k) ((w.g d.t).score i) with g|g
      · rw [backward, (h.tri k i g).2, mul_zero]
        exact spot_zero ..
      · refine ((spot_glow ..).mul (h.vi k i)).mono ?_
        simp only [adjLev, colLev, Pi.zero_apply]
        cash only [hs,g]
    · exact (fair w σ one_pos).mono fun _ h _ _ _ => h.clean ..

lemma plain_le (hs : 0 ≤ s) :
    plain w σ f c s ≤ actual w σ f c s + coin w.B := by
  rw [actual_eq w σ f c hs]
  apply twin_score (colThin w) (rowThin w)
  filter_upwards [gain_bound w σ] with d h i
  unfold adjLev; cash only [(abs_le.mp (h i)).1]

lemma actual_le (hs : 0 ≤ s) :
    actual w σ f c s ≤ plain w σ f c s + coin w.B := by
  rw [actual_eq w σ f c hs]
  apply twin_score (colThin w) (rowThin w)
  filter_upwards [gain_bound w σ] with d h i
  rw [adjLev, one_mul]
  exact add_le_add le_rfl (abs_le.mp (h i)).2

/-- Wire surcharge at these column scores. -/
def wire (s z : ℝ) (d : Ix) :=
  pool (s * w.A) (adjLev w σ s z d) + -(s * w.rent d.t)

/-- Both matrices stripped. -/
def bare (s z : ℝ) : Ledger α :=
  stamp (whereAt c s w.v) f + bill (wire w σ s z)

lemma bare_eq (hs : 0 ≤ s) (z) :
    bare w σ f c s z =
    twin (whereAt c s w.u) (whereAt c s w.v) (fun d a i (j : Col w d × w.X) =>
      if i = j.1 ∧ f a = j.2 then 1 else 0)
      (adjLev w σ s z) (fun d _ => -(s * w.rent d.t)) := by
  have he := rho_whereAt c s hs w.u w.v
  rw [whereAt, whereAt, rho_loc] at he
  unfold whereAt
  rw [twin_packed _ _ f _ (colThin w), he]
  rfl

lemma bare_le (hs : 0 ≤ s) (z) :
    bare w σ f c s z ≤ rebased w σ f c s z + coin (s * w.b) := by
  rw [bare_eq w σ f c hs, ← bill_const]
  refine twin_right (colThin w) (rowThin w) ((colThin w).prod (.const w.X))
    (fun d k j => undo w σ d k.2 k.1 j) ?_ ?_
  · intro ε hε
    filter_upwards [clean_bound w σ hε, tendsto_t.eventually w.h_bound] with d hc h k j
    refine (hc ..).2.mono ?_
    unfold rowLev; cash only [hs,(abs_le.mp (h j)).1]
  · refine .of_forall fun d a i k => ?_
    simp_rw [mul_comm (undo ..)]
    rw [clean_undo]

lemma rebased_le (hs : 0 ≤ s) (z) :
    rebased w σ f c s z ≤ bare w σ f c s z + coin (s * w.b) := by
  rw [bare_eq w σ f c hs, ← bill_const]
  refine twin_right (colThin w) ((colThin w).prod (.const w.X)) (rowThin w)
    (fun d j k => clean w σ d k.2 k.1 j) ?_ ?_
  · intro ε hε
    filter_upwards [clean_bound w σ hε, tendsto_t.eventually w.h_bound] with d hc h j k
    refine (hc ..).1.mono ?_
    unfold rowLev; cash only [hs,(abs_le.mp (h j)).2]
  · exact .of_forall fun _ _ _ _ => by simp [Fintype.sum_prod_type, ite_and]

lemma wire_ge (hs : 0 ≤ s) (z) : ∀ᶠ d in tailF, s * w.b ≤ wire w σ s z d := by
  filter_upwards [tendsto_t.eventually w.g_bound, gain_sum w σ] with d h hg
  have hav : ∑ _ : Col w d, s * -w.a ≤ ∑ i, adjLev w σ s z d i := by
    unfold adjLev
    rw [Finset.sum_add_distrib, ← Finset.mul_sum _ _ z, hg, mul_zero, add_zero]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (abs_le.mp (h i)).1 hs
  have hk := pool_ge_const (mul_nonneg hs w.A_pos.le) hav
  rw [Nat.card_eq_fintype_card, show Fintype.card (Col w d) = _ from (w.g d.t).card_col] at hk
  unfold wire Cash.rent
  cash only [hk]

lemma stamp_le (hs : 0 ≤ s) (z) :
    stamp (whereAt c s w.v) f ≤ rebased w σ f c s z :=
  (cash_cancel coin (s * w.b)).mp
    ((add_le_add le_rfl (Under.of_eventually (wire_ge w σ hs z)).bill_le).trans
      (bare_le w σ f c hs z))

lemma actual_nonneg (hs : 0 ≤ s) : 0 ≤ actual w σ f c s := by
  rw [actual_eq w σ f c hs]
  exact (stamp_nonneg ..).trans (stamp_le w σ f c hs 1)

lemma plain_nonneg (hs : 0 ≤ s) : 0 ≤ plain w σ f c s := by
  rw [← rebased_zero]
  exact (stamp_nonneg ..).trans (stamp_le w σ f c hs 0)

lemma wire_zero : wire w σ 0 0 = 0 := by
  funext d
  have e : colLev w 0 d = fun _ => 0 := funext fun _ => zero_mul _
  simp [wire, e, pool_const le_rfl]

lemma plain_zero : plain w σ f c 0 = stamp (scene.core c) f := by
  rw [← rebased_zero, ← whereAt_zero c w.v]
  refine le_antisymm ?_ (stamp_le w σ f c le_rfl 0)
  simpa [bare, wire_zero] using rebased_le w σ f c le_rfl 0

end Audit
end OAI.NumberTheory.BSD.C02.Mill.Sun
