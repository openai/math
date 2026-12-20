module
public import OAI.NumberTheory.BSD.C05.Energy.MatrixDegree
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Fee
public import Mathlib.Order.Hom.BoundedLattice

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints
open HeckeWeil.AR

/-- Matrix degree data prior to closure. K is the lattice of presentations. -/
structure MDraft (P : Paint) (L : Type*) [RankLat L] (K : Type*)
    [Lattice K] [BoundedOrder K] where
  cut : BoundedLatticeHom K L
  d : K → P.Swatch
  d_bot : d ⊥ = 0
  d_le_bot {p} : cut p = ⊥ → d p ≤ 0
  d_le_top {p} : cut p = ⊤ → d p ≤ d ⊤
  supermod (p q) : d p + d q ≤ d (p ⊓ q) + d (p ⊔ q)
  bdd : ∃ B : P.Swatch, ∀ p, d p ≤ B

attribute [simp] MDraft.d_bot

variable {P : Paint} {L : Type*} [RankLat L]

namespace MDraft

variable {K : Type*} [Lattice K] [BoundedOrder K] (A : MDraft P L K)

/-- Regular cuts before closure. -/
def reg (x : L) : Prop := x ∈ Set.range A.cut

@[simp] lemma reg_cut (p : K) : A.reg (A.cut p) := ⟨p, rfl⟩

@[simp] lemma reg_bot : A.reg ⊥ := ⟨⊥, map_bot _⟩
@[simp] lemma reg_top : A.reg ⊤ := ⟨⊤, map_top _⟩

lemma reg_inf {x y : L} : A.reg x → A.reg y → A.reg (x ⊓ y) := by
  rintro ⟨p, rfl⟩ ⟨q, rfl⟩
  exact ⟨p ⊓ q, map_inf ..⟩

lemma reg_sup {x y : L} : A.reg x → A.reg y → A.reg (x ⊔ y) := by
  rintro ⟨p, rfl⟩ ⟨q, rfl⟩
  exact ⟨p ⊔ q, map_sup ..⟩

/-- Call between literal endpoints in K (before closure). -/
def callBetween (X : P.Swatch) (p q : K) (s : ℝ) : ℝ :=
  sSup ((fun r => X ⬝ₘ A.d r - X ⬝ₘ A.d p - s * (len (A.cut r) - len (A.cut p))) ''
    Set.Icc p q)

variable {p q r : K} {x y : L} {X : P.Swatch} {s : ℝ}

lemma callBetween_le {b : ℝ} (hpq : p ≤ q)
    (h : ∀ r, p ≤ r → r ≤ q →
      X ⬝ₘ A.d r - X ⬝ₘ A.d p - s * (len (A.cut r) - len (A.cut p)) ≤ b) :
    A.callBetween X p q s ≤ b :=
  csSup_le ((Set.nonempty_Icc.mpr hpq).image _) (by
    rintro _ ⟨r, ⟨hpr, hrq⟩, rfl⟩
    exact h r hpr hrq)

def dv (X : P.Swatch) (x : L) :=
  sSup ((fun p => X ⬝ₘ A.d p) '' {p | A.cut p = x})

lemma dv_le (hx : A.reg x) {b : ℝ} (h : ∀ p, A.cut p = x → X ⬝ₘ A.d p ≤ b) :
    A.dv X x ≤ b := by
  refine csSup_le ((show ({p | A.cut p = x} : Set K).Nonempty from hx).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

lemma dot_bdd (hX : 0 ≤ X) : ∃ C, ∀ p, X ⬝ₘ A.d p ≤ C := by
  obtain ⟨B, hB⟩ := A.bdd
  exact ⟨_, fun p => P.dot_mono_right hX (hB p)⟩

lemma le_callBetween (hX : 0 ≤ X) (hpr : p ≤ r) (hrq : r ≤ q) (s : ℝ) :
    X ⬝ₘ A.d r - X ⬝ₘ A.d p - s * (len (A.cut r) - len (A.cut p)) ≤ A.callBetween X p q s := by
  refine le_csSup ?_ (Set.mem_image_of_mem _ ⟨hpr, hrq⟩)
  obtain ⟨C, hC⟩ := A.dot_bdd hX
  refine ⟨C - X ⬝ₘ A.d p + |s| * total L, ?_⟩
  rintro _ ⟨u, ⟨hpu, _⟩, rfl⟩
  dsimp only
  rw [sub_eq_add_neg _ (s * _), ← neg_mul]
  refine add_le_add (sub_le_sub (hC u) le_rfl) (mul_le_mul (neg_le_abs _) ?_ ?_ (abs_nonneg _))
  · exact (sub_le_self _ (len_nonneg _)).trans (len_le_total _)
  · exact sub_nonneg.mpr (len_mono (OrderHomClass.mono A.cut hpu))

lemma le_dv (hX : 0 ≤ X) (p : K) : X ⬝ₘ A.d p ≤ A.dv X (A.cut p) := by
  refine le_csSup ?_ (Set.mem_image_of_mem _ rfl)
  obtain ⟨C, hC⟩ := A.dot_bdd hX
  exact ⟨C, by rintro _ ⟨u, _, rfl⟩; exact hC u⟩

lemma dv_supermod (hX : 0 ≤ X) (hx : A.reg x) (hy : A.reg y) :
    A.dv X x + A.dv X y ≤ A.dv X (x ⊓ y) + A.dv X (x ⊔ y) := by
  apply add_le_of_le_sub_right
  apply A.dv_le hx
  rintro p rfl
  rw [le_sub_comm]
  apply A.dv_le hy
  rintro q rfl
  rw [le_sub_iff_add_le', ← map_inf, ← map_sup]
  refine le_trans ?_ (add_le_add (A.le_dv hX _) (A.le_dv hX _))
  rw [← Paint.dot_add_right, ← Paint.dot_add_right]
  exact P.dot_mono_right hX (A.supermod p q)

lemma dv_bot (hX : 0 ≤ X) : A.dv X ⊥ = 0 := by
  refine le_antisymm (A.dv_le A.reg_bot fun p hp => ?_) ?_
  · simpa using P.dot_mono_right hX (A.d_le_bot hp)
  · simpa using A.le_dv hX ⊥

/-- Scalar view. Supremizes degrees over presentations of each cut.
For non-PSD input replace the test by zero. -/
def view (X : P.Swatch) : Degree L where
  reg := A.reg
  d := A.dv (P.test X)
  reg_bot := A.reg_bot
  reg_top := A.reg_top
  reg_inf := A.reg_inf
  reg_sup := A.reg_sup
  d_bot := A.dv_bot (P.test_nonneg _)
  supermod := A.dv_supermod (P.test_nonneg _)
  bdd := by
    obtain ⟨C, hC⟩ := A.dot_bdd (P.test_nonneg X)
    exact ⟨C, fun _ hx => A.dv_le hx fun p _ => hC p⟩
  d_eq_zero := by
    intro x hx
    have hem : ({p | A.cut p = x} : Set K) = ∅ := Set.not_nonempty_iff_eq_empty.mp hx
    simp [dv, hem]

@[simp] lemma reg_view (X : P.Swatch) : (A.view X).reg = A.reg := rfl

lemma d_view (hX : 0 ≤ X) : (A.view X).d = A.dv X := by simp [view, P.test_eq hX]

lemma le_view (hX : 0 ≤ X) (p : K) : X ⬝ₘ A.d p ≤ (A.view X).d (A.cut p) := by
  rw [A.d_view hX]; exact A.le_dv hX _

lemma view_le (hX : 0 ≤ X) (hx : A.reg x) {b : ℝ}
    (h : ∀ p, A.cut p = x → X ⬝ₘ A.d p ≤ b) : (A.view X).d x ≤ b := by
  rw [A.d_view hX]; exact A.dv_le hx h

lemma view_top (hX : 0 ≤ X) : (A.view X).d ⊤ = X ⬝ₘ A.d ⊤ :=
  le_antisymm (A.view_le hX A.reg_top fun _ hp => P.dot_mono_right hX (A.d_le_top hp))
    (by simpa using A.le_view hX ⊤)

lemma le_call (hX : 0 ≤ X) (p : K) (s : ℝ) :
    X ⬝ₘ A.d p - s * len (A.cut p) ≤ (A.view X).call s :=
  (sub_le_sub (A.le_view hX _) le_rfl).trans ((A.view X).le_call (A.reg_cut _) _)

lemma call_le (hX : 0 ≤ X) {b : ℝ} (h : ∀ p, X ⬝ₘ A.d p - s * len (A.cut p) ≤ b) :
    (A.view X).call s ≤ b := by
  apply Degree.call_le
  intro x hx
  rw [sub_le_iff_le_add]
  apply A.view_le hX hx
  rintro p rfl
  exact sub_le_iff_le_add.mp (h p)

lemma callBetween_bot_top (hX : 0 ≤ X) : A.callBetween X ⊥ ⊤ = (A.view X).call := by
  ext s
  refine le_antisymm (A.callBetween_le bot_le fun p _ _ => ?_) (A.call_le hX fun p => ?_)
  · simpa using A.le_call hX p s
  · simpa using A.le_callBetween hX (show ⊥ ≤ p from bot_le) le_top s

variable {ι : Type*} [Fintype ι] (V : ι → L) (a : ι → ℝ)

lemma le_call_fee (hX : 0 ≤ X) (p : K) (s : ℝ) :
    X ⬝ₘ A.d p + Degree.receipt V a (A.cut p) - s * len (A.cut p)
      ≤ ((A.view X).fee V a).call s := by
  apply le_trans _ (Degree.le_call _ (A.reg_cut p) _)
  rw [Degree.d_fee_eq _ _ _ (A.reg_cut _)]
  exact sub_le_sub (add_le_add (A.le_view hX _) le_rfl) le_rfl

lemma call_fee_le (hX : 0 ≤ X) {b : ℝ}
    (h : ∀ p, X ⬝ₘ A.d p + Degree.receipt V a (A.cut p) - s * len (A.cut p) ≤ b) :
    ((A.view X).fee V a).call s ≤ b := by
  apply Degree.call_le
  intro x hx
  rw [Degree.d_fee_eq (A.view X) _ _ hx, sub_le_iff_le_add, ← le_sub_iff_add_le]
  apply A.view_le hX hx
  rintro p rfl
  exact le_sub_iff_add_le.mpr (sub_le_iff_le_add.mp (h p))

lemma le_call_feeOne (hX : 0 ≤ X) (x : L) (p : K) (s : ℝ) :
    X ⬝ₘ A.d p + len (A.cut p ⊓ x) - s * len (A.cut p)
      ≤ ((A.view X).feeOne x).call s := by
  simpa [Degree.receipt, Degree.feeOne] using A.le_call_fee (fun _ : Unit => x) (fun _ => 1) hX p s

lemma call_feeOne_le (hX : 0 ≤ X) {b : ℝ}
    (h : ∀ p, X ⬝ₘ A.d p + len (A.cut p ⊓ x) - s * len (A.cut p) ≤ b) :
    ((A.view X).feeOne x).call s ≤ b :=
  A.call_fee_le _ _ hX (by simpa [Degree.receipt] using h)

lemma view_smul (hX : 0 ≤ X) {c : ℝ} (hc : 0 ≤ c) :
    A.view (c • X) = (A.view X).scale c := by
  have hY : 0 ≤ c • X := P.nonneg_iff_probe.mpr fun i y => by
    rw [Paint.dot_smul_right]
    exact mul_nonneg hc (P.nonneg_iff_probe.mp hX i y)
  ext x hx
  · rfl
  rw [Degree.d_scale _ hc]
  apply le_antisymm
  · apply A.view_le hY hx
    rintro p rfl
    rw [Paint.dot_smul_left]
    exact mul_le_mul_of_nonneg_left (A.le_view hX p) hc
  · rcases hc.eq_or_lt with rfl | hc'
    · obtain ⟨p, rfl⟩ := hx
      simpa using A.le_view hY p
    rw [← le_div_iff₀' hc']
    apply A.view_le hX hx
    rintro p rfl
    rw [le_div_iff₀' hc', ← Paint.dot_smul_left]
    exact A.le_view hY p

end MDraft

namespace MatrixDegree

variable (D : MatrixDegree P L)

/-- Regular cuts as presentation lattice. -/
def Presentation := Subtype D.reg

instance : Lattice D.Presentation := Subtype.lattice (fun _ _ => D.reg_sup) (fun _ _ => D.reg_inf)

instance : BoundedOrder D.Presentation := Subtype.boundedOrder D.reg_bot D.reg_top

lemma presentation_le {p q : D.Presentation} : p ≤ q ↔ p.1 ≤ q.1 := .rfl

/-- Same degree data, on regular cuts. -/
def draft : MDraft P L D.Presentation where
  cut := {
    toFun := fun p => p.1
    map_sup' := fun _ _ => rfl
    map_inf' := fun _ _ => rfl
    map_bot' := rfl
    map_top' := rfl
  }
  d p := D.d p.1
  d_bot := D.d_bot
  d_le_bot {p} h := (congrArg D.d (show p.1 = ⊥ from h)).trans_le D.d_bot.le
  d_le_top h := (congrArg D.d h).le
  supermod p q := D.supermod p.2 q.2
  bdd := by
    obtain ⟨B, hB⟩ := D.bdd
    exact ⟨B, fun p => hB _ p.2⟩

variable (p : D.Presentation)

@[simp] lemma draft_cut : D.draft.cut p = p.1 := rfl

@[simp] lemma draft_d : D.draft.d p = D.d p.1 := rfl

@[simp] lemma draft_reg : D.draft.reg = D.reg := by
  ext x
  exact ⟨by rintro ⟨q, rfl⟩; exact q.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

@[simp] lemma draft_view : D.draft.view = D.view := by
  funext X
  ext x hx
  · simp
  change D.draft.dv (P.test X) x = P.test X ⬝ₘ D.d x
  obtain ⟨q, rfl⟩ := hx
  refine le_antisymm (D.draft.dv_le (D.draft.reg_cut q) fun r hr => ?_)
    (D.draft.le_dv (P.test_nonneg X) q)
  rw [← hr]
  exact le_rfl

lemma draft_callBetween {X : P.Swatch} (hX : 0 ≤ X) {p q : D.Presentation} (hpq : p ≤ q) :
    D.draft.callBetween X p q = (D.view X).callBetween p.1 q.1 := by
  ext s
  apply le_antisymm
  · apply D.draft.callBetween_le hpq
    intro r hpr hrq
    simpa only [D.d_view hX, draft_d, draft_cut] using
      (D.view X).le_callBetween r.2 (show p.1 ≤ r.1 from hpr) (show r.1 ≤ q.1 from hrq) s
  · apply (D.view X).callBetween_le p.2 hpq
    intro x hx hpx hxq
    rw [D.d_view hX, D.d_view hX]
    exact D.draft.le_callBetween (r := ⟨x, hx⟩) hX hpx hxq s

end MatrixDegree
end OAI.NumberTheory.BSD.Paints
