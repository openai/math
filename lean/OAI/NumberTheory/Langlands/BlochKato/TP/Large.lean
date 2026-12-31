module

import OAI.NumberTheory.Langlands.Place.RatEquiv
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pole.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tail
public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.TPPoles

/-!
# Pole lattice with two geometric tails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open Function Filter _root_.MeasureTheory
open scoped Classical
namespace Pin

lemma exists_bins : ∃ e : Place ℚ ≃ ℕ, e (.infinite default) = 0 := by
  have : Infinite (Place ℚ) := Infinite.of_injective _ Place.ratEquiv.symm.injective
  obtain ⟨e⟩ := (nonempty_equiv_of_countable : Nonempty (Place ℚ ≃ ℕ))
  exact ⟨e.trans (Equiv.swap (e (.infinite default)) 0), Equiv.swap_apply_left ..⟩

def bins := exists_bins.choose

lemma bins_zero : bins (.infinite default) = 0 := exists_bins.choose_spec

def tail : Tail staff where
  fee := width
  mono := width_mono
  bin x := bins x.rational
  bar n := base (bins.symm n)
  region n x := by simp [← bins.eq_symm_apply]
  one _ := width_base _
  bounded := bdd
  finite f := by
    have h := bins.symm.injective.tendsto_cofinite.eventually (Pin.finite f)
    rw [Nat.cofinite_eq_atTop, eventually_atTop] at h
    obtain ⟨n, hn⟩ := h
    exact ⟨n, fun x e ↦ hn _ e x (by simp)⟩

lemma H_tail : H = tail.bar 0 :=
  congrArg base (bins.eq_symm_apply.mpr bins_zero)

end Pin

abbrev BigPin := Pin.tail.Large

abbrev Pin.large : Pin →ₗ[ℝ] BigPin := Pin.tail.large
abbrev BigPin.width := Pin.tail.width

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

namespace Anchor

def bins : ℤ ≃ ℕ := Classical.choice nonempty_equiv_of_countable

def slice (n : ℤ) : Anchor K :=
  bar K n (n + 1) 1 - bar K (n + 1) (n + 1) 1

lemma width_slice (n : ℤ) : width (slice (K := K) n) = 1 := by simp [slice]

lemma slice_apply (n : ℤ) (x : TimeGroup K) :
    slice n x = if ⌊x.1.toAdd⌋ = n then 1 else 0 := by
  simp only [slice, Voice.sub_apply, bar_apply, Set.mem_Icc, Int.floor_eq_iff]
  grind

variable (K) in
def tail : Tail (staff K) where
  fee := width
  mono := width_mono
  bin x := bins ⌊x.1.toAdd⌋
  bar n := slice (bins.symm n)
  region n x := by simp only [slice_apply, ← bins.eq_symm_apply]
  one _ := width_slice _
  bounded := bdd
  finite f := by
    obtain ⟨C,h⟩ := support_time f
    obtain ⟨n,hn⟩ := ((Set.finite_Icc ⌊-C⌋ ⌊C⌋).image bins).bddAbove
    refine ⟨n + 1, fun x hx ↦ of_not_not fun p ↦ ?_⟩
    obtain ⟨h₁,h₂⟩ := abs_le.mp (h x p)
    exact (Nat.not_succ_le_self n) (hx.trans (hn ⟨_, ⟨Int.floor_mono h₁, Int.floor_mono h₂⟩, rfl⟩))

end Anchor

variable (K) in
abbrev BigAnchor := (Anchor.tail K).Large

abbrev Anchor.large : Anchor K →ₗ[ℝ] BigAnchor K := (Anchor.tail K).large
abbrev BigAnchor.width := (Anchor.tail K).width

variable (K) in
abbrev BigPole := BigPin × BigAnchor K

/-- Embedding of compact poles. -/
def Pole.large : Pole K →ₗ[ℝ] BigPole K := Pin.large.prodMap Anchor.large

namespace BigPole

def width : BigPole K →ₗ[ℝ] ℝ :=
  BigPin.width.coprod BigAnchor.width

lemma width_eq (p : BigPole K) :
    width p = BigPin.width p.1 + BigAnchor.width p.2 := rfl

lemma width_mono : Monotone (width (K := K)) :=
  fun _ _ h ↦ add_le_add (Pin.tail.width_mono h.1) ((Anchor.tail K).width_mono h.2)

@[simp] lemma width_large (p : Pole K) : width (Pole.large p) = Pole.width p :=
  congrArg₂ (· + ·) (Pin.tail.width_large p.1) ((Anchor.tail K).width_large p.2)

variable (K) in
def H : BigPole K := Pole.large (Pole.pin K Pin.H)

variable (K) in
def J : BigPole K :=
  (Pin.tail.unit - (1/2 : ℝ) • Pin.tail.large Pin.H,
   (1/2 : ℝ) • (Anchor.tail K).unit)

lemma H_fst : (H K).1 = Pin.tail.large Pin.H := rfl

lemma H_snd : (H K).2 = 0 := rfl

@[simp] lemma width_H : width (H K) = 1 := by simp [H]

@[simp] lemma width_J : width (J K) = 1 := by
  simp only [J, width_eq, BigPin.width, BigAnchor.width, map_sub, map_smul, Tail.width_unit,
    Tail.width_large]
  rw [show Pin.tail.fee Pin.H = 1 from Pin.width_H]
  norm_num


def box : ℝ × ℝ →ₗ[ℝ] BigPole K :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (H K) + (LinearMap.snd ℝ ℝ ℝ).smulRight (J K)

lemma box_eq (s : ℝ × ℝ) : box (K := K) s = s.1 • H K + s.2 • J K := rfl

lemma box_fst (s : ℝ × ℝ) (x : PinPoint) :
    (box (K := K) s).1 x = if Pin.tail.bin x = 0 then s.1 else s.2 * Pin.tail.roof x := by
  simp only [box_eq, Prod.fst_add, Prod.smul_fst, H_fst, J, Voice.add_apply, Voice.smul_apply,
    Voice.sub_apply, Tail.large_apply, Pin.H_tail, Pin.tail.region]
  split
  · rename_i h
    have : Pin.tail.unit x = 1/2 := by
      change Tail.weight (Pin.tail.bin x) = _
      simp [h, Tail.weight]
    rw [this]; ring
  · simp [Tail.unit]

lemma box_snd (s : ℝ × ℝ) (x : TimeGroup K) :
    (box s).2 x = s.2 * (1/2 * (Anchor.tail K).roof x) := by
  simp [box_eq, H_snd, J, Tail.unit]

def boxUpper (p : BigPole K) : Set ℝ :=
  p.1 '' {x | Pin.tail.bin x = 0}

def boxLower (p : BigPole K) : Set ℝ :=
  (fun x ↦ p.1 x / Pin.tail.roof x) '' {x | Pin.tail.bin x ≠ 0} ∪
  Set.range (fun x ↦ p.2 x / (1/2 * (Anchor.tail K).roof x))

private lemma upper_bdd (p : BigPole K) : BddAbove (boxUpper p) := by
  obtain ⟨c, hc⟩ := Pin.tail.bound p.1
  refine ⟨c * Tail.weight 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← show Pin.tail.bin x = 0 from hx]; exact hc x

private lemma lower_bdd (p : BigPole K) : BddAbove (boxLower p) := by
  obtain ⟨c, hc⟩ := Pin.tail.bound p.1
  obtain ⟨d, hd⟩ := (Anchor.tail K).bound p.2
  refine ⟨max c (2 * d), ?_⟩
  rintro _ (⟨x,-,rfl⟩ | ⟨x,rfl⟩)
  · exact le_sup_of_le_left ((div_le_iff₀ (Pin.tail.roof_pos x)).mpr (hc x))
  · refine le_sup_of_le_right ((div_le_iff₀
      (mul_pos (by norm_num) ((Anchor.tail K).roof_pos x))).mpr ?_)
    calc
      _ ≤ d * (Anchor.tail K).roof x := hd x
      _ = _ := by ring

def cover (p : BigPole K) : ℝ × ℝ := (sSup (boxUpper p), sSup (boxLower p))

lemma cover_le (p : BigPole K) (s : ℝ × ℝ) : cover p ≤ s ↔ p ≤ box s := by
  have tp x : 0 < 1/2 * (Anchor.tail K).roof x :=
    mul_pos (by norm_num) ((Anchor.tail K).roof_pos _)
  constructor
  · rintro ⟨h,k⟩
    constructor
    · intro x
      rw [box_fst]
      split
      · rename_i hx
        exact le_trans (le_csSup (upper_bdd p) ⟨x,hx,rfl⟩) h
      · rename_i hx
        exact (div_le_iff₀ (Pin.tail.roof_pos x)).mp
          (le_trans (le_csSup (lower_bdd p) (.inl ⟨x,hx,rfl⟩)) k)
    · intro x
      rw [box_snd]
      exact (div_le_iff₀ (tp x)).mp
        (le_trans (le_csSup (lower_bdd p) (.inr ⟨x,rfl⟩)) k)
  · rintro ⟨h,k⟩
    constructor
    · change sSup (boxUpper p) ≤ _
      obtain ⟨y,hy⟩ := Pin.tail.onto 0
      refine csSup_le ⟨_, y, hy, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      simpa only [box_fst, ite_eq_left (show Pin.tail.bin x = 0 from hx)] using h x
    · change sSup (boxLower p) ≤ _
      refine csSup_le ⟨_, .inr ⟨1,rfl⟩⟩ ?_
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, rfl⟩)
      · exact (div_le_iff₀ (Pin.tail.roof_pos x)).mpr (by
          simpa only [box_fst, ite_eq_right (show Pin.tail.bin x ≠ 0 from hx)] using h x)
      · exact (div_le_iff₀ (tp x)).mpr (by simpa only [box_snd] using k x)

instance : Poles (BigPole K) where
  width := width
  box := box
  cover := cover
  width_mono := width_mono
  width_box s := by simp [box_eq]
  cover_le := cover_le
  box_le_box s t := by
    constructor
    · rintro ⟨h,k⟩
      constructor
      · obtain ⟨y,hy⟩ := Pin.tail.onto 0
        simpa only [box_fst, ite_eq_left hy] using h y
      · exact le_of_mul_le_mul_right (by simpa only [box_snd] using k 1)
          (mul_pos (show 0 < (1:ℝ)/2 by norm_num) ((Anchor.tail K).roof_pos 1))
    · intro h
      rw [← cover_le]
      exact le_trans ((cover_le _ _).mpr le_rfl) h

lemma width_eq_width : (Poles.width : BigPole K →ₗ[ℝ] ℝ) = width := rfl
lemma box_eq_box : (Poles.box : ℝ × ℝ →ₗ[ℝ] BigPole K) = box := rfl
lemma H_eq : Poles.H (BigPole K) = H K := by simp [Poles.H, box_eq_box, box_eq]
lemma J_eq : Poles.J (BigPole K) = J K := by simp [Poles.J, box_eq_box, box_eq]

@[simp] lemma poles_width_large (p : Pole K) : Poles.width (Pole.large p) = Pole.width p :=
  width_large _

lemma H_large : Poles.H (BigPole K) = Pole.large (Pole.pin K Pin.H) := H_eq

variable (K) in
/-- Embedding of compact pins. -/
def pin : Pin →ₗ[ℝ] BigPole K := Pole.large.comp (Pole.pin K)

lemma pin_apply (p) : pin K p = Pole.large (Pole.pin K p) := rfl

@[simp] lemma poles_width_pin (p) : Poles.width (pin K p) = Pin.width p := by simp [pin_apply]

lemma poles_H : Poles.H (BigPole K) = pin K Pin.H := H_large

/-- Compress the tails into finite bins. -/
def trunc (n : ℕ) : BigPole K →ₗ[ℝ] Pole K :=
  (Pin.tail.trunc n).prodMap ((Anchor.tail K).trunc n)

@[simp] lemma trunc_large (n : ℕ) (p : Pole K) : trunc n (Pole.large p) = p :=
  Prod.ext (Pin.tail.trunc_large _ _) ((Anchor.tail K).trunc_large _ _)

lemma width_trunc (n : ℕ) (p : BigPole K) : Pole.width (trunc n p) = Poles.width p :=
  congrArg₂ (· + ·) (Pin.tail.fee_trunc _ _) ((Anchor.tail K).fee_trunc _ _)

lemma eventually_trunc_sup (p q : BigPole K) :
    ∀ᶠ n in atTop, trunc n (p ⊔ q) = trunc n p ⊔ trunc n q := by
  filter_upwards [Pin.tail.eventually_trunc_sup p.1 q.1,
    (Anchor.tail K).eventually_trunc_sup p.2 q.2] with _ a b
  exact Prod.ext a b

end BigPole

namespace Pole

variable (p q : Pole K)

@[simp] lemma large_fst : (large p).1 = Pin.large p.1 := rfl
@[simp] lemma large_snd : (large p).2 = Anchor.large p.2 := rfl

@[simp] lemma large_le_large : large p ≤ large q ↔ p ≤ q := Iff.rfl

@[simp] lemma large_nonneg : 0 ≤ large p ↔ 0 ≤ p := Iff.rfl

lemma large_mono : Monotone (large (K := K)) := fun _ _ h ↦ h

@[simp] lemma large_sup : large (p ⊔ q) = large p ⊔ large q := rfl

@[simp] lemma large_inf : large (p ⊓ q) = large p ⊓ large q := rfl

end Pole

namespace BigPole

variable (p q : Pin)

@[simp] lemma pin_le_pin : pin K p ≤ pin K q ↔ p ≤ q := by simp [pin_apply]

@[simp] lemma pin_nonneg : 0 ≤ pin K p ↔ 0 ≤ p := by simp [pin_apply]

@[simp] lemma pin_sup : pin K (p ⊔ q) = pin K p ⊔ pin K q := by simp [pin_apply]

@[simp] lemma pin_inf : pin K (p ⊓ q) = pin K p ⊓ pin K q := by simp [pin_apply]

end BigPole

end OAI.NumberTheory.Langlands.BlochKato.TP
