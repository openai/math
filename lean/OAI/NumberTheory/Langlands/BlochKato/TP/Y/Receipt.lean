module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Rebate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.UnaryWard

/-!
# Unary and blank rebates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Pad Shape
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [SMulCommClass K0 E.R R] [Quartic] [Package] [RadAPI]
variable (M : ℕ) [NeZero M]

theorem get_ward (pack : Pack.Statement) (h : Excellent A w B E) :
    UnaryWard A w B E M := by
  intro x z xz d l l' sp p a hp ha apart hw H r hH hr y hy cash
  have hd := screen_slot h (J M)
  have hy' : y ∈ slotRead B E (J M) (flat B ℝ) d 1 := by
    rwa [hd.flat, Budget.mem_slot h.radial.closed]
  refine rebate pack h (poi_nonneg.mpr ha) sp (fun s hs => ?_) hH hr hy' cash
  rw [← map_smul]
  exact ⟨_, harp_valid (ι := Unit) (p := fun _ => p) (a := fun _ => s • a) h
    ⟨fun _ => hp, fun _ _ ne => (ne (Subsingleton.elim _ _)).elim⟩
    (by rw [plus, wide_add_ne _ _ _ xz]; simpa using hw)
    (fun _ => Apart.smul apart hs)⟩

variable {M}

lemma blank (pack : Pack.Statement) (h : Excellent A w B E)
    {d : Cost P} {z : ℕ} {l l' : P} (sp : Spare A w d z l l')
    {H r : ℝ} (hH : 1 < H) (hr : 0 < r) {y : Pulse B (J M)}
    (hy : y ∈ B.pulse (J M) d)
    (cash : (sharp B).Discount d (poi z l) 0 ((r / M)^2) y 0) :
    E.Force (192 * A.vol w d / H) (fun g => B.Gauge d (100 * H * (100 * H * r)) (g • y)) := by
  have hy' : y ∈ slotRead B E (J M) (flat B ℝ) d 1 := by
    rwa [(screen_slot h _).flat, Budget.mem_slot h.radial.closed]
  refine rebate pack h le_rfl sp (fun s _ => ?_) hH hr hy' cash
  rw [smul_zero, add_zero]
  refine ⟨{plus d z l},
    h, flat_sound h.radial, fun _ _ => sharp_sound h.radial,
    fun _ => le_rfl, fun _ => rfl, fun _ => directedOn_singleton _, ?_⟩
  intro I hi
  simp only [solo, (screen_aura h hi).flat]
  constructor
  · intro x hx r hr
    refine ⟨x (), by simpa only [widen.singleton] using hx (), ?_⟩
    rintro ⟨⟩ _
    rw [sub_self]; exact zero_mem _
  · intro K _ δ hδ hδ' fit
    have hk := fit () ()
    rw [Mark.far, widen.singleton, auraRead,
      sharp_aura _ h.radial.closed hi (sub_pos.mpr hδ')] at hk
    rw [le_bot_iff.mp hk, size_bot]
    exact mul_nonneg hδ.le ENNReal.toReal_nonneg

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
