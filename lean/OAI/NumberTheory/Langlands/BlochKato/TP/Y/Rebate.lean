module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount.Release
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Back
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Spare

/-!
# Discount rebate on a spare unit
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
variable {M : ℕ} [NeZero M] {H r : ℝ}

def plus (d : Cost P) (z : ℕ) (l : P) : Cost P := d + poi z ((4 : ℝ) • l)

def solo (L T : Shape B ℝ) (d m : Cost P) (D : Set (Cost P)) : Bazaar B Unit Unit where
  L := L
  T _ _ := T
  d := d
  m _ := m
  D _ := D

variable {d : Cost P} {z : ℕ} {l l' : P}

lemma rebate (pack : Pack.Statement) (h : Excellent A w B E)
    {L T : Shape B ℝ} {a : Cost P} (ha : 0 ≤ a) (sp : Spare A w d z l l')
    (plan : ∀ s : ℝ, 0 ≤ s → ∃ D,
      (solo L T (plus d z l) (plus d z l + s • a) D).Valid A w E)
    (hH : 1 < H) (hr : 0 < r) {x : Pulse B (J M)}
    (hx : x ∈ L.slot E (J M) d 1)
    (cash : T.Discount d (poi z l) a ((r / M)^2) x 0) :
    E.Force (192 * A.vol w d / H) (fun g => B.Gauge d (100 * H * (100 * H * r)) (g • x)) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hH0 := one_pos.trans hH
  obtain ⟨_, hp⟩ := plan 0 le_rfl
  have hL : Sound L E := hp.left
  have hT : Sound T E := hp.test () ()
  have hx' := hL.slot_le_budget d 1 hx
  obtain ⟨s, hs, ℓ, e, q, cq, iq⟩ := cash.cash hT.toRegular ha
    (poi_nonneg.mpr sp.nonneg) (by positivity)
    ((Budget.mem_slot h.radial.closed).mp hx')
  rw [← map_smul] at iq
  obtain ⟨D, hv⟩ := plan s hs
  have apart : Apart l' ((4 : ℝ) • l) := (Apart.symm sp.sep).smul (by norm_num)
  have le : d ≤ plus d z l := le_add_of_nonneg_right (poi_nonneg.mpr apart.snd)
  have hf := hv.force pack hH hr (hL.slot_mono le le_rfl hx)
    (Or.inr ⟨ℓ, e, fun i =>
      ⟨q, cq, by
        change In ((flat B ℝ).sensor _ _).toAddSubgroup q
        rw [flat_sensor]
        exact iq.mono (hT.route_le_ear ..), fun _ => ⟨_, hv.reaches i, iq⟩⟩⟩)
  have vol : A.vol w (plus d z l) = 5 * A.vol w d := by
    apply vol_add_scale (by norm_num)
    rw [map_smul, sp.width, sp.wide, smul_eq_mul]
    norm_num
  rw [show 192 * A.vol w d / H =
      32 * A.vol w (plus d z l) / H + 32 * A.vol w d / H by rw [vol]; ring]
  exact back pack h apart (sp.width'.trans sp.wide.symm) hH (by positivity) hx'
    (by rw [sub_self]; exact zero_mem _) hf

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
