module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Charge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Color.Bones

/-!
# Charging residues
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
variable {M : ℕ} [NeZero M]

variable {C : ℕ} {d : Cost P} {z : ℕ}
variable (pack : Pack.Statement) (h : Excellent A w B E) (spark : CatalystInput A w B E M C)
variable (hz : A.wide w (.inl z) d = 1) {p m : ℕ} {H : ℝ} (eq : M = p * m) (high : 2 ≤ H)

include pack h spark hz eq high

lemma acquire (hm : 2 ≤ m) {x : Pulse B (J M)}
    (hx : Color.Bone (B.ear d) p x) :
    E.Force (C * A.vol w d * (1 + Real.log M) / H + 192 * A.vol w d / H)
      (fun g => ∃ y, B.Gauge d (bill C H p) y ∧ m • y = m • (g • x)) := by
  have dm : m ∣ M := ⟨p, eq.trans (mul_comm ..)⟩
  have dp : p ∣ M := ⟨m, eq⟩
  have pos : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_dvd_of_pos dp (NeZero.pos M)
  obtain ⟨t, ht, hr, β, rfl⟩ := hx
  obtain ⟨l, l', sp, hforce⟩ := spark d z hz
  apply (hforce m hm dm H p high pos t ht hr β).bind
  rintro g ⟨c, y, hy, y', hy', cash, cash', e⟩
  have hT := (sharp_sound h.radial).toRegular
  have hl : 0 ≤ poi z l := poi_nonneg.mpr sp.nonneg
  have sub := cash.sub hT le_rfl hl (sq_nonneg _) cash'
  rw [sub_self] at sub
  have high0 : 0 < H := by linarith
  have p0 : (0 : ℝ) < p := by linarith
  refine (blank pack h sp (by linarith) (by positivity) (sub_mem hy hy')
    (sub.mono hT hl le_rfl (fee C M (by exact_mod_cast eq)))).imp ?_
  intro g' hy
  exact ⟨_, hy, by rw [smul_comm m g', e, ← smul_comm, mul_smul]⟩

lemma residue {x : Pulse B (J M)} (hx : x ∈ B.slot E (J M) d) :
    E.Force ((2 * C + 400 : ℝ) * A.vol w d * (1 + Real.log M) / H)
      (fun g => ∃ y ∈ B.slot E (J M) d,
        B.Gauge d ((H * p) ^ (2 * C + 400 : ℝ)) (g • x - p • y)) := by
  have dp : p ∣ M := ⟨m, eq⟩
  have dm : m ∣ M := ⟨p, eq.trans (mul_comm ..)⟩
  have mp := Nat.pos_of_dvd_of_pos dm (NeZero.pos M)
  have pp := Nat.pos_of_dvd_of_pos dp (NeZero.pos M)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast pp
  have hH : 0 < H := by linarith
  have hc := h.radial.closed
  have move (g : E.M) : g • x ∈ B.pulse (J M) d :=
    (Budget.mem_slot hc).mp (Submodule.smul_mem _ (E.of g) hx)
  by_cases hm : 2 ≤ m
  · obtain ⟨u, v, hu, hv, e⟩ := Color.bones eq pp ((Budget.mem_slot hc).mp hx)
    refine (((acquire pack h spark hz eq high hm hu).and
      (acquire pack h spark hz eq high hm hv)).mono (price_two C _ M (A.vol_nonneg ..) hH)).imp ?_
    rintro g ⟨⟨a, ha, ea⟩, b, hb, eb⟩
    have hsum := ha.add hb hc
    have ey : m • (g • x - (a + b)) = 0 := by
      rw [smul_sub, smul_add, ea, eb, ← smul_add, ← smul_add, smul_comm m g, e,
        ← smul_comm m g, sub_self]
    obtain ⟨y, hy, ez⟩ := Color.j_div eq (sub_mem (move g) hsum.mem) ey
    refine ⟨_, (Budget.mem_slot hc).mpr hy, ?_⟩
    rw [ez, sub_sub_cancel]
    exact hsum.mono hc (bill_radius C high hp)
  · have e : M = p := by rw [eq, show m = 1 by omega, mul_one]
    have hv := A.vol_nonneg w d
    have hl : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast NeZero.pos M)
    refine (Point.Force.zero ?_).mono (by positivity)
    intro g
    refine ⟨0, zero_mem _, ?_⟩
    rw [smul_zero, sub_zero]
    refine (Budget.Gauge.all hc (move g)).mono hc ?_
    rw [e]
    exact affordable (by linarith) hp (by linarith [four_le C])

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
