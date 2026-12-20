module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.SliceFork
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Rolling

/-!
# Pair defect bound
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First OAI.NumberTheory.HeckeWeil.AR C04.FA Tape Set Filter Topology
open scoped ENNReal

namespace Bargain

variable {E : Curve} {k : ℕ} {C D a w : ℝ} {c : C04.FA.Color E k}

namespace Stage

def flaw (G : Stage C D a c w) (R : Rig a) (P : Label E k) :=
  G.arena.flaw (G.run (bare R.B)) (G.run (R.sail P))

variable [GeometryAPI] [JetRowThm]

lemma flaw_eq (G : Stage C D a c w) (R : Rig a) (P : Label E k) (hw : R.outer.mass ≤ w) :
    G.flaw R P = G.amt w (bare R.B) + G.amt w (R.sail P) - G.amt w (R.joint P) := by
  rw [flaw, Arena.flaw, sup_comm, G.run_joint R P hw]
  simp only [arena, World.arena, cost_run, amt]

variable [Koszul] [RowSplitThm] [Curve.PacketFields]

/-- Pair defect has arbitrarily small ratio to stage scale, uniformly. -/
lemma paired (R : Rig a) (P : Label E k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in atTop, ∀ (G : Stage C D a c w),
      G.flaw R P ≤ G.amt w (R.piece P) + ε * G.scale := by
  let M := R.joint P
  obtain ⟨s,hs,hf⟩ := fork (C := C) (D := D) (c := c) R P
  filter_upwards [increment (C := C) (D := D) (c := c) (a := a) M hs hε,
    eventually_ge_atTop R.outer.mass] with w hi hw G
  obtain ⟨p,q,hpq⟩ := exists_pair_ne Nat.Primes
  have h0 : 0 ≤ w := R.outer.mass_nonneg.trans hw

  have split : G.bill w (R.sail P) + G.bill w (bare R.B) + G.bill (w+s+s) M ≤
      2 * G.bill (w+s) M + G.bill w (R.piece P) :=
    (Koszul.split G.setup.valid hpq hs h0 rfl rfl (G.step M p q hw hs)
      (G.eq_joint R P hw) (hf G hw p) (hf G hw q)).trans_eq
        (congrArg (_+·) (fee_congr (G.eq_piece R P hw)))
  have hv := le_add_of_nonneg_right (a := w) hs
  have hb := R.narrow hw
  have h1 := G.bill_finite (R.sail P) hw hw
  have h2 := G.bill_finite (bare R.B) hb hb
  have h3 := G.bill_finite M hw ((hw.trans hv).trans (le_add_of_nonneg_right hs))
  have h4 := ENNReal.mul_ne_top (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    (G.bill_finite M hw (hw.trans hv))
  have h5 := G.bill_finite (R.piece P) hb hb
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h4,h5⟩) split
  rw [ENNReal.toReal_add h4 h5, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1,h2⟩) h3,
    ENNReal.toReal_add h1 h2] at real
  rw [G.flaw_eq R P hw]
  have lo := (hi G _ hv).1
  have hi' := (hi G w le_rfl).2
  unfold amt at lo hi' ⊢
  linarith only [lo,hi',real]

lemma unary (R : Rig a) (P : Label E k) :
    ∀ᶠ w in atTop, ∀ (G : Stage C D a c w),
      G.flaw R P ≤ len (G.run (R.piece P)) * unaryRate D k R.B w a (E.height P) := by
  let Eps := (R.B.mass * (R.d/a)) * (R.B.avgNu * a)
  have ha := R.pos.trans R.lt
  have hm : 0 < R.B.mass := mul_pos R.thick R.B.ell_pos
  have hd := R.pos
  have hε : 0 < Eps := by unfold Eps; positivity
  filter_upwards [paired (C := C) (D := D) (c := c) R P hε,
    eventually_ge_atTop R.B.mass] with w hp hw G
  have hlen := G.piece_len_lower R P hw
  let t := len (G.run (R.piece P))
  have hstd : std D a R.B P w + R.B.avgNu * a ≤ unaryRate D k R.B w a (E.height P) := by
    rw [std, Jet.rate, jetErr_self, unaryRate, add_assoc, ← mul_add, add_assoc (_ * E.height _)]
    gcongr
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [G.ceil.jet, E.jetC_nonneg]) ha.le
  apply (hp G).trans
  calc
    _ ≤ t * std D a R.B P w + t * (R.B.avgNu * a) :=
      add_le_add (G.std_bound (R.piece P) hw hw) (by
        apply le_trans _ (mul_le_mul_of_nonneg_right hlen (by positivity))
        unfold Eps; exact le_of_eq (by ring))
    _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hstd (len_nonneg _)

end Stage
end Bargain

end OAI.NumberTheory.BSD.RADCOM.Jet
