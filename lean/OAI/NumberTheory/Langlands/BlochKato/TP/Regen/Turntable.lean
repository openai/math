module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Record
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon.Balanced
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding.Meridian
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Mist
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Quarto
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Spark

/-!
# One feedback record in the world gauge

Apply the Echo expense bounds to any coefficient pair at ordinary stage.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Filter Scale Studio Local

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]


private lemma box_mono {b} (hb : ∀ i, 0 < b i) :
    Monotone (boxVol (K := K) b) := by
  have fin (d : ℕ →₀ Pole K) :
      Function.HasFiniteMulSupport (fun i => max (boxWidth b d i) 0 / b i) :=
    d.support.finite_toSet.subset fun i hi => Finsupp.mem_support_iff.mpr fun hi' =>
      hi (by simp [boxWidth,hi',max_eq_left (hb _).le,(hb _).ne'])
  intro d e h
  exact finprod_le_finprod₀ (fin d) (fun i => div_nonneg (le_max_right ..) (hb i).le) (fin e)
    fun i => div_le_div_of_nonneg_right (max_le_max
      (add_le_add le_rfl (Pole.width_mono (h i))) le_rfl) (hb i).le

lemma vol_nonneg (A : Aura K) {d} (hd : Quarto A.P A.b d) : 0 ≤ Raw.vol A.P A.b d := by
  rw [← boxVol_eq hd.1]
  exact finprod_nonneg fun i => div_nonneg (le_max_right ..) (A.D.pos i).le

private def shift (d : Paint K) (x : ℕ) (s : ℝ) := d + mark x (Pole.pin K (s • Pin.H))

private lemma shift_mono (d : Paint K) (x : ℕ) : Monotone (shift d x) :=
  fun ⦃_ _⦄ h => add_le_add le_rfl <| mark_le_mark.mpr <| (Pole.pin_le_pin ..).mpr <|
    smul_le_smul_of_nonneg_right h Pin.H_nonneg

private lemma shift_zero (d : Paint K) (x : ℕ) : shift d x 0 = d := by simp [shift]

private lemma shift_add (d : Paint K) (x : ℕ) (s t : ℝ) :
    shift d x (s+t) = shift (shift d x s) x t := by
  simp [shift,add_smul,add_assoc]

def paid (d : Paint K) (x n : ℕ) := d + mark x (Pole.pin K (debit n))

private lemma quarto_shift {P : Packets K} {b d} (hd : Quarto P b d) (x : ℕ)
    {s} (hs : 0 ≤ s) : Quarto P b (shift d x s) :=
  hd.larger (by simp [shift,hd.1]) (by simpa [shift_zero] using shift_mono d x hs)

lemma paid_quarto {P : Packets K} {b d} (hd : Quarto P b d) (x n : ℕ) :
    Quarto P b (paid d x n) :=
  quarto_shift hd x (toll_nonneg n)

def play {A : Aura K} {G : ℕ → Globe} {g : A.D.Gnomon G} (p : A.L.Meridian g)
    (x : ℕ) (U : Coef) (n : ℕ) : Module.End A.E.R (A.fixed.M U) :=
  p.run x U (record (G x) n)

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {A : Aura K} {G : ℕ → Globe} {g : A.D.Gnomon G} {R : Rates K}
  (h : A.StageLights R) (p : A.L.Meridian g) (bal : g.Balanced A.dye)
  (x : ℕ) (m : ℕ) [NeZero m]

include h bal

private lemma lever_cost (n j : ℕ) {d} (hd : Quarto A.P A.b d)
    {H} (hH : 2 ≤ H) :
    let e := shift d x (load (G x) n j)
    Expense A.E (A.mist m d) (A.mist m e)
      (p.run x (Coef.pair m) (gear (G x) n j)) (H^1000) (boxVol A.b e.1 / H) := by
  have c := bal.lever x m (knob n j) (bit n j) d.1 H hH
  refine ⟨c.one_le, c.nonneg, fun r hr => Point.Force.h_le ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have w := h.ok.choose_spec m
  have hvX := w.mem hd.high hr hv
  refine (Point.Force.of_h c.nonneg (c.le r hr) hv).imp fun t ht => ?_
  rw [Set.mem_preimage,
    ← show A.L.ink _ (t • v) = t • A.L.ink _ v from
      ((h.fixture.jacket _).iso.draws d.1).act t hvX,
    p.ink _ _ _ (show t • v ∈ A.D.X _ d.1 from A.E.stable_submodule _ t hvX)]
  exact ⟨_,ht,rfl⟩

private lemma stereo {n} (hn : Audible (G x) n) {d} (hd : Quarto A.P A.b d)
    {H} (hH : 2 ≤ H) :
    Stringed A.E (fun s => A.mist m (shift d x s))
      (fun j => p.run x (Coef.pair m) (gear (G x) n j)) n (load (G x) n) (H^1000)
      (Raw.vol A.P A.b (paid d x n) / H) := by
  have q := paid_quarto hd x n
  have hH₁ : 1 ≤ H := by linarith
  have hH₀ := zero_le_one.trans hH₁
  have w := h.mist h.ok.choose_spec m
  refine {
    one_le := one_le_pow₀ hH₁
    nonneg := div_nonneg (vol_nonneg A q) hH₀
    ball := fun hs => w.ball (quarto_shift hd x hs)
    increase := fun hs ht _ => w.larger (quarto_shift hd x hs)
      (quarto_shift hd x (hs.trans ht)).1 (shift_mono d x ht)
    fee_nonneg := load_nonneg _ _
    fees := hn
    cost := ?_ }
  intro j s hs hst
  have c := lever_cost h p bal x m n j (quarto_shift hd x hs) hH
  dsimp only at c
  rw [← shift_add] at c
  refine c.mono (w.ball (quarto_shift hd x (add_nonneg hs (load_nonneg ..)))) le_rfl ?_
  rw [← boxVol_eq q.1]
  exact div_le_div_of_nonneg_right (box_mono A.D.pos (shift_mono d x hst).1) hH₀

theorem play_gross (H : ℕ → ℝ) (hH : ∀ n, 2 ≤ H n) (qp : QP' H) :
    ∃ B : ℕ → ℝ, QP' B ∧ ∀ᶠ n in uf.f, 1 ≤ B n ∧
      ∀ (k : ℕ) [NeZero k] (d), Quarto A.P A.b d →
      Expense A.E (A.mist k d) (A.mist k (paid d x n)) (play p x (Coef.pair k) n)
        (B n) (Raw.vol A.P A.b (paid d x n) / H n) := by
  let J := fun n => count n * H n
  let B := fun n => (16 * (J n)^1000) ^ count n * 2^clicks n
  refine ⟨B, ?_, ?_⟩
  · unfold B J
    growth [huge_N, qp, pl_count, pl_clicks]
  filter_upwards [ae_audible (G x)] with n hn
  have hn₁ : (1 : ℝ) ≤ count n := by exact_mod_cast count_pos n
  have hn₀ := zero_lt_one.trans_le hn₁
  have hJ : 2 ≤ J n := le_trans (hH n) <|
    le_mul_of_one_le_left (by linarith [hH n]) hn₁
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ <|
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith)))
      (one_le_pow₀ (by norm_num)), fun k _ d hd => ?_⟩
  rw [play, record, ite_eq_left hn, map_echo]
  simpa only [shift_zero,J,mul_div_assoc',mul_div_mul_left _ _ hn₀.ne'] using!
    (stereo h p bal x k hn hd hJ).gross

theorem play_sharp : ∀ᶠ n in uf.f,
    ∀ (k : ℕ) [NeZero k] (d), Quarto A.P A.b d →
      Expense A.E (A.mist k d) (A.mist k (paid d x n))
        (play p x (Coef.pair k) n - ((2^clicks n:ℤ) • (1 : Module.End _ _)))
        (loss n 0 * 2^clicks n) (count n * (2 * (Raw.vol A.P A.b (paid d x n) / cool n))) := by
  filter_upwards [ae_audible (G x), ae_cool, ae_loss, ae_mag_loss (1000:ℕ)]
    with n hn hH hl hg k _ d hd
  rw [play, record, ite_eq_left hn, map_echo, zsmul_eq_mul,mul_one,Int.cast_pow,Int.cast_ofNat]
  simp only [Real.rpow_natCast] at hg
  simpa only [shift_zero] using! (stereo h p bal x k hn hd hH).sharp hl hg

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
