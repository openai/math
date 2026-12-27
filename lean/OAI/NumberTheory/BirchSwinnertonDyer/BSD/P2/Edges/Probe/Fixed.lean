module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Probe.Pass.Trial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Fixed steps on a seam

Inner limit already taken in Trial. Now shrink first probe, then
second with seam, then remove the insets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology

namespace BSD.P2.Edges.Probe
open H SharedCat

variable {A : Arith}

open Film Tape.K10.Far

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]
variable {F : Level} {z : TimeAxis} {a b : ℝ} {m : Mesh}
variable (r : Nat.Primes)

namespace Block.Flight

def test (F : Level) : Block.Flight F 1 := ⟨fun i => ⟨FreqBox.testBox 0 i⟩, FreqBox.testBox_thin 0⟩

lemma enlarge (N : Flight F z) : ∃ R : Flight F z,
    Tendsto (fun n => (R.b n).m / (N.b n).m) atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, (N.b n).p.StrictlyInside (R.b n).p := by
  obtain ⟨C,h,p,e⟩ := N.thin.enlarge
  refine ⟨⟨fun i => ⟨C i⟩,h⟩,?_,?_⟩
  · simpa [Block.m,Block.p,FreqBox.mu_pulse,div_div_div_cancel_right₀
      (Nat.cast_ne_zero (R := ℝ) |>.mpr F.degree_pos.ne')] using p
  · filter_upwards [e] with n hn
    exact FreqBox.strictlyInside_pulse _ _ hn.1 hn.2.1 hn.2.2

end Block.Flight

lemma Block.lsc (P : Block F z) : P.p.Lsc := FreqBox.lsc_pulse ..
lemma Block.level (P : Block F z) : P.p.AtLevel F := FreqBox.atLevel_pulse ..

namespace Pass

lemma price (L : Block.Flight F 1) (R N : Block.Flight F z)
    (inside : ∀ᶠ n in atTop, (N.b n).p.StrictlyInside (R.b n).p) :
    ∀ᶠ j in trials, ∀ Z, Rational Z → Z ≤ pullCut (eval T a b (L.b j.2) (R.b j.1)) ⊥ →
      cutDeg Z + (L.b j.2).p.nu * dirDist Z (T.diag a b (N.b j.1).p) ≤ 0 := by
  rw [trials,eventually_curry_iff]
  filter_upwards [inside] with n hn
  obtain ⟨δ,hd,g⟩ := T.diag_compare (R.b n).lsc (N.b n).lsc
    (R.b n).level (N.b n).level hn
  filter_upwards [L.thin.within_pulse F hd] with j hj Z h le
  rw [eval,pullCut_tensor_bot,Block.pull T,Block.pull T] at le
  exact ((g (L.b j).lsc (L.b j).level hj a b).2 Z h le).trans (cutDeg_nonpos _)

variable (U V : Pass F m z a b) (ha : 0 < a) (hb : 0 < b)
variable (N : Block.Flight F z)

include ha hb in
lemma fixed_bound {δ : ℝ} (hd : 0 < δ) (hm : 2*δ < m.d)
    {t : ℝ} (ht : (a+z.R*b-U.mark V δ)⁺ < t) :
    ∀ᶠ n in atTop, U.leak T r V (T.diag a b (N.b n).p) / (N.b n).m ≤ t := by
  obtain ⟨R,ratio,inside⟩ := N.enlarge
  let L := Block.Flight.test F
  let w := a+z.R*b
  let rhs (j : ℕ × ℕ) :=
    ((R.b j.1).m / (N.b j.1).m) *
      ((L.b j.2).p.nu + (w - U.bill r V (L.b j.2) (R.b j.1) δ)⁺ +
        (L.b j.2).error T a + (R.b j.1).error T b) /
      ((L.b j.2).p.nu / (L.b j.2).m)
  have lim : Tendsto rhs trials (𝓝 (w-U.mark V δ)⁺) := by
    have s := L.ratio
    rw [TimeType.one_R] at s
    have p := ((U.limit r V L R δ).const_sub w).max (tendsto_const_nhds (x := 0))
    have q := (L.nu.comp trials_snd).add p
    have e := q.add ((L.error T r ha).comp trials_snd)
    simpa only [zero_add,add_zero,one_mul,div_one] using!
      ((ratio.comp trials_fst).mul (e.add ((R.error T r hb).comp trials_fst))).div
        (s.comp trials_snd) one_ne_zero
  suffices ∀ᶠ j in trials, U.leak T r V (T.diag a b (N.b j.1).p) / (N.b j.1).m ≤ t by
    simpa only [trials,eventually_curry_iff,eventually_const] using this
  filter_upwards [lim.eventually (ge_mem_nhds ht), price T (a := a) (b := b) L R N inside,
    trials_snd.eventually (L.sends hd hm),trials_fst.eventually (R.sends hd hm)]
    with j hi price sp sq
  apply le_trans _ hi
  have pay := U.trial T r V _ _ hd hm sp sq _
    (T.clear_diag a b (N.b j.1).lsc.nonneg) price
  unfold rhs
  rw [le_div_iff₀' (div_pos (Block.nu_pos _) (Block.m_pos _)),
    div_mul_div_comm, div_le_iff₀ (mul_pos (Block.m_pos _) (Block.m_pos _))]
  refine pay.trans_eq ?_
  field_simp [(N.b j.1).m_pos.ne']
  rfl

def total := min U.claim V.claim + (U.credit.prof ⊓ V.credit.prof).mu

lemma total_le : U.total V ≤ a+z.R*b := by
  rw [total,add_comm]
  exact (add_le_add (Profile.mu_mono inf_le_left) (min_le_left ..)).trans U.bound

include ha hb in
theorem seam {t : ℝ} (ht : a + z.R*b - U.total V < t) :
    ∀ᶠ n in atTop, U.leak T r V (T.diag a b (N.b n).p) / (N.b n).m ≤ t := by
  have l : Tendsto (U.mark V) (𝓝[>] 0) (𝓝 (U.total V)) := by
    simpa [total,cells] using U.final_mark V
  obtain ⟨δ,g,h,k⟩ := (((l.const_sub (a+z.R*b)).eventually (gt_mem_nhds ht)).and
    ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos m.pos))))).exists
  exact U.fixed_bound T r V ha hb N h (by linarith only [k])
    (max_lt g ((sub_nonneg.mpr (U.total_le V)).trans_lt ht))

end Pass
end BSD.P2.Edges.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
