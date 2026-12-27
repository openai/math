module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.VoiceAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Floor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Filtration


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology

namespace BSD.P2.Edges.Probe
open H SharedCat

variable {A : Arith}

/-- A choice of single-colour probe, for literal evaluation. -/
structure Block (F : Level) (z : TimeAxis) where
  B : FreqBox

namespace Block

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]
variable {F : Level} {z : TimeAxis} {a b : ℝ}
variable (P : Block F z)

def p := P.B.pulse F (F.res z.g)
def m := P.p.mu
def M (a : ℝ) := T.slot a P.p

def evaluate (a : ℝ) : T.obj a ⟶ P.M T a := T.eval a P.p

lemma spoken : T.Spoken P.p := T.spoken_pulse ..

lemma rank : mass (P.M T a) = P.m := (P.spoken T).mass_slot a

instance : Bundle (P.M T a) := by unfold M; infer_instance

lemma pull : pullCut (P.evaluate T a) ⊥ = T.kernel a P.p := (P.spoken T).pull_eval_bot _

lemma slope₀ : SlopesGE (P.M T P.B.μ) 0 := by
  have le : P.p.mu ≤ P.B.μ := by
    rw [p,FreqBox.mu_pulse]
    exact div_le_self P.B.μ_pos.le (by exact_mod_cast F.degree_pos)
  have := (P.spoken T).iso_generic_toSlot le
  have : Epi (A.η.map (T.eval P.B.μ P.p)) := by
    rw [Tape.eval,Functor.map_comp]; infer_instance
  unfold M
  exact (semistable_zero _).ge.of_genEpi (T.eval ..)

variable (r : Nat.Primes)

def base (x : ℝ) := (P.B.digitDur r x)⁺

lemma radix_down (h : a ≤ b) :
    imageSubobject (T.slotRadix r a b P.p) ≤
      (A.shiftP r (P.base r (b-a))).down _ := by
  let d := A.shiftP r (P.B.digitDur r (b-a))
  have e : A.shiftP r (P.base r (b-a)) = d := by
    unfold base d
    rcases le_total (P.B.digitDur r (b-a)) 0 with g | g
    · rw [posPart_eq_zero.mpr g,Shift.of_nonpos _ g,Shift.map_zero]
    · rw [posPart_of_nonneg g]
  rw [e,← d.kernel_π,← Subobject.pull_bot,← Subobject.push_le_iff_le_pull,← d.redMap_image]
  rw [p,T.red_slotRadix_zero_pulse P.B F _ r h (le_refl d)]
  simp

lemma slope (ha : P.B.μ ≤ a) :
    SlopesGE (P.M T a) (P.base r (a-P.B.μ)) := by
  let x := P.base r (a-P.B.μ)
  let d := A.shiftP r x
  let f := T.slotRadix r P.B.μ a P.p
  have : IsIso (A.η.map f) := (P.spoken T).iso_generic_slotRadix _ ha
  have gen : liftCut (imageSubobject f) = ⊤ := by
    rw [liftCut_image,Subobject.image_eq_top_iff]; infer_instance
  have ini : SlopesGE (T.slot P.B.μ P.p) 0 := P.slope₀ T
  have q := (ini.of_epi (factorThruImageSubobject f)).H1_zero
  have low : H1 (d.down (T.slot a P.p) : A.C) (-0) ≤ 0 :=
    (H1_sub_le_sub (P.radix_down T r ha) (gen.ge.trans' le_top) _).trans q.le
  have c : d.cost = x := by
    rw [Shift.cost_apply _ (show 0 ≤ x from posPart_nonneg _),Arith.shiftP,A.weight_shiftBase,one_mul]
  rw [d.H1_down (T.slot a P.p),neg_zero,zero_sub,c] at low
  exact low.antisymm (H1_nonneg ..)

lemma m_pos : 0 < P.m := FreqBox.mu_pulse_pos ..
lemma nu_pos : 0 < P.p.nu := FreqBox.nu_pulse_pos ..

def ceiling (a : ℝ) :=
  P.p.nu * (a + T.rates (some F) * P.B.h * P.B.len⁻¹) / P.m

def error (a : ℝ) := deviation (P.M T a) (z.R*a) / P.m

lemma error_bound (ha : P.B.μ ≤ a) :
    P.error T a ≤ P.ceiling T a - P.base r (a-P.B.μ) + |z.R*a - P.base r (a-P.B.μ)| := by
  let v := P.base r (a-P.B.μ)
  have floor : H1 (P.M T a) (-v) = 0 := P.slope T r ha
  have fee : deg (P.M T a) ≤ P.ceiling T a * P.m := by
    rw [ceiling,div_mul_cancel₀ _ P.m_pos.ne']
    exact T.deg_slot_pulse_le ..
  have d : deviation (P.M T a) v = deg (P.M T a) - v*P.m := by
    rw [deviation, floor, add_zero, ← sub_zero (H0 ..), ← floor, H0_sub_H1, chi, rank]
    ring
  rw [error,div_le_iff₀ P.m_pos]
  refine (deviation_triangle _ _ v).trans ?_
  rw [d, rank, add_mul, sub_mul]
  exact add_le_add_left (sub_le_sub_right fee _) _

def cross (t : ℝ) := (Real.exp P.B.x * (t - P.B.h))⁺

/-- A sequence of thin probes. -/
structure Flight (F : Level) (z : TimeAxis) where
  b : ℕ → Block F z
  thin : ThinBox z.t (fun n => (b n).B)

namespace Flight

variable (L : Flight F z)

lemma cross {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (L.b n).cross t) atTop (𝓝 (z.R*t)) := by
  have h : Tendsto (fun n => (L.b n).cross t) atTop (𝓝 (z.R*(t-0))⁺) :=
    (L.thin.tendsto_x.rexp.mul (L.thin.tendsto_h.const_sub t)).max tendsto_const_nhds
  rwa [sub_zero,posPart_of_nonneg (mul_nonneg z.R_pos.le ht)] at h

lemma varying_base {s : ℕ → ℝ} {t : ℝ} (hs : Tendsto s atTop (𝓝 t)) (ht : 0 ≤ t) :
    Tendsto (fun n => (L.b n).base r (s n)) atTop (𝓝 (z.R*t)) := by
  have h : Tendsto (fun n => (L.b n).base r (s n)) atTop (𝓝 (z.R*(t-0*logPeriod r))⁺) :=
    (L.thin.tendsto_x.rexp.mul (hs.sub (L.thin.tendsto_h.mul_const _))).max tendsto_const_nhds
  rwa [zero_mul,sub_zero,posPart_of_nonneg (mul_nonneg z.R_pos.le ht)] at h

lemma base {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (L.b n).base r t) atTop (𝓝 (z.R*t)) :=
  L.varying_base r tendsto_const_nhds ht

lemma ratio : Tendsto (fun n => (L.b n).p.nu / (L.b n).m) atTop (𝓝 z.R) :=
  L.thin.tendsto_nu_div_mu_pulse ..

lemma nu : Tendsto (fun n => (L.b n).p.nu) atTop (𝓝 0) :=
  L.thin.tendsto_nu_pulse ..

omit [H.Good A] in
lemma ceiling :
    Tendsto (fun n => (L.b n).ceiling T a) atTop (𝓝 (z.R*a)) := by
  have lim := L.ratio.mul ((L.thin.tendsto_h_mul_inv.const_mul (T.rates (some F))).const_add a)
  simpa only [Block.ceiling,mul_zero,add_zero,mul_assoc,div_mul_eq_mul_div] using lim

include r in
lemma error (ha : 0 < a) :
    Tendsto (fun n => (L.b n).error T a) atTop (𝓝 0) := by
  have l := L.thin.tendsto_μ.const_sub a
  rw [sub_zero] at l
  have g := L.varying_base r l ha.le
  have f := ((L.ceiling T (a := a)).sub g).add (g.const_sub (z.R*a)).abs
  rw [sub_self,abs_zero,add_zero] at f
  refine squeeze_zero' (.of_forall fun n => div_nonneg (deviation_nonneg ..) (m_pos _).le) ?_ f
  filter_upwards [L.thin.tendsto_μ.eventually (ge_mem_nhds ha)] with n hn
  exact error_bound T _ r hn

end Flight
end Block
end BSD.P2.Edges.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
