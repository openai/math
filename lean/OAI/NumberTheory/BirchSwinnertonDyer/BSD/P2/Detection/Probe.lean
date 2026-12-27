module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.VoiceAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Leakage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-! Detection probes on thin sequences. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology Real
open scoped Classical

namespace BSD.P2.Detection
open H SharedCat _root_.CategoryTheory CategoryTheory

/-- Single-sector thin sequence. -/
structure Probe where
  F : Level
  g : F.G
  x : ℝ
  B : ℕ → FreqBox
  thin : ThinBox x B

namespace Probe

variable (r : Probe)

def ρ := exp r.x

lemma ρ_pos : 0 < r.ρ := exp_pos _

def hue := Tint.single r.F r.g
def tag (n) := (r.B n).pole r.hue
def vol (n) := (r.tag n).width

lemma vol_pos (n) : 0 < r.vol n := (r.B n).width_pole_pos _
lemma vol_eq (n) : r.vol n = (r.B n).μ / r.hue.deg := (r.B n).width_pole _

lemma tag_nn (n) : 0 ≤ r.tag n := (r.B n).pole_nonneg _

lemma anchor (n) : (r.tag n).IsAnchor := (r.B n).isAnchor_pole _

lemma vol_small {w} (hw : 0 < w) : ∀ᶠ n in atTop, r.vol n ≤ w := by
  have h : Tendsto r.vol atTop (𝓝 0) := by
    simpa only [← r.vol_eq,zero_div] using r.thin.tendsto_μ.div_const r.hue.deg
  exact h.eventually (ge_mem_nhds hw)

def image (v : Place r.F) : Place r.F := r.g⁻¹ • v

def line (A : Arith) [Shifts A] (v : Place r.F) := A.shiftAt r.F (r.image v)

variable {A : Arith} (T : Tape A)

def K (w : ℝ) (n) := T.cut w (r.tag n)

def wave (n) := (r.B n).pulse r.F r.g

lemma mu (n) : (r.wave n).mu = r.vol n := (FreqBox.mu_pulse ..).trans (r.vol_eq n).symm


abbrev S (w : ℝ) (n) := T.slot w (r.wave n)
abbrev e (w : ℝ) (n) : T.obj w ⟶ r.S T w n := T.eval w (r.wave n)

lemma far (A : Arith) [Shifts A] (p : Pole) (hp : 0 ≤ p) (vp : p.IsPin) :
    ∃ q, ∀ s, (A.depth p).Coprm (A.shiftP q s) := by
  let i (q : Nat.Primes) := Place.finite (ratPlace q)
  have hi : Function.Injective i := fun _ _ h => Place.finite.inj h
  obtain ⟨q,hq⟩ := (p.finite_baseSupport.preimage hi.injOn).exists_notMem
  refine ⟨q,fun s => ?_⟩
  rcases le_total s 0 with hs|hs
  · rw [(A.shiftP q).of_nonpos hs]
    simp [Depth.Coprm]
  change (A.depth p).Coprm (A.shiftBase (i q) s)
  have nn := smul_nonneg hs (Pole.atBase_nonneg (i q))
  have he : p ⊓ (s • Pole.atBase (i q)) = 0 := by
    apply le_antisymm _ (le_inf hp nn)
    rintro (v|z)
    · rcases (hp (.inl v)).eq_or_lt with e|h
      · exact le_trans inf_le_left e.ge
      · have ne : v.base ≠ i q := fun e => hq (show i q ∈ p.baseSupport from
          e ▸ Pole.mem_baseSupport h.ne')
        simp [Pole.atBase_inl,ne]
    · simp [vp z]
  rw [Depth.Coprm,← A.depth_base _ hs,← A.depth_inf hp vp nn
    ((Pole.isPin_atBase _).smul _),he,A.depth_zero]
  rfl

/-- Target place drop plus a little slack at infinity. -/
def drop (v : Place r.F) (s δ : ℝ) :=
  s • (Cell.place r.F v).pole + δ • Pole.H

variable [Shifts A]

/-- Normalized leakage. -/
def leak (v : Place r.F) (s δ w : ℝ) (n) :=
  (r.line A v (r.ρ*s)).leak (r.e T w n) (T.cut w (r.drop v s δ)) / r.vol n

lemma leak_nonneg (v s δ w n) : 0 ≤ r.leak T v s δ w n :=
  div_nonneg (Depth.leak_nonneg ..) (r.vol_pos _).le

variable [T.Good]

/-- Upper bound for slot fee. -/
def fee (w : ℝ) (n : ℕ) :=
  (r.wave n).nu * (w + T.rates (some r.F) * (r.B n).h * (r.B n).len⁻¹)

lemma fee_limit (w : ℝ) :
    Tendsto (fun n => r.fee T w n / r.vol n) atTop (𝓝 (r.ρ*w)) := by
  have h : Tendsto (fun n => (r.wave n).nu / (r.wave n).mu) atTop (𝓝 r.ρ) :=
    r.thin.tendsto_nu_div_mu_pulse r.F r.g
  have k := h.mul ((r.thin.tendsto_h_mul_inv.const_mul (T.rates (some r.F))).const_add w)
  simpa only [fee,mul_zero,add_zero,r.mu,div_mul_eq_mul_div,mul_assoc] using k

variable [Good A] {s δ w : ℝ}

lemma spoken (n) : T.Spoken (r.wave n) := T.spoken_pulse ..

lemma mass_S (n) : mass (r.S T w n) = r.vol n :=
  ((r.spoken T n).mass_slot w).trans (r.mu n)

lemma fee_le (w) (n) : deg (r.S T w n) ≤ r.fee T w n :=
  T.deg_slot_pulse_le ..

lemma ker (n) : pullCut (r.e T w n) ⊥ = r.K T w n :=
  ((r.spoken T n).pull_eval_bot w).trans (T.kernel_pulse ..)

lemma epi {n} (h : r.vol n ≤ w) : Epi (A.η.map (r.e T w n)) := by
  have hw := (r.vol_pos n).le.trans h
  have ht : pushCut (r.e T w n) ⊤ = ⊤ := by
    rw [← size_eq_mass,size_pushCut,r.ker,top_inf_eq,r.mass_S]
    simp [K,T.size_cut_of_le (r.tag_nn n) h,posPart_eq_self.mpr hw,vol]
  exact Subobject.image_eq_top_iff.mp (by simpa [pushCut,Subobject.push_top] using ht)

lemma stride (n) {q : Nat.Primes} {d : Depth A}
    (hq : ∀ s, d.Coprm (A.shiftP q s)) {W} (h : w ≤ W) :
    ∃ b : r.S T w n ⟶ r.S T W n,
      r.e T w n ≫ b = T.radix q w W ≫ r.e T W n ∧ IsIso (d.redMap b) :=
  ⟨_,(r.spoken T n).eval_slotRadix q h,(r.spoken T n).iso_red_slotRadix q h hq⟩

/-- Digit duration for the probe aimed at v. -/
def window (v : FPlace r.F) (n : ℕ) (s : ℝ) :=
  (r.B n).digitDur (r.g⁻¹ • v).p s

lemma tends_window (v : FPlace r.F) (s : ℝ) :
    Tendsto (fun n => r.window v n s) atTop (𝓝 (r.ρ*s)) := by
  simpa only [zero_mul,sub_zero] using!
    r.thin.tendsto_x.rexp.mul ((r.thin.tendsto_h.mul_const
      (logPeriod (r.g⁻¹ • v).p)).const_sub s)

omit [Good A] in
lemma digit {s t : ℝ} (v : FPlace r.F) (n : ℕ) (hw : s ≤ w) (ht : t ≤ r.window v n s) :
    let d := r.line A (.finite v) t
    d.spec (T.cut w (s • (Cell.place r.F (.finite v)).pole)) ≤ d.spec (r.K T w n) := by
  have hd := T.spec_digit (.single r.F (r.g⁻¹ • v) r.g) (r.B n) hw
    ((r.line A (.finite v)).monotone ht)
  simpa only [Route.target,Sector.pole,smul_inv_smul] using! hd

end Probe
end BSD.P2.Detection

end OAI.NumberTheory.BirchSwinnertonDyer
