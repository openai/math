module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Pocket
import OAI.NumberTheory.Langlands.Digit.Shift

/-!
# Special packets from limits on one horizontal frequency slit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel

open Digit Reading Filter MeasureTheory Clip Copy
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D]
local notation "R" => AinfC p

/-- Desired algebra lemma. -/
class Cycles (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] : Prop where
  rotate (L : List (Row p D)) (u) (j : ℤ) (x) :
    x ∈ frobRaw j (rows L u) ↔ x ∈ std p _ ∧
      ∀ r ∈ L, x ∈ track (twist r j) ((p:ℝ)^j * r.depth u)

abbrev Valid (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] :=
  {g : DigitPacket p D // g.Valid}

namespace Special

open ArithmeticGeometry.Langlands

variable (g : Valid p D)

abbrev I := {r // r ∈ g.val.rows}

omit [Finite D] in
instance : Finite (I g) :=
  (List.finite_toSet g.val.rows).to_subtype

def clip (t : ℝ) : Clip p D where
  t := t
  b := g.val.base
  hb := g.property.base_nonneg
  home := {
    I := I g
    r := Subtype.val
    d := fun i => g.val.depth i
    valid := fun i => g.property.isDepth i i.property }
  nonneg i q := add_nonneg (mul_nonneg g.property.base_nonneg (posPart_nonneg _)) <|
    by split; exact g.property.nonneg i i.property _; exact le_rfl

instance (t) : Finite (clip g t).home.I := inferInstanceAs (Finite (I g))

variable (A : Axes p D) (o : Octave p)

lemma demand (t) (i : I g) (j : ℤ) (q : Plane) :
    (clip g t).demand i j q = (clip g t).base q +
      (p:ℝ)^j * if 0 < q.re then i.val.depth (-Real.log q.re + j • logP p) else 0 := by
  simp only [Clip.demand,base,clip,DigitPacket.depth,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hp := amp p j
  simp only [mul_pos_iff_of_pos_left (inv_pos.mpr hp)]
  have e : (((p:ℝ)^j)⁻¹ * q.re)⁺ = ((p:ℝ)^j)⁻¹ * q.re⁺ := by
    simp [posPart,mul_max_of_nonneg _ _ (inv_pos.mpr hp).le]
  rw [e,mul_add,mul_left_comm ((p:ℝ)^j),mul_inv_cancel_left₀ hp.ne',← add_assoc]
  split
  next h =>
    rw [Real.log_mul (inv_pos.mpr hp).ne' h.ne',Real.log_inv,Real.log_zpow,neg_add_rev,
      neg_neg,zsmul_eq_mul]
  rfl

lemma cert [Cycles p D] (t) (q : Plane) (hq : q ∈ o.band) :
    Print ((clip g t).cut A o) q (shift (t * q.im) (g.val.fromFreq q.re)) := by
  unfold DigitPacket.fromFreq
  split
  next hr =>
    let j := - toIocDiv (logP_pos p) g.val.start (-Real.log q.re)
    have act (k) : -Real.log q.re + k • logP p ∈
        Set.Ioc g.val.start (g.val.start + logP p) ↔ k = j := by
      rw [show k = - -k by simp, neg_smul, ← sub_eq_add_neg,
        ← toIocDiv_eq_iff (logP_pos p),neg_neg]
      unfold j;omega
    rw [DigitPacket.lattice,Digit.delta,neg_neg,Real.exp_log hr,periodize,
      unfoldFrom_eq j ((act j).mpr rfl),
      show g.val.base * q.re = (clip g t).b * q.re⁺ by rw [posPart_eq_self.mpr hr.le];rfl]
    refine pocket _ A o hq _ j
      (fun i : I g => (p:ℝ)^j * i.val.depth (-Real.log q.re + j • logP p)) ?_ ?_ ?_
    · intro i; erw [Special.demand,ite_eq_left hr]
    · intro i k hk
      erw [Special.demand,ite_eq_left hr,g.property.support i.val i.property _ ((act k).not.mpr hk),
        mul_zero,add_zero]
    · intro x; rw [Cycles.rotate]
      exact and_congr_right fun _ => ⟨fun h i => h i.val i.property, fun h r hr => h ⟨r,hr⟩⟩
  next hr =>
    rw [← shift_zero (std p (DA p D)), show (0:ℝ) = (clip g t).b * q.re⁺ by
      rw [posPart_eq_zero.mpr (le_of_not_gt hr),mul_zero]]
    refine pocket _ A o hq _ 0 (fun _ => 0) ?_ ?_ ?_
    · intro i; erw [Special.demand,ite_eq_right hr,mul_zero]
    · intro i k _; erw [Special.demand,ite_eq_right hr,mul_zero,add_zero]
    · exact fun x => ⟨fun h => ⟨h,fun _ => std_track _ h⟩,And.left⟩

variable (h : Valid p D) (H : ℝ)

def pair : Bool → Clip p D
  | false => clip g 0
  | true => clip h H

def joint (q : Plane) : ℝ≥0∞ :=
  boxOut p (std p _) (g.val.fromFreq q.re ⊓ shift (H*q.im) (h.val.fromFreq q.re))

lemma length_pair [Cycles p D] :
    (splice (pair g h H) A o).length = o.band.indicator (joint g h H) := by
  funext q
  by_cases hq : q ∈ o.band
  · let U (b : Bool) := cond b (shift (H*q.im) (h.val.fromFreq q.re)) (g.val.fromFreq q.re)
    have hc b : Print ((pair g h H b).cut A o) q (U b) := by
      cases b
      · have := cert g A o 0 q hq
        rw [zero_mul,shift_zero] at this
        exact this
      · exact cert h A o H q hq
    rw [Set.indicator_of_mem hq,splice,(Print.join hc).length,iInf_bool_eq,inf_comm]
    rfl
  rw [Set.indicator_of_notMem hq]
  refine Cut.On.zero ?_ hq
  exact fun i => (pair g h H i.1).on A o i.2

def horizontal (p) : Octave p := ⟨1,1,one_ne_zero,one_pos⟩

def strip (p : ℕ) := {q : Plane | |q.re| ∈ Set.Ico (1 : ℝ) p}

lemma hor_strip (p : ℕ) :
    (Λ Plane).restrict (horizontal p).band = (Λ Plane).restrict (strip p) := by
  apply Measure.restrict_congr_set
  simpa [strip,horizontal,Octave.band] using
    (slab_ae_Ico (u:=1) (a:=1) (b:=p) one_ne_zero)

lemma meas_joint [PPower p D] [Cycles p D] :
    AEMeasurable (joint g h H) ((Λ Plane).restrict (strip p)) := by
  obtain ⟨A⟩ := axes p D
  rw [← hor_strip]
  refine (splice (pair g h H) A (horizontal p)).measurable_length.aemeasurable.congr ?_
  rw [length_pair]
  exact (horizontal p).ae.mono fun _ hq => Set.indicator_of_mem hq _

variable [VerticalSystem] {N : Type} [Nontrivial N] (c : LocalScene p N) (a : Apt N)

lemma state (t) : (clip g t).state c a = c.packet a t g.val := by
  refine eq_of_forall_ge_iff fun s => ?_
  simp only [Clip.state,Cut.state,clip,LocalScene.packet,sup_le_iff,iSup_le_iff]
  exact ⟨fun ⟨⟨h,h'⟩,h''⟩ => ⟨⟨h,h''⟩,fun i hi => h' ⟨i,hi⟩⟩,
    fun ⟨⟨h,h''⟩,h'⟩ => ⟨⟨h,fun i => h' i.val i.property⟩,h''⟩⟩

lemma price [PPower p D] [Cycles p D] [DigitLaws] [SaveAPI] :
    (c.packet a 0 g.val ⊔ c.packet a H h.val).val.price =
      ∫⁻ q in strip p, joint g h H q ∂Λ Plane := by
  obtain ⟨A⟩ := axes p D
  have := showing (pair g h H) A (horizontal p) c a
  rw [play,iSup_bool_eq,sup_comm ((pair g h H true).state c a),pair,pair,state,state,
    sup_eq_right.mpr ?_,Cut.bill,length_pair,lintegral_indicator _,hor_strip] at this
  exact this
  · exact measurableSet_slab
  · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)

end Special
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel
