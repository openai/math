module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix.HalfAggregation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatVertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Neumann series; completion of the right solution

[V] D1.4. Apply Neumann corrections on the right; the polynomial
identities show we retain the left cost. Average with the transpose
conjugate, which preserves our estimates as L respects symmetry.
Also check the resulting operator preserves wide-band packets,
and the solution is continuous even as the background varies.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix

set_option autoImplicit false

open Beam Beam.Path Roll Semi Stat
open scoped Accelerate
set_option synthInstance.maxSize 512 -- large Pi normed spaces

attribute [local instance] Run.curr

variable [Run]

section
variable {s : Studio} {a e : ℝ} {m m' : Mode}
  {c : ℋ Cell} (hc : Background c)
  {f : ℋ (s.Fields (Mat 4))}

include hc

lemma series_cost (ha : BandOk a) (hf : Price a a m e f) (hm : Allow m m') (n : ℕ) :
    Price a a m' (e-a) (fun t i k => series c.g n (f t i k)) := by
  induction n generalizing f with
  | zero => simp only [series]; exact Price.zero
  | succ n ih =>
    have hn : m ≠ .sup := by
      rcases hm with h | ⟨rfl, _⟩
      · exact h.1
      · decide
    have hb := (bounce_cost hc ha hf hn).up (sub_le_self _ ha.pos.le)
    simp only [series]
    exact (pass_cost hc hf hm).add (ih hb)

lemma series_error (ha : BandOk a) (hf : Price a a m e f) (hm : m ≠ .sup) (n : ℕ) :
    Price a a m (e-n*a) (fun t i k =>
      Tay.Lop c.g c.g (series c.g n (f t i k)) - f t i k) := by
  induction n generalizing e f with
  | zero =>
    simp only [series, LinearMap.zero_apply, map_zero, zero_sub, Nat.cast_zero, zero_mul, sub_zero]
    exact hf.neg
  | succ n ih =>
    rw [show e - ↑(n+1)*a = e-a-n*a by push_cast; ring]
    refine (ih (bounce_cost hc ha hf hm)).congr ?_
    evt []
    funext t i k
    simp only [series, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    simp only [bounce, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    abel

lemma series_L (hf : Price a a m e f) (hm : m ≠ .sup) (n : ℕ) :
    Price a a m e (fun t i k => series c.g n (Tay.Lop c.g c.g (f t i k))) := by
  induction n generalizing f with
  | zero => simp only [series]; exact Price.zero
  | succ n ih =>
    have hv := pass_L hc hf hm
    refine (hv.add (ih (hf.sub hv))).congr ?_
    evt []
    funext t i k
    change _ + series _ _ (Tay.Lop _ _ (f t i k - _)) = _
    rw [map_sub, series]
    rfl

end

/-! ### Transpose symmetrization -/

omit [Run] in
def swap : Mat 4 →L[ℝ] Mat 4 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj i).comp (.proj j : Mat 4 →L[ℝ] (D → ℝ))

omit [Run] in
lemma flip_eq (g : Met) :
    flip g = (2:ℝ) • (Tay.sym ∘ g) - g := by
  funext x i j
  simp [flip, Tay.sym]
  ring

omit [Run] in
lemma paired_symm (A : Met →ₗ[ℝ] Met) {f : Met} (hf : ∀ x, (f x).Symm) :
    ∀ x, (paired A f x).Symm := by
  have he : flip f = f := by
    funext x i j
    exact hf x _ _
  intro x i j
  simp only [paired, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, he]
  exact congrArg ((2:ℝ)⁻¹ • ·) (add_comm (A f x i j) (A f x j i))

lemma flip_L {a b : ℝ} {c : ℋ Cell} (hc : Background c)
    {f : ℋ Met} (hf : Packet a b f) :
    Ev (Tay.Lop c.g c.g (flip f) = flip (Tay.Lop c.g c.g f)) := by
  evt [hf.Lop_sym hc] with h
  rw [flip_eq, flip_eq, map_sub, map_smul, h]

section
open scoped Dominance
variable {s : Studio} {a e : ℝ} {m m' : Mode}
  {c : ℋ Cell} (hc : Background c)
  {f : ℋ (s.Fields (Mat 4))}

lemma flip_price (hf : Price a a m e f) :
    Price a a m e (fun t i k => flip (f t i k)) :=
  hf.clm swap

lemma twin {u : ℋ (s.Fields (Mat 4))}
    (hf : Price a a m e f) (hu : Price a a m e u) :
    Price a a m e (fun t i k => (2:ℝ)⁻¹ • (f t i k + flip (u t i k))) := by
  rw [← zero_add e]
  exact (hf.add (flip_price hu)).smul (r := (2:ℝ)⁻¹) (by dominance)

include hc

lemma paired_cost (ha : BandOk a) (hf : Price a a m e f) (hm : Allow m m') (n) :
    Price a a m' (e-a) (fun t i k => paired (series c.g n) (f t i k)) :=
  twin (series_cost hc ha hf hm n) (series_cost hc ha (flip_price hf) hm n)

lemma paired_L (hf : Price a a m e f) (hm : m ≠ .sup) (n) :
    Price a a m e (fun t i k => paired (series c.g n) (Tay.Lop c.g c.g (f t i k))) := by
  refine (twin (series_L hc hf hm n) (series_L hc (flip_price hf) hm n)).congr ?_
  refine fields_eq fun t i k => ?_
  evt [flip_L hc (hf.packet t i k)] with he
  rw [he]
  rfl

lemma paired_error (ha : BandOk a) (hf : Price a a m e f) (hm : m ≠ .sup) (n : ℕ) :
    Price a a m (e-n*a) (fun t i k =>
      Tay.Lop c.g c.g (paired (series c.g n) (f t i k)) - f t i k) := by
  have hp := series_cost hc ha (flip_price hf) (.inl ⟨hm, rfl⟩) n
  refine (twin (series_error hc ha hf hm n)
    (series_error hc ha (flip_price hf) hm n)).congr ?_
  refine fields_eq fun t i k => ?_
  evt [flip_L hc (hp.packet t i k)] with he
  simp only [paired, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    map_smul, map_add, map_sub, he, show flip (flip (f t i k)) = f t i k from rfl]
  module

end

/-! ### Wide band and continuity -/

def solo : Studio := .mk Unit Unit Unit (Few.const _) (Few.const _)

section
variable {a b : ℝ} {c : ℋ Cell} (hc : Background c)
  {f : ℋ Met} (hf : Packet a b f)
include hc hf

lemma pass_packet : Packet a b (pass c.g f) := by
  obtain ⟨e, he⟩ := hf.bd
  have hp := (Cost.sup_iff.mpr ⟨hf, he⟩).toSlice
  exact (pass_cost (s := solo) (f := fun _ _ _ => f) hc hp (.inl ⟨by decide, rfl⟩)).packet () () ()

lemma bounce_packet : Packet a b (bounce c.g f) :=
  hf.sub ((pass_packet hc hf).Lop hc)

lemma series_packet (n : ℕ) : Packet a b (series c.g n f) := by
  induction n generalizing f with
  | zero => simp only [series]; exact Packet.zero_packet
  | succ n ih =>
    simp only [series]
    exact (pass_packet hc hf).add (ih (bounce_packet hc hf))

omit hc in
lemma flip_packet : Packet a b (flip f) := hf.clm swap

lemma paired_packet (n : ℕ) : Packet a b (paired (series c.g n) f) :=
  ((series_packet hc hf n).add (flip_packet (series_packet hc (flip_packet hf) n))).smul
    ((N.const_bd _).modt)

end

open Function

omit [Run] in
lemma continuous_twice {A : Type} [TopologicalSpace A] {f : A → Stereo}
    (h : Continuous (uncurry f)) : Continuous (fun a => twice (f a)) :=
  continuous_pi fun _ => double.continuous.comp (h.comp (continuous_id.prodMk continuous_const))

omit [Run] in
lemma continuous_stereo {A : Type} [TopologicalSpace A] {f : A → Met}
    (h : Continuous (uncurry f)) :
    Continuous (uncurry fun a => stereo (f a)) :=
  promote.continuous.comp h

variable {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]
  {a b : ℝ} {c : ℋ (A → Cell)} (hc : ∀ p : ℋ A, Background (c p))
  (hcc : Ev (Continuous (fun p => (c p).g)))
  {f : ℋ (A → Met)} (hf : ∀ p : ℋ A, Packet a b (f p))
  (hfc : Ev (Continuous f))

include hc hcc hf hfc

lemma portion_frame_cv {p} {ε : ℋ ℝ} (he : WaveLen ε p) (j) (l : ℋ ℤ) :
    Ev (Continuous (fun x => both j (DSS.patch l (c x).g) ε (view 1 l (f x)))) := by
  have hv := Scale.RegT.joint (fun a => ((hf a).view 1 l).reg)
    (hfc.mono fun h => (continuous_view 1 l).comp h) 0
  have hh : Ev (Continuous (uncurry fun x => stereo (view 1 l (f x)))) := by
    evt [hv]
    exact continuous_stereo (continuous_iff_continuousAt.mpr fun z => (hv z.1 z.2).continuousAt)
  have hg : Ev (Continuous (fun x => DSS.patch l (c x).g)) := by
    evt [hcc]
    exact continuous_pi fun _ => (continuous_apply _).comp hcc
  have hj := Scale.Reg.joint (fun a => ((hc a).patch l).cost_g.packet.reg) hg
  evt [half_cv (g := fun a => DSS.patch l (c a).g) he
    (fun a => ((hc a).patch l).climate) hj j hh] with hx
  exact continuous_twice hx

lemma portion_cv {p} {ε : ℋ ℝ} (he : WaveLen ε p) (j) :
    Ev (Continuous (fun x => portion j (c x).g ε (f x))) := by
  have h : Ev (∀ l, Continuous (fun x => both j (DSS.patch l (c x).g) ε (view 1 l (f x)))) :=
    Ev.forall_iff.mpr (portion_frame_cv hc hcc hf hfc he j)
  evt [h]
  simp only [portion_eq]
  exact ((continuous_assemble 1).comp (continuous_pi h)).const_smul (ε ^ 2)

lemma pass_cv : Ev (Continuous (fun x => pass (c x).g (f x))) := by
  have h (j) : Ev (Continuous
      (fun x => ∑ k ∈ range, portion j (c x).g (waveLength k) (f x))) := by
    have h : Ev (∀ k ∈ range, Continuous (fun x => portion j (c x).g (waveLength k) (f x))) :=
      Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hk => by
        obtain ⟨p, hp⟩ := range_wave hk
        exact portion_cv hc hcc hf hfc hp j
    evt [h]
    exact continuous_finsetSum _ h
  evt [h .center, h .left, h .right] with hm hl hr
  simp only [pass, LinearMap.sum_apply]
  simp only [sum_chunks]
  exact hm.add (hr.add hl)

lemma bounce_cv : Ev (Continuous (fun x => bounce (c x).g (f x))) := by
  have h := continuous_Lop hc hcc (fun x => pass_packet (hc x) (hf x))
    (pass_cv hc hcc hf hfc)
  evt [h, hfc]
  exact hfc.sub h

lemma series_cv (n : ℕ) : Ev (Continuous (fun x => series (c x).g n (f x))) := by
  induction n generalizing f with
  | zero => simp only [series]; exact Ev.all continuous_const
  | succ n ih =>
    have h := ih (fun x => bounce_packet (hc x) (hf x)) (bounce_cv hc hcc hf hfc)
    evt [pass_cv hc hcc hf hfc, h] with hp h
    simp only [series]
    exact hp.add h

omit [Run] hc hcc hf hfc in
lemma flip_cv : Continuous flip :=
  continuous_pi fun _ => swap.continuous.comp (continuous_apply _)

lemma paired_cv (n : ℕ) :
    Ev (Continuous (fun x => paired (series (c x).g n) (f x))) := by
  evt [series_cv hc hcc hf hfc n,
    series_cv hc hcc (fun x => flip_packet (hf x))
      (hfc.mono fun h => flip_cv.comp h) n] with h₁ h₂
  exact (h₁.add (flip_cv.comp h₂)).const_smul _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix
