module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.StitchingEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Soft
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Data.Disks
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry
import OAI.Analysis.AsymptoticField.StandardScale.ArchBase
import OAI.Analysis.AsymptoticField.DirectionalJets


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Metric Function

namespace Stitch

variable [p : Params]

theorem d_big : 1 < de 1 :=
  Real.one_lt_exp_iff.mpr (mul_pos (p.B_pos _) one_pos)

theorem rate_big : 1 < maxRate :=
  Real.one_lt_exp_iff.mpr (mul_pos (p.S_pos _) (by norm_num))

end Stitch

section
variable [Scale]

theorem Radial.invariant {f : AsymptoticVector2 → 𝓡} (h : Radial f) (g : O2) (x) :
    f (g.act2 x) = f x :=
  h _ _ (by simp)

theorem Radial.of_invariant {f : AsymptoticVector2 → 𝓡} (h : ∀ (g : O2) x, f (g.act2 x) = f x) :
    Radial f := by
  intro x y e
  obtain ⟨t, rfl⟩ := O2.rotate2_to (x := x) (y := y) (by simp [clen, e])
  exact (h _ _).symm

/-- Horizontal length unit on the guides. -/
def Shape.span (s : Shape) : 𝓡 := s.radius * s.m

variable [Params]

namespace Shape.Good

variable {s : Shape}

theorem span_pos (hs : s.Good) : 0 < s.span :=
  mul_pos (zero_lt_one.trans_le hs.radius_one) hs.m_pos

theorem norm_span (hs : s.Good) : ‖s.span‖ = ‖s.m‖ := by
  rw [span, norm_mul, (Arch.norm_le hs.radius_arch).antisymm (norm_mono zero_le_one hs.radius_one),
    norm_one, one_mul]

end Shape.Good

namespace Stitch

variable {s : Shape}

theorem m_pos (hs : s.Good) : 0 < ‖s.m‖ := norm_pos_iff.mpr hs.m_pos.ne'

theorem m_clip (hs : s.Good) (x) : ‖s.m‖ ≤ s.clip x :=
  le_min (le_max_right ..) hs.m_le

/-- Shape information in joint families. -/
structure Batch {J : Type} {J₀ : ℕ → Type} [Model J J₀]
    (U : Set J) (s : J → Shape) : Prop where
  good : ∀ j ∈ U, (s j).Good
  radius : NearlyInternalOn (fun j => (s j).radius) U
  m : NearlyInternalOn (fun j => (s j).m) U

variable {J : Type} {J₀ : ℕ → Type} [Model J J₀] {U : Set J}

theorem Batch.fixed (hs : s.Good) : Batch U (fun _ => s) :=
  ⟨fun _ _ => hs, .const _, .const _⟩

theorem Batch.span {s : J → Shape} (h : Batch U s) : NearlyInternalOn (fun j => (s j).span) U :=
  h.radius.mul h.m

/-- Rate range needed in graph geometry. -/
structure Pace (R : ℝ) : Prop where
  lo : 1 ≤ R
  hi : R ≤ maxRate

omit [Scale] in
theorem Pace.max : Pace maxRate := ⟨rate_big.le, le_rfl⟩

omit [Scale] in
theorem Pace.pos {R} (h : Pace R) : 0 < R := zero_lt_one.trans_le h.lo

end Stitch
end

open Stitch

variable [Scale] [Params]

theorem bonus_lt : ‖bonus‖ < 1 := by trop [d_big]

theorem bonus_ne : bonus ≠ 0 :=
  norm_pos_iff.mp (by trop)

section

omit [Scale]

theorem slim_le : hSlim ≤ hBroad := by trop [d_big]

theorem pose_le_rate : poseMax ≤ maxRate := by trop [rate_big]

theorem HRate.freq' {j : ℕ} (hj : j ≤ numTiers) : HRate (freq j) :=
  ⟨freq_mono (Nat.zero_le j), (freq_le hj).trans pose_le_rate⟩

theorem HRate.pace {R} (h : HRate R) : Pace R :=
  ⟨(one_lt_freq _).le.trans h.1, h.2⟩

end

namespace Data.Secure
variable {s : Shape} {d e : Data}

theorem add_err (h : d.Secure s) (he : Err s e) : Secure s (d + e) where
  splits := by
    obtain ⟨b, hb, hd⟩ := h.splits
    exact ⟨b, hb, add_sub_right_comm d e b ▸ hd.add he⟩
  guard x := by
    change ‖(d.tag x).g + (e.tag x).g‖ ≤ 1
    have k : ‖(e.tag x).g‖ ≤ de (-0.25) :=
      (norm_le_pi_norm (e.tag x).1 1).trans ((norm_fst_le _).trans
        ((norm_snd_le (e x)).trans (he.le x)))
    trop [k, h.guard x, d_big]

theorem of_bonus (h : d.Secure s) (he : Err s (bonus⁻¹ • (e - d))) : e.Secure s := by
  simpa [smul_inv_smul₀ bonus_ne] using h.add_err (he.smul_of_le_one bonus_lt.le)

end Data.Secure

theorem Knot.Fine.broad {s R x} (h : Fine s R x) : Broad s R x :=
  ⟨h.secure, h.height.mono (norm_nonneg _) slim_le⟩

namespace Course
variable {c : Course} {i j : Hyper ℕ}

omit [Params]

theorem pass_plot {d} (hd : Data.Plot d) :
    Data.Plot (fun z => c.pass i j (d z)) :=
  fun _ => hd _

theorem lift_plot {h} (hh : Height.Plot h) :
    Height.Plot (fun z => c.lift i j (h z)) :=
  fun b _ => (Disc.const _).mul (hh b _)

end Course

namespace Course.Good

variable {c : Course} {i j : Hyper ℕ}

theorem seg (hc : c.Good) : c.g.Good :=
  match e : c.up with
  | true => (hc.vert e).toGood
  | false => (hc.horiz e).toGood

theorem node (hc : c.Good) (hi : i ≤ c.n) : (c.s i).Good :=
  hc.shape.good hi

theorem m_next (hc : c.Good) (hi : i < c.n) : ‖(c.s (i + 1)).m‖ = ‖(c.s i).m‖ := by
  rw [hc.shape.m (Hyper.hsucc_le hi), hc.shape.m hi.le]
  exact (hc.seg.step hi).m_eq

theorem pass [FarApart] (hc : c.Good) (hij : i ≤ j) (hj : j ≤ c.n)
    {A B d} (hd : Data.Fits (c.s i) A B d) :
    Data.Fits (c.s j) A B (c.pass i j d) :=
  hd.transfer (hc.node (hij.trans hj)) (hc.node hj) (hc.shape.transfer hij hj)

theorem secure [FarApart] (hc : c.Good) (hij : i ≤ j) (hj : j ≤ c.n)
    {d} (hd : Data.Secure (c.s i) d) :
    Data.Secure (c.s j) (c.pass i j d) where
  guard _ := hd.guard _
  splits := by
    obtain ⟨b, hb, he⟩ := hd.splits
    exact ⟨_, hc.pass hij hj hb, hc.pass hij hj he⟩

end Course.Good

namespace Stitch

omit [Params] in
theorem unit_bend {n : ℕ} {f : AsymptoticVector n → AsymptoticVector n} (hf : Regular f)
    (jet : ∀ x, JetBound {v | ‖v‖ ≤ 1} (f - id) x 1) :
    Bend 1 1 f := by
  have hb x : ‖(f - id : AsymptoticVector n → AsymptoticVector n) x‖ ≤ 1 := (jet x).norm
  have hd x : RigOn (f - id) (ball x 1) :=
    rigOn_ball_of_cjet zero_lt_one
      ((hf.sub RegularOn.id).mono (subset_univ _)) (fun _ _ => jet _)
  have hl : Lip 1 (f - id) := by simpa using lip_of_rig zero_lt_one hb hd
  rw [← add_sub_cancel id f]
  exact ⟨zero_lt_one, le_rfl, zero_le_one, Lip.id.add hl, fun x => RigOn.id.add (hd x)⟩

end Stitch

namespace Course.Good

variable {c : Course} {i j : Hyper ℕ}

/-- Vertical-stretch height propagation is scalar. -/
theorem lift_vertical (hc : c.Good) (up : c.up = true) (hij : i ≤ j) (hj : j ≤ c.n)
    (h : Height) :
    c.lift i j h = ((c.s i).m / (c.s j).m) ^ 2 • h := by
  rw [hc.shape.m (hij.trans hj), hc.shape.m hj]
  funext b x
  rw [lift, (hc.vert up).p_id hij hj, (hc.vert up).q_ratio hij hj]
  rfl

theorem m_one (hc : c.Good) (up : c.up = false) (hi : i ≤ c.n) :
    (c.s i).m = 1 := by
  rw [hc.shape.m hi, (hc.horiz up).m_one hi]

variable {R A : ℝ} {h : Height}

private theorem lift_horizontal (hc : c.Good) (up : c.up = false)
    (hij : i ≤ j) (hj : j ≤ c.n) (hr : 1 ≤ R) (hh : Height.Fits 1 R A h) :
    Height.Fits 1 R A (c.lift i j h) := by
  have hi := hij.trans hj
  have T := hc.horiz up
  have M := hc.seg.maps hij hj
  intro b
  have qj := M.q_jet b
  rw [T.m_one hi, T.m_one hj, div_one, norm_one, one_pow] at qj
  apply Level.one
  · exact (M.q_regular b).ni.mul ((hh b).ni.comp (M.p_regular b).ni (fun _ _ => trivial))
  · intro x
    have p := unit_bend (M.p_regular b) (M.p_jet b)
    have qr : RigOn (c.g.q i j b) (ball x 1) :=
      rigOn_ball_of_cjet zero_lt_one ((M.q_regular b).mono (subset_univ _)) (fun _ _ => qj _)
    have k := ball_subset_ball (x := x) (inv_le_one_of_one_le₀ hr)
    refine (qr.mono k).mul (((hh b).rig (c.g.p i j b x)).comp ((p.rig x).mono k) ?_)
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy ⊢
    exact (p.lip.one y x).trans_lt hy
  · apply Radial.of_invariant
    intro g x
    rw [lift, lift, M.q_equiv, M.p_equiv, (hh b).radial.invariant]
  · intro x
    have q : ‖c.g.q i j b x‖ ≤ 1 := (qj x).norm
    rw [lift, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) q).trans ((hh b).bound _)

/-- Unit-cost height propagation (includes the whole horizontal stretch). -/
theorem lift_unit (hc : c.Good) (hij : i ≤ j) (hj : j ≤ c.n)
    (hm : ‖(c.s i).m‖ = ‖(c.s j).m‖) (hr : 1 ≤ R)
    (hh : Height.Fits ‖(c.s i).m‖ R A h) :
    Height.Fits ‖(c.s j).m‖ R A (c.lift i j h) := by
  rw [hm] at hh
  cases up : c.up
  · rw [hc.m_one up hj, norm_one] at hh ⊢
    exact hc.lift_horizontal up hij hj hr hh
  · rw [hc.lift_vertical up hij hj]
    exact (hh.smul _).mono (norm_nonneg _) (by
      rw [norm_pow, norm_div, hm, div_self (m_pos (hc.node hj)).ne', one_pow, one_mul])

section

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {U : Set I} {i j : I → Hyper ℕ}

theorem batch (hc : c.Good) (hi : NearlyInternalOn i U) (hm : MapsTo i U c.nodes) :
    Batch U (c.s ∘ i) where
  good _ h := hc.node (hm h)
  radius := (NearlyInternalOn.const _).congr (fun _ h => hc.shape.radius (hm h))
  m := (hc.seg.ni_m.comp hi (fun _ _ => trivial)).congr (fun _ h => hc.shape.m (hm h))

theorem many_back (hc : c.Good) (hi : NearlyInternalOn i U) (hj : NearlyInternalOn j U) :
    Many U (fun t => c.g.back (i t) (j t)) :=
  hc.seg.ni_back.comp
    ((Many.param hi).prod ((Many.param hj).prod Many.arg)) (fun _ _ => trivial)

theorem many_f (hc : c.Good) (hi : NearlyInternalOn i U) (hj : NearlyInternalOn j U) :
    Many U (fun t => c.g.f (i t) (j t)) :=
  hc.seg.ni_f.comp
    ((Many.param hi).prod ((Many.param hj).prod Many.arg)) (fun _ _ => trivial)

theorem many_pass (hc : c.Good) (hi : NearlyInternalOn i U) (hj : NearlyInternalOn j U)
    {d : I → Data} (hd : Many U d) :
    Many U (fun t => c.pass (i t) (j t) (d t)) :=
  hd.chain (hc.many_back hi hj)

theorem bulk_lift (hc : c.Good) (hi : NearlyInternalOn i U) (hj : NearlyInternalOn j U)
    {h : I → Height} (hh : Height.Bulk U h) :
    Height.Bulk U (fun t => c.lift (i t) (j t) (h t)) := by
  intro b
  have ni := (Many.param (X := AsymptoticVector2) hi).prod ((Many.param hj).prod Many.arg)
  have p : Many U (fun t => c.g.p (i t) (j t) b) :=
    (hc.seg.ni_p b).comp ni (fun _ _ => trivial)
  exact ((hc.seg.ni_q b).comp ni (fun _ _ => trivial)).mul ((hh b).chain p)

end
end Course.Good

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
