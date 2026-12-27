module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Lip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.ThermalAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.ReadHull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Temperature

/-!
# Gauge trial and quantum exit target regularity
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section
noncomputable section
namespace BSD.Ad.Ell
open Layer MatU World Neb _root_.Filter Filter Set Topology
open RS RS.Modular CAT
open scoped UpperHalfPlane MatrixGroups Matrix.Norms.Elementwise

namespace Layer

variable (l : Layer) (S : World)

lemma gate_finPeriod :
    FinPeriod group (fun τ => shift (S := S) (l.gate τ)) := by
  let ρ := (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (level (3*l.N))))).comp
    (labelSL.comp (CongruenceSubgroup.Gamma 6).subtype)
  refine ⟨ρ.ker,inferInstance,inferInstance,fun γ h τ => ?_⟩
  obtain ⟨c,hc⟩ := l.gate_period τ γ h
  funext x
  dsimp only
  rw [show γ • τ = (γ : SL(2,ℤ)) • τ from rfl,hc,shift_mul,shift_scal]

private lemma component {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (h : AnalyticAt ℂ f z) (i j : Fin 2) :
    AnalyticAt ℂ (fun t => f t i j) z :=
  ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp h

lemma gate_hol (τ : ℍ) (d : l.D) (i j) :
    HolAt (fun z => (l.gate z d).mat i j) τ := by
  rw [← chart.right_inv (show τ ∈ chart.target from trivial), holAt_chart _ (chart.map_target trivial)]
  exact component (l.gate_analytic τ d) i j

lemma gate_lip : LocallyLipschitz l.gate := by
  intro τ
  refine lipAt_pi.mpr fun d => ?_
  have h : LipAt (fun z => (l.gate z d).mat) τ :=
    (lipAt_pi (Q := fun _ => Fin 2 → ℂ)).mpr fun i => lipAt_pi.mpr fun j =>
      (l.gate_hol τ d i j).lipAt
  exact h.of_dist_le (C := 1) (by filter_upwards with x; rw [one_mul, isometry_mat.dist_eq])

end Layer

section Trial

variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y] {ι : Type} [Fintype ι]
variable {B : Bundle ι Y} {p o : Y} {a : ℝ}

/-- Trial from radial estimates. -/
lemma Bundle.Radial.trial (h : B.Radial p o a) {H : ℝ} (hH : 2 ≤ H)
    (ha : a ≤ (40*H + 4)⁻¹) :
    ∃ ψ : ℍ → Y, arena.Reg ψ ∧ arena.J ψ ≤ Surgery.fee*(40*a) ∧
      ∀ τ ∉ arena.tail H, dist (ψ τ) (B.act (B.M τ) p) ≤ 1 := by
  have ha' := (inv_le_inv₀ (by linarith : 0 < 40*H+4) (by norm_num : (0:ℝ)<40)).mpr (by linarith)
  obtain ⟨L,hL,h⟩ := ((eventually_ge_atTop H).and (h.bounds (ha.trans (by simpa using ha')))).exists
  obtain ⟨U,hs,hcat,hcomp,p',o',hp',hr⟩ := B.ready h
  obtain ⟨ψ,hψ,hj,hc⟩ := hr.sew
  refine ⟨ψ,hψ, hj.trans_eq (by ring), fun τ hτ => ?_⟩
  apply (dist_triangle _ (B.act (B.M τ) p'.1) _).trans
  rw [(B.iso _).dist_eq p'.1]
  rw [← one_div, le_div_iff₀ (by linarith only [hH])] at ha
  exact (add_le_add (hc H ⟨hH,by linarith only [hL]⟩ τ hτ) hp').trans (by linarith only [ha])

end Trial


section
variable {X A : Type} [Finite A]

lemma deck_mem (g : X × A → Gl) : deck g ∈ chambers X A :=
  ⟨_,rfl⟩

variable [Finite X] [Nonempty X] [Nonempty A] {S : World}

/-- Chamber smoothness. -/
abbrev clear (y : Studio S X A) := y.Smooth (chambers X A)

lemma continuous_shift {y : Studio S X A} (h : clear y) :
    Continuous (fun g => shift g y) :=
  h.continuousOn.comp_continuous
    (continuous_pi fun x => continuous_block.comp (continuous_pi fun a => continuous_apply (x,a)))
    deck_mem

lemma at_shift {R : Type} [TopologicalSpace R] [Surface R] {y : R → Studio S X A}
    {g : R → X × A → Gl} {z : R} (hy : W.At y z) (hc : ∀ w, clear (y w))
    (hol : ∀ d i j, HolAt (fun w => (g w d).mat i j) z) :
    W.At (fun w => shift (g w) (y w)) z := by
  refine at_wave hy (Eventually.of_forall hc) (Eventually.of_forall fun w => deck_mem (g w)) ?_
  classical
  rintro x ⟨a,i⟩ ⟨b,j⟩
  simp only [deck,block_apply]
  split
  · exact hol _ _ _
  · exact holAt_const

end


namespace Layer

variable (l : Layer) (S : World)

private def rig : Bundle l.D (l.Room S) where
  act := shift
  one := shift_one
  mul := shift_mul
  iso := isometry_shift
  preserves _ := preserves_wave _
  locus := {y | clear y}
  stable := stable_smooth
  maps g _ h := Smooth.wave h (deck_mem g)
  cont _ h := (continuous_shift h).continuousAt
  M := l.gate
  lip := l.gate_lip
  period := l.gate_finPeriod S
  sends _ hf z h := at_shift h hf (l.gate_hol z)

/-- Needed from thermal: chamber smoothness at beacon-based states. -/
structure Lit : Prop where
  first : clear (start S l.X l.A)
  last : clear (hot S l.X l.A)

/-- Trial budget. -/
structure Hums (H C : ℝ) (ψ : ℍ → l.Room S) : Prop where
  reg : arena.Reg ψ
  budget : arena.J ψ ≤ C / S.k
  core (τ) : τ ∉ arena.tail H → dist (ψ τ) (l.raw S τ) ≤ 1


/-- Low-energy theta trial on the whole modular arena. -/
theorem trial :
    ∃ C > 0, ∀ H ≥ 2, ∃ k₀, ∀ (S : World), k₀ ≤ S.k → ∀ l : Layer, l.Lit S →
      ∃ ψ, l.Hums S H C ψ := by
  obtain ⟨D,hD,h⟩ := studio_radial
  have := Surgery.fee_pos
  have hD0 : 0 < D := by linarith only [hD]
  refine ⟨Surgery.fee * (40 * (Real.sqrt 2 * D)), by positivity, fun H hH => ?_⟩
  obtain ⟨k₀,hk⟩ := exists_nat_gt (Real.sqrt 2 * D * (40*H + 4))
  refine ⟨k₀, fun S hk' l hl => ?_⟩
  have ha : S.μ * D ≤ (40*H + 4)⁻¹ := by
    have hk' : (k₀:ℝ) ≤ S.k := by exact_mod_cast hk'
    rw [μ,div_mul_eq_mul_div,← one_div,
        div_le_div_iff₀ S.k_pos (by linarith only [hH]),one_mul]
    exact hk.le.trans hk'
  have hr : (l.rig S).Radial _ _ (S.μ*D) :=
    ⟨hl.first,hl.last, mul_pos S.μ_pos hD0, h S l⟩
  obtain ⟨ψ,hψ,hj,hc⟩ := hr.trial hH ha
  exact ⟨ψ,hψ,hj.trans_eq (by rw [μ]; ring),hc⟩


variable {l S} {H : ℝ} (lit : l.Lit S) (s : Sheet H) (hk : S.k = l.P^2)
include lit

lemma target_continuous : ContinuousOn (l.target S s) (l.run s hk).arena :=
  fun _ hz => ((continuous_shift lit.first).continuousAt.comp
    (l.wing_cont s hk hz)).continuousWithinAt

lemma target_at {z : ℂ → l.X → ℂ} {t : ℂ}
    (ha : ∀ x, AnalyticAt ℂ (fun u => z u x) t)
    (hz : z t ∈ (l.run s hk).arena) :
    W.At (fun u => l.target S s (z u)) t := by
  obtain ⟨c,hc,h⟩ := l.wing_phase s hk z t ha hz
  let g (u : ℂ) := l.wing s (z u) * bit (fun x => scalar _ (c u x))
  have hh := at_shift (g := g) (W.at_const _ t) (fun _ => lit.first)
    (fun d i j => holAt_complex.mpr (component (h d) i j))
  refine hh.congr (Eventually.of_forall fun u => ?_)
  dsimp only [g,target]
  rw [shift_mul,phase_fix S _ _ (hc u)]

lemma target_disk (z : ℂ → l.X → ℂ)
    (ha : ∀ x, Differentiable ℂ (fun u => z u x))
    (hz : MapsTo z W.disk (l.run s hk).arena) :
    W.IsDisk (fun u => l.target S s (z u)) := by
  have h t ht := target_at lit s hk (fun x => (ha x).analyticAt t) (hz ht)
  exact ⟨fun t ht => (h t ht).continuousAt.continuousWithinAt,
    fun t ht => h t (Metric.ball_subset_closedBall ht)⟩

end Layer
end BSD.Ad.Ell


end
end

/-!
# Knot exit comparison
-/

public section
noncomputable section
namespace BSD.Ad.Ell.Layer
open World CAT Neb
open scoped Real

variable (l : Layer) (S : World)

/-- A relation between classical and quantum candidates,
compatible with interpolation and containing knot pairs. -/
structure Link (K : S.Sky l.D → l.Room S → Prop) : Prop where
  convex {t : ℝ} {u v u' v'} : t ∈ Set.Icc (0:ℝ) 1 →
    K u v → K u' v' → K (mix t u u') (mix t v v')
  center {u v} : ContinuousOn u W.edge → ContinuousOn v W.edge →
    (∀ ζ ∈ W.edge, K (u ζ) (v ζ)) → K (W.center u) (W.center v)
  node (t) : K (S.read (fun d => d.2 + t d.1) 0 1) (l.node S t)

variable {H : ℝ}

/-- Passing knot comparison output on a sheet. -/
structure Contact (s : Sheet H) (B : ℝ) (u : S.Sky l.D) (v : l.Room S) : Prop where
  mem : u ∈ S.readHull l.D
  near : dist u (S.read (l.step s.g) 0 1) ≤ √(Real.log S.k) + B
  test : u.test (fun d => ell s.τ (frac (l.val s.g d))) ≤ B
  close : dist v (l.raw S (s.γ • s.τ)) ≤ B


/-- Chamber smoothness (thermal bit input). -/
lemma lit : l.Lit S := by
  constructor
  · rw [start, ← S.read_const () zero_le_one]
    exact S.smooth_read _
  · rw [hot, ← S.read_id zero_le_one]
    exact S.smooth_read _

private def FloatFee (C B : ℝ) : Prop :=
  ∀ u, Floats u C S.k →
    dist (start S l.X l.A) (shift u (start S l.X l.A)) ≤ B

private lemma small_hole {C : ℝ} (hC : 1 ≤ C) :
    ∃ k₀, ∀ (S : World), k₀ ≤ S.k → Exit.hole S.k < C⁻¹ := by
  obtain ⟨k₀,h⟩ := exists_nat_gt (- Real.log C⁻¹)
  refine ⟨k₀,fun S hk => ?_⟩
  rw [Exit.hole, ← Real.lt_log_iff_exp_lt (by positivity : 0 < C⁻¹)]
  linarith only [h, (by exact_mod_cast hk : (k₀:ℝ) ≤ S.k), S.k_pos]

open scoped Matrix.Norms.Elementwise in
private lemma float_fee (C : ℝ) (hC : 1 ≤ C) :
    ∃ B k₀, ∀ (S : World), k₀ ≤ S.k → ∀ l : Layer, l.FloatFee S C B := by
  obtain ⟨D,_,h⟩ := cost_tiny hC
  obtain ⟨k₁,h₁⟩ := exists_nat_gt D
  obtain ⟨k₂,h₂⟩ := small_hole hC
  refine ⟨D * Real.exp (-10 / D), max k₁ k₂, fun S hk l => ?_⟩
  rintro u ⟨U,z,hz,hu⟩
  rw [max_le_iff] at hk
  rw [show u = (fun d => U.u d.2 (z d.1)) from funext (fun _ => hu _ _)]
  refine h (S := S) (Sky.lower_beacon le_rfl) (by norm_num) ?_ hz U.zero ?_ ?_
    (.inr ⟨fun y a b => U.det _ _ _ ((hz y).trans_lt (h₂ S hk.2)),
      _, _, (S.read_const () zero_le_one).symm⟩)
  · linarith only [h₁, (by exact_mod_cast hk.1 : (k₁:ℝ) ≤ S.k), S.k_pos]
  · exact fun p i j w hw => (component (U.analytic p w hw) i j).differentiableAt
  · exact fun p i j w hw => (Matrix.norm_entry_le_entrywise_sup_norm _).trans (U.bound p w hw).1

variable {l S}

private lemma Link.conditions {K} (link : l.Link S K)
    (s : Sheet H) (hk : S.k = l.P^2)
    {C B : ℝ} (hC : 1 ≤ C) (h : Theta.Control s.τ C)
    (hb : l.FloatFee S C B) (hole : Exit.hole S.k < C⁻¹) :
    Conditions (l.run s hk) (· ∈ S.readHull l.D) (fun f => S.read f 0 1)
      (fun u v => u ∈ S.readHull l.D ∧ K u v) (l.target S s)
      (8*C+64+2*boxL H+B) where
  first := And.left
  convex ht hu hv :=
    ⟨(S.stable_readHull _).mix.mix_mem ht hu.1 hv.1, link.convex ht hu.2 hv.2⟩
  center hu hv hz := ⟨(S.stable_readHull _).center_mem hu fun _ ha => (hz _ ha).1,
    link.center hu hv fun _ ha => (hz _ ha).2⟩
  disk := target_disk (l.lit S) s hk
  continuous := target_continuous (l.lit S) s hk
  bounded := l.target_bounded S s hk hC h
  knot n :=
    ⟨_,_,_,l.good _ hk _ n,⟨S.read_mem_hull _,link.node _⟩,fun _ hz hn =>
      l.target_hit S s hk hC h B hb hole hz hn⟩

/-- Uniform knot exit. -/
theorem knot_exit (H : ℝ) :
    ∃ B > 0, ∃ k₀, ∀ (S : World), k₀ ≤ S.k → ∀ l : Layer, S.k = l.P^2 →
      ∀ K, l.Link S K → ∀ s : Sheet H,
      ∃ u v, K u v ∧ l.Contact S s B u v := by
  obtain ⟨C,hC,h⟩ := box_control H
  obtain ⟨a,k₁,h₁⟩ := model
  obtain ⟨b,k₂,h₂⟩ := float_fee C hC
  obtain ⟨k₃,h₃⟩ := small_hole hC
  let d := SkyModel.bound (boxL H) a (8*C+64+2*boxL H+b)
  have hd : 0 ≤ d := SkyModel.bound_nonneg (boxL_ge H)
  refine ⟨d + (2*C+22), by linarith only [hd,hC], max (max k₁ k₂) k₃, ?_⟩
  intro S hk l he K link s
  rw [max_le_iff,max_le_iff] at hk
  have hole := h₃ S hk.2
  obtain ⟨u,v,⟨hu,hv⟩,near,test,close⟩ := (h₁ S hk.1.1 _).simulate
    (link.conditions s he hC (h s) (h₂ S hk.1.2 l) hole)
  have dm : d ≤ d+(2*C+22) := by linarith only [hC]
  exact ⟨u,v,hv,hu,near.trans (add_le_add le_rfl dm),test.trans dm,
    (dist_triangle ..).trans (add_le_add close (l.target_start S s he hC (h s)))⟩

end BSD.Ad.Ell.Layer

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
