module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Arena
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Probe.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric

/-!
# Approximating arbitrary matching prescriptions
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat Stage Film Probe

variable {A : Arith} [Shifts A] [H.Good A]

namespace Reduction

section

variable {T : Tape A} [T.Good] {F : Level} {r : Nat.Primes}
variable {z : TimeAxis} {a b : ℝ}

/-- Thinning factors. -/
private lemma factors : ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k, c k < 1) ∧
    Tendsto c atTop (𝓝 1) := by
  refine ⟨fun k => 1 - (Mesh.test k).d,
    fun k => sub_nonneg.mpr ((Mesh.test k).le.trans (by norm_num)),
    fun k => sub_lt_self _ (Mesh.test k).pos,?_⟩
  simpa using Mesh.tendsto_test.const_sub 1

variable {U : (stage T F r).Claim a} {h : Modulator} {d : ℕ → ℝ}

structure Minor (z : TimeAxis) (U : (stage T F r).Claim a) (h : Modulator) where
  ax (k : ℕ) : Axis F (Mesh.test k) z a
  convergence : Tendsto (fun k => (ax k).drop) atTop (𝓝 (a - U.width))
  le k : (ax k).step.prof ≤ U.f.left z⁻¹
  mass : Tendsto (fun k => (ax k).step.prof.mu) atTop (𝓝 U.f.mu)
  contains k : ∀ᶠ n in atTop, pr (U.call h n) ≤ (ax k).cut T r 1

private lemma call_le (n) {m : Mesh} {B : Axis F m z a}
    (hf : B.step.prof ≤ (h.r n • U.f).left z⁻¹)
    (hw : U.x n ≤ B.x) :
    pr (U.call h n) ≤ B.cut T r 1 := by
  have g : B.f ≤ h.r n • U.f := by
    intro x
    simpa [Axis.f] using hf (z⁻¹ * x)
  rw [Claim.call,Stage.pre_slot _ (smul_nonneg (h.nonneg n) U.phase.nonneg),
    Axis.cut,Profile.right_one]
  change T.kernel a (h.r n • U.f) ⊓ pushCut (T.radix r (U.x n) a) ⊤ ≤ _
  refine inf_le_inf (T.kernel_antitone _ B.phase.nonneg g) ?_
  rw [← T.radix_comp r hw B.le,pushCut_comp]
  exact pushCut_mono _ le_top

private lemma minor (ha : 0 < a) (i : U.Active h d) (pos : ∀ n, 0 ≤ d n)
    (z : TimeAxis) : Nonempty (Minor z U h) := by
  have hx : U.width ≤ a := le_of_tendsto' U.lim U.hx
  have hx' : U.f.mu ≤ U.width := by
    apply sub_nonneg.mp
    exact ge_of_tendsto (U.ylim h) (i.mono fun n e => (pos n).trans e)
  obtain ⟨c,hc,lt,lim⟩ := factors
  obtain ⟨p,l,f,le,eq⟩ := (U.phase.left z⁻¹).exists_lower
  have mu : p.mu = U.f.mu := by
    rw [← Profile.mu_left U.f z⁻¹]
    exact MeasureTheory.integral_congr_ae eq
  change p.AtLevel F at f
  let q k := l.toBasic.inner F (Mesh.test k)
  have rise : p.Rises (fun k => (q k).prof) := l.rises_inner f Mesh.tendsto_test
  let ax (k) : Axis F (Mesh.test k) z a := {
    step := (q k).scale (hc k)
    x := a - c k * (a-U.width)
    le := sub_le_self _ (mul_nonneg (hc k) (sub_nonneg.mpr hx))
    room := by
      rw [Step.scale_prof,Profile.mu_smul]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        ((Profile.mu_mono (rise.le k)).trans (mu.le.trans hx')) (hc k)) ?_
      linarith only [mul_lt_mul_of_pos_right (lt k) ha] }
  have less k s (hs : c k ≤ s) : (ax k).step.prof ≤ (s • U.f).left z⁻¹ := by
    simp only [ax,Step.scale_prof,Profile.left_smul]
    exact (smul_le_smul_of_nonneg_right hs (rise.nn k)).trans
      (smul_le_smul_of_nonneg_left ((rise.le k).trans le) ((hc k).trans hs))
  refine ⟨⟨ax,?_,fun k => by simpa using less k _ (lt k).le,?_,fun k => ?_⟩⟩
  · simpa [ax,Axis.drop] using lim.mul_const (a-U.width)
  · simpa [ax,mu] using lim.mul rise.mu
  · have later : ∀ᶠ n in atTop, U.x n ≤ (ax k).x := by
      rcases hx.eq_or_lt with h|h
      · exact .of_forall fun n => by simpa [ax,h] using U.hx n
      · exact U.lim.eventually (ge_mem_nhds (by
          dsimp [ax]
          linarith only [mul_lt_mul_of_pos_right (lt k) (sub_pos.mpr h)]))
    filter_upwards [later,h.lim.eventually (le_mem_nhds (lt k))] with n nw nc
    exact call_le n (less _ _ nc) nw

variable {U' : (stage T F r).Claim a} {V V' : (stage T F r).Claim b}

def sheet (x : Minor 1 U h) (y : Minor z V h) (k) : Pass F (Mesh.test k) z a b := ⟨x.ax k,y.ax k⟩

omit [H.Good A] in
private lemma contains (x : Minor 1 U h) (y : Minor z V h) (k) :
    ∀ᶠ n in atTop,
      pr (U.call h n ⊞ₑ V.call h n) ≤ (sheet x y k).cut T r 1 := by
  filter_upwards [x.contains k, y.contains k] with n l r
  exact tensorCut_mono l r

omit [H.Good A] in
private lemma low (x : Minor 1 U h) (y : Minor z V h) (k) :
    (sheet x y k).credit.prof ≤ combine z U.f V.f := by
  simp only [Pass.credit,Step.add_prof,Step.scale_prof,sheet]
  exact add_le_add (by simpa using x.le k)
    (smul_le_smul_of_nonneg_left (y.le k) z.R_pos.le)

omit [H.Good A] in
private lemma credit (x : Minor 1 U h) (y : Minor z V h) :
    Tendsto (fun k => (sheet x y k).credit.prof.mu) atTop (𝓝 (combine z U.f V.f).mu) := by
  simp only [Pass.credit,Step.add_prof,Step.scale_prof,sheet,Profile.mu_add,Profile.mu_smul,
    mu_combine]
  exact x.mass.add (y.mass.const_mul z.R)

omit [H.Good A] in
private lemma drop (x : Minor 1 U h) (y : Minor z V h) :
    Tendsto (fun k => (sheet x y k).claim) atTop
      (𝓝 (a+z.R*b - (U.room+z.R*V.room) - (combine z U.f V.f).mu)) := by
  rw [mu_combine,Claim.room,Claim.room,show
      a+z.R*b - (U.width-U.f.mu+z.R*(V.width-V.f.mu)) - (U.f.mu+z.R*V.f.mu)
      = a-U.width+z.R*(b-V.width) by ring]
  exact x.convergence.add (y.convergence.const_mul _)

omit [H.Good A] in
private lemma pair (x : Minor 1 U h) (y : Minor z V h) (x' : Minor 1 U' h) (y' : Minor z V' h)
    (e : combine z U.f V.f = combine z U'.f V'.f)
    (er : U.room+z.R*V.room = U'.room+z.R*V'.room) :
    Tendsto (fun k => a+z.R*b - (sheet x y k).total (sheet x' y' k))
      atTop (𝓝 (U.room+z.R*V.room)) := by
  have d := (drop x y).min (drop x' y')
  rw [← er,← e,min_self] at d
  suffices Tendsto (fun k => ((sheet x y k).credit.prof ⊓ (sheet x' y' k).credit.prof).mu)
      atTop (𝓝 (combine z U.f V.f).mu) by
    simpa only [Pass.total,sub_add_cancel,sub_sub_cancel] using
      (d.add this).const_sub (a+z.R*b)
  have g := ((credit x y).add (credit x' y')).sub_const (combine z U.f V.f).mu
  rw [← e,add_sub_cancel_right] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le g (credit x y) (fun k => ?_)
    (fun _ => Profile.mu_mono inf_le_left)
  rw [sub_le_iff_le_add, ← Profile.mu_add, ← inf_add_sup, Profile.mu_add]
  exact add_le_add le_rfl (Profile.mu_mono (sup_le (low x y k) (by rw [e]; exact low x' y' k)))

end

public theorem compares (T : Tape A) [T.Good] (F : Level) (r : Nat.Primes) :
    (stage T F r).Compares := by
  intro z N a b ha hb h U U' V V' hu hv hu' hv' e g t ht
  have pos n := mul_nonneg z.R_pos.le (N.m.pos n).le
  obtain ⟨x⟩ := minor ha hu pos 1
  obtain ⟨x'⟩ := minor ha hu' pos 1
  obtain ⟨y⟩ := minor hb hv (fun n => (N.m.pos n).le) z
  obtain ⟨y'⟩ := minor hb hv' (fun n => (N.m.pos n).le) z
  obtain ⟨k,hk⟩ := ((pair x y x' y' e g).eventually (gt_mem_nhds ht)).exists
  let flight : Block.Flight F z := ⟨fun n => ⟨N.B n⟩,N.thin⟩
  filter_upwards [Pass.seam T r (sheet x y k) (sheet x' y' k) ha hb flight hk,
    contains x y k, contains x' y' k] with n hn i j
  rw [dirDist_pr]
  exact (div_le_div_of_nonneg_right (dirDist_mono_left (sup_le_sup i j) _) (N.m.pos n).le).trans hn

end Reduction
end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
