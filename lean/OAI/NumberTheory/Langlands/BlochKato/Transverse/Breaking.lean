module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Relative

/-!
# Break and vertical projection

At the break slope, triangle cokernels force a lower bound
on vertical rate in terms of same gauge as horizontal.
Then saturation yields equality and the vertical budget.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

open Gauge TimeGroup Surface

namespace Deck

open Analysis.Langlands

variable {p : Nat.Primes} {c : Corners F} {R : Radar F} {M N : F.Model}

local notation "ν" => legMeasure G p
local notation "μ" => phaseMeasure G p
local notation "κ" => kappa G
local notation "j" => R.j p

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [SecondCountableTopology G]
variable (k : Deck c R) (hp : p ∈ B.good)

include k hp


variable [T2Space G] {a : ℝ} {f : Age G}

private lemma v_ge (h : Hop (B.rel f) M N) (hf : Short a f) :
    ∀ᵐ z ∂ν, e+ (Age.u (B.focal a z) * delta R.rel M N (B.focal a z)) ≤
      toll j true M N z := by
  have g := k.cal.relFit
  let U := twist (B.rel f) M
  have e : delta R.rel M U =ᵐ[κ] f := by
    simpa using g.delta_twist (B.rel f) M
  have h₂ := h.rest k.adm
  filter_upwards [k.jet.below_scalar k.adm h.left.adm hf.cap hp,
    k.h_toll hp h₂ hf, (B.quasi_focal a).ae e] with z zlow zhi ze
  let u := Age.u (B.focal a z)
  have hu : 0 < u := Age.u_pos _
  have hs := inv_pos.mpr hu
  specialize zlow hs
  rw [break_foot hf, ← ze, ← delta_trans _ M N U, ENNReal.ofReal_add
    (g.delta_nn h.le _) (g.delta_nn h₂.le _)] at zlow
  have low : Below u⁻¹ (cok (j z) p u⁻¹ M.val N.val) (e+ (delta R.rel M N (B.focal a z))) := by
    refine zlow.drop ENNReal.ofReal_lt_top fun t ht => (cok_trans _ _
      (show M.val ≤ N.val from h.le) h₂.le _ _).trans (add_le_add le_rfl ?_)
    have up := (k.scan hp).cok_toll (i := false) h₂.toStep (by simp) z hs ht
    rw [factor, ite_eq_right (by decide), ENNReal.ofReal_one, one_mul] at up
    exact up.trans (mul_le_mul_right zhi _)
  have l := low.compare hs (fun t ht => (k.scan hp).cok_toll
    (i := true) h.toStep (by simp) z hs ht)
  rw [ENNReal.ofReal_mul hu.le]
  refine (mul_le_mul_right l _).trans_eq ?_
  rw [factor, ite_eq_left rfl, ← mul_assoc, ← ENNReal.ofReal_mul hu.le,
    mul_inv_cancel₀ hu.ne', ENNReal.ofReal_one, one_mul]

omit hp [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [T2Space G] in
private lemma v_mass (h : Hop (B.rel f) M N) (hf : Short a f) :
    (∫⁻ z, e+ (Age.u (B.focal a z) * delta R.rel M N (B.focal a z)) ∂ν) =
      e+ (logPrime p) * e+ (∫ y, Age.u y * delta R.rel M N y ∂κ) := by
  have g := k.cal.part h.toStep
  exact focal_mass B g.integrable_u
    (g.nn.mono fun _ hy => mul_nonneg (Age.u_pos _).le hy)
    ((g.off hf).mono fun y hy e => by rw [hy e,mul_zero])

private lemma v_le (h : Hop (B.rel f) M N) (hf : Short a f) :
    (∫ y, Age.u y * delta R.rel M N y ∂κ) ≤ N.charges true - M.charges true := by
  have lo := (lintegral_mono_ae (k.v_ge hp h hf)).trans (k.budget_all hp h (by simp))
  rw [k.v_mass h hf, ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr (logPrime_pos p)).ne' ENNReal.ofReal_ne_top,
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (F.ax.charges_mono h.le true))] at lo
  exact lo

lemma v_budget (h : Hop (B.rel f) M N) (hf : Short a f) :
    (∫ y, Age.u y * delta R.rel M N y ∂κ) = N.charges true - M.charges true := by
  have h₂ := h.rest k.adm
  refine le_antisymm (k.v_le hp h hf) ?_
  have e := integral_add (k.cal.part h.toStep).integrable_u
    (k.cal.part h₂.toStep).integrable_u
  simp_rw [← mul_add,delta_trans] at e
  have z : (∫ y, Age.u y * delta R.rel M (twist (B.rel f) M) y ∂κ) = Age.V f := by
    rw [Age.V_def]
    refine integral_congr_ae ?_
    filter_upwards [k.cal.relFit.delta_twist (B.rel f) M] with y hy
    rw [hy,B.age_rel]
  have b := k.v_le hp h₂ hf
  rw [F.ax.charges_twist,B.deg_rel,Pi.add_apply,moment_v] at b
  linarith only [e,z,b]

lemma v_toll (h : Hop (B.rel f) M N) (hf : Short a f) :
    toll j true M N =ᵐ[ν]
      (fun z => e+ (Age.u (B.focal a z) * delta R.rel M N (B.focal a z))) := by
  symm
  apply ae_eq_of_ae_le_of_lintegral_le (k.v_ge hp h hf)
  · rw [k.v_mass h hf]; finiteness
  · exact (k.scan hp).toll_meas ..
  · rw [k.v_mass h hf,k.v_budget hp h hf]
    exact k.budget_all hp h (by simp)

private lemma v_move (h : Move M N) (hf : 0 ≤ f) :
    Near (B.rel f) M N →
    (∫ y, Age.u y * delta R.rel M N y ∂κ) = N.charges true - M.charges true := by
  have hi {X Y} (h : Move X Y) :
      Integrable (fun y => Age.u y * delta R.rel X Y y) κ := by
    obtain ⟨_,d⟩ := h.hop
    exact (k.cal.portion d.toStep).integrable_u
  refine h.pieces k.adm (fun X Y => Near (B.rel f) X Y →
    (∫ y, Age.u y * delta R.rel X Y y ∂κ) = Y.charges true - X.charges true) span_pos ?_ ?_ ?_
  · intro i q t X Y s n
    obtain rfl := s.near.eq n (B.inf_rel_zero s.nonneg (B.age_lane ..) hf)
    simp [delta]
  · intro a g X Y s hg _
    exact k.v_budget hp s (a := a) ⟨rel_pos s.toStep,hg⟩
  · intro X Y Z u v e g n
    have a := integral_add (hi u) (hi v)
    rw [e ⟨.of_le u.le, (LeOff.of_le v.le).trans n.2⟩,
      g ⟨.of_le v.le,n.2.trans (.of_le u.le)⟩] at a
    simp_rw [← mul_add,delta_trans] at a
    rw [a]; ring

lemma v_total (hm : M.Tame) (hn : N.Tame) (hf : 0 ≤ f) (h : Near (B.rel f) M N) :
    (∫ y, Age.u y * delta R.rel M N y ∂κ) = N.charges true - M.charges true := by
  have u : Move (M ⊓ N) M := ⟨hm.inf k.adm hn,hm,inf_le_left⟩
  have v : Move (M ⊓ N) N := ⟨u.left,hn,inf_le_right⟩
  have n : Near (B.rel f) (M ⊓ N) M := by
    simpa using (Near.refl M).inf h.symm (B.rel.nonneg hf)
  obtain ⟨_,d⟩ := u.hop
  obtain ⟨_,e⟩ := v.hop
  have a := integral_sub (k.cal.portion e.toStep).integrable_u
    (k.cal.portion d.toStep).integrable_u
  rw [k.v_move hp v hf (n.trans h), k.v_move hp u hf n] at a
  simpa [← mul_sub,delta] using a

lemma rel_change [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]
    (hm : M.Tame) (hn : N.Tame) (hf : 0 ≤ f) (h : Near (B.rel f) M N)
    (i) {x} (hx : F.Regular x) :
    N.axis i x = M.axis i x +
      ↑(∫ z, (if i then Age.u z else 1) * ((R.rel z).J x N - (R.rel z).J x M) ∂κ) := by
  refine readIntegral κ _ k.cal.relFit.reads inf_le_left inf_le_right i
    (F.rr.regular_good hx).1 ?_
  have n := near_spec (B.rel.nonneg hf) h x
  cases i
  · simpa using k.cal.relFit.bill n
  have u : Move (M ⊓ N) M := ⟨hm.inf k.adm hn,hm,inf_le_left⟩
  have v : Move (M ⊓ N) N := ⟨u.left,hn,inf_le_right⟩
  exact k.v_total hp (u.spec hx).1.right (v.spec hx).1.right hf n

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Transverse
