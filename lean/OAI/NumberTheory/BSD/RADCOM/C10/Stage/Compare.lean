module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Cost
import Mathlib.Analysis.Convex.Cone.Extension
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost

/-!
# Stage pressure comparison via optimizer profiles

Obtain simultaneous linear lower bounds on all pressures with
equality at a specified test, just as in the low pressure law.
The sample optimizer profiles need not be measurable; use a
positive mean extending integration on continuous functions.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open MeasureTheory

private def bounded (Ω : Samples) : Submodule ℝ (Ω → ℝ) where
  carrier := {f | ∃ c, ∀ ω, |f ω| ≤ c}
  zero_mem' := ⟨0, fun _ => le_of_eq (abs_zero)⟩
  add_mem' := by
    rintro f g ⟨a,h⟩ ⟨b,k⟩
    exact ⟨a+b, fun ω => (abs_add_le _ _).trans (add_le_add (h ω) (k ω))⟩
  smul_mem' := by
    rintro r f ⟨a,h⟩
    refine ⟨|r| * a, fun ω => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h ω) (abs_nonneg _)

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem cb {f : Ω → ℝ} (hf : Continuous f) : f ∈ bounded Ω := by
  obtain ⟨c, hc⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨c, fun ω => hc ⟨ω,rfl⟩⟩

namespace Stage

variable (S : Stage s Ω a) {Z : HMat D}

private theorem mean_exists :
    ∃ m : (Ω → ℝ) →ₗ[ℝ] ℝ, (∀ {f}, Continuous f → m f = S.avg f) ∧
      ∀ {f g}, f ∈ bounded Ω → g ∈ bounded Ω → f ≤ g → m f ≤ m g := by
  let p : Submodule ℝ (bounded Ω) := {
    carrier := {f | Continuous f.1}
    zero_mem' := continuous_const
    add_mem' := fun h k => h.add k
    smul_mem' := fun r _ h => continuous_const.smul h
  }
  let L : (bounded Ω) →ₗ.[ℝ] ℝ := ⟨p, {
    toFun f := S.avg f.1.1
    map_add' f g := by
      change S.avg (fun ω => f.1.1 ω + g.1.1 ω) = S.avg f.1.1 + S.avg g.1.1
      rw [avg, integral_add (Samples.integrable f.2) (Samples.integrable g.2), add_div]
      rfl
    map_smul' r f := by
      change S.avg (fun ω => r * f.1.1 ω) = r * S.avg f.1.1
      rw [avg, avg, integral_const_mul, mul_div_assoc]
  }⟩
  have : PosSMulMono ℝ (bounded Ω) :=
    ⟨fun _ h _ _ e ω => mul_le_mul_of_nonneg_left (e ω) h⟩
  obtain ⟨l, hl, hlp⟩ := riesz_extension (PointedCone.positive ℝ _) L
    (fun _ hx => div_nonneg (integral_nonneg hx) S.r_pos.le)
    (by
      intro y
      obtain ⟨c, hc⟩ := y.2
      refine ⟨⟨⟨fun _ => c, cb continuous_const⟩, continuous_const⟩, fun ω => ?_⟩
      exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (hc ω)))
  obtain ⟨m, hm⟩ := l.exists_extend
  have he (x : bounded Ω) : m x = l x := LinearMap.congr_fun hm x
  refine ⟨m, fun {f} hf => ?_, fun {f g} hf hg h => ?_⟩
  · exact (he ⟨f, cb hf⟩).trans (hl ⟨⟨f, cb hf⟩, hf⟩)
  · rw [← sub_nonneg, ← map_sub]
    exact le_trans (hlp _ (show (0 : Ω → ℝ) ≤ _ from sub_nonneg.mpr h))
      (he ⟨g - f, (bounded Ω).sub_mem hg hf⟩).ge

private noncomputable def pay (g : S.Tpl → Ω → ℝ) (p : Pens ι S.Tpl) (t : ℝ) : Ω → ℝ :=
  t • g ⊥ - ∑ i, p.w i • g (p.tgt i)

private theorem pb {g : S.Tpl → Ω → ℝ} (hg : ∀ U, g U ∈ bounded Ω)
    (p : Pens ι S.Tpl) (t : ℝ) : pay S g p t ∈ bounded Ω :=
  (bounded Ω).sub_mem ((bounded Ω).smul_mem _ (hg _))
    ((bounded Ω).sum_mem fun _ _ => (bounded Ω).smul_mem _ (hg _))

variable [s.StarLaw] [s.PPRank] [s.PPLL]
variable {p : Pens ι S.Tpl}

public theorem opt_W (h : Z ∈ S.dom) (x : QCol D) (hp : p.Nonneg) (t : ℝ) :
    ∃ (g : GapProfile (S.ρ Z)) (d : ℝ), d ≤ 0 ∧
      S.W Z x p t = d + g.payoff p t ∧
      ∀ {κ : Type} [Fintype κ] {q : Pens κ S.Tpl}, q.Nonneg →
        ∀ r : ℝ, d + g.payoff q r ≤ S.W Z x q r := by
  obtain ⟨m, mc, mm⟩ := mean_exists S
  choose f d hd he hlo using fun ω => Kit.opt_W (S.cov_legal h ω) (S.B * x) hp t
  let g (U : S.Tpl) (ω : Ω) := (f ω).g U
  have gb (U : S.Tpl) : g U ∈ bounded Ω := by
    refine ⟨S.Y.rk, fun ω => ?_⟩
    have hx := S.cov_legal h ω
    have a := (f ω).sub_le U ⊤
    rw [GapProfile.top, sub_zero, sup_top_eq, Term.rk_top hx] at a
    exact (abs_of_nonneg ((f ω).nonneg U)).le.trans
      (a.trans (sub_le_self _ (U.rk_nonneg hx)))
  let G : GapProfile (S.ρ Z) := {
    g U := m (g U)
    top := by rw [show g ⊤ = 0 from funext (fun ω => (f ω).top), map_zero]
    sub_le U V := by
      rw [ρ, ρ, ← mc (S.continuous_rk h _), ← mc (S.continuous_rk h _),
        ← map_sub, ← map_sub]
      exact mm ((bounded Ω).sub_mem (gb _) (gb _))
        (cb ((S.continuous_rk h _).sub (S.continuous_rk h _))) fun ω =>
          (f ω).sub_le U V
  }
  have pa {κ : Type} [Fintype κ] (q : Pens κ S.Tpl) (r : ℝ) (ω : Ω) :
      pay S g q r ω = (f ω).payoff q r := by
    rw [pay, Pi.sub_apply, Finset.sum_apply]
    rfl
  have pm {κ : Type} [Fintype κ] (q : Pens κ S.Tpl) (r : ℝ) :
      m (pay S g q r) = G.payoff q r := by
    simp [pay, GapProfile.payoff, G]
  have de : d = (fun ω => s.W (S.cov Z ω) (S.B * x) p t) - pay S g p t := by
    funext ω
    rw [Pi.sub_apply, pa, he, add_sub_cancel_right]
  have db : d ∈ bounded Ω := de.symm ▸ (bounded Ω).sub_mem
      (cb (S.continuous_W h x hp t)) (pb S gb p t)
  refine ⟨G, m d, (mm db (bounded Ω).zero_mem hd).trans_eq (map_zero m), ?_, ?_⟩
  · rw [de, map_sub, pm, sub_add_cancel, mc (S.continuous_W h x hp t)]
    rfl
  · intro κ _ q hq r
    rw [← pm, ← map_add, W, ← mc (S.continuous_W h x hq r)]
    refine mm ((bounded Ω).add_mem db (pb S gb q r))
      (cb (S.continuous_W h x hq r)) fun ω => ?_
    rw [Pi.add_apply, pa]
    exact hlo ω hq r

public theorem W_compare (h : Z ∈ S.dom) (x : QCol D) {q : Pens κ S.Tpl}
    (hp : p.Nonneg) (hq : q.Nonneg) {t r c : ℝ}
    (hc : ∀ g : GapProfile (S.ρ Z), g.payoff p t ≤ g.payoff q r + c) :
    S.W Z x p t ≤ S.W Z x q r + c := by
  obtain ⟨g, d, _, e, lo⟩ := S.opt_W h x hp t
  rw [e]
  exact (add_le_add (le_refl d) (hc g)).trans
    (by rw [← add_assoc]; exact add_le_add (lo hq r) le_rfl)

end Stage
end OAI.NumberTheory.BSD.RADCOM.C10
