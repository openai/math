module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Balance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

/-!
# From height condition to balance

Binary-tree local envelope. Cutting its leaves at a local valuation
threshold yields a two-way split with no additional overhead.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat

open _root_.Filter Filter Topology
open H

variable {K P Q : Type} [Field K] [NumberField K] [Places K]
variable {F : TF P K}

lemma TF.HasSplit.mono {v : FPlace K} {t : Ten P K} {d d' a : ℝ}
    (h : F.HasSplit v t d a) (e : d ≤ d') : F.HasSplit v t d' a := by
  obtain ⟨b,x,ht,hb,hx⟩ := h
  exact ⟨b,x,ht,hb.trans (WithBot.coe_le_coe.mpr e),hx⟩

lemma TF.HeightCondition.pull (h : F.HeightCondition) (f : Q → P) :
    (F.pull f).HeightCondition := by
  intro t ht hi s a ha δ hδ hw
  apply h (t.push f) ht hi s a ha δ hδ
  intro N
  obtain ⟨n,hn,he⟩ := hw N
  exact ⟨n,hn,fun v hv => by rw [← Ten.push_pow]; exact he v hv⟩

namespace Envelope
namespace Height

/-- Charge global cost plus the largest log-valuation. -/
def base (h : F.Triv) (l : LogVal K) : Base P l where
  leaf t d := ∃ a : ℝ, F t ≤ ↑(d-a) ∧ ∀ i, l (t.val i) ≤ (a : WithBot ℝ)
  scalar x d := by
    constructor
    · rintro ⟨a,ha,hx⟩
      by_cases hx0 : x = 0
      · simp [hx0]
      rw [F.scalar,h,LogVal.trivial_of_ne hx0,← WithBot.coe_zero,WithBot.coe_le_coe] at ha
      exact (hx ()).trans (WithBot.coe_le_coe.mpr (sub_nonneg.mp ha))
    · intro hx
      exact ⟨d,by rw [F.scalar,h]; simpa using LogVal.trivial_le x,fun _ => hx⟩
  restrict := by
    rintro t u d ⟨a,ha,hx⟩ ⟨k,hk,he⟩
    exact ⟨a,(h.monotone (show t ≤ u from ⟨k,he⟩)).trans ha,by rw [← he]; exact hk.act_le hx⟩
  mul := by
    rintro t u d e ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a+b,?_,fun i => ?_⟩
    · rw [F.mul,show d+e-(a+b) = d-a+(e-b) by ring]; exact add_le_add ha hb
    · change l (_ * _) ≤ _
      rw [l.map_mul]; exact add_le_add (hx _) (hy _)

variable (h : F.Triv) {c r : ℝ} (hc : Allowance F c)
include hc

lemma split (v : FPlace K) (hr : 0 < r) {b : Box P} {x : b.I → K} {d : ℝ}
    (w : (base h (placeVal v r hr)).Tree c b x d) (a : ℝ) :
    F.HasSplit v (b.tensor x) (d-r*a) a := by
  induction w with
  | @leaf x d hw =>
    obtain ⟨q,hq,hx⟩ := hw
    rcases le_total (r*a) q with e|e
    · exact ⟨x,0,(add_zero x).symm,hq.trans (WithBot.coe_le_coe.mpr (by linarith)),
        fun i => by simp [(Real.exp_pos _).le]⟩
    · refine ⟨0,x,(zero_add x).symm,?_,fun i => ?_⟩
      · have hz : ¬ (b.tensor (0 : b.I → K)).NZ := not_not.mpr rfl
        exact ((F.eq_bot_iff _).mpr hz).trans_le bot_le
      · exact (absScaled_le _ _ hr _ _).mp
          ((hx i).trans (WithBot.coe_le_coe.mpr e))
  | mono _ e ih => exact ih.mono (by linarith)
  | @add x y d _ _ ix iy =>
    obtain ⟨p,m,hx,hp,hm⟩ := ix
    obtain ⟨q,n,hy,hq,hn⟩ := iy
    rw [add_sub_right_comm]
    exact ⟨p+q,m+n,(congrArg₂ (·+·) hx hy).trans (add_add_add_comm ..),hc.add hp hq,
      fun i => (v.isNonarchimedean_abs ..).trans (max_le (hm i) (hn i))⟩

include h

lemma split_minorant (v : FPlace K) (d : Demand P K) :
    ∃ G, Local F v d.pos G ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      F.HasSplit v (d.t^n) (n*(F.real d.t-ε))
        (-(n*((loss F G d.t-2*ε)/d.r))) := by
  let R := (base h (placeVal v d.r d.pos)).rate c hc.nonneg
  obtain ⟨G,hG,hb,hw⟩ := R.minorant d.t
  refine ⟨G,⟨hG,fun t ht => ?_⟩,fun ε hε => ?_⟩
  · apply real_le_iff.mpr
    apply (hb t).trans
    exact Rate.le_wb fun _ e => R.price_le
      (.leaf ⟨0,by simpa using e.le,fun i =>
        (placeVal_nonpos _ d.pos _).mpr (ht i)⟩)
  · have he : G d.t < ↑(G.real d.t+ε) := by
      rw [← G.coe_real d.test.nz,WithBot.coe_lt_coe]; linarith
    filter_upwards [hw _ he] with n hn
    refine (split h hc v d.pos hn _).mono (le_of_eq ?_)
    unfold loss
    field_simp [d.pos.ne']
    ring

lemma balance_of_allowance (hh : F.HeightCondition) : HasBalance False F := by
  refine ⟨h,fun d => ?_⟩
  choose p hp hw using fun v => split_minorant h hc v d
  refine ⟨p,fun v _ => hp v,False.elim,?_⟩
  rw [← div_le_iff₀' d.pos,Finset.sum_div]
  let a (ε : ℝ) (v) := (loss F (p v) d.t - 2*ε) / d.r
  have ht : Tendsto (fun ε => ∑ v ∈ d.s, wf v * a ε v) (𝓝[>] 0)
      (𝓝 (∑ v ∈ d.s, wf v * a 0 v)) :=
    (show Continuous (fun ε => ∑ v ∈ d.s, wf v * a ε v) from by
      unfold a; fun_prop).continuousWithinAt
  suffices ∑ v ∈ d.s, wf v * a 0 v ≤ d.t.logHeight by simpa [a,mul_div_assoc]
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  let s := d.s.filter fun v => 0 < a ε v
  have e : ∑ v ∈ s, wf v * a ε v ≤ d.t.logHeight := by
    apply hh _ d.test.nz d.test.basic s _ (fun _ hv => (Finset.mem_filter.mp hv).2) ε he
    intro N
    obtain ⟨n,hn,hall⟩ := ((eventually_ge_atTop N).and
      (eventually_all.mpr fun v : s => hw v ε he)).exists
    exact ⟨n,hn,fun v hv => hall ⟨v,hv⟩⟩
  unfold s at e
  rw [Finset.sum_filter] at e
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) e
  split
  · exact le_rfl
  · rename_i hv
    exact mul_nonpos_of_nonneg_of_nonpos (wf_pos _).le (not_lt.mp hv)

end Height

theorem balance_of_height (h : F.Triv) (hh : F.HeightCondition) :
    HasBalance False F := by
  apply of_finite_limit F
  · intro Q _ f g
    obtain ⟨_,hc⟩ := exists_allowance (F.pull f)
    exact (Height.balance_of_allowance (F := F.pull f) h hc (hh.pull f)).pull g
  · exact fun u _ hg ht => HasBalance.limit u ht hg

end Envelope
end BSD.Flat

namespace BSD.Flat.Envelope

open _root_.Filter Filter H
open scoped NumberField

variable {P K : Type} [Field K] [NumberField K] [Places K]
variable {t : Ten P K}

/-- Clear denominators. -/
lemma clear_test (ht : t.NZ) :
    ∃ x : K, x ≠ 0 ∧ Test (Ten.scalar x * t) := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) t.val
  let x : K := algebraMap (𝓞 K) K d
  have hx : x ≠ 0 := (IsLocalization.map_units K d).ne_zero
  refine ⟨x,hx,((Ten.scalar_nz _).mpr hx).mul ht,fun v i => ?_⟩
  obtain ⟨z,hz⟩ := h i.2
  rw [Algebra.smul_def] at hz
  change v.abs (algebraMap (𝓞 K) K d * t.val i.2) ≤ _
  rw [← hz]
  exact (v.norm_le_one_iff z).mpr (v.toPrime.valuation_le_one z)

lemma scalar_height (s : Finset (FPlace K)) (x : K) :
    ∃ u : Finset (FPlace K), s ⊆ u ∧
      ∑ v ∈ u, wf v * Real.log (v.abs x) =
        -(Ten.scalar x : Ten P K).logHeight := by
  classical
  cases nonempty_fintype (IPlace K)
  let c (w : Place K) := w.localDegree * Real.log (w.abs x)
  have hc : Function.HasFiniteSupport c :=
    (Place.hasFiniteSupport_log_norm x).subset (Function.support_mul_subset_right _ _)
  have hs := (Place.hasFiniteSupport_iff _).mp hc
  let u := s ∪ hs.toFinset
  have pf : ∑ᶠ w, c w = 0 := Place.product_formula_log x
  rw [Place.finsum_split _ hc, finsum_eq_sum_of_support_subset _ (s := u)
    (fun _ h => Finset.mem_union_right _ (hs.mem_toFinset.mpr h)),
    finsum_eq_sum_of_fintype] at pf
  refine ⟨u,Finset.subset_union_left,?_⟩
  change _ = -logHeight (fun _ : Unit => x)
  unfold logHeight
  simp only [archNorm_single,arch_eq,wf,wi,div_mul_eq_mul_div,← Finset.sum_div]
  rw [← neg_div]
  exact congrArg (· / _) (eq_neg_of_add_eq_zero_left pf)

variable {F G : TF P K} {v : FPlace K} {r : ℝ} {hr : 0 < r}

omit [NumberField K] [Places K] in
lemma loss_mul (F G : TF P K) {u : Ten P K} (ht : t.NZ) (hu : u.NZ) :
    loss F G (t*u) = loss F G t + loss F G u := by
  simp only [loss,TF.real_mul _ ht hu]; ring

lemma Local.scalar_loss (h : Local F v hr G) (hF : F.Triv) {x : K} (hx : x ≠ 0) :
    loss F G (Ten.scalar x) = -(r * Real.log (v.abs x)) := by
  have nz : (Ten.scalar x : Ten P K).NZ := (Ten.scalar_nz _).mpr hx
  have e : F.real (Ten.scalar x) = 0 := by
    apply WithBot.coe_eq_coe.mp
    rw [F.coe_real nz,F.scalar,hF,LogVal.trivial_of_ne hx]; rfl
  have e' : G.real (Ten.scalar x) = r * Real.log (v.abs x) := by
    apply WithBot.coe_eq_coe.mp
    rw [G.coe_real nz,G.scalar,h.logVal]
    exact absScaled_of_ne _ _ _ hx
  rw [loss,e,e',zero_sub]

lemma HasBalance.answer_outside {b : Prop} (h : HasBalance b F)
    (hr : 0 < r) (ht : t.NZ) (s : Finset (FPlace K)) (hs : t.GoodOutside s) :
    ∃ p : FPlace K → TF P K, (∀ v, Local F v hr (p v) ∧ (b → (p v).dist = F.dist)) ∧
      ∑ v ∈ s, wf v * loss F (p v) t ≤ r*t.logHeight := by
  obtain ⟨x,hx,test⟩ := clear_test ht
  let z : Ten P K := Ten.scalar x
  have hz : z.NZ := (Ten.scalar_nz _).mpr hx
  obtain ⟨u,hu,e⟩ := scalar_height (P := P) s x
  let d : Demand P K := ⟨z*t,test,u,r,hr⟩
  obtain ⟨p,hp,hl⟩ := h.all_local d
  change ∀ v, Local F v hr (p v) ∧ _ at hl
  refine ⟨p,hl,le_trans (Finset.sum_le_sum_of_subset_of_nonneg hu (fun v _ hv =>
    mul_nonneg (wf_pos _).le (sub_nonneg.mpr ((hl v).1.le _ (hs v hv))))) ?_⟩
  have scalar : ∑ v ∈ u, wf v * loss F (p v) z = r*z.logHeight := by
    calc
      _ = -r * ∑ v ∈ u, wf v * Real.log (v.abs x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by
          rw [(hl v).1.scalar_loss h.triv hx]; ring
      _ = _ := by rw [e,neg_mul_neg]
  have main := hp.budget
  change ∑ v ∈ u, wf v * loss F (p v) (z*t) ≤ r*(z*t).logHeight at main
  simpa only [loss_mul _ _ hz ht,Ten.logHeight_mul hz ht,
    mul_add,Finset.sum_add_distrib,scalar,add_le_add_iff_left] using main

end BSD.Flat.Envelope

end OAI.NumberTheory.BirchSwinnertonDyer
