module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Preserve

/-!
# Balance

Finite-place product formula for a trivial-valuation tensor functional.
Formulated as demand-response; the demand includes one tensor, scale,
and a finite set of finite places. At this stage we only test globally
integral tensors. Responses specify one local TF per selected place,
dominated on tensors basic at that place. Balance comes in the
ordinary form and the exact-metric variant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope

open _root_.Filter Filter Topology
open H

variable {K P Q : Type} [Field K]

section Absolute

variable (a : AbsoluteValue K ℝ) (ha : IsNonarchimedean a)

open Classical in
def absLog (ha : IsNonarchimedean a) : LogVal K where
  toFun x := if x = 0 then ⊥ else ↑(Real.log (a x))
  map_zero := by simp
  map_one := by simp
  map_mul x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp [hx,hy,Real.log_mul (a.pos hx).ne' (a.pos hy).ne']
  map_add_le_max x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [_root_.ite_eq_right hx,_root_.ite_eq_right hy]
    split
    · exact bot_le
    · rename_i h
      exact le_max_iff.mpr ((le_max_iff.mp (ha x y)).imp
        (fun e => WithBot.coe_le_coe.mpr (Real.log_le_log (a.pos h) e))
        (fun e => WithBot.coe_le_coe.mpr (Real.log_le_log (a.pos h) e)))

def absScaled (ha : IsNonarchimedean a) (r : ℝ) (hr : 0 < r) :=
  (absLog a ha).scale r hr

variable {r : ℝ} (hr : 0 < r)

lemma absScaled_of_ne {x : K} (hx : x ≠ 0) :
    absScaled a ha r hr x = ↑(r * Real.log (a x)) := by
  simp [absScaled,absLog,hx]

lemma absScaled_le (x : K) (b : ℝ) :
    absScaled a ha r hr x ≤ ↑(r*b) ↔ a x ≤ Real.exp b := by
  by_cases hx : x = 0
  · simp [hx,(Real.exp_pos _).le]
  · rw [absScaled_of_ne _ _ _ hx,WithBot.coe_le_coe,mul_le_mul_iff_right₀ hr,
      Real.log_le_iff_le_exp (a.pos hx)]

lemma scale_absScaled {s : ℝ} (hs : 0 < s) :
    (absScaled a ha r hr).scale s hs = absScaled a ha (s*r) (mul_pos hs hr) := by
  ext; simp [absScaled,wbScale_mul]

end Absolute

variable [NumberField K] [Places K]

abbrev placeVal (v : FPlace K) (r : ℝ) (hr : 0 < r) : LogVal K :=
  absScaled v.abs v.isNonarchimedean_abs r hr

lemma placeVal_nonpos (v : FPlace K) {r : ℝ} (hr : 0 < r) (x : K) :
    placeVal v r hr x ≤ 0 ↔ v.abs x ≤ 1 := by
  simpa [placeVal] using absScaled_le v.abs v.isNonarchimedean_abs hr x 0

/-- A global integral tensor as a test. -/
structure Test (t : Ten P K) : Prop where
  nz : t.NZ
  basic (v : FPlace K) : t.BasicAt v

namespace Test
variable {t u : Ten P K} {I : Type} [Finite I]

lemma mul (ht : Test t) (hu : Test u) : Test (t*u) :=
  ⟨ht.nz.mul hu.nz,fun v => (ht.basic v).mul (hu.basic v)⟩

lemma pi {t : I → Ten P K} (ht : ∀ i, Test (t i)) : Test (Ten.pi t) :=
  ⟨(Ten.pi_nz _).mpr (fun i => (ht i).nz),fun v => .pi (fun i => (ht i).basic v)⟩

lemma pow (ht : Test t) (n : ℕ) : Test (t^n) := pi (fun _ : Fin n => ht)

lemma push (ht : Test t) (f : P → Q) : Test (t.push f) :=
  ⟨ht.nz,ht.basic⟩

lemma one : Test (1 : Ten P K) :=
  ⟨by simp,fun v _ => by change v.abs 1 ≤ 1; simp⟩

lemma wire [Nonempty I] (x y : P) : Test (Ten.wire K x y I) := by
  classical
  refine ⟨Ten.wire_nz _ _ _,fun v i => ?_⟩
  rw [Ten.wire_val]; split <;> simp

end Test

def loss (F G : TF P K) (t : Ten P K) : ℝ :=
  F.real t - G.real t

omit [NumberField K] [Places K] in
@[fun_prop]
lemma continuous_loss (t : Ten P K) :
    Continuous fun z : TF P K × TF P K => loss z.1 z.2 t := by
  unfold loss; fun_prop

structure Local (F : TF P K) (v : FPlace K) {r : ℝ} (hr : 0 < r)
    (G : TF P K) : Prop where
  logVal : G.logVal = placeVal v r hr
  le (t : Ten P K) : t.BasicAt v → G.real t ≤ F.real t

variable {F G : TF P K} {t : Ten P K} {r s : ℝ} {hr : 0 < r}
variable {v : FPlace K}

omit [NumberField K] [Places K] in
lemma real_le_iff : G.real t ≤ F.real t ↔ G t ≤ F t := by
  by_cases ht : t.NZ
  · rw [← WithBot.coe_le_coe,F.coe_real ht,G.coe_real ht]
  · simp [G.real_eq_zero ht,F.real_eq_zero ht,(G.eq_bot_iff _).mpr ht]

namespace Local

variable (h : Local F v hr G)
include h

lemma apply_le (ht : t.BasicAt v) : G t ≤ F t := real_le_iff.mp (h.le t ht)

lemma loss_nonneg (ht : Test t) : 0 ≤ loss F G t :=
  sub_nonneg.mpr (h.le _ (ht.basic v))

lemma dist (x y : P) : G.dist x y ≤ F.dist x y :=
  div_le_div_of_nonneg_right (h.le _ ((Test.wire ..).basic v))
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

lemma pull (f : Q → P) : Local (F.pull f) v hr (G.pull f) :=
  ⟨h.logVal,fun t ht => h.le (t.push f) ht⟩

lemma scale (hs : 0 < s) {q : ℝ} (hq : 0 < q) (e : s*r = q) :
    Local (F.scale s hs) v hq (G.scale s hs) := by
  subst q
  refine ⟨by rw [TF.scale_logVal,h.logVal]; exact scale_absScaled ..,fun t ht => ?_⟩
  simpa using mul_le_mul_of_nonneg_left (h.le t ht) hs.le

end Local

structure Demand (P K : Type) [Field K] [NumberField K] [Places K] where
  t : Ten P K
  test : Test t
  s : Finset (FPlace K)
  r : ℝ
  pos : 0 < r

structure Response (strong : Prop) (F : TF P K) (d : Demand P K)
    (p : FPlace K → TF P K) : Prop where
  loc (v : FPlace K) : v ∈ d.s → Local F v d.pos (p v)
  precise : strong → ∀ v ∈ d.s, (p v).dist = F.dist
  budget : ∑ v ∈ d.s, wf v * loss F (p v) d.t ≤ d.r*d.t.logHeight

structure HasBalance (strong : Prop) (F : TF P K) : Prop where
  triv : F.Triv
  answer (d : Demand P K) : ∃ p, Response strong F d p

variable {b : Prop}

namespace HasBalance

variable (h : HasBalance b F)
include h

lemma pull (f : Q → P) : HasBalance b (F.pull f) := by
  refine ⟨h.triv,fun d => ?_⟩
  obtain ⟨p,hp⟩ := h.answer ⟨d.t.push f,d.test.push f,d.s,d.r,d.pos⟩
  refine ⟨fun v => (p v).pull f,fun v hv => (hp.loc v hv).pull f,fun hb v hv => ?_,hp.budget⟩
  ext; simp [hp.precise hb v hv]

lemma scale (s : ℝ) (hs : 0 < s) : HasBalance b (F.scale s hs) := by
  refine ⟨h.triv.scale ..,fun d => ?_⟩
  let d' : Demand P K := { d with r := d.r/s, pos := div_pos d.pos hs }
  have e : s*d'.r = d.r := mul_div_cancel₀ _ hs.ne'
  obtain ⟨p,hp⟩ := h.answer d'
  refine ⟨fun v => (p v).scale s hs,fun v hv => (hp.loc v hv).scale hs d.pos e,
    fun hb v hv => ?_,?_⟩
  · ext; simp [hp.precise hb v hv]
  · have g := mul_le_mul_of_nonneg_left hp.budget hs.le
    rw [← mul_assoc,e,Finset.mul_sum] at g
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) g
    simp [loss,d',← mul_sub,mul_left_comm (wf v) s]

lemma one_local (v : FPlace K) (hr : 0 < r) :
    ∃ G, Local F v hr G ∧ (b → G.dist = F.dist) := by
  let d : Demand P K := ⟨1,.one,{v},r,hr⟩
  have hv : v ∈ d.s := by simp [d]
  obtain ⟨p,hp⟩ := h.answer d
  exact ⟨p v,hp.loc v hv,fun hb => hp.precise hb v hv⟩

lemma all_local (d : Demand P K) :
    ∃ p, Response b F d p ∧ ∀ v, Local F v d.pos (p v) ∧ (b → (p v).dist = F.dist) := by
  classical
  obtain ⟨p,hp⟩ := h.answer d
  choose q hq using fun v => h.one_local v d.pos
  let p' (v) := if v ∈ d.s then p v else q v
  have h' (v) : Local F v d.pos (p' v) ∧ (b → (p' v).dist = F.dist) := by
    unfold p'; split
    · rename_i hv; exact ⟨hp.loc v hv,fun hb => hp.precise hb v hv⟩
    · exact hq v
  refine ⟨p', ⟨fun v _ => (h' v).1,fun hb v _ => (h' v).2 hb,?_⟩,h'⟩
  exact le_trans (Finset.sum_le_sum fun v hv => by simp [p',hv]) hp.budget

end HasBalance

section Limit

variable {ι : Type*} (u : Ultrafilter ι) {g : ι → TF P K}

lemma local_limit {v : FPlace K} (hr : 0 < r) (p : ι → TF P K)
    (hg : Tendsto g ↑u (𝓝 F))
    (hv : ∀ᶠ i in (u : Filter ι), (p i).logVal = placeVal v r hr)
    (hb : ∃ c : ℝ, ∀ t : Ten P K, t.BasicAt v →
      ∀ᶠ i in (u : Filter ι), (p i).real t ≤ (g i).real t + c) :
    ∃ G, Tendsto p ↑u (𝓝 G) ∧ Local F v hr G := by
  obtain ⟨c,hc⟩ := hb
  have hd (x y) : ∃ z, ∀ᶠ i in (u : Filter ι), (p i).dist x y ≤ z := by
    let t := Ten.wire K x y Bool
    obtain ⟨z,hz⟩ := exists_gt (F.real t)
    refine ⟨(z+c) / Real.log 2,?_⟩
    filter_upwards [hc t ((Test.wire ..).basic _),
      (((TF.continuous_real _).tendsto F).comp hg).eventually (ge_mem_nhds hz)] with i hi hj
    exact div_le_div_of_nonneg_right (hi.trans (add_le_add hj le_rfl))
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  obtain ⟨G,hG⟩ := TF.ultralimit u p
    (fun x => ⟨placeVal v r hr x,hv.mono fun i hi => by rw [hi]⟩) hd
  refine ⟨G,hG,tendsto_nhds_unique ((TF.continuous_logVal.tendsto _).comp hG)
    (tendsto_const_nhds.congr' (hv.mono fun _ => Eq.symm)),fun t ht => ?_⟩
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt (c / (G.real t - F.real t))
  have h := le_of_tendsto_of_tendsto
    (((TF.continuous_real _).tendsto _).comp hG)
    ((((TF.continuous_real _).tendsto _).comp hg).add_const c)
    (hc (t^n) (ht.pow n))
  rw [G.real_pow,F.real_pow] at h
  linarith [(div_lt_iff₀ (sub_pos.mpr he)).mp hn]

/-- Limiting principle for responses with several modes of approximation. -/
lemma answer_limit (d : Demand P K) (p : ι → FPlace K → TF P K)
    (hg : Tendsto g ↑u (𝓝 F))
    (hv : ∀ v ∈ d.s, ∀ᶠ i in (u : Filter ι), (p i v).logVal = placeVal v d.r d.pos)
    (hb : ∀ v ∈ d.s, ∃ c : ℝ, ∀ t : Ten P K, t.BasicAt v →
      ∀ᶠ i in (u : Filter ι), (p i v).real t ≤ (g i).real t + c)
    (bud : ∀ ε > 0, ∀ᶠ i in (u : Filter ι),
      ∑ v ∈ d.s, wf v * loss (g i) (p i v) d.t ≤ d.r*d.t.logHeight+ε)
    (hd : b → ∀ v ∈ d.s, ∀ x y, ∀ ε > 0, ∀ᶠ i in (u : Filter ι),
      (g i).dist x y ^ 2 ≤ (p i v).dist x y ^ 2 + ε) :
    ∃ q, Response b F d q := by
  have this (v) : ∃ G, v ∈ d.s →
      Tendsto (fun i => p i v) ↑u (𝓝 G) ∧ Local F v d.pos G := by
    by_cases h : v ∈ d.s
    · obtain ⟨G,hG⟩ := local_limit u d.pos _ hg (hv v h) (hb v h)
      exact ⟨G,fun _ => hG⟩
    · exact ⟨F,fun hv => False.elim (h hv)⟩
  choose q hq using this
  refine ⟨q,fun v h => (hq v h).2,fun h v hv => ?_,?_⟩
  · ext x y
    obtain ⟨ht,hl⟩ := hq v hv
    apply le_antisymm (hl.dist x y)
    apply le_of_sq_le_sq _ ((q v).dist_nonneg ..)
    apply le_of_forall_pos_le_add
    intro ε hε
    exact le_of_tendsto_of_tendsto
      ((((TF.continuous_dist x y).tendsto _).comp hg).pow 2)
      (((((TF.continuous_dist x y).tendsto _).comp ht).pow 2).add_const ε)
      (hd h v hv x y ε hε)
  · apply le_of_forall_pos_le_add
    intro ε hε
    refine le_of_tendsto ?_ (bud ε hε)
    exact tendsto_finsetSum _ fun v hv => Tendsto.const_mul _
      (((continuous_loss _).tendsto _).comp (hg.prodMk_nhds (hq v hv).1))

lemma HasBalance.limit (hg : Tendsto g ↑u (𝓝 F)) (h : ∀ i, HasBalance b (g i)) :
    HasBalance b F := by
  refine ⟨TF.isClosed_triv.mem_of_tendsto hg
    (Eventually.of_forall fun i => (h i).triv),fun d => ?_⟩
  choose p hp using fun i => (h i).answer d
  apply answer_limit u d p hg
  · exact fun v hv => Eventually.of_forall fun i => ((hp i).loc v hv).logVal
  · exact fun v hv => ⟨0,fun t ht => Eventually.of_forall fun i =>
      by simpa using ((hp i).loc v hv).le t ht⟩
  · exact fun _ he => Eventually.of_forall fun i =>
      le_add_of_le_of_nonneg (hp i).budget he.le
  · exact fun hb v hv _ _ _ he => Eventually.of_forall fun i => by
      rw [(hp i).precise hb v hv]; exact le_add_of_nonneg_right he.le

end Limit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
