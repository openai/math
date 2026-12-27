module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Incidence

/-!
# Infinitesimal modification: existence, additivity and estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2

namespace Wild

open _root_.CategoryTheory CategoryTheory MonoidalCategory H Realm Tape Rx
open Filter Topology

universe u
variable {A : Arith.{u}}
variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]
variable {F : Level} {w : ℝ} {p q d : Profile}
variable [T.Detection]

open _root_.MeasureTheory MeasureTheory
open scoped Pointwise

namespace Test

variable {t u : Test F}

def total (t : Test F) := ∫ x, t.f x ∂(gammaTotal F)

lemma lim_total {t : Test F} {u : ℕ → Test F}
    (ht : Tendsto (fun n => (u n).cls) atTop (𝓝 t.cls)) :
    Tendsto (fun n => (u n).total) atTop (𝓝 t.total) := by
  simp_rw [total, ← integral_cls]
  exact L1.integralCLM.continuous.continuousAt.tendsto.comp ht

lemma over (ov : Over u.p t.f) :
    ∀ᶠ d in 𝓝[>] 0, ∀ᶠ e in 𝓝[>] 0, Into F (pip F d) t.p (pip F e) u.p := by
  have h := Over.thin (x := 1) (by rwa [view_one]) u.reg t.reg
  filter_upwards [h,eventually_pos] with d h hd
  exact h _ (pip_thin hd)

structure Shot (t : Test F) where
  size : ℕ → ℝ
  lim : Tendsto size atTop (𝓝[>] 0)
  width : ℕ → ℝ
  view (n) : View F (width n) (pip F (size n)) t.p

lemma Shot.exists (t : Test F) : Nonempty (Shot t) := by
  obtain ⟨d,h,k⟩ := exists_seq_forall_of_frequently (eventually_pos.and t.sep).frequently
  exact ⟨d,h,_,fun n => ⟨(pip_cap (k n).1).reg,t.reg,(k n).2,
    lt_add_one _,pip_pos (k n).1⟩⟩

def pipShot (t : Test F) : Shot t := Classical.choice (Shot.exists t)

def read (t : Test F) (n : ℕ) : Reader A := (t.pipShot.view n).reader T

lemma read_price (t : Test F) :
    Tendsto (fun n => (t.read T n).price) atTop (𝓝 t.total) := by
  simp_rw [read, View.price]
  exact t.price.comp t.pipShot.lim

lemma read_deep (ov : Over u.p t.f) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop, (u.read T j).Deep ⊤ (t.read T i).p (t.read T i).q := by
  filter_upwards [t.pipShot.lim.eventually (over ov)] with i hi
  filter_upwards [u.pipShot.lim.eventually hi] with j hj
  exact (u.pipShot.view j).split T (t.pipShot.view i) hj

lemma convergence (t : Test F) : ∃ s, Reader.Follows (t.read T) s := by
  obtain ⟨v,ov,lim⟩ := t.high.approx
  apply exists_srep_of_stable _ (fun _ => Reader.sample_full _)
  rw [stable_iff]
  intro ε he
  have upper := lt_add_of_pos_right t.total (half_pos he)
  obtain ⟨i,hi⟩ := ((lim_total lim).eventually (gt_mem_nhds upper)).exists
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((read_deep T (ov i)).and
    ((t.read_price T).eventually (le_mem_nhds (sub_lt_self t.total (half_pos he)))))
  refine ⟨n,fun a ha b hb => ?_⟩
  obtain ⟨j,da,db,c⟩ := ((hn a ha).1.and ((hn b hb).1.and
    (((v i).read_price T).eventually (ge_mem_nhds hi)))).exists
  exact (da.xle_rev.trans db.xle).weaken (by linarith [(hn a ha).2])

def step (t : Test F) : Stride A := (t.convergence T).choose

lemma follows (t : Test F) : Reader.Follows (t.read T) (t.step T) :=
  (t.convergence T).choose_spec

lemma charge (t : Test F) : (t.step T).charge = t.total :=
  (t.follows T).charge (t.read_price T)

lemma change_hit (t : Test F) {E} (le : F ≤ E)
    (hp : p.Regular E) (hq : q.Regular E)
    (h : ∀ᶠ e in 𝓝[>] 0, Into E p q (pip F e) t.p) :
    Hit T E p q (t.step T) := by
  intro v d hd hw
  apply (t.follows T).upper
  filter_upwards [t.pipShot.lim.eventually h] with n g
  have v := t.pipShot.view n
  have k := View.mk (v.left.mono le) (v.right.mono le) v.sep v.wide v.pos
  exact k.deep T hp hq hd hw g

lemma lower (t : Test F) (hp : p.Regular F) (hq : q.Regular F)
    (h : ∀ᶠ e in 𝓝[>] 0, Into F (pip F e) t.p p q) (w : ℝ) :
    K T w q ≤ K T w p ⊔ act (t.step T) ⊤ :=
  (t.follows T).lower ((t.pipShot.lim.eventually h).mono fun n g =>
    (t.pipShot.view n).shallow T hp hq w g)

lemma over_hit (ov : Over u.p t.f) :
    ∀ᶠ d in 𝓝[>] 0, Hit T F (pip F d) t.p (u.step T) := by
  filter_upwards [eventually_pos,over ov] with d hd g
  exact u.change_hit T le_rfl (pip_cap hd).reg t.reg g

lemma detect (t : Test F) {s : Stride A}
    (h : ∀ᶠ d in 𝓝[>] 0, Hit T F (pip F d) t.p s) :
    t.step T ≤ s :=
  (t.follows T).detect ((t.pipShot.lim.eventually h).mono fun n hn =>
    hn.wide (t.pipShot.view n).wide)

lemma step_le (ov : Over u.p t.f) :
    t.step T ≤ u.step T := t.detect T (over_hit T ov)

open Flux

lemma step_approx (t : Test F) :
    ∃ v : ℕ → Test F, (∀ n, Over (v n).p t.f) ∧
      Tendsto (fun n => embed ((v n).step T)) atTop (𝓝 (embed (t.step T))) := by
  obtain ⟨v,ov,lim⟩ := t.high.approx
  refine ⟨v,ov,?_⟩
  rw [tendsto_iff_dist_tendsto_zero, ← sub_self t.total]
  apply ((lim_total lim).sub_const _).congr
  intro n
  rw [dist_eq_norm, norm_nonneg_eq (sub_nonneg.mpr (embed_le.mpr (step_le T (ov n)))),
    map_sub, charge_embed, charge_embed, Test.charge, Test.charge]

lemma step_mono (le : t.f ≤ u.f) : t.step T ≤ u.step T := by
  obtain ⟨v,ov,lim⟩ := u.step_approx T
  exact embed_le.mp (ge_of_tendsto lim (.of_forall fun n =>
    embed_le.mpr (step_le T ((ov n).mono le))))

lemma step_add (t u : Test F) : (t+u).step T = t.step T + u.step T := by
  apply Stride.eq_of_charge
  · obtain ⟨v,ov,lim⟩ := t.step_approx T
    obtain ⟨w,ov',lim'⟩ := u.step_approx T
    rw [← embed_le, map_add]
    refine ge_of_tendsto (lim.add lim') (.of_forall fun n => ?_)
    rw [← map_add, embed_le]
    apply detect
    filter_upwards [eventually_pos,over_hit T (ov n),over_hit T (ov' n)] with d hd h k
    exact h.add k (pip_cap hd).reg t.reg u.reg
  · simp only [Stride.charge_add, Test.charge, total, add_f]
    exact (integral_add t.high.integrable u.high.integrable).ge

lemma into_ray (t : Test F) : ∃ s : Ray A, 0 ≤ s ∧ s.step = t.step T := by
  let f (a : ℝ) := (t.scale a⁺ (posPart_nonneg a)).step T
  have e a (h : 0 ≤ a) : f a = (t.scale a h).step T := by
    dsimp only [f]
    congr 1
    exact Test.ext (by simp [h])
  suffices hs : ∃ s : Ray A, 0 ≤ s ∧ cost s = t.total ∧
      ∀ a : ℝ, 0 ≤ a → (a • s).step = f a by
    obtain ⟨s,ns,_,k⟩ := hs
    refine ⟨s,ns,?_⟩
    simpa [e 1 zero_le_one, show t.scale 1 zero_le_one = t from Test.ext (by simp)]
      using k 1 zero_le_one
  apply Ray.realize
  · intro a b ha le
    rw [e _ ha, e _ (ha.trans le)]
    exact step_mono T (fun x => mul_le_mul_of_nonneg_right le (t.nonneg x))
  · intro a ha
    rw [e _ ha, Test.charge, total, total]
    exact integral_const_mul ..
  · have add {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) : f (a+b) = f a + f b := by
      rw [e _ ha, e _ hb, e _ (add_nonneg ha hb), ← step_add]
      congr 1
      exact Test.ext (add_smul a b t.p)
    intro n a ha
    induction n with
    | zero => simpa using (add (a := 0) le_rfl le_rfl).symm
    | succ n ih => rw [succ_nsmul, succ_nsmul, add (nsmul_nonneg ha n) ha, ih]

end Test

/-- Displacement charge functional on L¹, after infinitesimal stabilization. -/
structure Spectrum (F : Level) where
  D : (F.Time →₁[gammaTotal F] ℝ) →L[ℝ] Ray A
  test (t : Test F) : (D t.cls).step = t.step T
  charge (x) : cost (D x) = L1.integralCLM x
  bound (x) : ‖D x‖ ≤ ‖x‖
  positive (x) : 0 ≤ x → 0 ≤ D x

def spectrum (F : Level) : Spectrum T F := Classical.choice (by
  choose d nn step using fun t : Test F => t.into_ray T
  have c t : cost (d t) = t.total := by
    rw [← Ray.step_charge (nn _), step, Test.charge]
  refine (Test.extension d ?_ c ?_).elim fun D ⟨g,h,b,n⟩ =>
    ⟨D,fun t => by rw [g,step],h,b,n⟩
  · intro t u le
    rw [← Ray.step_le_iff (nn _), step, step]
    exact Test.step_mono T le
  · intro t u
    rw [le_antisymm_iff, ← Ray.step_le_iff (add_nonneg (nn _) (nn _)),
      ← Ray.step_le_iff (nn _), Ray.step_add (nn _) (nn _)]
    simp [step, Test.step_add])

open scoped Classical in
def depth (f : F.Time → ℝ) : Ray A :=
  if i : Integrable f (gammaTotal F) then (spectrum T F).D (i.toL1 f) else 0

variable {f g : F.Time → ℝ}

lemma depth_eq (i : Integrable f (gammaTotal F)) :
    depth T f = (spectrum T F).D (i.toL1 f) := by rw [depth,_root_.dite_eq_left i]

lemma cost_depth (h : High f) : cost (depth T f) = ∫ x, f x ∂(gammaTotal F) := by
  rw [depth_eq T h.integrable,(spectrum T F).charge, ← L1.integral_eq,
    L1.integral_eq_integral]
  exact integral_congr_ae h.integrable.coeFn_toL1

lemma depth_nn (h : High f) : 0 ≤ depth T f := by
  rw [depth_eq T h.integrable]
  apply (spectrum T F).positive
  rw [← Lp.coeFn_nonneg]
  filter_upwards [h.integrable.coeFn_toL1] with x e
  exact (h.nonneg x).trans_eq e.symm

lemma depth_mono (h : High f) (k : High g) (le : f ≤ g) : depth T f ≤ depth T g := by
  rw [depth_eq T h.integrable,depth_eq T k.integrable,← sub_nonneg, ← map_sub]
  apply (spectrum T F).positive
  rw [sub_nonneg, ← Lp.coeFn_le]
  filter_upwards [h.integrable.coeFn_toL1,k.integrable.coeFn_toL1] with x e d
  exact e.trans_le ((le x).trans_eq d.symm)

lemma depth_test (t : Test F) : (depth T t.f).step = t.step T := by
  rw [depth_eq T t.high.integrable]
  exact (spectrum T F).test _

lemma depth_approx (h : High f) :
    ∃ t : ℕ → Test F, (∀ n, Over (t n).p f) ∧
      Tendsto (fun n => depth T (t n).f) atTop (𝓝 (depth T f)) := by
  obtain ⟨t,ov,lim⟩ := h.approx
  refine ⟨t,ov,?_⟩
  rw [depth_eq T h.integrable]
  exact ((spectrum T F).D.continuous.continuousAt.tendsto.comp lim).congr
    (fun n => (depth_eq T (t n).high.integrable).symm)

variable {X J : Set F.Time} {x : F.Time} {a b r : ℝ}

/-- Finite cover by a charge. -/
lemma depth_upper (h : High f)
    (hp : Cap F p a) (hq : q.Regular F) (cx : IsCompact X)
    (hx : On p X) (hr : ∀ x ∈ X, x.t ≤ r)
    (fee : ∀ x ∈ X, ∀ z, 0 < q.down F z → (a+q.down F z) * Real.exp r ≤ f (x⁻¹*z)) :
    Cover T F p q (depth T f) := by
  obtain ⟨t,ov,lim⟩ := depth_approx T h
  refine Cover.lim lim (.of_forall fun n => ?_)
  rw [Cover,depth_test]
  exact (t n).change_hit T le_rfl hp.reg hq ((ov n).into (t n).reg hp hq cx hx hr fee)

/-- Small contacts are asymptotically modifications by a scalar depth (uniform also in
width and prior profile). Distance expressed by two one-sided gap bounds on the grade,
pre-push to the quotient; the factor `p.mu` is its rank. -/
lemma shrink (h : Center q x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ p, Thin p x δ →
      ∀ ⦃w d⦄, Profile.Regular F d → (d+p+q).mu < w →
      let contact := K T w (d+p) ⊔ K T w (d+q)
      let band := K T w (d+p) ⊔ slide (depth T (view q x)) (K T w d)
      GLE contact band (p.mu*ε) ∧ GLE band contact (p.mu*ε) := by
  obtain ⟨t,ov,lim⟩ := depth_approx T h.high
  obtain ⟨n,cheap⟩ := ((cost.continuous.continuousAt.tendsto.comp lim).eventually
    (ge_mem_nhds (lt_add_of_pos_right _ (half_pos he)))).exists
  filter_upwards [h.sep,(ov n).thin (t n).reg h.reg,h.price_total (half_pos he)]
    with δ sep thin price p ht w d hd hw
  have cov : Cover T F p q (depth T (t n).f) := by
    rw [Cover,depth_test]
    exact (t n).change_hit T le_rfl ht.cap.reg h.reg (thin p ht)
  have hi := depth_mono T h.high (t n).high ((ov n).le (t n).reg)
  have m := seam_mark T hd ht.cap.reg h.reg (sep p ht) hw
  have lo : p.mu * cost (depth T (view q x)) ≤ p.contact q + p.mu * (ε/2) := by
    rw [cost_depth T h.high, ← pred]
    linarith [(abs_le.mp (price p ht)).1]
  obtain ⟨u,v⟩ := m.shrink (depth_nn T h.high) hi (cov.after hd hw) cheap lo
  exact ⟨u,v.weaken (mul_le_mul_of_nonneg_left (half_le_self he.le) m.nn)⟩

def xi (J : Set F.Time) := depth T (J.indicator fun _ => 1)

lemma xi_nn (h : Good J) : 0 ≤ xi T J := depth_nn T (h.high zero_le_one)

lemma cost_xi (h : Good J) : cost (xi T J) = (gammaTotal F).real J := by
  rw [xi,cost_depth T (h.high zero_le_one),integral_indicator h.meas,
    setIntegral_const, smul_eq_mul, mul_one]

lemma depth_ind (h : Good J) (hb : 0 ≤ b) :
    depth T (J.indicator fun _ => b) = b • xi T J := by
  rw [depth_eq T (h.high hb).integrable, xi, depth_eq T (h.high zero_le_one).integrable,
    ← map_smul, ← Integrable.toL1_smul]
  congr 2
  ext z; by_cases z ∈ J <;> simp [*]

/-- Forced depth. No width restriction here. -/
lemma xi_lower (hp : Cap F p a) (hq : q.Regular F)
    (cx : IsCompact X) (hx : On p X) (hr : ∀ x ∈ X, r ≤ x.t)
    (floor : Floor q (X*J) b) (hJ : Good J) (w : ℝ) :
    K T w q ≤ K T w p ⊔ slide (((b-a)*Real.exp r) • xi T J) ⊤ := by
  apply le_band_of_lim (l := 𝓝[<] ((b-a)*Real.exp r))
    ((tendsto_id.mono_left nhdsWithin_le_nhds).smul_const _)
  filter_upwards [self_mem_nhdsWithin] with k hk
  rcases le_total k 0 with kn|kn
  · refine le_top.trans (le_sup_of_le_right ?_)
    simpa [slide_zero] using slide_anti (⊤ : Realm (T.obj w))
      (smul_nonpos_of_nonpos_of_nonneg kn (xi_nn T hJ))
  obtain ⟨d,pos,good,key⟩ := (eventually_pos.and (hJ.tube_eventually.and
    (from_floor hp hq cx hx hr hJ floor hk))).exists
  obtain ⟨v,hv,onv,fl,c⟩ := plateau_cont hJ.1 pos kn
  let t : Test F := ⟨v,hv.reg,c,notMem_tsupport_iff_eventuallyEq.mp (good.tsupp onv).2⟩
  have l : k • xi T J ≤ depth T t.f := by
    rw [← depth_ind T hJ kn]
    apply depth_mono T (hJ.high kn) t.high
    exact Set.indicator_le' (fun _ hx => fl hx) (fun _ _ => t.nonneg _)
  refine (t.lower T hp.reg hq (key v hv onv) w).trans (sup_le_sup le_rfl ?_)
  rw [← depth_test]
  exact slide_anti ⊤ l

lemma Test.projection_le {E} (le : F ≤ E) (t : Test F) :
    depth T (t.raise le).f ≤ depth T t.f := by
  obtain ⟨v,ov,lim⟩ := depth_approx T t.high
  refine ge_of_tendsto lim (.of_forall fun n => ?_)
  rw [← Ray.step_le_iff (depth_nn T (v n).high), depth_test, depth_test]
  apply Test.detect
  filter_upwards [Test.over (ov n), eventually_pos] with d h hd
  apply (v n).change_hit T le (pip_cap hd).reg (t.raise le).reg
  filter_upwards [h] with e into
  obtain ⟨g,hg,pair,cmp⟩ := into
  refine ⟨g,hg.mono le,?_,cmp⟩
  intro x y xp yp
  have low := pip_le le hd x
  exact (add_le_add (mul_le_mul_of_nonneg_left low x.R_pos.le) le_rfl).trans
    (pair x y (xp.trans_le low) yp)

/-- Compatibility on compact displacements. -/
lemma xi_preimage {E} (le : F ≤ E) (hJ : Good J) :
    xi T (Level.restrTime le ⁻¹' J) = xi T J := by
  apply eq_of_cost
  · obtain ⟨t,ov,lim⟩ := depth_approx T (hJ.high zero_le_one)
    refine ge_of_tendsto lim (.of_forall fun n => le_trans ?_ ((t n).projection_le T le))
    apply depth_mono T ((hJ.preimage le).high zero_le_one) ((t n).raise le).high
    intro x
    rw [Test.raise_f]
    exact (ov n).le (t n).reg (Level.restrTime le x)
  · rw [cost_xi T hJ, cost_xi T (hJ.preimage le), Measure.real,
      gammaTotal_preimage_restr le hJ.meas hJ.2]
    rfl

end Wild
end BSD.P2

namespace BSD.P2.Wild

open _root_.CategoryTheory CategoryTheory MonoidalCategory H Realm
open Filter Topology Real
open scoped Pointwise

universe u

variable {A : Arith.{u}} [Shifts A] [H.Good A] (T : Tape A) [T.Good]
variable [T.Detection]
variable {F E : Level} {w : ℝ}

variable {d : ℝ}

lemma mesh_steps (hd : 0 < d) (P : ℝ → Prop) (h0 : P 0)
    (step : ∀ r t : ℝ, 0 ≤ r → r ≤ t → t ≤ 1 → t-r ≤ d → P r → P t) :
    P 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  suffices h : ∀ (k : ℕ) t, 0 ≤ t → t ≤ 1 → t ≤ k*d → P t from
    h n 1 zero_le_one le_rfl ((div_lt_iff₀ hd).mp hn).le
  intro k
  induction k with
  | zero =>
    intro t ht _ hle
    simp only [Nat.cast_zero, zero_mul] at hle
    simpa [hle.antisymm ht] using h0
  | succ k ih =>
    intro t ht h1 hle
    rcases le_total t (k*d) with h | h
    · exact ih t ht h1 h
    · refine step _ t (by positivity : 0 ≤ k*d) h h1 ?_
        (ih _ (by positivity) (h.trans h1) le_rfl)
      rw [Nat.cast_succ] at hle
      linarith


section
variable {α : Type*} [Lattice α] [IsModularLattice α] {x y z a b : α}

lemma half_le (h : x ≤ a ⊔ b) (k : a ⊓ (x ⊔ b) ≤ z) :
    x ≤ a ⊓ z ⊔ b := by
  have e : x ⊔ b = (b ⊔ a) ⊓ (x ⊔ b) := by
    rw [sup_comm b a, inf_eq_right.mpr (sup_le h le_sup_right)]
  refine (le_sup_left.trans e.le).trans ?_
  rw [sup_inf_assoc_of_le _ le_sup_right, sup_comm]
  exact sup_le_sup (le_inf inf_le_left k) le_rfl

/-- Two-chain weaving in a modular lattice (a flexible Birkhoff argument).
Only the first chain need be nested. We can take steps of size up to d. -/
lemma weave_half {X Z : α}
    (hd : 0 < d) (a b : ℝ → α)
    (h0 : a 0 ⊓ (X ⊔ b 0) ≤ Z)
    (hx : ∀ t, 0 ≤ t → t ≤ 1 → X ≤ a t ⊔ b t)
    (cross : ∀ r t, 0 ≤ r → r ≤ t → t ≤ 1 → t-r ≤ d →
      a r ≤ a t ∧ a t ⊓ (b r ⊔ b t) ≤ Z) :
    a 1 ⊓ (X ⊔ b 1) ≤ Z := by
  apply mesh_steps hd (fun t => a t ⊓ (X ⊔ b t) ≤ Z) h0
  intro r t hr hs ht hm ih
  obtain ⟨ha,hc⟩ := cross r t hr hs ht hm
  refine (inf_le_inf le_rfl (sup_le_sup (half_le (hx r hr (hs.trans ht)) ih) le_rfl)).trans ?_
  rw [sup_assoc, sup_comm, ← inf_sup_assoc_of_le _ (inf_le_left.trans ha)]
  exact sup_le hc inf_le_right

lemma weave {X Z : α}
    (hd : 0 < d) (a b : ℝ → α)
    (h0 : X ≤ a 0 ⊓ Z ⊔ b 0)
    (h1 : b 1 ≤ Z)
    (hx : ∀ t, 0 ≤ t → t ≤ 1 → X ≤ a t ⊔ b t)
    (cross : ∀ r t, 0 ≤ r → r ≤ t → t ≤ 1 → t-r ≤ d →
      a r ≤ a t ∧ a t ⊓ (b r ⊔ b t) ≤ Z) :
    X ≤ Z := by
  suffices h : X ≤ a 1 ⊓ Z ⊔ b 1 from h.trans (sup_le inf_le_right h1)
  refine half_le (hx 1 zero_le_one le_rfl) (weave_half hd a b ?_ hx cross)
  have z := (cross 0 0 le_rfl le_rfl zero_le_one (by linarith)).2
  refine (inf_le_inf le_rfl (sup_le_sup h0 le_rfl)).trans ?_
  rw [sup_assoc, sup_comm, ← inf_sup_assoc_of_le _ inf_le_left]
  exact sup_le z inf_le_right

end

omit [Shifts A] [H.Good A] in
lemma weave_depth {B : A.C} [Bundle B] {x p : Realm B} {s : Ray A}
    (hs : 0 ≤ s) (hd : 0 < d)
    (f : ℝ → Realm B)
    (hc : ∀ t, Closed (f t))
    (anti : ∀ r t, 0 ≤ r → r ≤ t → f t ≤ f r)
    (low : ∀ r, 0 ≤ r → r ≤ 1 → f r ≤ p ⊔ slide (r • s) ⊤)
    (up : ∀ t, 0 ≤ t → t ≤ 1 → x ≤ f t ⊔ slide ((1+d-t) • s) ⊤) :
    x ≤ p ⊔ slide s ⊤ := by
  apply weave hd (fun t => slide ((1+d-t) • s) ⊤) f
  · rw [sup_comm]
    refine (up 0 le_rfl zero_le_one).trans
      (sup_le_sup le_rfl (le_inf le_rfl ((slide_anti _ ?_).trans le_sup_right)))
    exact (one_smul ℝ s).symm.le.trans (smul_le_smul_of_nonneg_right (by linarith) hs)
  · simpa using low 1 zero_le_one le_rfl
  · intro t h k
    rw [sup_comm]
    exact up t h k
  · intro r t hr h ht hm
    refine ⟨slide_anti _ (smul_le_smul_of_nonneg_right (by linarith) hs), ?_⟩
    rw [sup_eq_left.mpr (anti r t hr h), inf_comm, (hc r).inf_slide_of_le _ le_top]
    refine (slide_mono _ (low r hr (h.trans ht))).trans ?_
    rw [slide_sup, ← add_slide (smul_nonneg (by linarith) hs) (smul_nonneg hr hs),
      ← add_smul]
    exact sup_le_sup (slide_le ..) (slide_anti _
      ((one_smul ℝ s).symm.le.trans (smul_le_smul_of_nonneg_right (by linarith) hs)))

lemma comp_via_floor {I J : Set F.Time} {a : ℝ}
    (hI : Good I) (hJ : Good J) (ha : ∀ x ∈ I, a ≤ x.t)
    {q : Profile} (hq : q.Regular F) (pos : 0 < d) (fl : Floor q (tube (2*d) (I*J)) (1+2*d)) :
    ∀ w, K T w q ≤ K T w (pip F d) ⊔ slide (xi T I ⊓ (exp (a-2*d) • xi T J)) ⊤ := by
  obtain ⟨p,hp,hx,hf⟩ := plateau (tube_compact (r := d) hI.1) pos zero_le_one
  have d0 := pos.le
  intro w
  apply weave_depth
    (le_inf (xi_nn T hI) (smul_nonneg (exp_pos _).le (xi_nn T hJ))) pos
    (fun t => K T w ((d+t) • p)) (fun t => closed_K T w _)
  · intro r t hr h
    exact K_anti T w (hp.reg.smul (add_nonneg d0 hr))
      (hp.reg.smul (add_nonneg d0 (hr.trans h)))
      (smul_le_smul_of_nonneg_right (by linarith) hp.reg.nonneg)
  · intro r hr _
    have hr' := add_nonneg d0 hr
    have floor : Floor ((d+r) • p) (bud d * I) ((d+r)*1) :=
      (hf.smul hr').mono (Set.mul_subset_mul bud_wind .rfl) le_rfl
    refine (xi_lower T (pip_cap pos) (hp.reg.smul hr')
      (bud_compact pos) (pip_on pos) bud_low floor hI w).trans
      (sup_le_sup le_rfl (slide_anti _ ?_))
    rw [exp_zero, mul_one, mul_one, add_sub_cancel_left]
    exact smul_le_smul_of_nonneg_left inf_le_left hr
  · intro t ht ht1
    have hx' : On ((d+t) • p) (tube (2*d) I) :=
      (hx.smul _).mono (tube_tube.trans (tube_mono (by linarith) .rfl))
    have low : ∀ x ∈ tube (2*d) I, a-2*d ≤ x.t := by
      rintro _ ⟨x,hx,y,hy,rfl⟩
      rw [TimeType.mul_t]; linarith [hx.1.1,ha y hy]
    have floor : Floor q (tube (2*d) I * J) (1+2*d) := by rw [tube_mul]; exact fl
    refine (xi_lower T (hp.smul (add_nonneg d0 ht)) hq
      (tube_compact hI.1) hx' low floor hJ w).trans
      (sup_le_sup le_rfl (slide_anti _ ?_))
    rw [show 1+2*d-(d+t)*1 = 1+d-t by ring, mul_smul]
    exact smul_le_smul_of_nonneg_left inf_le_right (by linarith)

lemma bound_test (t : Test F) {s : Ray A} {f : ℝ → Ray A}
    (lim : Tendsto f (𝓝[>] 0) (𝓝 s))
    (lower : ∀ᶠ d in 𝓝[>] 0, ∀ w, K T w t.p ≤ K T w (pip F d) ⊔ slide (f d) ⊤) :
    s ≤ depth T t.f := by
  obtain ⟨u,ov,hu⟩ := depth_approx T t.high
  refine ge_of_tendsto hu (.of_forall fun n => le_of_tendsto lim ?_)
  filter_upwards [eventually_pos,lower,Test.over_hit T (ov n)] with d hd low h
  have cov : Cover T F (pip F d) t.p (depth T (u n).f) := by rwa [Cover,depth_test]
  exact cov.detect (pip_cap hd).reg (pip_pos hd) (depth_nn T (u n).high) low

lemma over_floor {J : Set F.Time} {q : Profile}
    (g : Over q (J.indicator fun _ => 1)) :
    ∀ᶠ d in 𝓝[>] 0, Floor q (tube (2*d) J) (1+2*d) := by
  obtain ⟨e,he,over⟩ := g
  filter_upwards [small.eventually (ge_mem_nhds (half_pos he))] with d low
  rintro _ ⟨w,hw,x,hx,rfl⟩
  specialize over x (by simp [hx]) w (wind_mono (by linarith) hw)
  rw [Set.indicator_of_mem hx] at over
  nlinarith [one_le_exp he.le]

/-- Minimum propagation along composition of two displacements. -/
lemma xi_comp {I J : Set F.Time} {a : ℝ}
    (hI : Good I) (hJ : Good J) (h : Good (I*J)) (ha : ∀ x ∈ I, a ≤ x.t) :
    xi T I ⊓ (exp a • xi T J) ≤ xi T (I*J) := by
  have hl : Tendsto (fun d => exp (a-2*d)) (𝓝[>] 0) (𝓝 (exp a)) := by
    simpa using ((small.const_mul 2).const_sub a).rexp
  obtain ⟨t,ov,lim⟩ := depth_approx T (h.high zero_le_one)
  refine ge_of_tendsto lim (.of_forall fun n => bound_test T (t n)
    (tendsto_const_nhds.inf_nhds (hl.smul_const (xi T J))) ?_)
  filter_upwards [eventually_pos,over_floor (ov n)] with d hd fl
  exact comp_via_floor T hI hJ ha (t n).reg hd fl

end BSD.P2.Wild

end OAI.NumberTheory.BirchSwinnertonDyer
