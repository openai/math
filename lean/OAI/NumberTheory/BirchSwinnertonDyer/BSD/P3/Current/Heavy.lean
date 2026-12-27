module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Convergence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Legs

/-!
# The two seam rules

If seam thickness, at any one winding, exceeds the weighted
sum of side durations, we can use the same pair event to test
excess sample products. Indeed, on expanding the product
every term vanishes by duration. Likewise a leg complement
serves for the two-band congruence when the seam covers
all relevant leg pairs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

namespace Layer

variable (L : Layer n Q c X x y)

open Cyc
local notation "τ" => Phase.period p

private def rate (d : ℤ) (g : WeilGroup p) :=
  if g.deg = d then scale p g.deg else 0

private lemma mass_le_emp {h k : EdgeProfile p} (st : Strict h k) (A : Cyc.Chart p) :
    ∀ᶠ u in A.sampling k, ∀ d, (h.piece d).mass ≤ A.emp u (rate d) := by
  obtain ⟨t,lt,st⟩ := st.enlarge
  have close : ∀ᶠ u in A.sampling k, ∀ d ∈ h.degrees,
      0 < (h.piece d).mass → (h.piece d).mass ≤ A.emp u (rate d) := by
    rw [eventually_all_finset]
    intro d _
    rw [eventually_all]
    intro pos
    have hm : t * (h.piece d).mass ≤ moment k (rate d) := by
      rw [EdgeProfile.mass, ← integral_const_mul]
      have loc : IsLocallyConstant (rate (p := p) d) :=
        loc_deg.comp (fun i => if i = d then scale p i else 0)
      apply integral_mono ((h.piece d).integrable.const_mul _) (integrable_rho_mul k loc)
      intro g
      dsimp only [rate,rho]
      rw [EdgeProfile.piece_apply]
      split
      · rw [div_mul_cancel₀ _ (scale_pos _).ne',← h.scale_apply (zero_le_one.trans lt.le)]
        exact st.le g
      · simp
    have good : A.GoodTest (rate d) :=
      ⟨loc_deg.comp (fun i => if i = d then scale p i else 0),
        by intro g hg w; unfold rate; rw [A.stable_deg g hg]⟩
    exact (A.test k good).eventually (le_mem_nhds ((lt_mul_of_one_lt_left pos lt).trans_le hm))
  filter_upwards [close] with u hu d
  rcases le_or_gt (h.piece d).mass 0 with le|pos
  · refine le.trans (mul_nonneg (A.beta_pos _).le (ms_nonneg fun g _ => ?_))
    unfold rate
    exact ite_nonneg (scale_pos _).le le_rfl
  · exact hu d (h.height_pos.mp (pos.trans_le (h.mass_piece_le d))) pos

variable {a b : NNReal}

private lemma halve {s} (m : MeasurableSet s) {t} (mt : MeasurableSet t)
    {qs} (l : QSlot.Live X (pins p x y) qs) {z : Bi p}
    (h : z ∈ L.relations l (s ∩ t)) (k : z ∈ L.relations l (s ∩ tᶜ)) :
    z ∈ L.relations l s := by
  rw [mem_relations,crop_eq] at *
  have e : L.proj s = L.proj (s ∩ t) + L.proj (s ∩ tᶜ) := by
    rw [L.proj.inter m mt,L.proj.inter m mt.compl,L.proj.compl mt,← mul_add,
      add_sub_cancel, mul_one]
  rw [e,mul_add,map_add,h,k,add_zero]

private def term (r s : TiltInt p) := (amb p).x (AInf.teich r) * (amb p).y (AInf.teich s)

private lemma term_kill {s} (m : MeasurableSet s) {r w : TiltInt p}
    {i j : ℝ} (er : Cyc.v r = ↑i) (ew : Cyc.v w = ↑j)
    (h : ∀ᵐ z, z ∈ s → a * τ / z.1.delta ≤ i ∨ b * τ / z.2.delta ≤ j) :
    term r w ∈ L.relations (box_live a b) s := by
  have mt : MeasurableSet {z : Pair p | a * τ / z.1.delta ≤ i} :=
    measurableSet_le (by fun_prop) measurable_const
  apply L.halve m mt
  · refine Ideal.mul_mem_right _ _ (L.spends _ (m.inter mt) .fst a
      (QSlot.killed _ List.mem_cons_self) r (.of_forall fun z hz => ?_))
    rw [er]
    exact WithTop.coe_le_coe.mpr hz.2
  · refine Ideal.mul_mem_left _ _ (L.spends _ (m.inter mt.compl) .snd b
      (QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self)) w ?_)
    filter_upwards [h] with z hz sub
    rw [ew]
    exact WithTop.coe_le_coe.mpr ((hz sub.1).resolve_left sub.2)

private lemma expand {s} (m : MeasurableSet s) (A : Cyc.Chart p) (u : Sample p)
    {r w : TiltInt p} {i j : ℝ} (er : Cyc.v r = ↑i) (ew : Cyc.v w = ↑j)
    (h : ∀ᵐ z, z ∈ s → ∃ d, a * τ / z.1.delta + scale p d * (b * τ / z.2.delta) ≤
      A.emp u (rate d) + i + scale p d * j) :
    term r w * A.product (amb p) false u ∈ L.relations (box_live a b) s := by
  unfold Chart.emp at h
  unfold Chart.product
  generalize u.labels = S at h ⊢
  induction S using Multiset.induction_on generalizing r w i j with
  | empty =>
    rw [mp_zero,mul_one]
    apply L.term_kill m er ew
    filter_upwards [h] with z hz sub
    obtain ⟨d,hd⟩ := hz sub
    rw [ms_zero,mul_zero,zero_add] at hd
    by_contra! k
    exact (add_lt_add k.1 (mul_lt_mul_of_pos_left k.2 (scale_pos _))).not_ge hd
  | @cons g S ih =>
    let t := root u.n A.t
    let v := g.hatTilt t
    have e : term r w * A.factor (amb p) false u.n g = term r (w*t) - term (r*v) w := by
      simp [Chart.factor,Chart.input,term,v,t]
      ring
    rw [mp_cons, ← mul_assoc,e,sub_mul]
    apply Ideal.sub_mem
    · apply ih er (v_mul ew (A.v_root _))
      filter_upwards [h] with z hz sub
      obtain ⟨d,hd⟩ := hz sub
      refine ⟨d,hd.trans ?_⟩
      rw [ms_cons]
      have le : rate d g ≤ scale p d := by
        unfold rate
        split
        · exact le_of_eq (by congr)
        · exact (scale_pos _).le
      linear_combination mul_le_mul_of_nonneg_left le (A.beta_pos u.n).le
    · apply ih (v_mul er (A.v_hat_root g _)) ew
      filter_upwards [h] with z hz sub
      obtain ⟨d,hd⟩ := hz sub
      refine ⟨d,hd.trans ?_⟩
      rw [ms_cons]
      have le : rate d g ≤ scale p g.deg := by
        unfold rate
        split
        · exact le_rfl
        · exact (scale_pos _).le
      linear_combination mul_le_mul_of_nonneg_left le (A.beta_pos u.n).le

/-- Slot form of the heavy-edge estimate. -/
def HeavyLaw : Prop :=
  ∀ {E : Cut Seam} (_ : E.val.Compact) (a b : NNReal)
    {s} (_ : MeasurableSet s) (_ : ∀ᵐ z : Pair p, z ∈ s → Patch.HeavyEdge E.val (a*τ) (b*τ) z),
    Dark (box_live a b) (seamCut x y E) (L.proj s)

theorem Buoyant.heavy [Length.Complete (LengthInf.Fin D)]
    {L : Layer n Q c X x y} (h : L.Buoyant) : L.HeavyLaw := by
  intro E hE a b s m hs
  apply h.dark _ (L.box_regular a b) hE
  intro t mt h k cover st A _
  filter_upwards [mass_le_emp st A] with u mass
  rw [← L.crop_one,L.crop_mul m mt,one_mul, ← L.mem_relations]
  have one : Cyc.v (1 : TiltInt p) = ↑(0 : ℝ) := by simp [Cyc.v]
  rw [← one_mul (A.product ..),← show term (p := p) 1 1 = 1 by simp [term]]
  apply L.expand (m.inter mt) A u one one
  filter_upwards [hs,cover] with z hz cov sub
  obtain ⟨d,hd⟩ := hz sub.1
  refine ⟨d,?_⟩
  rw [mul_zero,add_zero,add_zero]
  refine le_trans ?_ (hd.trans (le_trans ?_ (mass d)))
  · unfold scale Phase.delta
    rw [Real.exp_neg,Real.exp_neg]
    apply le_of_eq
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  · rw [EdgeProfile.piece,EdgeProfile.mass_restrict]
    exact integral_mono ((E.val.profile E.2 hE z).integrable.restrict) h.integrable.restrict (cov sub.2)

/-! ### Leg test -/

abbrev braid (u v : AInf p) := (amb p).x u * (amb p).y v

def BandLaw : Prop :=
  ∀ {E : Cut Seam} (_ : E.val.Compact) (J F : Finset ℤ) (a b r : ℕ) (_ : a+b ≤ r+1)
    {s} (_ : MeasurableSet s) (_ : ∀ᵐ z : Pair p, z ∈ s → Patch.LegsCover E J F r z)
    {m u v} (_ : Partner (band p J a) u n m) (_ : Partner (band p F b) v n m),
    Dark (expo_live m m) (seamCut x y E) (L.crop s (braid u v))

lemma partner_eq (i : Side) {f u : AInf p} {m} (pf : Partner f u n m) :
    L.scalar i f * L.scalar i u = L.scalar i (AInf.z p ^ m) := by
  have d := map_dvd (L.scalar i) pf
  rwa [map_pow,map_natCast,L.p_pow',zero_dvd_iff,map_sub,map_mul,sub_eq_zero,eq_comm] at d

private lemma ratio {f u : AInf p} {m} (pf : Partner f u n m) (i : Side) (s) :
    i.leg f * i.leg u ∈ L.relations (expo_live m m) s := by
  rw [mem_relations,crop_eq,map_mul L.bi,bi_leg,bi_leg,L.partner_eq i pf,map_mul]
  rw [(L.reads_z _ i m).zero (QSlot.killed _ _),zero_mul]
  cases i
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

private lemma threads {m} {f g u v : AInf p} (pf : Partner f u n m) (pg : Partner g v n m)
    (s) {z} (hz : z ∈ legs f g n) :
    braid u v * z ∈ L.relations (expo_live m m) s := by
  let I := L.relations (expo_live m m) s
  have le : legs f g n ≤ I.colon {braid u v} := by
    rw [legs_le]
    simp only [Submodule.mem_colon_singleton,smul_eq_mul,braid]
    refine ⟨?_,?_,I.mul_mem_right _ (L.p_mem ..)⟩
    · rw [← mul_assoc]
      exact I.mul_mem_right _ (L.ratio pf .fst s)
    · rw [mul_left_comm]
      exact I.mul_mem_left _ (L.ratio pg .snd s)
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.mp (le hz)

theorem Buoyant.band [Length.Complete (LengthInf.Fin D)]
    {L : Layer n Q c X x y} (h : L.Buoyant) : L.BandLaw := by
  intro E hE J F a b r le s ms hs m u v pf pg
  apply h.dark _ (L.expo_regular m m) hE
  intro t mt h k cov st A hk
  by_cases frequent : ∃ᶠ z in MeasureTheory.ae volume, z ∈ s∩t
  · obtain ⟨z,mz,hz,kz⟩ := (frequent.and_eventually (hs.and cov)).exists
    filter_upwards [falls_legs J F a b r st le
      (fun i hi j hj w d => (hz mz.1 i hi j hj w d).trans (kz mz.2 w)) n A hk] with q hq
    rw [L.crop_mul ms mt, ← L.mem_relations]
    exact L.threads pf pg _ (hq false)
  · refine .of_forall fun _ => ?_
    dsimp only
    have eq : (s ∩ t : Set _) =ᵐ[volume] (∅ : Set _) :=
      (not_frequently.mp frequent).mono fun _ h => propext ⟨h,fun f => False.elim f⟩
    rw [L.crop_mul ms mt,crop_eq,L.proj_ae (ms.inter mt) MeasurableSet.empty eq,Events.empty,mul_zero,
      _root_.map_zero]

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
