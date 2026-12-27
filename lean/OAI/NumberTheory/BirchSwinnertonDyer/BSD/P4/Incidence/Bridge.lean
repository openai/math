module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Pave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.ProfileApprox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic

/-!
# Two triangles via an inner approximation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open P2 SharedCat Guard Real Topology Filter MeasureTheory TopologicalSpace
open scoped SharedCat.Cut
variable {F : Level} {w : FPlace F}

variable {E G R S : Cut Seam}

private lemma envelope {K : Set TimeAxis} (gc : G.val.Compact)
    (hc : IsCompact K) (hn : K.Nonempty)
    {fee : TimeAxis → ℝ} (hf : Continuous fee) (hf0 : ∀ y ∈ K, 0 ≤ fee y)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ Q : Cut Seam, Q.val.Compact ∧
      (∀ z L, (∀ y ∈ K, L + ε ≤ y.R * (G.val (y*z) - fee y)) → L ≤ Q.val z) ∧
      (∀ z, 0 < Q.val z → ∀ y ∈ K, Q.val z ≤ y.R * (G.val (y*z) - fee y)) := by
  let H (z y : TimeAxis) := y.R * (G.val (y*z) - fee y)
  let M z := max (sInf (H z '' K)) 0
  have Hc : Continuous (Function.uncurry H) :=
    (TimeType.continuous_R.comp continuous_snd).mul
      ((G.val.continuous.comp (continuous_snd.mul continuous_fst)).sub (hf.comp continuous_snd))
  have Mc : Continuous M := (hc.continuous_sInf Hc).max continuous_const
  have minimum (z) := hc.exists_sInf_image_eq_and_le (f := H z) hn
    (Hc.comp (continuous_const.prodMk continuous_id)).continuousOn
  have ub (z) (h : 0 < M z) (y) (hy : y ∈ K) : M z ≤ H z y := by
    obtain ⟨t, ht, eq, low⟩ := minimum z
    have : 0 < H z t := by simpa [M, eq] using h
    simpa [M, eq, this.le] using low y hy
  have zro (z) : 0 ≤ M z := le_max_right _ _
  have compact : HasCompactSupport M := by
    obtain ⟨y, hy⟩ := hn
    refine (gc.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft y)).of_isClosed_subset
      (isClosed_tsupport M) (closure_mono ?_)
    intro z hz
    have h := (zro z).lt_of_ne (Ne.symm hz)
    exact ((hf0 y hy).trans_lt (sub_pos.mp
      ((mul_pos_iff_of_pos_left y.R_pos).mp (h.trans_le (ub z h y hy))))).ne'
  obtain ⟨Q, nn, smooth, compact, -, app⟩ :=
    Profile.exists_inner_approx (f := M) zro Mc compact pos
  refine ⟨⟨⟨Q, smooth⟩, nn⟩, compact, ?_, ?_⟩
  · intro z L h
    obtain ⟨y, hy, eq, -⟩ := minimum z
    have low : L + ε ≤ M z :=
      (h y hy).trans (eq.symm.trans_le (le_max_left _ _))
    change L ≤ Q z
    linarith [(app z).2]
  · exact fun z hp y hy => (app z).1.trans (ub z (hp.trans_le (app z).1) y hy)

/-- A bridge if we have strict slack, uniformly over a compact second-label set K. -/
private lemma bridge_gap {K : Set TimeAxis} (gc : G.val.Compact)
    (hc : IsCompact K) (hn : K.Nonempty)
    {fee : TimeAxis → ℝ} (hf : Continuous fee) (hf0 : ∀ y ∈ K, 0 ≤ fee y)
    (hs : ∀ y, 0 < S.val y → y ∈ K ∧ S.val y ≤ fee y)
    {ε : ℝ} (pos : 0 < ε)
    (gap : ∀ x z, 0 < R.val x → 0 < E.val z → ∀ y ∈ K,
      x.R * (R.val x + E.val z) + ε ≤ y.R * (G.val (y * (x⁻¹ * z)) - fee y)) :
    Bridge E G R S := by
  obtain ⟨Q, cq, lower, upper⟩ := envelope gc hc hn hf hf0 pos
  refine ⟨Q, cq, ?_, ?_⟩
  · intro u v w hx he
    rw [Profile.thick_pos] at hx he
    have h := lower _ _ (gap _ _ hx he)
    rw [inv_div, div_mul_div_cancel, TimeType.div_R,
      div_mul_eq_mul_div, div_le_iff₀ v.R_pos, mul_add] at h
    exact h.trans_eq (mul_comm _ _)
  · change S.val.toProfile.transpose.Triangle _ _
    intro v u w
    rw [Profile.thick_transpose, Profile.thick_pos, Profile.thick_pos]
    intro hp hq
    have h := upper _ hq _ (hs _ hp).1
    rw [div_mul_div_cancel, TimeType.div_R,
      div_mul_eq_mul_div, le_div_iff₀ v.R_pos, mul_sub] at h
    unfold Profile.thick
    linarith [mul_le_mul_of_nonneg_left (hs _ hp).2 u.R_pos.le]

private lemma tube {X : Type} [TopologicalSpace X] {K : Set X} (ck : IsCompact K)
    {P : Set ((ℝ × ℝ × ℝ) × X)} (op : IsOpen P)
    {t : ℝ} (h : ∀ x ∈ K, ((0,t,t), x) ∈ P) :
    ∃ J ∈ 𝓝 t, IsCompact J ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ u ∈ J, ∀ v ∈ J, ∀ x ∈ K, ((ε,u,v), x) ∈ P := by
  obtain ⟨U,V,ou,-,inU,inV,sub⟩ := generalized_tube_lemma
    (s := {(0,t,t)}) isCompact_singleton ck op (by rintro ⟨_,x⟩ ⟨rfl,hx⟩; exact h x hx)
  obtain ⟨I,hI,D,hD,inside⟩ := mem_nhds_prod_iff.mp
    (ou.mem_nhds (inU (Set.mem_singleton _)))
  obtain ⟨A,ha,B,hb,cross⟩ := mem_nhds_prod_iff.mp hD
  obtain ⟨ε,hε,he⟩ := (frequently_gt_nhds (0:ℝ)).and_eventually hI |>.exists
  obtain ⟨a,b,-,ht,incl⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem ha hb)
  exact ⟨_, ht, isCompact_Icc, ε, hε, fun u hu v hv _ hx =>
    sub ⟨inside ⟨he,cross ⟨(incl hu).1,(incl hv).2⟩⟩,inV hx⟩⟩

variable {d : ℤ} {f g : F.G → ℝ}

private def colors (f : F.G → ℝ) := {σ : GQ | 0 < f (F.res σ)}

private lemma colors_compact : IsCompact (colors f) :=
  ((isClosed_discrete {σ | 0 < f σ}).preimage F.continuous_res).isCompact

private lemma colors_nonempty (h : Weight w d g) : (colors g).Nonempty := by
  obtain ⟨τ,hτ⟩ : ∃ τ, 0 < g τ := by
    by_contra! k
    exact (Finset.sum_nonpos (fun i _ => k i)).not_gt (by rw [h.total]; norm_num)
  obtain ⟨τ,rfl⟩ := F.surjective_res τ
  exact ⟨τ,hτ⟩

/-- Center inequality in the third-axis units. -/
private def Center (w : FPlace F) (d : ℤ) (f g : F.G → ℝ)
    (a : ℝ) (E G : Cut Seam) : Prop :=
  ∀ x y : TimeAxis, x.g ∈ colors f → y.g ∈ colors g → y.t = x.t + d * period w →
    ∀ z, 0 < E.val z →
      x.R * (quota w a * f (F.res x.g) + E.val z) ≤
        y.R * (G.val (y * (x⁻¹ * z)) - quota w a * g (F.res y.g))

variable {a : Cut ℝ} {c : ℝ}

private lemma strict (h : Center w d f g a E G) (gap : c < quota w a)
    (x y : TimeAxis) (hx : x.g ∈ colors f) (hy : y.g ∈ colors g)
    (sync : y.t = x.t + d * period w)
    (z : TimeAxis) (hz : z ∈ tsupport (fun z => E.val z)) :
    x.R * (c * f (F.res x.g) + E.val z) <
      y.R * (G.val (y * (x⁻¹ * z)) - c * g (F.res y.g)) := by
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (add_lt_add_left (mul_lt_mul_of_pos_right gap hx) _) x.R_pos)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_lt_mul_of_pos_right gap hy).le _) y.R_pos.le)
  refine le_on_closure ?_
    (((continuous_const.add E.val.continuous).const_mul _).continuousOn)
    ((((G.val.continuous.comp
      (continuous_const.mul (continuous_const.mul continuous_id))).sub
        continuous_const).const_mul _).continuousOn) hz
  exact fun z hz => h x y hx hy sync z ((E.2 z).lt_of_ne (Ne.symm hz))

private lemma cast (h : Center w d f g a E G)
    (ec : E.val.Compact) (gc : G.val.Compact)
    (ha : 0 < a.val) (hf : Weight w 0 f) (hg : Weight w d g) :
    Cast w.p (stake w a) E G := by
  apply cast_of_bridges ha hf hg
  intro c hc gap t
  let L (k : F.G → ℝ) (x : TimeAxis) := c * k (F.res x.g)
  have hL (k) : Continuous (L k) := continuous_const.mul
    (continuous_of_discreteTopology.comp (F.continuous_res.comp TimeType.continuous_g))
  let K := (colors f) ×ˢ (colors g) ×ˢ (tsupport (fun z => E.val z))
  have compact : IsCompact K :=
    colors_compact.prod (colors_compact.prod ec.hasCompactSupport)
  let go (q : ℝ × GQ) : TimeAxis := ⟨q.1 + d * period w, q.2⟩
  have run : Continuous go := TimeType.continuous_mk
    (continuous_fst.add continuous_const) continuous_snd
  let X := (ℝ × ℝ × ℝ) × (GQ × GQ × TimeAxis)
  let x (q : X) : TimeAxis := ⟨q.1.2.1, q.2.1⟩
  let y (q : X) := go (q.1.2.2, q.2.2.1)
  let z (q : X) := q.2.2.2
  let P : Set ((ℝ × ℝ × ℝ) × GQ × GQ × TimeAxis) := {q | (x q).R * (L f (x q) + E.val (z q)) + q.1.1 <
    (y q).R * (G.val (y q * ((x q)⁻¹ * z q)) - L g (y q))}
  have op : IsOpen P := by
    have cx : Continuous x := TimeType.continuous_mk continuous_fst.snd.fst continuous_snd.fst
    have cy : Continuous y := run.comp (continuous_fst.snd.snd.prodMk continuous_snd.snd.fst)
    have cz : Continuous z := continuous_snd.snd.snd
    exact isOpen_lt (((TimeType.continuous_R.comp cx).mul
      (((hL f).comp cx).add (E.val.continuous.comp cz))).add continuous_fst.fst)
      ((TimeType.continuous_R.comp cy).mul
        ((G.val.continuous.comp (cy.mul (cx.inv.mul cz))).sub ((hL g).comp cy)))
  obtain ⟨J, hj, cj, ε, he, hit⟩ := tube (t := t) compact op (by
    intro q hq
    simp only [P, _root_.Set.mem_ofPred, add_zero]
    exact strict (a := a) h gap (x ((0,t,t),q)) (y ((0,t,t),q)) hq.1 hq.2.1 rfl _ hq.2.2)
  refine ⟨J, hj, fun R S hr hs => ?_⟩
  refine bridge_gap gc ((cj.prod (colors_compact (f := g))).image run)
    (((nonempty_of_mem hj).prod (colors_nonempty hg)).image go)
    (hL g) (fun _ _ => mul_nonneg hc.le (hg.nonneg _)) ?_ he ?_
  · intro r hp
    obtain ⟨e, m, l⟩ := hs.boundFull r hp
    exact ⟨⟨⟨phase w d r.t, r.g⟩, ⟨e, m⟩, TimeType.ext (sub_add_cancel _ _) rfl⟩, l⟩
  rintro r z hp hz _ ⟨⟨v,τ⟩, ⟨hv,hτ⟩, rfl⟩
  obtain ⟨e, m, l⟩ := hr.boundFull r hp
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add l le_rfl) r.R_pos.le) le_rfl)
  apply le_of_lt
  exact hit r.t (by simpa [phase] using e) v hv (r.g,τ,z)
    ⟨m,hτ,subset_tsupport _ hz.ne'⟩

lemma stake_cast (h : BoundsAt w.p w E G a)
    (ec : E.val.Compact) (gc : G.val.Compact)
    (ha : 0 < a.val) :
    Cast w.p (stake w a) E G := by
  obtain ⟨k,s,t,hs,ht,bound⟩ := h
  refine cast ?_ ec gc ha hs ht
  intro x y hx hy sync z hz
  have pos : 0 < ((w.p : ℕ) : ℝ) := by exact_mod_cast w.p.property.pos
  have e : x.R = y.R * (w.p : ℝ)^(-k) := by
    unfold TimeType.R
    unfold Guard.period at sync
    rw [sync, exp_add, ← log_zpow, exp_log (zpow_pos pos _), zpow_neg,
      mul_inv_cancel_right₀ (zpow_ne_zero _ pos.ne')]
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ y.R_pos.le
  rw [le_sub_iff_add_le', add_comm (quota w a * s _) _]
  exact bound _ _ hx hy _ _ hz
    (by simp [sync, Guard.period]; ring) (by simp [mul_assoc])

lemma local_cast {p : Nat.Primes} {U : Clopens (PlaceOver (.finite p))}
    (ec : E.val.Compact) (gc : G.val.Compact)
    (h : Bounds p U E G a)
    (ha : 0 < a.val) :
    ∀ v ∈ U, ∃ (W : Clopens (PlaceOver (.finite p))) (P : Cut Pole),
      v ∈ W ∧ P.val = a.val • Pole.sector (.finite p) W ∧ Cast p P E G := by
  intro v hv
  obtain ⟨L,w,e,k⟩ := h v hv
  have hwp : w.p = p := by
    simpa [v.2, Place.below_finite, FPlace.below_rat] using
      congrArg (Place.below ℚ) e.symm
  subst p
  exact ⟨jamb w, stake w a, e, stake_sector, stake_cast k ec gc ha⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
