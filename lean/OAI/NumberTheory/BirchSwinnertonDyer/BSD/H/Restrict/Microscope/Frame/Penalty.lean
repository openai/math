module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Microscope.Relay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Pairing

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Call
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Grade

/-!
# Height recovery given master inequalities

We set up abstract master inequalities on a Frame, with potential
(a Lipschitz charge on cuts). If master inequalities for the
two frames D, F can be made to share a response score with a primary
trace bound, **adjusted height** transfers at matched cuts.

The mechanism is to penalize away from the matched strict level
using affine functions of the score; we only need agreement of laws.
To force the comparison of witnessed minima to lower bounds on the
other side we combine the cross inequality with a spike experiment
at the strict level.

Taking zero potential gets ordinary height transfer. Together
these force equality of potentials at matching finite-height cuts.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology

namespace BSD.H.Restrict.Microscope.Frame
open SharedCat P2 P2.Score P2.Primary

/-! ### Strict-level penalties -/

section
variable {L : Type} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {f p : Score L}

omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma symmetric (hp : p.Bounded) :
    ∃ N : ℝ, 0 < N ∧ const (-N) ≤ p ∧ p ≤ const N := by
  obtain ⟨a,b,h₁,h₂⟩ := hp
  let N := max 1 (max (-a) b)
  exact ⟨N, zero_lt_one.trans_le (le_max_left ..),
    (const_mono (neg_le.mp ((le_max_left ..).trans (le_max_right ..)))).trans h₁,
    h₂.trans (const_mono ((le_max_right ..).trans (le_max_right ..)))⟩

private lemma size_right (f : Score L) (t) :
    Tendsto (fun s => size (f.level s)) (𝓝[>] t) (𝓝 (size (f.strict t))) :=
  (continuous_size.tendsto _).comp (f.tendsto_level_right t)

open MeasureTheory

private lemma deg_strict (f p : Score L) (t) :
    p.deg (f.strict t) =
      ∫ z, ({z : ℝ × ℝ | t < z.1}.indicator Prod.snd z) ∂(f.pair p) := by
  have law : (p.restrict (f.strict t)).law =
      ((f.pair p).restrict {z | t < z.1}).map Prod.snd := by
    refine ext_real_Ici fun a => ?_
    rw [law_Ici, size_Iic, level_restrict, coe_restrictMap, inf_comm,
      measureReal_def, Measure.map_apply measurable_snd measurableSet_Ici,
      Measure.restrict_apply (measurableSet_Ici.preimage measurable_snd),
      inter_comm]
    have h := (f.restrict (p.level a)).law_Ioi t
    rw [size_Iic, strict_restrict, coe_restrictMap, law_restrict_level,
      measureReal_def, Measure.map_apply measurable_fst measurableSet_Ioi,
      Measure.restrict_apply (measurableSet_Ioi.preimage measurable_fst)] at h
    exact h.symm
  rw [deg, trace, law, integral_indicator (by measurability), integral_map]
  all_goals fun_prop

private lemma own (f : Score L) (t) :
    f.deg (f.strict t) = ∫ x, (Ioi t).indicator id x ∂f.law := by
  rw [deg_strict,pair_self,integral_map]
  · rfl
  all_goals first | fun_prop | exact (measurable_snd.indicator (by measurability)).aestronglyMeasurable

structure Spike (f : Score L) (x : L) (N ε : ℝ) : Prop where
  pos : 0 < N
  bounded : f.Bounded
  edge : x = f.strict (-N)
  small : 2*N * (size x - size (f.level N)) ≤ ε

variable {x : L} {N ε : ℝ}

private def err (N : ℝ) (t : ℝ) :=
  (Ioi (-N)).indicator (fun _ => 2*N) t - (Ici N).indicator (fun _ => 2*N) t

private lemma err_mem (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (err N) μ :=
  ((integrable_const _).indicator measurableSet_Ioi).sub
    ((integrable_const _).indicator measurableSet_Ici)

private lemma Spike.err_le (s : Spike f x N ε) :
    ∫ t, err N t ∂f.law ≤ ε := by
  unfold err
  rw [integral_sub ((integrable_const _).indicator measurableSet_Ioi)
    ((integrable_const _).indicator measurableSet_Ici),
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ici,
    setIntegral_const, setIntegral_const,
    law_Ioi, law_Ici, ← sub_smul, smul_eq_mul, mul_comm, ← s.edge]
  exact s.small

lemma Spike.penalty (s : Spike f x N ε) (z) :
    f.deg z + N * dist z x ≤ f.deg x + ε := by
  have hn : -N < N := (neg_neg_of_pos s.pos).trans s.pos
  let μ := f.law
  let ν := (f.restrict z).law
  have h : ν ≤ μ := f.law_restrict_le z
  have hm : Integrable (fun t => t) μ := s.bounded.l1
  let e := (Ioi (-N)).indicator (fun _ => N)
  let m := (Ioi (-N)).indicator (@id ℝ)
  have ie : Integrable e μ := (integrable_const _).indicator measurableSet_Ioi
  have im : Integrable m μ := hm.indicator measurableSet_Ioi

  have hp (t) :
      max (t + N - e t - e t) 0 ≤ m t - e t + err N t := by
    simp only [err,e,m,indicator,mem_Ioi,mem_Ici,id_eq]
    split_ifs <;> apply max_le <;> linarith
  have hi := (integral_mono
    ((((hm.add (integrable_const N)).sub ie).sub ie).mono_measure h)
    (((im.sub ie).add (err_mem μ (N := N))).mono_measure h)
    (fun t => (le_max_left ..).trans (hp t))).trans
    (integral_mono_measure h (.of_forall fun t => (le_max_right ..).trans (hp t))
      ((im.sub ie).add (err_mem μ)))
  have ie' := ie.mono_measure h
  have hn' := hm.mono_measure h
  rw [integral_sub' ((hn'.add (integrable_const N)).sub ie') ie',
    integral_sub' (hn'.add (integrable_const N)) ie',
    integral_add' hn' (integrable_const N),
    integral_const, integral_add' (im.sub ie) (err_mem μ), integral_sub' im ie] at hi

  dsimp only [μ,ν,m,e] at hi
  rw [← own, integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Ioi, setIntegral_const,setIntegral_const,
    law_univ,law_Ioi,law_Ioi,strict_restrict,
    size_Iic, size_Iic, coe_restrictMap, ← s.edge] at hi

  change f.deg z + size z * N - size (x ⊓ z) * N - size (x ⊓ z) * N ≤
    f.deg x - size x * N + _ at hi
  rw [dist_comm,LengthLattice.dist_eq]
  linarith only [hi,s.err_le,congrArg (· * N) (size_inf_add_size_sup x z)]

lemma Spike.cross (s : Spike f x N ε)
    (ha : const (-N) ≤ p) (hb : p ≤ const N) :
    (p ⊔ f).trace - (f ⊔ 0).trace ≤ p.trace - p.deg x + ε := by
  have hp : p.Bounded := ⟨_,_,ha,hb⟩
  have u := s.bounded.l1.fst p
  have v := hp.l1.snd f
  have ie := (err_mem (N := N) ((f.pair p).map Prod.fst))
  refine le_trans ?_ (add_le_add le_rfl s.err_le)
  rw [s.edge,deg_strict,sup_comm,zero_eq,trace,trace,trace,
    law_sup,law_sup_const, ← f.pair_fst p, ← f.pair_snd p]
  rw [integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) ie.aestronglyMeasurable]

  have i₁ : Integrable (fun z => max z.1 z.2) (f.pair p) := u.sup v
  have i₂ : Integrable (fun z => max z.1 0) (f.pair p) := u.sup (integrable_const _)
  have i₃ := v.indicator (show MeasurableSet {z : ℝ × ℝ | -N < z.1} by measurability)
  have i₄ : Integrable (fun z => err N z.1) (f.pair p) := ie.comp_measurable measurable_fst
  rw [← integral_sub i₁ i₂, ← integral_sub' v i₃, ← integral_add (v.sub i₃) i₄]

  refine integral_mono_ae (i₁.sub i₂) ((v.sub i₃).add i₄) ?_
  have hr := ((const_le_iff_ae ..).mp ha).and ((le_const_iff_ae ..).mp hb)
  rw [← f.pair_snd] at hr
  filter_upwards [ae_of_ae_map (by fun_prop) hr] with z hz
  simp only [Pi.sub_apply, err, indicator, _root_.Set.mem_ofPred, mem_Ioi, mem_Ici]
  rw [sub_le_iff_le_add]
  split_ifs <;> apply max_le <;>
    linarith [hz.1,hz.2,s.pos,le_max_left z.1 0,le_max_right z.1 0]

end

private lemma spike {L : Type} [CompleteLattice L] [MetricSpace L]
    [LengthLattice L] [CompleteSpace L] {g : Score L}
    (hg : g.Bounded) (t) {N ε} (hN : 0 < N) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] t, Spike
      (((g.shift (-t)).scale (2*N/(s-t))).shift (-N)) (g.strict t) N ε := by
  have h := ((size_right g t).const_sub (size (g.strict t))).const_mul (2*N)
  rw [sub_self,mul_zero] at h
  filter_upwards [self_mem_nhdsWithin,h.eventually (ge_mem_nhds hε)] with s hs he
  have hc : 0 < 2*N/(s-t) := div_pos (by positivity) (sub_pos.mpr hs)
  refine ⟨hN,((hg.shift _).scale _).shift _,?_,?_⟩
  · simp [strict_scale _ hc]
  · rw [level_shift, level_scale _ hc, level_shift]
    have heq : (N - -N) / (2*N/(s-t)) - -t = s := by
      rw [div_div_eq_mul_div]
      field_simp
      ring
    rwa [heq]

variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
  [∀ n, LengthLattice (Y n)] [∀ n, CompleteSpace (Y n)]
variable {u : Ultrafilter ℕ} {π : Plate u} {M : Microscope Y π}
  {h : ∀ n, X n → WithTop ℝ}
  {G : ∀ n, Score (X n) → Score (Y n)} {k : ∀ n, Y n → WithTop ℝ}
variable {D : Base u h} {F : M.Frame G k}
  {p f : ∀ n, Score (X n)}
  {x : D.T} {y : F.T} {N ε : ℝ}

lemma Match.spikes (hm : Match D F x y) (hN : 0 < N) (hε : 0 < ε) :
    ∃ f, Agrees D F f ∧ Spike (D.record f) x N ε ∧ Spike (F.record f) y N ε := by
  obtain ⟨g,t,hg,rfl,rfl⟩ := hm
  obtain ⟨s, hs, h₁, h₂⟩ := (Eventually.and (self_mem_nhdsWithin (s := Ioi t))
    ((spike (D.bounded hg.uniform) t hN hε).and (spike (F.bounded hg.uniform) t hN hε))).exists
  have hc : 0 ≤ 2*N/(s-t) := div_nonneg (by positivity) (sub_pos.mpr hs).le
  refine ⟨_,((hg.shift (-t)).scale hc).shift (-N), ?_⟩
  have hu := hg.uniform
  rw [record_shift _ ((hu.shift _).scale _), record_shift _ ((hu.shift _).scale _),
    record_scale _ (hu.shift _), record_scale _ (hu.shift _), record_shift _ hu, record_shift _ hu]
  exact ⟨h₁,h₂⟩

lemma Match.cross (hm : Match D F x y) (hp : Uniform u p) :
    (F.record p ⊓ 0).trace ≤ (D.record p).trace - (D.record p).deg x := by
  obtain ⟨N,hN,ha,hb⟩ := symmetric (D.bounded hp)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f,hf,s,_⟩ := hm.spikes hN hε
  have h := Frame.cross D F hp hf.uniform 0
  have he : (F.record f ⊔ const 0).trace = (D.record f ⊔ const 0).trace := by
    simp [trace,law_sup_const,hf.law]
  rw [he,zero_mul,sub_zero, ← zero_eq] at h
  exact (le_sub_iff_add_le.mpr h).trans (s.cross ha hb)

/-! ### Abstract adjusted value and master inequality -/

/-- Lipschitz charge and nonnegative cost. -/
structure Potential (F : M.Frame G k) where
  nonneg : ∀ n y, 0 ≤ k n y
  j : F.T → ℝ
  bot : j ⊥ = 0
  L : ℝ
  lip : ∀ y z, j y - j z ≤ L * dist y z

namespace Potential

variable (K : Potential F)

lemma bound (y) : K.j y ≤ K.L * size y := by
  simpa [K.bot,LengthLattice.dist_eq] using K.lip y ⊥

lemma zero (hL : K.L = 0) (y) : K.j y = 0 := by
  refine le_antisymm ?_ ?_
  · simpa [hL] using K.bound y
  · simpa [hL,K.bot] using K.lip ⊥ y

/-- Response inequality at all strikes. -/
@[expose] def Master (a r : Score F.T) : Prop :=
  ∀ y d, F.Good k y d → ∀ t : ℝ,
    ∃ z e, y ⊓ r.strict t ≤ z ∧ z ≤ y ⊓ r.level t ∧ F.Good k z e ∧
      e - (a.deg z + K.j z) + t * size z ≤
        d - (a.deg y + K.j y) + (r ⊓ const t).deg y

variable {K} {a r : Score F.T} {d : ℝ}

lemma Master.lower (m : K.Master a r) (hr : r.Bounded)
    (hy : F.Good k y d) :
    - r.deg y ≤ d - (a.deg y + K.j y) := by
  obtain ⟨_,b,_,hb⟩ := hr
  obtain ⟨t,ht⟩ := exists_gt b
  obtain ⟨z,e,_,hz,he,h⟩ := m _ _ hy t
  obtain rfl : z = ⊥ := bot_unique
    ((hz.trans inf_le_right).trans (level_bot_of_lt hb ht).le)
  rw [deg_bot,K.bot,size_bot,inf_eq_left.mpr (hb.trans (const_mono ht.le))] at h
  linarith only [h,he.nonneg K.nonneg]

private lemma good_top (F : M.Frame G k) : F.Good k ⊤ 0 :=
  ⟨⊤,TopHomClass.map_top _,F.sharp.cost⟩

lemma Master.full (m : K.Master a r) (hr : r.Bounded) :
    a.trace + K.j ⊤ ≤ r.trace := by
  have h := m.lower hr (good_top F)
  rw [deg_top, deg_top] at h
  linarith only [h]

/-- A witness of minimality for h-q. -/
structure Low (K : Potential F) (a : Score F.T) (I : ℝ) : Prop where

  le : ∀ z e, F.Good k z e → I ≤ e - (a.deg z + K.j z)
  attain : ∃ z e, F.Good k z e ∧ e - (a.deg z + K.j z) ≤ I

private lemma balance (hr : r.Bounded) :
    (r ⊓ 0).trace - r.trace = -(r ⊔ 0).trace := by
  have h := trace_sup_add_inf hr.l1 .zero
  rw [trace_zero] at h
  linarith only [h]

lemma Master.low (m : K.Master a r) (hr : r.Bounded)
    (eq : a.trace + K.j ⊤ = r.trace) :
    K.Low a (-(r ⊔ 0).trace) := by
  constructor
  · intro z e he
    refine le_trans (neg_le_neg ?_) (m.lower hr he)
    have h₁ := deg_mono hr.l1 (hr.l1.sup .zero) le_sup_left z
    have h₂ := deg_sub_le .zero (hr.l1.sup .zero) le_sup_right z
    rw [show (0 : Score F.T).deg z = 0 by simp [zero_eq],trace_zero] at h₂
    linarith only [h₁,h₂]
  · obtain ⟨z,e,_,_,he,h⟩ := m _ _ (good_top F) 0
    refine ⟨_,_,he,?_⟩
    rw [deg_top,eq,deg_top, ← zero_eq] at h
    rw [← balance hr]
    linarith only [h]

lemma strict (K : Potential F)
    (h : ∀ N ε : ℝ, 0 < N → 0 < ε →
      ∃ a I, K.Low a I ∧ Spike a y N ε ∧
        I ≤ d - a.deg y) :
    F.Good k y (d + K.j y) := by
  apply Film.Good.closed
  intro ε hε
  let c := d + K.j y + ε/2
  obtain ⟨N,hN⟩ := exists_gt (max 0 (max K.L (K.L + c/ε)))
  obtain ⟨hp,hL,hb⟩ : 0 < N ∧ K.L < N ∧ K.L + c/ε < N := by simpa using hN
  obtain ⟨a,I,m,s,hs⟩ := h N _ hp (half_pos hε)
  obtain ⟨z,e,he,hw⟩ := m.attain
  have hz : e + (N-K.L) * dist z y ≤ c := by
    dsimp [c]
    linarith only [hw,hs,s.penalty z,K.lip z y]
  refine ⟨z,?_,he.mono ((le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr hL.le) dist_nonneg)).trans hz)⟩
  have hc : c < (N-K.L) * ε := (div_lt_iff₀ hε).mp (lt_sub_iff_add_lt'.mpr hb)
  exact lt_of_mul_lt_mul_left
    (((le_add_of_nonneg_left (he.nonneg K.nonneg)).trans hz).trans_lt hc)
    (sub_nonneg.mpr hL.le)

end Potential

lemma trace_le (D : Base u h) (F : M.Frame G k) (hp : Uniform u p) :
    (F.record p).trace ≤ (D.record p).trace := by
  have h := Frame.cross D F hp hp 0
  rw [sup_idem,zero_mul,sub_zero,← zero_eq] at h
  linarith only [h,Potential.balance (F.bounded hp)]

/-- A master response can be synchronized and has the right primary
trace bound. -/
structure Coupled (J : Potential D) (K : Potential F) : Prop where
  top : J.j ⊤ = K.j ⊤
  response : ∀ f {A}, 0 ≤ A → Box f (-A) A →
    ∃ p, Uniform u p ∧
      (D.record p).trace ≤ (D.record f).trace + J.j ⊤ ∧
      J.Master (D.record f) (D.record p) ∧
      K.Master (F.record f) (F.record p)

namespace Coupled

variable {J : Potential D} {K : Potential F}

lemma respond (c : Coupled J K) (hf : Uniform u f) :
    ∃ p, Uniform u p ∧
      (D.record p).trace ≤ (D.record f).trace + J.j ⊤ ∧
      J.Master (D.record f) (D.record p) ∧
      K.Master (F.record f) (F.record p) := by
  obtain ⟨g,A,he,hA,hg⟩ := uniform_patch hf
  rw [D.record_congr he,F.record_congr he]
  exact c.response g hA hg

lemma compare (c : Coupled J K) (hf : Agrees D F f) (hm : Match D F x y) :
    ∃ I I', J.Low (D.record f) I ∧ K.Low (F.record f) I' ∧ I ≤ I' ∧
      ∀ d, D.Good h x d → I' ≤ d - ((D.record f).deg x + J.j x) := by
  obtain ⟨p,hp,ht,m,m'⟩ := c.respond hf.uniform
  have b := D.bounded hp
  have b' := F.bounded hp
  have eq : (D.record f).trace + J.j ⊤ = (F.record f).trace + K.j ⊤ :=
    congrArg₂ (· + ·) hf.trace c.top
  have e := trace_le D F hp
  have e' := m'.full b'
  have same := le_antisymm e ((ht.trans eq.le).trans e')
  refine ⟨_,_,m.low b (le_antisymm (m.full b) ht),
    m'.low b' (le_antisymm e' (e.trans (ht.trans eq.le))), ?_,?_⟩
  · exact neg_le_neg (call_le D F hp 0)
  · intro d hx
    refine le_trans ?_ (m.lower b hx)
    rw [← Potential.balance b',same]
    linarith only [hm.cross hp]

theorem adjusted (c : Coupled J K) (hm : Match D F x y) (d) :
    D.Good h x (d + J.j x) ↔ F.Good k y (d + K.j y) := by
  constructor
  · intro hx
    apply K.strict
    intro N ε hN hε
    obtain ⟨f,hf,s,t⟩ := hm.spikes hN hε
    obtain ⟨I,I',m,m',le,le'⟩ := c.compare hf hm
    refine ⟨_,_,m',t,?_⟩
    have he : (D.record f).deg x = (F.record f).deg y := by
      rw [s.edge,t.edge,own,own,hf.law]
    linarith only [he,le' _ hx]
  · intro hy
    apply J.strict
    intro N ε hN hε
    obtain ⟨f,hf,s,t⟩ := hm.spikes hN hε
    obtain ⟨I,I',m,m',le,le'⟩ := c.compare hf hm
    refine ⟨_,_,m,s,?_⟩
    have he : (D.record f).deg x = (F.record f).deg y := by
      rw [s.edge,t.edge,own,own,hf.law]
    linarith only [he,le,m'.le _ _ hy]

end Coupled

@[expose] def Heights (D : Base u h) (F : M.Frame G k) : Prop :=
  ∀ x y, Match D F x y → ∀ d, D.Good h x d ↔ F.Good k y d

namespace Coupled

variable {J : Potential D} {K : Potential F}

theorem heights (c : Coupled J K) (hJ : J.L = 0) (hK : K.L = 0) : Heights D F := by
  intro x y hm d
  simpa [J.zero hJ,K.zero hK] using c.adjusted hm d

private lemma unique_shift {P : ℝ → Prop} {a b}
    (hp : ∀ d, P (d+a) ↔ P (d+b)) (hne : ∃ d, P d)
    (hb : ∀ d, P d → 0 ≤ d) : a = b := by
  let s := _root_.Set.ofPred P
  have h : BddBelow s := ⟨0,fun d => hb d⟩
  have h₁ : sInf s + a - b ≤ sInf s := by
    refine le_csInf hne fun d hd => ?_
    have hp' : P ((d-a)+b) := (hp _).mp (by rwa [sub_add_cancel])
    linarith only [csInf_le h hp']
  have h₂ : sInf s + b - a ≤ sInf s := by
    refine le_csInf hne fun d hd => ?_
    have hp' : P ((d-b)+a) := (hp _).mpr (by rwa [sub_add_cancel])
    linarith only [csInf_le h hp']
  linarith only [h₁,h₂]

theorem charge (c : Coupled J K) (ht : Heights D F) (hm : Match D F x y) {d}
    (hx : D.Good h x d) : J.j x = K.j y :=
  unique_shift (fun _ => (c.adjusted hm _).trans (ht _ _ hm _).symm)
    ⟨d,hx⟩ (fun _ hd => hd.nonneg J.nonneg)

end Coupled
end BSD.H.Restrict.Microscope.Frame

end OAI.NumberTheory.BirchSwinnertonDyer
