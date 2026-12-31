module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.ContactRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Probe
public import OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe.Assay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Far.Slice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Horizon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GraphRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Sequence

/-! # Graph assay via cross-rank continuity; reflection without horizon -/

@[expose] public section
noncomputable section

/-! ### RankGate -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}

open Filter Topology TimeGroup Ground

variable {p : Setoid (Fin 2)}
local notation "B₂" => g.stage (two G.Z p)
local notation "R₂" => g.Chart (two G.Z p)

namespace OperatorRules

variable [s.Play g.model]

private theorem depth_near_one (q : A.Pt) {w} (h : s.rat w) (r : s.rank (w-1) < 1) :
    s.depth q w ≤ 0 := by
  by_contra! hd
  have hw : s.StrictAt q w := ⟨h,hd.le⟩
  have i : s.StrictAt q 1 := s.clear_one.strictAt q
  have z := s.rank_tan_le (hw.sub i)
  rw [s.tan_sub hw i,s.tan_one,s.tan_eq_zero h hd,zero_sub,s.rank_neg,s.rank_one] at z
  exact r.not_ge z

theorem rank_gate (h : g.OperatorRules s)
    {d : R₂} {U} (hd : g.Denom U (g.op₂ d))
    {x y} (out : U (x / y) = 0) (χ : G.Pt)
    {w} (hw : s.rat w) (r : s.rank (w - g.read₂ x y d) < 1) :
    s.depth (A.inc χ) w ≤ G.D U x y χ := by
  obtain ⟨z,_,zd,p⟩ := h.pole hd x y out
  have rz : s.rank (z * w - 1) < 1 := by
    rw [← zd, ← mul_sub]
    exact (s.mul.rank_right ..).trans_lt r
  have k := (s.mul.depth (A.inc χ) p.rat hw).trans (depth_near_one _ (s.mul.rat p.rat hw) rz)
  apply EReal.sub_nonpos.mp
  rw [sub_eq_add_neg,add_comm]
  exact (add_le_add_left (p.depth χ) _).trans k

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules

/-! ### FarLimit -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Far

open Filter Topology TimeGroup

variable {G : Ground} [G.Places]

theorem dur_pos' (f : G.Far) (x) : (0 : EReal) < f.duration x :=
  EReal.coe_pos.mpr (f.duration_pos x)

theorem le_div {f : G.Far} {x : G.Z} {t : ℝ} {b : EReal} :
    t ≤ b / ↑(f.duration x) ↔ ↑(f.duration x * t) ≤ b := by
  rw [EReal.le_div_iff_mul_le (f.dur_pos' _) (EReal.coe_ne_top _), EReal.coe_mul,mul_comm]

theorem lt_div {f : G.Far} {x : G.Z} {t : ℝ} {b : EReal} :
    t < b / ↑(f.duration x) ↔ ↑(f.duration x * t) < b :=
  lt_iff_lt_of_le_iff_le (by
    rw [EReal.div_le_iff_le_mul (f.dur_pos' _) (EReal.coe_ne_top _), EReal.coe_mul])


theorem duration_stable (x : G.Z) {t u : ℝ} (h : t < u) :
    ∀ᶠ y in 𝓝 x, ∀ f : G.Far, f.duration x * t < f.duration y * u := by
  have c : Continuous (fun y : G.Z => scale y * u) := continuous_scale.mul continuous_const
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds
    (mul_lt_mul_of_pos_left h (scale_pos x)))] with y hy f
  rw [duration,duration,mul_assoc,mul_assoc]
  exact mul_lt_mul_of_pos_left hy (farWeight_pos _)

open scoped ENNReal

theorem coe_div_ofReal (a : ℝ≥0∞) {d : ℝ} (h : 0 < d) :
    (↑(a / ENNReal.ofReal d) : EReal) = a / (d : EReal) := by
  symm
  rw [EReal.div_eq_iff (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (EReal.coe_pos.mpr h).ne']
  rw [show (d:EReal) = ENNReal.ofReal d by rw [EReal.coe_ennreal_ofReal,max_eq_left h.le]]
  rw [← EReal.coe_ennreal_mul, ENNReal.div_mul_cancel
    (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top]

theorem tendsto_contact [G.CalibrationRules] {U : Pattern G.Z} (c : Continuous U) (x) :
    Tendsto (fun f : G.Far => (G.D U (x/f.jump) 1 f.pt : EReal) / (f.duration x : EReal))
      (comap prime cofinite) (𝓝 ↑(U x)) := by
  simpa only [coe_div_ofReal _ (duration_pos ..), EReal.coe_ennreal_ofReal,
    max_eq_left (U.nonneg x)] using EReal.tendsto_coe_ennreal.mpr (CalibrationRules.far c x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Far

/-! ### FarProbe -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}

open Filter Topology TimeGroup Ground

variable {p : Setoid (Fin 2)}
local notation "B₂" => g.stage (two G.Z p)
local notation "R₂" => g.Chart (two G.Z p)
variable [G.Places] {γ : Ultrafilter G.Far}

def farProbe (g : Game G k) (γ : Ultrafilter G.Far) :
    DepthProbe G.Z (g.Chart (two G.Z p)) where
  ν x a := Ground.farOrder γ g.depth (g.op₂ a) x

abbrev look (g : Game G k) (x : G.Z) (f : G.Far) :
    g.Chart (two G.Z p) →ₐ[k] g.R := g.read₂ (x/f.jump) 1

theorem tendsto_farProbe (x) (a : R₂) :
    Tendsto (fun f : G.Far => g.depth f.pt (g.look x f a) / f.duration x)
      γ (𝓝 ((g.farProbe γ).ν x a)) :=
  Ground.tendsto_farOrder γ g.depth (g.op₂ a) x

namespace OperatorRules

variable (h : g.OperatorRules s)
include h

theorem tends (x) (a : R₂) :
    Tendsto (fun f : G.Far => s.depth (A.inc f.pt) (g.look x f a) / f.duration x)
      γ (𝓝 ((g.farProbe γ).ν x a)) := by
  simpa only [h.depth] using tendsto_farProbe (γ:=γ) x a

variable [s.Play g.model]

theorem limit (γ : Ultrafilter G.Far) :
    (g.farProbe γ).Limit (fun x f => (B₂).probe ![x/f.jump,1] s)
      γ.toFilter Far.pt Far.duration where
  pos := Far.duration_pos
  tends := h.tends
  base _ _ := (B₂).probe_law _ _ (fun _ => h.strict ..)

theorem copies (γ : Ultrafilter G.Far)
    {l r : (B₂).Rows} (d : ∀ i j, l i ≠ r j) :
    (g.farProbe γ).Copies ((B₂).rowHom l) ((B₂).rowHom r) :=
  (h.limit γ).copies fun _ _ => (B₂).probe_copies _ _ (fun _ => h.strict ..) d

theorem rank_gate_far {a : R₂} {U} (hd : g.Denom U (g.op₂ a)) (x) :
    ∀ᶠ f in Far.escape G, ∀ w, s.rat w → s.rank (w - g.look x f a) < 1 →
      s.depth (A.inc f.pt) w ≤ G.D U (x/f.jump) 1 f.pt := by
  filter_upwards [Far.eventually_out (s:={x}) isCompact_singleton U.isCompact]
    with f hf w hw r
  exact h.rank_gate hd (by rw [div_one]; exact Pattern.of_notMem (hf x rfl)) _ hw r

end OperatorRules

variable [G.CalibrationRules]

theorem farProbe_lower (esc : γ.toFilter ≤ Far.escape G)
    {a : R₂} {U : Pattern G.Z} (c : Continuous U) (i : G.Tests g.depth U (g.op₂ a)) (x) :
    U x ≤ (g.farProbe γ).ν x a :=
  le_of_tendsto_of_tendsto' ((Far.tendsto_contact c x).mono_left esc) (tendsto_farProbe ..)
    (fun f => EReal.div_le_div_right_of_nonneg (f.dur_pos' _).le ((i _ _).depth _))

theorem OperatorRules.farProbe_upper [s.Play g.model]
    (h : g.OperatorRules s) (esc : γ.toFilter ≤ Far.escape G)
    {a : R₂} {U : Pattern G.Z} (c : Continuous U) (d : g.Denom U (g.op₂ a)) (x) :
    (g.farProbe γ).ν x a ≤ U x := by
  refine le_of_tendsto_of_tendsto (h.tends ..) ((Far.tendsto_contact c x).mono_left esc)
    (esc (Eventually.mono (h.rank_gate_far d x) fun f hf => ?_))
  exact EReal.div_le_div_right_of_nonneg (f.dur_pos' _).le
    (hf _ (h.strict _ _).rat (by rw [sub_self,s.rank_zero]; exact zero_lt_one))

end OAI.NumberTheory.Langlands.FundamentalCurve.Game

/-! ### FarCross -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}

open Filter Topology TimeGroup Ground

variable {p : Setoid (Fin 2)}
local notation "B₂" => g.stage (two G.Z p)
local notation "R₂" => g.Chart (two G.Z p)
variable [G.Places] {γ : Ultrafilter G.Far}

namespace OperatorRules
variable (h : g.OperatorRules s)
include h

private theorem near (b : R₂) (x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ f : G.Far, s.rank (g.look y f b - g.look x f b) < ε := by
  let z (y : G.Z) : Fin 2 → G.Z := ![y/x,1]
  have c : Continuous z := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_id'.div' continuous_const
    · exact continuous_const
  have e : z x = 1 := by
    ext i : 1
    fin_cases i
    · exact div_self' x
    · rfl
  have t := c.tendsto x
  rw [e] at t
  filter_upwards [t.eventually ((h.read b).uc ε he)] with y hy f
  have e' : z y * ![x/f.jump,1] = ![y/f.jump,1] := by
    ext i : 1
    fin_cases i
    · exact div_mul_div_cancel ..
    · exact mul_one _
  specialize hy ![x/f.jump,1]
  rw [e'] at hy
  exact hy

theorem low_depth {x : G.Z} {I : Ideal (R₂)} {t : ℝ}
    (i : t < (g.farProbe γ).low x I) {a} (ha : a ∈ I) :
    ∀ᶠ f in γ.toFilter,
      ↑(f.duration x * t) < s.depth (A.inc f.pt) (g.look x f a) := by
  have hx := i.trans_le ((g.farProbe γ).low_le x ha)
  filter_upwards [(h.tends x a).eventually (eventually_gt_nhds hx)] with _ hz
  exact Far.lt_div.mp hz

variable [s.Play g.model]
variable {I J : Ideal (g.Chart (two G.Z p))}

private theorem cross_aux (x) (u v : ℝ) (ip : u < (g.farProbe γ).low x I)
    {d : R₂} (hd : d ∈ (I * J : Ideal (R₂))) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝 x, v < (g.farProbe γ).low y J →
        ∀ᶠ f in γ.toFilter, ∃ w, s.rat w ∧ s.rank (w - g.look x f d) < ε ∧
          (↑(f.duration x * u) : EReal) + ↑(f.duration y * v) ≤ s.depth (A.inc f.pt) w := by
  refine Submodule.mul_induction_on hd ?_ ?_
  · intro a ha b hb ε he
    filter_upwards [h.near b x he] with y hy jq
    filter_upwards [h.low_depth ip ha,h.low_depth jq hb] with f hf kf
    have ra : s.rat (g.look x f a) := (h.strict _ _).rat
    have rb : s.rat (g.look y f b) := (h.strict _ _).rat
    refine ⟨_,s.mul.rat ra rb,?_, (add_le_add hf.le kf.le).trans (s.mul.depth _ ra rb)⟩
    rw [map_mul,← mul_sub]
    exact (s.mul.rank_right ..).trans_lt (hy f)
  · intro a b p q ε he
    filter_upwards [p _ (half_pos he),q _ (half_pos he)] with y py qy jq
    filter_upwards [py jq, qy jq] with f pf qf
    obtain ⟨_,r,l,k⟩ := pf
    obtain ⟨_,r',l',k'⟩ := qf
    refine ⟨_,s.rat_add r r',?_, (le_min k k').trans (s.depth_add _ r r')⟩
    rw [map_add,add_sub_add_comm]
    exact (s.rank_add ..).trans_lt ((add_lt_add l l').trans_eq (add_halves ε))

variable [G.CalibrationRules]

/-- Two-point lower bound on every outer profile for a denominator
belonging to the ideal product. Threshold version. -/
theorem cross (esc : γ.toFilter ≤ Far.escape G) {x : G.Z} {u t v : ℝ}
    (ip : u < (g.farProbe γ).low x I) (tv : t < v)
    {d} (hd : d ∈ I * J) {U : Pattern G.Z} (c : Continuous U) (z : g.Denom U (g.op₂ d)) :
    ∀ᶠ y in 𝓝 x, v < (g.farProbe γ).low y J → u+t ≤ U x := by
  filter_upwards [h.cross_aux x u v ip hd 1 one_pos, Far.duration_stable x tv] with y w r jq
  apply EReal.coe_le_coe_iff.mp
  refine ge_of_tendsto ((Far.tendsto_contact c x).mono_left esc) ?_
  filter_upwards [w jq, esc (h.rank_gate_far z x)] with f wf e
  obtain ⟨_,rw,rw',k⟩ := wf
  apply Far.le_div.mpr
  rw [mul_add,EReal.coe_add]
  exact (add_le_add_right (EReal.coe_le_coe (r f).le) _).trans (k.trans (e _ rw rw'))

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules

/-! ### FarAssay -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}

open Filter Topology TimeGroup Ground

variable {p : Setoid (Fin 2)}
local notation "B₂" => g.stage (two G.Z p)
local notation "R₂" => g.Chart (two G.Z p)
variable [G.Places] {γ : Ultrafilter G.Far}

variable [G.CalibrationRules] [g.GraphRules]
variable (esc : γ.toFilter ≤ Far.escape G)
include esc

theorem farProbe_pass {f : R₂} {a} (hf : f ∈ g.graphIdeal p a) :
    (g.farProbe γ).Pass a f := by
  obtain ⟨_,e,t⟩ := GraphRules.mem_iff.mp hf
  exact DepthProbe.pass_of_envelope _ e (farProbe_lower esc e.cutoff.continuous t)

namespace OperatorRules
variable (h : g.OperatorRules s) [s.Play g.model]
include h

theorem tight (a x) : (g.farProbe γ).low x (g.graphIdeal p a) = a x := by
  obtain ⟨c⟩ := GraphRules.exists_chain (g:=g) p a
  apply le_antisymm
  · refine ge_of_tendsto (EReal.tendsto_coe.mpr (c.tightens.tendsto x))
      (.of_forall (fun n => ?_))
    exact ((g.farProbe γ).low_le x (c.mem n)).trans
      (h.farProbe_upper esc (c.gate n).outer.cutoff.continuous (c.gate n).denom _)
  · exact DepthProbe.le_low _ |>.mpr fun _ hf =>
      (farProbe_pass esc hf).le (h.limit γ).law _

theorem outside {a : Pattern G.Z} {x} (hx : x ∉ a.carrier) :
    ∃ f ∈ g.graphIdeal p a, (g.farProbe γ).ν x f ≤ 0 := by
  obtain ⟨c⟩ := GraphRules.exists_chain (g:=g) p a
  obtain ⟨n,i⟩ := (c.tightens.eventually_notMem hx).exists
  exact ⟨_,c.mem n,(h.farProbe_upper esc (c.gate n).outer.cutoff.continuous
    (c.gate n).denom x).trans (by rw [Pattern.of_notMem i,EReal.coe_zero])⟩

theorem graph_reflects {a b} (le : g.graphIdeal p b ≤ g.graphIdeal p a) : a ≤ b := by
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · by_contra n
    obtain ⟨_,hf,i⟩ := h.outside (p:=p) esc n
    exact ((farProbe_pass esc (le hf)).lt hx).not_ge (i.trans (EReal.coe_nonneg.mpr (a.nonneg x)))
  · have i := (g.farProbe γ).antitone x le
    rwa [h.tight esc,h.tight esc,EReal.coe_le_coe_iff] at i

theorem graph_reads (e : g.Horizon γ) :
    (g.farProbe γ).Reads (g.graphIdeal p) where
  toLaw := (h.limit γ).law
  tight := h.tight esc
  outside := h.outside esc
  mem := by
    refine ⟨farProbe_pass esc,fun i => GraphRules.mem_iff.mpr ?_⟩
    obtain ⟨_,k,j⟩ := i.envelope
    exact ⟨_,k,(e.criterion _ k.cutoff).mpr (j.le (h.limit γ).law)⟩

theorem graph_factors : (g.farProbe γ).Factors (g.graphIdeal p) := by
  intro a _ I J eq b c i j add x r cr
  obtain ⟨t,ct,tr⟩ := exists_between cr
  obtain ⟨v,tv,vr⟩ := exists_between tr
  have lt : a x - t < b x := by rw [sub_lt_iff_lt_add,←add]; exact add_lt_add_right ct _
  obtain ⟨u,k,ub⟩ := exists_between lt
  obtain ⟨ch⟩ := GraphRules.exists_chain (g:=g) p a
  obtain ⟨n,q⟩ := ((ch.tightens.tendsto x).eventually
    (eventually_lt_nhds (sub_lt_iff_lt_add.mp k))).exists
  have ip : u < (g.farProbe γ).low x I := by rw [i]; exact EReal.coe_lt_coe ub
  filter_upwards [h.cross esc ip tv (eq.ge (ch.mem n))
    (ch.gate n).outer.cutoff.continuous (ch.gate n).denom] with y hy
  by_contra! w
  exact q.not_ge (hy ((EReal.coe_lt_coe (vr.trans_le w)).trans_eq (j y).symm))

theorem graph_assay (e : g.Horizon γ) {l r : (B₂).Rows} (d : ∀ i j, l i ≠ r j) :
    (g.farProbe γ).Assay (g.graphIdeal p) ((B₂).rowHom l) ((B₂).rowHom r) where
  toReads := h.graph_reads esc e
  toCopies := h.copies γ d
  splices := (B₂).splices d
  factors := h.graph_factors esc

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
