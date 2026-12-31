module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.DoubleOrders
public import OAI.NumberTheory.Langlands.FundamentalCurve.Single
public import OAI.NumberTheory.Langlands.FundamentalCurve.Native
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Sequence

/-! # Incidence; unary descent using tube tangent separation -/

@[expose] public section
noncomputable section

/-! ### Transverse -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2

open Sites Filter Topology Ground

variable {x y : G.Z}

theorem read_diag (r : g.Plan (pairDiag x y)) (a : g.Chart C₂) :
    g.read 1 (g.map r a) = g.model.move ((g.subst _).wireMove r) (g.read₂ x y a) := by
  have e : (pairDiag x y).act 1 = ![x,y] := by
    rw [pairDiag,pair_act]
    change ![x*1,y*1] = _
    rw [mul_one,mul_one]
  rw [read_map,e]

namespace OperatorRules

variable [s.Play g.model] (h : g.OperatorRules s)
include h

theorem depth_diag (r : g.Plan (pairDiag x y)) (a) (q : G.Pt) :
    s.depth (A.inc q) (g.read 1 (g.map r a)) = g.depth q (g.read₂ x y a) := by
  rw [read_diag,h.depth]
  exact (s.pres_move _).depth _ (h.strict _ _).rat

theorem dvd_diag (r : g.Plan (pairDiag x y)) {U} {d : g.Chart C₂}
    (hd : g.Denom U (g.op₂ d)) (out : U (x/y) = 0)
    {f : g.Chart C₁} {a : G.Pt → ℝ}
    (dep : ∀ q, a q ≤ s.depth (A.inc q) (g.read 1 f))
    (low : ∀ q, (G.D U x y q : EReal) ≤ a q) :
    g.map r d ∣ f := by
  obtain ⟨z,left,right,P⟩ := h.pole hd x y out
  let m := g.model.move ((g.subst _).wireMove r)

  let j : g.Rˣ := ⟨m (g.op₂ d x y), m z,
    by rw [← map_mul,left,map_one], by rw [← map_mul,right,map_one]⟩
  refine h.single_stage.dvd (g:=j) (read_diag r d) ?_
  change s.Strict (m z * g.read 1 f)
  have rm : s.rat (m z) := (s.pres_move _).rat_iff.mpr P.rat
  refine ⟨s.mul.rat rm (h.strict f _).rat, fun p => ?_⟩
  refine le_trans ?_ (s.mul.depth p rm (h.strict f 1).rat)
  have e : s.depth p (m z) = s.depth p z := (s.pres_move _).depth p P.rat
  rw [e]
  by_cases hy : p ∈ Set.range A.inc
  · obtain ⟨q,rfl⟩ := hy
    refine le_trans ?_ (add_le_add ((EReal.neg_le_neg_iff.mpr (low q)).trans (P.depth q)) (dep q))
    rw [← EReal.coe_neg,← EReal.coe_add,neg_add_cancel,EReal.coe_zero]
  · exact add_nonneg (P.wandering hy).ok ((h.strict ..).ok p)


variable [G.Places] [G.IntersectionRules]
variable {a : Pattern G.Pt} {b : Pattern G.Z}

theorem diag_pass (r : g.Plan (pairDiag x y))
    (o : x/y ∉ b.carrier) (k : G.Restriction x y b a)
    {d : g.Chart C₂} (sd : G.Soft g.depth b (g.op₂ d)) :
    s.Pass a (g.read 1 (g.map r d)) := by
  obtain ⟨U,e,z⟩ := sd
  intro q hq
  have lt : (a q : EReal) < G.D U x y q := by
    have p := IntersectionRules.margin e o (k.carrier.subset hq)
    rw [← k.height] at p
    simpa only [EReal.coe_ennreal_ofReal,max_eq_left (a.nonneg q)] using
      EReal.coe_ennreal_lt_coe_ennreal_iff.mpr p
  obtain ⟨t,ht,it⟩ := EReal.exists_between_coe_real lt
  have tq := EReal.coe_lt_coe_iff.mp ht
  have c : (ENNReal.ofReal t : EReal) = t := by
    rw [EReal.coe_ennreal_ofReal,max_eq_left ((a.nonneg _).trans tq.le)]
  have l : ENNReal.ofReal t < G.D U x y q :=
    EReal.coe_ennreal_lt_coe_ennreal_iff.mp (c.trans_lt it)
  refine ⟨t,tq, ?_⟩
  filter_upwards [IntersectionRules.lower x y e.cutoff.continuous q _ l] with q' hq'
  rw [h.depth_diag,← c]
  exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hq'.le).trans ((z x y).depth q')


variable [g.GraphRules]

variable [G.Top]

theorem diag_transverse (r : g.Plan (pairDiag x y))
    (o : x/y ∉ b.carrier) (k : G.Restriction x y b a) :
    (g.graphIdeal ⊥ b).map (g.map r) = (g.stage C₁).unaryIdeal 1 s a := by
  refine le_antisymm ?_ ?_
  · exact Ideal.map_le_iff_le_comap.mpr (fun _ hd => Ideal.mem_comap.mpr
      (Shadow.Stage.pass_mem (h.diag_pass r o k (GraphRules.mem_iff.mp hd))))
  refine Ideal.span_le.mpr ?_
  intro f hf
  obtain ⟨U,e,fU⟩ := Scores.Pass.exists_envelope (x:=g.read 1 f) hf
  obtain ⟨F,kF,oF,inc⟩ := IntersectionRules.cofinal o k e
  obtain ⟨c⟩ := GraphRules.exists_chain (g:=g) ⊥ b
  obtain ⟨n,en⟩ := c.cofinal _ kF
  have on : x/y ∉ (c.outer n).carrier := fun w => oF (en.le.1 w)
  have dvd : g.map r (c.gen n) ∣ f := by
    refine h.dvd_diag r (c.gate n).denom (Pattern.of_notMem on)
      (fU.le (h.strict _ _)) (fun q => ?_)
    have l : G.D F x y q ≤ ENNReal.ofReal (U q) := by
      by_cases w : q ∈ G.incidence x y F.carrier
      · exact (inc q w).le
      · rw [IntersectionRules.zero w]
        exact zero_le
    have l' := EReal.coe_ennreal_le_coe_ennreal_iff.mpr ((D_mono en.le.2 x y q).trans l)
    rwa [EReal.coe_ennreal_ofReal,max_eq_left (U.nonneg _)] at l'
  exact Ideal.mem_of_dvd _ dvd (Ideal.mem_map_of_mem _ (c.mem n))

theorem transverse [A.Top] [s.Gates g.model]
    (o : x/y ∉ b.carrier) (k : G.Restriction x y b a) :
    ((g.double ⊥).ord b).restrict (g.diagram.map (pairDiag x y)) =
      (g.single s).ord a := by
  apply g.eq_of_origin
  rw [Display.Eqn.restrict_on,g.double_eval _ (g.plan _),h.single_on,h.diag_transverse _ o k]

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules

/-! ### Back -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2
open Sites Ground CategoryTheory

local notation "L₀" => Label.toOne (coord (free G.Z 2) 0)
local notation "L₁" => Label.toOne (coord (free G.Z 2) 1)
local notation "O" => (Pattern.single (1 : G.Z) 0)

/-- Point ideals on different legs cannot meet along the tube. -/
def Separated (g : Game G k) (s : Scores A g.R) : Prop :=
  ∀ x y : G.Pt, x ≠ y →
    ((g.single s).m {x}).restrict (g.diagram.map L₀) ⊔
    ((g.single s).m {y}).restrict (g.diagram.map L₁) ⊔
    (g.double ⊥).ord O = ⊤

variable [g.GraphRules] {res : Bool}

local notation "F" => g.curve res

omit [g.GraphRules] in
private theorem at_comp {c d : Context G.Z} (I : (g.stack d).Eqn)
    {X : (F).site.Test} (w : (F).idx X ⟶ c) (r : c ⟶ d) :
    (I.restrict (g.diagram.map r)).on ((F).evalObj X w) = I.on ((F).evalObj X (w ≫ r)) :=
  congrArg (fun z => z.on ((F).fiber X)) (g.diagram.eqn_comp I w r).symm

theorem Separated.apart (p : g.Separated s) {X : (F).site.Test} {u v : (F).idx X ⟶ C₁}
    (i : (F).Agree true X u v) :
    Marks.Native.Apart
      (fun a => ((g.single s).ord a).on ((F).evalObj X u))
      (fun a => ((g.single s).ord a).on ((F).evalObj X v)) := by
  have := g.tubeLaw res
  let w := pair (u.label 0) (v.label 0)
  have e : ((g.double ⊥).ord O).on ((F).evalObj X w) = ⊥ :=
    (F).rel_iff.mp (i 0)
  have j₀ : w ≫ L₀ = u := by
    refine hom_ext fun k => ?_
    rw [comp_label,Label.toOne_label,Subst.pull_coord,Subsingleton.elim (α:=Fin 1) k 0]
    rfl
  have j₁ : w ≫ L₁ = v := by
    refine hom_ext fun k => ?_
    rw [comp_label,Label.toOne_label,Subst.pull_coord,Subsingleton.elim (α:=Fin 1) k 0]
    rfl
  intro x y ne
  have h := congrArg (fun z => z.on ((F).evalObj X w)) (p x y ne)
  dsimp only at h
  rw [Display.Eqn.sup_on,e,sup_bot_eq,Display.Eqn.sup_on,
    at_comp _ w L₀,at_comp _ w L₁,j₀,j₁] at h
  exact h

variable [G.Top] [G.Places] [G.OrbitRules] [G.IntersectionRules]

private theorem hit_height (x : G.Pt) (r : ℝ) (hr : 0 < r) :
    ∃ (b : Pattern G.Z) (c : Pattern G.Pt),
      Continuous c ∧ c x = r ∧ 1 / 1 ∉ b.carrier ∧ G.Restriction 1 1 b c := by
  obtain ⟨b,o,f,k⟩ := IntersectionRules.orbit (G:=G) (G.place x) r hr.le
  let S := G.place ⁻¹' {G.place x}
  have sc : IsCompact S := OrbitRules.compact _
  have cl : IsClopen S := ⟨sc.isClosed,OrbitRules.open_fiber _⟩
  let c := Pattern.const S sc ⟨r,hr.le⟩
  have cc (y) (hy : y ∈ S) : c y = r := Set.indicator_of_mem hy (fun _ => r)
  refine ⟨b,c,?_,cc x rfl,by simpa using o,f.symm,fun y => ?_⟩
  · exact continuous_const.indicator (by rw [cl.frontier_eq]; simp)
  · by_cases hy : y ∈ S
    · rw [cc y hy,k _ hy]
    · rw [Pattern.of_notMem (a:=c) hy,
        IntersectionRules.zero (fun h => hy (f.subset h)),ENNReal.ofReal_zero]

namespace OperatorRules

variable [A.Top] [s.Play g.model] [s.Gates g.model] (h : g.OperatorRules s)
include h

private theorem respects (p : g.Separated s) {X : (F).site.Test} {u v : (F).idx X ⟶ C₁}
    (i : (F).Agree true X u v) (a) :
    ((g.single s).ord a).on ((F).evalObj X u) ≤
      ((g.single s).ord a).on ((F).evalObj X v) := by
  refine (h.singleRules.single.native ((F).evalObj X u)).bridge_le
    (h.singleRules.single.native ((F).evalObj X v)) ?_
    (p.apart i) (p.apart ((F).agree_refl ..)) a
  intro x r hr
  obtain ⟨b,c,cc,e,o,k⟩ := hit_height x r hr
  refine ⟨c,cc,e,?_⟩
  dsimp only
  rw [← h.transverse o k,at_comp _ u,at_comp _ v]
  exact g.double_descends res b X _ _ ((F).agree_comp i _)

theorem single_descends (p : g.Separated s) (a) :
    (F).Descends (c:=C₁) ((g.single s).ord a) :=
  fun X _ _ i => le_antisymm (h.respects p i a)
    (h.respects p (((F).agree_equiv true X).symm i) a)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules

/-! ### Leg -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2
open Sites Ground CategoryTheory

local notation "L₀" => Label.toOne (coord (free G.Z 2) 0)
local notation "L₁" => Label.toOne (coord (free G.Z 2) 1)
local notation "O" => (Pattern.single (1 : G.Z) 0)

/-- Specialized form of pencil criterion. -/
def Triple (g : Game G k) (s : Scores A g.R) : Prop :=
  ∀ (I : Ideal (g.Chart C₂)) (f : Fin 3 → g.Chart C₂), (∀ i, f i ∈ I) →
    (∀ (p : (C₂).Pose) (q : A.Pt), ∃ i, IsUnit (s.tan q (g.read p (f i)))) → I = ⊤


namespace OperatorRules
variable (h : g.OperatorRules s) [s.Play g.model] [A.Top]
include h

omit [A.Top] in
/-- Unit tangent specializes after row map. -/
private theorem tan_leg {u : C₂ ⟶ C₁}
    (r : g.Plan u) (x : g.Chart C₁) (p : (C₂).Pose) {z : G.Z}
    (hz : u.act p = fun _ => z) (q : A.Pt) :
    s.tan q (g.read p (g.map r x)) =
      g.model.move ((g.subst _).wireMove r) (s.tan (z • q) (g.read 1 x)) := by
  rw [read_map, (s.pres_move _).tan ((h.strict x _).strictAt q), hz, h.read_single,
    s.tan_tr _ _ ((h.strict x _).strictAt _)]

private theorem leg_gate {u : C₂ ⟶ C₁} (r : g.Plan u)
    {F U} {x : g.Chart C₁} (hx : (g.stage C₁).Gate 1 s F U x)
    {p : (C₂).Pose} {z : G.Z} (hz : u.act p = fun _ => z)
    {q : A.Pt} (n : ¬ IsUnit (s.tan q (g.read p (g.map r x)))) :

    ∃ χ : G.Pt, A.inc χ = q ∧ z • χ ∈ U.carrier := by
  rw [h.tan_leg r x _ hz] at n
  obtain ⟨-,w,e,b,k⟩ := hx
  change g.read 1 x = ↑w at e
  rw [e] at n
  have o : s.StrictAt (z • q) ↑w := e ▸ (h.strict x _).strictAt _
  have t : ¬ 0 ≤ s.depth (z • q) ↑(w⁻¹) := by
    intro le; apply n
    have : IsUnit (s.tan (z • q) ↑w) :=
      (s.strictAt_inv_iff o).mp ⟨(s.unit w).rat o.rat,le⟩
    exact this.map _
  obtain ⟨ψ,i⟩ : z • q ∈ Set.range A.inc := by_contra fun ne => t (k _ ne)
  refine ⟨z⁻¹ • ψ, by rw [A.inc_smul,i,inv_smul_smul], ?_⟩
  rw [smul_inv_smul]
  by_contra no
  have l := b ψ
  rw [i,Pattern.of_notMem no,EReal.coe_zero,neg_zero] at l
  exact t l

variable [G.Places] [G.IntersectionRules]

omit [A.Top] in
private theorem tangent_gate {U} {d : g.Chart C₂} (hd : g.Denom U (g.op₂ d))
    {x y} {χ : G.Pt}
    (n : ¬ IsUnit (s.tan (A.inc χ) (g.read₂ x y d))) :
    χ ∈ G.incidence x y U.carrier := by
  by_contra no
  have out : x/y ∉ U.carrier := fun m => no ⟨1,one_smul _ _,by simpa only [mul_one]⟩
  obtain ⟨v,i,j,k⟩ := h.pole hd x y (Pattern.of_notMem out)
  let w : g.Rˣ := ⟨_,v,i,j⟩
  apply n
  have o : s.StrictAt (A.inc χ) ↑w := (h.strict d _).strictAt _
  refine (s.strictAt_inv_iff o).mp ⟨k.rat, ?_⟩
  change 0 ≤ s.nu χ v
  simpa only [IntersectionRules.zero no,EReal.coe_ennreal_zero,neg_zero] using k.depth χ


variable [g.GraphRules] [G.Top] [s.Gates g.model]

theorem separated (t : g.Triple s) : g.Separated s := by
  intro x y ne
  apply g.eq_of_origin
  rw [Display.Eqn.sup_on,Display.Eqn.sup_on,Display.Eqn.restrict_on,Display.Eqn.restrict_on,
    g.origin_eval _ (g.plan L₀),g.origin_eval _ (g.plan L₁),g.double_on,
    Marks.m,Marks.m,h.single_on,h.single_on,Display.Eqn.top_on]
  obtain ⟨M,P,m,p,xm,yp,dis⟩ := t2_separation ne
  obtain ⟨B,N,b,q,o,yn,k⟩ :=
    isOpen_prod_iff.mp (p.preimage (continuous_fst.smul continuous_snd))
      (1 : G.Z) y (show (1 : G.Z) • y ∈ P from (one_smul G.Z y).symm ▸ yp)
  obtain ⟨_,_,e,i,z,gz⟩ := h.single_localizes.gate_avoid (.baseOn {x}) m
    (Set.singleton_subset_iff.mpr xm)
  obtain ⟨_,_,f,j,w,gw⟩ := h.single_localizes.gate_avoid (.baseOn {y}) q
    (Set.singleton_subset_iff.mpr yn)
  obtain ⟨ch⟩ := GraphRules.exists_chain (g:=g) ⊥ O
  obtain ⟨n,l⟩ := (ch.tightens.eventually_carrier
    (b.mem_nhdsSet.mpr (Set.singleton_subset_iff.mpr o))).exists
  refine t _ ![g.map (g.plan L₀) z,g.map (g.plan L₁) w,ch.gen n] ?_ ?_
  · intro a
    fin_cases a
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Ideal.mem_map_of_mem _ (Shadow.Stage.pass_mem (gz.pass e))))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Ideal.mem_map_of_mem _ (Shadow.Stage.pass_mem (gw.pass f))))
    · exact Submodule.mem_sup_right (ch.mem n)
  · intro u r
    by_contra! nu
    have hz : (L₀).act u = fun _ => u 0 := funext (fun _ => one_mul _)
    have hw : (L₁).act u = fun _ => u 1 := funext (fun _ => one_mul _)
    obtain ⟨χ,rfl,hi⟩ := h.leg_gate (g.plan _) gz hz (nu 0)
    obtain ⟨χ',eq,hj⟩ := h.leg_gate (g.plan _) gw hw (nu 1)
    obtain rfl := A.inc_injective eq.symm
    have nw : ¬ IsUnit (s.tan (A.inc χ) (g.read₂ (u 0) (u 1) (ch.gen n))) := by
      rw [read₂, show ![u 0,u 1] = u from funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)]
      exact nu 2
    obtain ⟨v,ev,bv⟩ := h.tangent_gate (ch.gate n).denom nw
    have mp : (u 0 * v / u 1) • (u 1 • χ) ∈ P := @k (_,_) ⟨l bv,j hj⟩
    rw [← mul_smul,div_mul_cancel,mul_smul,ev] at mp
    exact Set.disjoint_left.mp dis (i hi) mp

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
