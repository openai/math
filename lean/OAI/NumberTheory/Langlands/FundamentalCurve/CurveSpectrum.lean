module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Single
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowLoci

@[expose] public section
noncomputable section

/-! # Unary spectrum -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open CategoryTheory Sites Display TopologicalSpace Context

namespace Sites.Display.Patch

variable {k : Type} [CommRing k] {D : Display k}

open PrimeSpectrum


/-- Radical ideal corresponding to a patch on a test. -/
def radical (U : D.Patch) (X : D.Test) : Ideal X.base.unop :=
  vanishingIdeal (↑(U.on X) : Set X.base.space)ᶜ

theorem radical_of_eq (U : D.Patch) (X : D.Test) {I} (h : U.on X = affD I) :
    U.radical X = I.radical := by
  rw [radical, h, coe_affD, compl_compl, vanishingIdeal_zeroLocus_eq_radical]

theorem affD_radical (U : D.Patch) (X : D.Test) : affD (U.radical X) = U.on X := by
  rw [← Opens.coe_inj, coe_affD, radical, zeroLocus_vanishingIdeal_eq_closure, IsClosed.closure_eq, compl_compl]
  exact (U.on X).isOpen.isClosed_compl

theorem radical_map (U : D.Patch) {X Y : D.Test} (f : X ⟶ Y) :
    U.radical X = ((U.radical Y).map (coeff (baseMap f))).radical := by
  apply radical_of_eq
  rw [← preimage_affD,U.affD_radical,U.map]

theorem radical_top (X : D.Test) : (⊤ : D.Patch).radical X = ⊤ := by
  rw [radical_of_eq _ _ (show (⊤ : D.Patch).on X = affD ⊤ by simp),Ideal.radical_top]

variable {T : D.Test} (reach : ∀ X : D.Test, Nonempty (X ⟶ T))
include reach

theorem radical_le_iff {U V : D.Patch} : U.radical T ≤ V.radical T ↔ U ≤ V := by
  refine ⟨fun h X => ?_, fun h => ?_⟩
  · obtain ⟨f⟩ := reach X
    rw [← U.map f,← V.map f,← U.affD_radical T,← V.affD_radical T]
    intro x
    rw [mem_preimage,mem_preimage]
    exact fun e => affD_mono h e
  · exact vanishingIdeal_anti_mono (Set.compl_subset_compl.mpr (h T))

theorem radical_eq_iff {U V : D.Patch} : U.radical T = V.radical T ↔ U = V := by
  rw [le_antisymm_iff, radical_le_iff reach, radical_le_iff reach,
    ← le_antisymm_iff]

end Sites.Display.Patch

namespace Game

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}

local notation "C" => free G.Z 1
local notation "B" => g.stage C


variable [s.Play g.model]

private theorem q_turn (h : g.OperatorRules s) (z) (p : g.Plan (Context.shift C z))
    (x : g.Chart C) (r) :
    s.q r 0 (g.read 1 (g.map p x)) = s.q (z • r) 0 (g.read 1 x) := by
  have e : (Context.shift C z).act 1 = fun _ => z := funext fun _ => mul_one z
  rw [read_map, (s.pres_move _).q _ ((h.strict x _).strictAt _), mul_one, e, h.read_single]
  simpa only [mul_zero] using s.q_tr r z 0 ((h.strict x _).strictAt _)


variable [ContinuousConstSMul G.Z G.Pt]

private theorem spectrum
    (h : g.OperatorRules s) (l : (B).Loci 1 s)
    {D : Display k} (M : Marks G.Pt D) (T : G.Z → DisplayMap D D)
    (turn : ∀ a z, (M.ord a).restrict (T z) = M.ord (a.turn z))
    (t : D.Obj (g.origin C).base)
    (reach : ∀ X : D.Test, Nonempty (X ⟶ ⟨_,t⟩))
    (eval : ∀ a, (M.ord a).on ⟨_,t⟩ = (B).unaryIdeal 1 s a)
    (row : ∀ p, ∃ f : (⟨_,t⟩ : D.Test) ⟶ ⟨_,t⟩, coeff (baseMap f) = (B).rowMap p)
    (sub : ∀ z, ∃ f : (T z).obj ⟨_,t⟩ ⟶ ⟨_,t⟩,
      coeff (baseMap f) = g.map (g.plan (Context.shift C z))) :
    M.Spectrum T := by
  let X : D.Test := ⟨_,t⟩
  have patch (K) : (M.patch K).radical X = (B).cell 1 s K := by
    apply Patch.radical_of_eq
    unfold Marks.patch Marks.m
    rw [Eqn.patch_on,eval]
    rfl
  have closed (U : D.Patch) : (B).ClosedPart (U.radical X) := by
    intro p
    obtain ⟨f,e⟩ := row p
    rw [← e]
    exact (U.radical_map f).symm
  refine ⟨turn, ?_, ?_, ?_, ?_, ?_⟩
  · intro K L
    rw [← Patch.radical_le_iff reach,patch,patch,l.cell_le]
  · rw [← Patch.radical_eq_iff reach,patch,l.cell_bot,Patch.radical_top]
  · intro K Y q
    obtain ⟨f⟩ := reach Y
    let r := spaceMap (baseMap f) q
    have m (L) :
        q ∈ (M.patch L).on Y ↔ ¬(B).cell 1 s L ≤ r.asIdeal := by
      rw [← (M.patch L).map f,mem_preimage,← Patch.affD_radical,patch,mem_affD]
    simp only [m]
    rw [l.union _ _ r.isPrime]
    simp
  · intro K U e
    rw [← Patch.radical_le_iff reach, patch] at e
    obtain ⟨L,f⟩ := l.upper (closed U) K e
    refine ⟨L, ?_⟩
    rwa [← Patch.radical_eq_iff reach, patch]
  · intro U n i
    have inv : (B).TurnInvariant 1 s (U.radical X) := by
      intro z x hx
      refine ⟨_,?_,q_turn h z (g.plan _) x⟩
      obtain ⟨f,e⟩ := sub z
      rw [← e,← i z]
      change _ ∈ U.radical ((T z).obj X)
      rw [U.radical_map f]
      exact Ideal.le_radical (Ideal.mem_map_of_mem _ hx)
    rw [Ne,← Patch.radical_eq_iff reach, Patch.radical_top] at n
    obtain ⟨p,e⟩ := l.invariant (closed U) inv n
    refine ⟨p, ?_⟩
    rwa [← Patch.radical_le_iff reach, patch]


theorem single_spectrum (h : g.OperatorRules s) (c : g.SingleRules s)
    (l : (B).Loci 1 s) :
    (g.single s).Spectrum (fun z => g.diagram.map (Context.shift C z)) :=
  spectrum h l _ _ c.single_turn (g.origin C).data c.single_chart.reach c.single_on
    (fun p => ⟨_, congrArg coeff ((B).recordChart.base_step p)⟩)
    (fun _ => ⟨_, g.coeff_originSub _⟩)

theorem line_spectrum (h : g.OperatorRules s) (c : g.CurveRules s)
    (l : (B).Loci 1 s) (res sep) :
    (g.line res s sep).Spectrum ((g.curve res).turnOne sep) :=
  spectrum h l _ _ (c.laws res sep).turn (g.board res sep C).data
    (c.line_chart _ _).reach (c.line_board _ _)
    (fun p => ⟨_, g.coeff_boardRow p⟩)
    (fun _ => ⟨_, g.coeff_boardSub _⟩)

end Game
end OAI.NumberTheory.Langlands.FundamentalCurve


/-! ### Reading the signed orders -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Localizes

open Sites Display TopologicalSpace PrimeSpectrum
open scoped CompactlySupported

variable {W k : Type} [Field k] {P : Pool W}
variable {G : Ground} [G.Top] {A : Arena G}
variable {M : Type} {m : M → Model k P}
variable {B : Stage m} {i : M} {s : Scores A (m i).R}
variable {K : Compacts G.Pt} (o : IsOpen (K : Set G.Pt))
variable {a b : Pattern G.Pt}

local notation "J" => B.umarks i s
local notation "X" => B.origin
local notation "U" => Marks.patch J K
local notation "R" => Patch.sections U X
local notation "φ" => algebraMap B.Chart R

private def hgt (K : Compacts G.Pt) (t : ℝ) : Pattern G.Pt :=
  .const K K.isCompact t.toNNReal

private theorem val {p} (hp : p ∈ K) {t} (h : 0 ≤ t) : hgt K t p = t := by
  rw [hgt, Pattern.const_apply, Set.indicator_of_mem hp, Real.coe_toNNReal _ h]

private theorem hgt_le {t} (h : 0 ≤ t) (k : (K : Set G.Pt) ⊆ a.carrier)
    (i : ∀ p ∈ K, t ≤ a p) : hgt K t ≤ a := by
  refine ⟨k, fun p => ?_⟩
  by_cases hp : p ∈ K
  · rw [val hp h]; exact i p hp
  rw [Pattern.of_notMem (a := hgt K t) hp]
  exact a.nonneg _

include o

private theorem hp (t) : (hgt K t).Profile K := by
  refine ⟨rfl, ?_⟩
  exact IsClopen.continuous_indicator ⟨K.isCompact.isClosed,o⟩ continuous_const

private theorem cutoff (ha : a.Profile K) {t} (h : 0 < t) :
    (a + hgt K t).IsCutoff := by
  have c := ha.add (hp o t)
  refine ⟨c.continuous,(a + hgt K t).tsupport_subset.antisymm (fun p m => subset_closure ?_)⟩
  apply ne_of_gt
  rw [Pattern.add_apply, val (c.carrier.subset m) h.le]
  exact add_pos_of_nonneg_of_pos (a.nonneg _) h

variable [s.Play (m i)] (l : B.Localizes i s)
include l

/-- Gate between two small uniform increments. -/
private theorem narrow (ha : a.Profile K) {t} (h : 0 < t) :
    ∃ d ∈ ((J).ord a).on X,
      B.Gate i s (a + hgt K (t / 2)) (a + hgt K t) d := by
  have k := half_pos h
  obtain ⟨d,g⟩ := l.gate (cutoff o ha k) ⟨cutoff o ha h, by
    intro p m
    have q := (ha.add (hp o _)).carrier.subset m
    rw [Pattern.add_apply,Pattern.add_apply,val q k.le,val q h.le]
    exact add_lt_add_right (half_lt_self h) _⟩
  rw [l.umarks_on]
  refine ⟨d,pass_mem (g.pass ⟨cutoff o ha k, ?_⟩),g⟩
  intro p m
  rw [Pattern.add_apply,val (ha.carrier.subset m) k.le]
  exact lt_add_of_pos_right _ k


private theorem principal :
    ∃ d : B.Chart, IsUnit (B.read i d) ∧ (U).on X = basicOpen d ∧
      ∃ c, Pattern.Profile K c ∧ ((J).ord c).on X ≤ Ideal.span {d} := by
  obtain ⟨d,m,g⟩ := narrow o l (hp o 1) one_pos
  have c := (hp o 1).add (hp o 1)
  have le : ((J).ord (hgt K 1 + hgt K 1)).on X ≤ Ideal.span {d} := by
    rw [l.umarks_on]
    exact fun _ hx => Ideal.mem_span_singleton.mpr (l.dvd_of_mem g hx)
  have patch {b} (h : Pattern.Profile K b) :
      (U).on X = affD (((J).ord b).on X) := by
    rw [← Eqn.patch_on, l.umarks_fracs.patch, h.foot]
  refine ⟨d,g.isUnit_read,le_antisymm ?_ ?_,_,c,le⟩
  · rw [patch c, ← affD_span_singleton]
    exact affD_mono le
  · rw [patch (hp o 1)]
    exact basicOpen_le_affD m

private theorem clear (z : R) :
    ∃ d : B.Chart, IsUnit (B.read i d) ∧ (∃ y, φ d * z = φ y) ∧
      ∃ c, Pattern.Profile K c ∧ ((J).ord c).on X ≤ Ideal.span {d} := by
  obtain ⟨d,hu,e,c,h,k⟩ := principal o l
  have : IsLocalization.Away d R := by
    change IsLocalization.Away d (Reg _)
    rw [e]
    infer_instance
  have pow (n : ℕ) : ∃ c, Pattern.Profile K c ∧ ((J).ord c).on X ≤ Ideal.span {d ^ n} := by
    induction n with
    | zero =>
      refine ⟨_,h, ?_⟩
      simp
    | succ n ih =>
      obtain ⟨_,ha,m⟩ := ih
      refine ⟨_,ha.add h,?_⟩
      rw [pow_succ, ← Ideal.span_singleton_mul_span_singleton,
        l.umarks_fracs.add, Eqn.mul_on]
      exact Ideal.mul_mono m k
  obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj d z
  exact ⟨_, by rw [map_pow]; exact hu.pow _, ⟨y,by rw [mul_comm,map_pow,hy]⟩, pow n⟩


private theorem evaluation (z : R) :
    ∃ r, B.Reads i s K z r ∧ s.rat r ∧ ∀ t, B.Reads i s K z t → t = r := by
  obtain ⟨d,⟨u,hu⟩,⟨y,h⟩,-⟩ := clear o l z
  let r := ↑(u⁻¹) * B.read i y
  have e : B.read i d * r = B.read i y := by simp [r, ← hu]
  have m : IsUnit (B.read i d) := ⟨u,hu⟩
  refine ⟨r, ?_, s.mul.rat ((s.unit u).rat (hu.symm ▸ l.rat d)) (l.rat y),
    fun _ k => m.mul_left_cancel ((k _ _ h).trans e.symm)⟩
  intro a b k
  have p : a * y = d * b := by
    apply (l.umarks_chart.regular.hasDense K).injective
    change φ (a*y) = φ (d*b)
    rw [map_mul, map_mul, ← h, ← k, mul_left_comm]
  apply m.mul_left_cancel
  rw [← mul_assoc, ← map_mul, mul_comm d, map_mul, mul_assoc, e, ← map_mul,
    p, map_mul]

variable {I : Frac ((B.umarks i s).patch K)}
variable {z : ((B.umarks i s).patch K).sections B.origin}

omit o in
private theorem within (w : R) (hw : w ∈ ((J).pos K a).on X) :
    ∃ y ∈ ((J).ord a).on X, φ y = w := by
  unfold Marks.pos at hw
  rw [Eqn.frac_on_dense _ (l.umarks_chart.regular.hasDense K)] at hw
  exact Eqn.mem_raw.mp hw

omit o in
private theorem room (gen : I.GeneratedAt X) (c : (J).m0 K * I = I)
    (h : z ∈ I.on X) :
    ∃ t : ℝ, t > 0 ∧ z ∈ ((J).pos K (hgt K t) * I).on X := by
  rw [← c, Marks.mul_on (l.umarks_chart.regular.hasDense K) (Eqn.frac_generatedAt ..) gen] at h
  refine Submodule.mul_induction_on (C := fun x =>
    ∃ t : ℝ, 0 < t ∧ x ∈ ((J).pos K (hgt K t) * I).on X) h ?_ ?_
  · intro w hw x hx
    obtain ⟨y,hy,rfl⟩ := within l w hw
    obtain ⟨a,e,m⟩ := l.umarks_fracs.envelope hy
    obtain ⟨t,p,k⟩ := K.isCompact.exists_forall_le' e.cutoff.continuous.continuousOn
      (a := 0) e.margin
    exact ⟨t,p,Frac.mul_mem_mul (Eqn.mem_frac_of_mem
      (l.umarks_fracs.anti (hgt_le p.le e.le.1 k) X m)) hx⟩
  · intro x y h k
    obtain ⟨v,p,hx⟩ := h
    obtain ⟨w,q,hy⟩ := k
    have pt : 0 < min v w := lt_min p q
    have e {r} (le : min v w ≤ r) : (J).pos K (hgt K r) * I ≤
        (J).pos K (hgt K (min v w)) * I := by
      refine mul_le_mul' (l.umarks_fracs.pos_anti _ (hgt_le pt.le le_rfl ?_)) le_rfl
      intro z hz
      rw [val hz (pt.le.trans le)]
      exact le
    exact ⟨_,pt,add_mem (e (min_le_left ..) _ hx) (e (min_le_right ..) _ hy)⟩



variable {r : (m i).R} {f : C_c(G.Pt, ℝ)}

/-- Forward: use a little room obtained from idempotent clipping,
then clear with a sufficiently narrow gate for the denominator profile. -/
private theorem margin (p : (J).Signed K f I) (gen : I.GeneratedAt X)
    (e : B.Reads i s K z r) (h : z ∈ I.on X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ((f x + δ : ℝ) : EReal) ≤ s.depth (A.inc x) r := by
  obtain ⟨a,b,ha,hb,ab,P⟩ := p.diff
  obtain ⟨t,ht,k⟩ := room l gen p.clip h
  have hp := half_pos ht
  obtain ⟨d,m,g⟩ := narrow o l hb hp
  have mul : φ d * z ∈ ((J).pos K (hgt K t + a)).on X := by
    rw [l.umarks_fracs.pos_add, ← P, ← mul_assoc, mul_comm _ ((J).pos K b)]
    exact Frac.mul_mem_mul (Eqn.mem_frac_of_mem m) k
  obtain ⟨y,hy,ey⟩ := within l _ mul
  obtain ⟨u,v,w,-⟩ := g.2
  refine ⟨_,hp,fun x hx => ?_⟩
  rw [show r = ↑(u⁻¹) * B.read i y by rw [← e _ _ ey.symm,v]; simp]
  rw [l.umarks_on] at hy
  refine le_trans ?_ (s.mul.depth _ ((s.unit u).rat (v ▸ l.rat d)) (l.rat y))
  refine le_trans ?_ (add_le_add (w x) ((l.mem_unaryIdeal.mp hy).le (l.strict y) x))
  rw [← EReal.coe_neg, ← EReal.coe_add]
  simp only [Pattern.add_apply,val hx ht.le,val hx hp.le,ab]
  exact EReal.coe_le_coe (by linarith)


omit o in
private theorem back {d} (g : B.Gate i s a b d) (gen : I.GeneratedAt X)
    (hz : φ d * z ∈ (I * (J).pos K b).on X) : z ∈ I.on X := by
  rw [Marks.mul_on (l.umarks_chart.regular.hasDense K) gen (Eqn.frac_generatedAt ..)] at hz
  have e : ∃ x ∈ I.on X, φ d * x = φ d * z := by
    refine Submodule.mul_induction_on (C := fun w => ∃ x ∈ I.on X, φ d * x = w) hz ?_ ?_
    · intro x hx y hy
      obtain ⟨a,m,rfl⟩ := within l _ hy
      rw [l.umarks_on] at m
      obtain ⟨c,rfl⟩ := l.dvd_of_mem g m
      exact ⟨c • x,Submodule.smul_mem _ _ hx,
        by rw [map_mul,Algebra.smul_def, ← mul_assoc,mul_comm]⟩
    · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨x+y,add_mem hx hy,mul_add ..⟩
  obtain ⟨x,hx,eq⟩ := e
  have : x = z := (Reg.regular_algebraMap (l.gate_regular g)).left eq
  rwa [← this]


/-- Backward: choose a narrow gate for the denominator profile
(amplified enough to clear the given fraction). Depth recognizes membership
in a slightly higher numerator order, giving membership in I by division. -/
private theorem reverse (p : (J).Signed K f I) (gen : I.GeneratedAt X)
    (e : B.Reads i s K z r) {t : ℝ} (ht : 0 < t)
    (h : ∀ x ∈ K, ((f x + t : ℝ) : EReal) ≤ s.depth (A.inc x) r) : z ∈ I.on X := by
  have rat : s.rat r := by
    obtain ⟨_,-,rat,u⟩ := evaluation o l z
    rwa [u r e]
  obtain ⟨a,b,ha,hb,ab,P⟩ := p.diff
  obtain ⟨w,-,⟨v,hv⟩,c,hc,k⟩ := clear o l z
  have hs := half_pos ht
  obtain ⟨d,m,g⟩ := narrow o l (hb.add hc) hs
  have yz : ∃ y, φ d * z = φ y := by
    have m' := (l.umarks_fracs.anti (le_add_of_nonneg_left b.zero_le)) X m
    obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp (k m')
    exact ⟨x * v,by rw [hx,mul_comm w,map_mul,mul_assoc,hv,map_mul]⟩
  obtain ⟨y,ey⟩ := yz
  apply back l g gen
  rw [ey,l.umarks_fracs.pos_add,l.umarks_fracs.pos_add,← mul_assoc,
    ← mul_assoc,P,← l.umarks_fracs.pos_add,← l.umarks_fracs.pos_add]
  apply Eqn.mem_frac_of_mem
  rw [l.umarks_on]
  apply pass_mem
  refine Scores.pass_of_envelope ⟨cutoff o (ha.add hc) ht,?_⟩ ?_
  · intro x hx
    have xx := ((ha.add hc).add (hp o _)).carrier.subset hx
    simp only [Pattern.add_apply,val xx hs.le,val xx ht.le]
    exact add_lt_add_right (half_lt_self ht) _
  intro x
  by_cases hx : x ∈ K
  · rw [← e _ _ ey]
    refine le_trans ?_ (s.mul.depth _ (l.rat d) rat)
    refine le_trans ?_ (add_le_add (g.lower x) (h x hx))
    rw [← EReal.coe_add]
    simp only [Pattern.add_apply,val hx ht.le,val hx (half_pos hs).le,ab]
    exact EReal.coe_le_coe (by linarith)
  · have : x ∉ (a+c+hgt K t).carrier :=
      fun H => hx (((ha.add hc).add (hp o t)).carrier.subset H)
    rw [Pattern.of_notMem this,EReal.coe_zero]
    exact (l.strict y).ok _

omit o in
theorem signs (auto : (J).Auto X) : B.Signs i s where
  localization o := by
    obtain ⟨_,e,k,-⟩ := principal o l
    exact ⟨_,e,k⟩
  reads o z := by
    obtain ⟨_,h,-,u⟩ := evaluation o l z
    exact ⟨_,h,u⟩
  rat {_ z _} o e := by
    obtain ⟨_,-,rat,u⟩ := evaluation o l z
    rwa [u _ e]
  mem ts o e :=
    let p := l.umarks_fracs.signed ts
    let gen := auto (l.umarks_fracs.pair ts).isInvertible
    ⟨margin o l p gen e, fun ⟨_,t,k⟩ => reverse o l p gen e t k⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Localizes

