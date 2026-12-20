module

public import OAI.NumberTheory.BSD.C15.PK.Test
public import OAI.NumberTheory.BSD.AG.Metric.SupAPI
import OAI.NumberTheory.BSD.AG.Widths.Positive
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.Widths.Pull
import OAI.NumberTheory.BSD.Central.Point.RegularOps
import OAI.NumberTheory.BSD.C03.Coord.Red

/-!
# Proof of SectionsAPI

At finite places the sup norm is nonarchimedean. With submultiplicativity
this gives closure. Almost-everywhere integrality is conveniently deduced
using an arbitrary global budget.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C15.PK
open RankCircuits.EC Filter
open scoped ComplexOrder

-- Avoid trying to infer Kalg scalar action by restriction from ℂ (performance).
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

variable [MarkAPI] [SupOrdAPI]

def good (E : Geo) (J : Scope) (q : Option Nat.Primes) : Sections Width MarkVal where
  Sec := PKAdmissible E J q
  one := ⟨.zero,.zero,le_rfl,one_mem_sections _ _,fun _ w _ => (supOrd_one E w).le⟩
  add' hs ht := by
    refine ⟨hs.raw,hs.scope,hs.nonneg,(sections _ _ _).add_mem hs.mem ht.mem,?_⟩
    intro h w e
    cases w with
    | inf => exact (h e.symm).elim
    | fin => exact (supOrd_add_le_max ..).trans (max_le (hs.bound h _ e) (ht.bound h _ e))
  neg' hs := by
    refine ⟨hs.raw,hs.scope,hs.nonneg,(sections _ _ _).neg_mem hs.mem,?_⟩
    intro h w e
    rw [supOrd_neg]
    exact hs.bound h _ e
  mul' hs ht := by
    refine ⟨hs.raw.add ht.raw,hs.scope.add ht.scope,add_nonneg hs.nonneg ht.nonneg,
      mul_mem_sections hs.mem ht.mem,?_⟩
    intro h w e
    exact (supOrd_mul_le hs.mem ht.mem w).trans <|
      (mul_le_of_le_one_left (supOrd_nonneg ..) (hs.bound h _ e)).trans (ht.bound h _ e)

variable {E : Geo} {J : Scope} {q : Option Nat.Primes} {W : Width} {s : MarkVal}

lemma adm (h : (sectionsPK E J q).Sec W s) : PKAdmissible E J q W s :=
  sectionsPK_least (good E J q) (fun _ _ h => h) h

lemma const_iff {x : Kalg} :
    (sectionsPK E J q).Sec 0 (algebraMap Kalg MarkVal x) ↔ PKInt q x := by
  exact ⟨fun h hq _ e => (supOrd_algebraMap ..).symm.trans_le ((adm h).bound hq _ e),
    fun h => secPK .zero .zero le_rfl (algebraMap_mem_sections ..) fun hq _ e =>
      (supOrd_algebraMap ..).trans_le (h hq _ e)⟩

public theorem sectionsAPI [Horiz.OKAPI] : SectionsAPI where
  secPK_iff := ⟨adm, PKAdmissible.sec⟩
  secPK_zero _ _ _ _ hw hJ hn :=
    secPK hw hJ hn (Submodule.zero_mem _) fun _ _ _ => by rw [supOrd_zero]; exact zero_le_one
  secPK_const_iff := const_iff
  cofinite h := by
    have hs := adm h
    obtain ⟨b,hb⟩ := Horiz.exists_budget hs.raw hs.mem
    filter_upwards [b.fin] with p hp
    refine secPK hs.raw hs.scope hs.nonneg hs.mem ?_
    intro _ w e
    refine (hb w).trans ?_
    cases w with
    | inf => cases e
    | fin f =>
        cases Option.some.inj e
        rw [show b (.fin f) = 0 from hp f, Real.exp_zero]
  pull h _ ha ho _ hJ := by
    have hs := adm h
    refine secPK (hs.raw.pullW ha) hJ (pullW_nonneg _ hs.nonneg)
      (pullM_mem ha ho hs.mem) ?_
    intro hq w e
    exact (supOrd_pullM_le hs.mem ha ho w).trans (hs.bound hq w e)

end OAI.NumberTheory.BSD.C15.PK
end

/-!
# Realization of kernel tests

We prove that on valid shapes the annihilation predicates already satisfy the test
axioms, using literal multiplier identities (especially the bounded split in
`Horiz.OKAPI`) and their specialization via budgets.

This proves `TestAPI`.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C15.PK.Realize

open ShaFiniteness Stage Obj Filter
open Lit Horiz Mixed AC

variable {X : Case} {S : ArithSys} (F : Bank X S) {P : S.A.Point} {q : Option Nat.Primes}
variable {s t u : Shape} {a b : Width} {f g : ℕ+ → MarkVal} {x y : MarkVal}
variable {r v : ℚ}

/-- The specialized multiplier. -/
abbrev pm (P : S.A.Point) (t s : Shape) (f) := P.rhom _ _ (F.mul t s f)

/-- Multiplier annihilation, at any valid decrement. -/
structure Null (P : S.A.Point) (q : Option Nat.Primes) (s : Shape)
    (U : (P.obj (F.obj s)).DCut) (a : Width) (f : ℕ+ → MarkVal) : Prop where
  ok : OKAt X.E q a f
  van : ∀ {t}, t.Step s a → U ≤ (pm F P t s f).dker

lemma okAt [SectionsAPI] [OKAPI] {E : RankCircuits.EC.Geo} {J : Scope}
    (hf : (sectionsPK E J q).Sec a x) (hr : 0 ≤ r) :
    OKAt E q (r • a) (power x r) :=
  okAt_power hf.raw hf.mem hr hf.bound

variable [MulAPI]
variable {U : (P.obj (F.obj s)).DCut}

lemma powHom_zero (P : S.A.Point) (hs : s.Valid) (x) :
    F.powHom P s s x 0 = (P.obj (F.obj s)).id := by
  rw [Bank.powHom, Bank.actPow, Rat.cast_zero, power_zero, F.mulLaw.one hs, P.rhom_id]

lemma congr (P : S.A.Point) (h : t.Step s a) (hf : OKAt X.E q a f)
    (he : f =ᶠ[dlarge] g) :
    pm F P t s f = pm F P t s g := by
  unfold pm
  rw [F.mulLaw.congr h hf.choose_spec.1 he]

section
variable {F}

lemma Null.congr (hf : Null F P q s U a f) (hw : a = b)
    (he : f =ᶠ[dlarge] g) :
    Null F P q s U b g := by
  subst b
  refine ⟨hf.ok.congr he, fun h => ?_⟩
  rw [← Realize.congr F P h hf.ok he]
  exact hf.van h

end

lemma Null.of_zero (hf : OKAt X.E q a f) (h0 : f =ᶠ[dlarge] 0) :
    Null F P q s U a f := by
  refine ⟨hf, fun h => ?_⟩
  rw [Realize.congr F P h hf h0, pm, F.mulLaw.zero h, P.rhom_zero]
  exact DCut.le_def.mpr fun _ _ => Hom.mem_dker.mpr (Hom.zero_dapply _)

lemma place_regular (p : Nat.Primes)
    (h : t.Step s a) (hf : OKAt X.E (some p) a f) :
    (S.place p).Regular _ _ (F.mul t s f) := by
  obtain ⟨b,hf,hb⟩ := hf
  exact S.coord.regular_of_integral_tw _ (S.bare_rat _)
    (fun w hw => (hb (by simp) w ((Region.mem_rat _).mp hw)).le) (F.mulLaw.integral h hf)

lemma regular (hp : PlaceOK S P q)
    (h : t.Step s a) (hf : OKAt X.E q a f) :
    P.Regular _ _ (F.mul t s f) := by
  apply hp.good.regular
  rintro ⟨p,rfl⟩
  exact place_regular F p h hf

lemma comp (hp : PlaceOK S P q)
    (h : t.Step s a) (k : u.Step t b) (hf : OKAt X.E q a f) (hg : OKAt X.E q b g) :
    pm F P u s (f*g) = pm F P t s f ∘ₒ pm F P u t g := by
  unfold pm
  rw [mul_comm, ← F.mulLaw.comp k h hg.choose_spec.1 hf.choose_spec.1]
  exact (regular F hp h hf).rhom_comp (regular F hp k hg)

variable [OKAPI]

section
variable {F}

lemma Null.mul (hf : Null F P q s U a f) (hp : PlaceOK S P q)
    (h : t.Step s a) (hg : OKAt X.E q b g) :
    Null F P q s U (a+b) (f*g) := by
  refine ⟨hf.ok.mul hg, ?_⟩
  intro u j
  have k : u.Step t b := by simpa using j.trans h.symm
  rw [comp F hp h k hf.ok hg, ← Hom.dmap_eq_bot, Hom.comp_dmap,
    (Hom.dmap_eq_bot ..).mpr (hf.van h), Hom.dmap_bot]

lemma Null.add (hf : Null F P q s U a f) (hp : PlaceOK S P q)
    (hg : Null F P q s U a g) :
    Null F P q s U a (f+g) := by
  refine ⟨hf.ok.add hg.ok, fun h => ?_⟩
  rw [pm, F.mulLaw.add h hf.ok.choose_spec.1 hg.ok.choose_spec.1,
    (regular F hp h hf.ok).rhom_add (regular F hp h hg.ok)]
  refine DCut.le_def.mpr fun x hx => Hom.mem_dker.mpr ?_
  rw [Hom.add_dapply,
    Hom.mem_dker.mp (DCut.le_def.mp (hf.van h) hx),
    Hom.mem_dker.mp (DCut.le_def.mp (hg.van h) hx), add_zero]

end

variable [SectionsAPI]

lemma powHom_add (hp : PlaceOK S P q)
    (h : t.Step s (r • a)) (k : u.Step t (v • a))
    (hx : (sectionsPK X.E s.z q).Sec a x) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    F.powHom P u s x (r+v) = F.powHom P t s x r ∘ₒ F.powHom P u t x v := by
  have j : u.Step s ((r+v) • a) := by rw [add_comm, add_smul]; exact k.trans h
  exact (congr F P j (okAt hx (add_nonneg hr hv)) (power_add hr hv x)).trans
    (comp F hp h k (okAt hx hr) (okAt hx hv))

lemma powHom_mul (hp : PlaceOK S P q)
    (h : t.Step s (r • a)) (k : u.Step t (r • b))
    (hx : (sectionsPK X.E s.z q).Sec a x) (hy : (sectionsPK X.E s.z q).Sec b y) (hr : 0 ≤ r) :
    F.powHom P u s (x*y) r = F.powHom P t s x r ∘ₒ F.powHom P u t y r := by
  rw [Bank.powHom, Bank.actPow, mul_power]
  exact comp F hp h k (okAt hx hr) (okAt hy hr)

/-- Actual annihilation defines a test at valid shapes. -/
def actual (hp : PlaceOK S P q) (hs : s.Valid) (U : (P.obj (F.obj s)).DCut) :
    Test (sectionsPK X.E s.z q) where
  Kill a x r := (sectionsPK X.E s.z q).Sec a x ∧ 0 < r ∧
    Null F P q s U (r • a) (power x r)
  sec' h := h.1
  pos' h := h.2.1
  kill_zero hx hr :=
    ⟨hx, hr, .of_zero F (okAt hx hr.le) (zero_power (Rat.cast_pos.mpr hr))⟩
  mono' := by
    rintro a x r v ⟨hx,hr,h⟩ e
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le e
    exact ⟨hx, hr.trans_le e, (h.mul hp (hx.step hs r) (okAt hx hv)).congr
      (add_smul _ _ _).symm (power_add hr.le hv x).symm⟩
  mul' := by
    rintro a b x y r ⟨hx,hr,h⟩ hy
    rw [mul_power, smul_add]
    exact ⟨hx.mul hy, hr, h.mul hp (hx.step hs r) (okAt hy hr.le)⟩
  add' := by
    rintro a x y r v ⟨hx,hr,h⟩ ⟨hy,hv,k⟩
    obtain ⟨f,g,hf,hg,e⟩ :=
      split_power hx.raw hx.mem hy.mem hr.le hv.le hx.bound hy.bound
    have h₁ := h.mul hp (hx.step hs r) hf
    have h₂ := k.mul hp (hy.step hs v) hg
    rw [add_comm] at h₂
    exact ⟨hx.add hy, add_pos hr hv, (h₁.add hp h₂).congr (add_smul _ _ _).symm e.symm⟩
  kill_pow_iff := by
    intro a x r n hx hn
    have hw : r • (n • a) = ((n : ℚ) * r) • a := by
      rw [mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
    constructor
    · rintro ⟨_,hr,h⟩
      exact ⟨hx, mul_pos (Nat.cast_pos.mpr hn) hr,
        h.congr hw (power_natCast_mul hr.le x n).symm⟩
    · rintro ⟨_,hr,h⟩
      have hr' := pos_of_mul_pos_right hr (Nat.cast_nonneg _)
      exact ⟨hx.pow n, hr', h.congr hw.symm (power_natCast_mul hr'.le x n)⟩

variable {F}

lemma null (hk : (F.test P q s U).Kill a x r)
    (hp : PlaceOK S P q) (hs : s.Valid) :
    Null F P q s U (r • a) (power x r) := by
  have hk' : (actual F hp hs U).Kill a x r := by
    refine Test.closure_least _ ?_ hk
    intro a x r hx hr h
    refine ⟨hx,hr,okAt hx hr.le,?_⟩
    intro t j
    rw [← j.dec_eq]
    exact h
  exact hk'.2.2

lemma le_dker (hk : (F.test P q s U).Kill a x r)
    (hp : PlaceOK S P q) (h : t.Step s (r • a)) :
    U ≤ (F.powHom P t s x r).dker :=
  (null hk hp h.right).van h

lemma shorten_mul (hk : (F.test P q s U).Kill a x r)
    (hp : PlaceOK S P q) (h : t.Step s b) (hg : OKAt X.E q b g) :
    (F.test P q t ((pm F P t s g).dmap U)).Kill a x r := by
  have hx : (sectionsPK X.E t.z q).Sec a x := h.same.1.symm ▸ hk.sec
  apply F.kill_dec hx hk.pos
  change _ ≤ (pm F P _ t _).dker
  have k := null hk hp h.right
  have j := hx.step h.left r
  rw [← Hom.dmap_eq_bot, ← Hom.comp_dmap, Hom.dmap_eq_bot,
    ← comp F hp h j hg k.ok, mul_comm]
  exact (k.mul hp (hk.sec.step h.right r) hg).van (j.trans h)

/-! ## Small local scalars -/

section

open RankCircuits.EC

-- Avoid trying to infer Kalg scalar action by restriction from ℂ (performance).
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

variable {p : Nat.Primes} {τ : ℝ}

omit [MulAPI] [OKAPI] [SectionsAPI] in
lemma r_pos (ht : 0 < τ) (hr : τ ≤ r * logp p) : 0 < r :=
  Rat.cast_pos.mp <| pos_of_mul_pos_left (ht.trans_le hr) (logp_pos _).le

omit [MulAPI] [OKAPI] [SectionsAPI] in
lemma scalar_step (hs : s.Valid) (r : ℚ) : s.Step s (r • (0 : Width)) := by
  rw [smul_zero]; exact .refl hs

variable (F) [SupOrdAPI]

/-- If a p-integral scalar x has size ≤ 1/p throughout a region R over p,
then the multiplier x^(rK) specializes to zero at that region (duration
τ ≤ r log p). -/
lemma scalar_sync
    (R : Region ⊤) (hl : R ≤ Region.rat (some p)) (v : S.A.Place)
    (hv : v.toBarePlace = S.coord.here R)
    (ht : 0 < τ) (hs : s.Valid) (hr : τ ≤ r * logp p)
    {x : Kalg} (hx : PKInt (some p) x)
    (hb : ∀ w ∈ R, w.v x ≤ (p.val : ℝ)⁻¹) :
    v.Sync τ (F.obj s) (F.obj s) (F.actPow s s (algebraMap Kalg MarkVal x) r) 0 := by
  have hx' : (sectionsPK X.E s.z (some p)).Sec 0 (algebraMap Kalg MarkVal x) :=
    secPK_const hx
  obtain ⟨b,hb₁,hb₂⟩ := exists_budget_local hx'.raw hx'.mem
    (q := some p) (d := (-logp p) • R.budget) (by
      intro w hw
      rw [supOrd_algebraMap, Budget.smul_apply]
      by_cases h : w ∈ R
      · rw [Region.budget_mem h, mul_one, Real.exp_neg, exp_logp]
        exact hb w h
      · rw [Region.budget_notMem h, mul_zero, Real.exp_zero]
        exact hx (by simp) w hw)
  have hok := ok_power hx'.raw hx'.mem (r_pos ht hr).le hb₁
  refine S.coord.sync_zero_of_integral_tw v hv ?_ (F.mulLaw.integral (scalar_step hs r) hok)
  intro w h
  have hw := (Region.mem_rat _).mp (Region.le_iff.mp hl h)
  rw [Budget.smul_apply, hb₂ w hw, Budget.smul_apply, Region.budget_mem h, mul_one, mul_neg]
  exact neg_le_neg hr

variable [BarePlace.EvalGap]

lemma kill_prime (p : Nat.Primes) (ht : 0 < τ) (hs : s.Valid) (U)
    (hr : τ ≤ r * logp p) :
    (F.test ((S.place p).point τ ht) (some p) s U).Kill 0 p.val r := by
  apply F.kill_of_le (scalar_step hs r) ((sectionsPK ..).natCast _) (r_pos ht hr)
  have hb (w : World) (hw : w.base = some p) :
      w.v ((p.val : Kalg) : ℂ) ≤ (p.val : ℝ)⁻¹ := by
    cases w <;> cases hw
    simpa using (World.v_p _).le
  have hx : PKInt (some p) p.val := fun _ w hw =>
    (hb w hw).trans (inv_le_one_of_one_le₀ (by exact_mod_cast p.prop.one_lt.le))
  have h := scalar_sync F _ le_rfl _ (S.bare_rat _) ht hs hr hx
    (fun w h => hb w ((Region.mem_rat _).mp h))
  rw [map_natCast] at h
  rw [Bank.powHom, (h.point ht).rhom_eq, map_zero]
  exact DCut.le_def.mpr fun _ _ => Hom.mem_dker.mpr (Hom.zero_dapply _)

lemma kill_spot
    {K : Amb} [NumberField K] (v : Spot K (some p))
    (ht : 0 < τ) (hs : s.Valid)
    {U} (hu : U ≤ ((S.place p).wrapRKHom τ (F.obj s) (F.obj s) ((S.spot v).sel _)).drange)
    (hr : τ ≤ r * logp p)
    {x : Kalg} (hx : PKInt (some p) x)
    (hb : ∀ e : ℂ ≃+* RankCircuits.Cp p,
      (∀ y : K, ‖e y‖ = v.abs y) → ‖e x‖ ≤ (p.val : ℝ)⁻¹) :
    (F.test ((S.place p).point τ ht) (some p) s U).Kill 0 (algebraMap Kalg MarkVal x) r := by
  have hx' : (sectionsPK X.E s.z (some p)).Sec 0 (algebraMap Kalg MarkVal x) :=
    secPK_const hx
  have h := scalar_sync F _ (v.region_le_rat le_top) _ (S.bare_spot v) ht hs hr hx (by
    intro w hw
    have hw' := (Region.mem_rat _).mp (Region.le_iff.mp (v.region_le_rat le_top) hw)
    cases w <;> cases hw'
    exact hb _ fun y => ((v.mem_region ..).mp hw y).symm)
  have j := scalar_step hs r
  have h₀ := S.spot_sel_point_rhom_zero v ht
    (place_regular F p j (okAt hx' (r_pos ht hr).le)) h
  apply F.kill_of_le j hx' (r_pos ht hr)
  apply hu.trans
  exact Hom.range_le_ker.mpr h₀

end

public theorem testAPI [SupOrdAPI] : TestAPI where
  mul_place_regular F p := fun h => place_regular F p h
  mul_regular F := fun hp => regular F hp
  okAt hx hr := okAt hx hr
  powHom_zero F hp := fun h => powHom_zero F hp h
  powHom_add F := fun hp h => powHom_add F hp h
  powHom_mul F := fun hp h => powHom_mul F hp h
  le_dker h hp j := le_dker h hp j
  shorten_mul h hp j hg := shorten_mul h hp j hg
  kill_prime F p := fun ht _ hs U _ hr => kill_prime F p ht hs U hr
  kill_spot F := fun v _ ht _ hs _ hu _ hr _ hx hb => kill_spot F v ht hs hu hr hx hb

end OAI.NumberTheory.BSD.C15.PK.Realize
