module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Window.DeskFresh
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Payment
import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.SingleTheory
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory

/-!
# Reverse billing, first step

A point of power bounded origin on a window can be paid at its physical
norm, using a catalog of strict chart elements priced by their physical
heights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open Filter CategoryTheory Topology

variable {k : Type} [Field k] (X : Desk k) [X.Geared]

lemma height_translate (x) (hx : X.probe.meter.rat x) (c : k) :
    X.probe.meter.height (x + algebraMap k _ c) = X.probe.meter.height x := by
  have hc := X.s.clear_algebraMap c
  apply le_antisymm
  · simpa only [hc.ht, add_zero] using! X.s.height_add hx hc.rat
  · simpa only [hc.neg.ht, add_zero, add_neg_cancel_right] using!
      X.s.height_add (X.s.rat_add hx hc.rat) hc.neg.rat

lemma price_le {S : CommAlgCat.{0} k} {f : S →ₐ[k] X.D.R}
    (hf : X.probe.meter.Rational f) (x) :
    (Reading.fixed f).price X.probe.meter (Trop.pair k x) ≤ X.s.height (f x) := by
  rw [hf.ok.price_eq]
  simpa using! hf.ok.beta_pair_le_of_translate _ X.height_translate x

/-- Catalog qualification. -/
def stock : Set (X.R × ℝ) := {p | 1 ≤ p.2 ∧ X.strict p.1 ∧ X.s.height (X.act p.1) ≤ p.2}

variable [Points k]

def cashbox (C : ℝ) (s : Set (X.R × ℝ)) : Budget X.R where
  cost := ⟨s,4*C^2,by positivity⟩
  atoms := {⟨1,BillAtom.theta k⟩}
  finite := Set.finite_singleton _
  bound := 1
  nonneg := zero_le_one
  length := 1

namespace Window

variable {X} (V : X.Window)

abbrev price := (Reading.fixed V.act).price X.probe.meter

lemma rational : X.probe.meter.Rational V.act := V.rat

variable [Points.HeightAPI k]

lemma price_term {d : ℕ} (hd : 0 < d) {p D}
    (h : (BillAtom.theta k).Term (𝟙 V.S) (d • p) D) :
    V.price D = 2 * (d * ‖V.toOpen.val p‖)^2 := by
  have he : ‖V.toOpen.val p‖^2 = X.probe.meter.q V.act p :=
    (X.q.norm_of_sq _).trans
      ((X.probe.rational_eval X.rat).q_comp V.into p).symm
  rw [mul_pow, he, ← mul_assoc]
  have hp : X.probe.meter.q V.act p = V.price _ :=
    V.rational.ok.q_price (Phi.lift_of_term hd h)
  rw [hp, map_smul, Rat.smul_def]
  push_cast
  rw [mul_inv_cancel_left₀ (by positivity)]

omit [X.Geared] [Points.HeightAPI k] in
private lemma coord_one {u : Option (Fin 1) → V.S} (hu : u none = 1) {p}
    (h : (BillAtom.theta k).Coord (𝟙 V.S) p u) :
    h.term = Trop.pair k (u (some 0)) := by
  classical
  unfold BillAtom.Coord.term Trop.of_tuple Trop.pair
  congr 1
  ext y
  simp [Option.exists,hu,eq_comm]

variable [HaveComponent k] [ClockRead k]

omit [Points.HeightAPI k] in
private lemma power (C t : ℝ) {v : V.S} (hv : v ∈ V.dec.pb) (hu : IsUnit v)
    (h : V.price (Trop.pair k v) < 4*C^2*t) :
    ∃ s, s.Finite ∧ s ⊆ X.stock ∧ ∀ s', s ⊆ s' →
      Budget.Power (X.cashbox C s').cost V.map v t := by
  obtain ⟨g,hg,hv⟩ := V.pb_iff.mp hv
  have hl : Tendsto (fun n : ℕ => X.s.height (V.act (v^(2^n : ℕ))) / 2^n)
      atTop (𝓝 (V.price (Trop.pair k v))) := by
    rw [price,V.rational.ok.price_eq]
    have ht := V.rational.ok.prices_beta X.probe.meter.height v hu
    unfold Reading.dyadic at ht
    simpa using! ht
  have hz : Tendsto (fun n : ℕ => (1 + X.s.height (V.act g)) / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n,hn⟩ := ((hz.add hl).eventually
    (gt_mem_nhds (by rwa [zero_add] : _ < 4*C^2*t))).exists
  let e := 2^n
  let r := 1 + X.s.height (V.act g) + X.s.height (V.act (v^e))
  obtain ⟨a,ha,he⟩ := hv e
  obtain ⟨b,hb,hg'⟩ := hg.mem
  change V.map b = _ at hg'
  change V.map a = _ at he
  refine ⟨{(a,r),(b,r)}, by simp, ?_, fun s hs => ⟨a,b,r,e,
    hs (by simp), hs (by simp), by rw [hg']; exact hg.unit,
    by unfold e; positivity, by rw [hg']; exact he, ?_⟩⟩
  · have hg₀ := X.s.height_nonneg (V.rat g)
    have hv₀ := X.s.height_nonneg (V.rat (v^e))
    have hr : 1 ≤ r := by unfold r; linarith
    refine Set.insert_subset ⟨hr, ha, ?_⟩ (Set.singleton_subset_iff.mpr ⟨hr,hb,?_⟩)
    · change X.s.height (X.act a) ≤ r
      rw [← V.act_map, he, map_mul]
      exact (X.s.mul.height (V.rat _) (V.rat _)).trans (by unfold r; linarith)
    · change X.s.height (X.act b) ≤ r
      rw [← V.act_map, hg']
      unfold r; linarith
  · unfold e
    push_cast
    rw [← add_div] at hn
    exact hn.le

open Trop (pair)

variable [Points.AccessAPI k]

private lemma witness {p} (hp : p ∈ V.toOpen.Pb) :
    ∃ d : ℕ, 0 < d ∧ ∃ D, (BillAtom.theta k).Term (𝟙 V.S) (d • p) D ∧
      ∃ v ∈ V.dec.pb, ∃ w ∈ V.dec.pb, IsUnit v ∧ IsUnit w ∧
        |D - pair k v| ≤ pair k w ∧ V.price (pair k w) ≤ 0 ∧
        (V.dec.unitBills → ∃ u, (BillAtom.theta k).Coord (𝟙 V.S) (d • p) u ∧
          u none = 1 ∧ u (some 0) = v) := by
  obtain ⟨p,rfl⟩ := hp
  by_cases h : V.dec.unitBills
  · obtain ⟨d,hd,u,hu,h₁,hv⟩ := Phi.unit_coord (V.many_units h) p
    refine ⟨d,hd,?_⟩
    rw [← map_nsmul]
    have hu' := hu.push V.dec.inc
    have h₁' : V.dec.inc (u none) = 1 := by rw [h₁, map_one]
    refine ⟨_, hu'.isTerm, V.dec.inc (u (some 0)), (u _).2, 1, one_mem _,
      (hv _).map V.dec.inc.hom, isUnit_one, ?_, ?_, fun _ => ⟨_,hu',h₁',rfl⟩⟩
    · rw [V.coord_one h₁' hu', sub_self, abs_zero]
      exact Trop.pair_nonneg ..
    · simp
  · obtain ⟨R,f,q,rfl,x,hx,hx',hu,hc⟩ := V.fresh h p
    obtain ⟨d,hd,D,hD,v,hv⟩ := Phi.fresh_coord hx hx' q
    refine ⟨d,hd,?_⟩
    rw [← map_nsmul, ← map_nsmul]
    refine ⟨_, hD.apply.push V.dec.inc, V.dec.inc v, v.val.2, V.dec.inc x, x.2,
      v.isUnit.map V.dec.inc.hom, hu.map V.dec.inc.hom,
      ?_, (X.price_le V.rational _).trans hc.ht.le, fun e => (h e).elim⟩
    simpa only [Trop.map_abs, map_sub, Trop.map_pair] using!
      Trop.map_mono V.dec.inc.hom hv

lemma payment {p} (hp : p ∈ V.toOpen.Pb) {C t} (hc : 0 < C)
    (ht : ‖V.toOpen.val p‖ < C*t) :
    ∃ s, s.Finite ∧ s ⊆ X.stock ∧ (X.cashbox C s).Pays V.map V.dec p t := by
  have ht' := pos_of_mul_pos_right ((norm_nonneg _).trans_lt ht) hc.le
  obtain ⟨d,hd,D,hD,v,hv,w,hw,hu,hu',ha,hw',hb⟩ := V.witness hp
  let a := (d*t)^2/2
  have hv' : V.price (pair k v) < 4*C^2*a := by
    have hle := (abs_le.mp ((V.price.abs_le _).trans (V.price.mono ha))).1
    rw [map_sub] at hle
    calc
      _ ≤ V.price D := by linarith
      _ = 2 * (d * ‖V.toOpen.val p‖)^2 := V.price_term hd hD
      _ < 2 * (d * (C*t))^2 := by gcongr
      _ = _ := by unfold a; ring
  have ha' : 0 < a := by unfold a; positivity
  obtain ⟨s,fs,hs,vs⟩ := V.power C a hv hu hv'
  obtain ⟨r,fr,hr,wr⟩ := V.power C a hw hu' (hw'.trans_lt (by positivity))
  have vp := vs (s ∪ r) Set.subset_union_left
  have wp := wr (s ∪ r) Set.subset_union_right
  refine ⟨_,fs.union fr, Set.union_subset hs hr, ht'.le, Short.of ?_⟩
  refine ⟨1,BillAtom.theta k,1,d,d • p,Set.mem_singleton _, ?_, hd, ⟨?_,?_⟩,?_⟩
  · apply (LCQ.norm_le _ zero_le_one).mpr
    intro x; change ‖(1:ℚ)‖ ≤ 1; rw [norm_one]
  · have he : D ≤ pair k v + pair k w :=
      sub_le_iff_le_add'.mp ((le_abs_self _).trans ha)
    have hc' := ((vp.covers hu ha'.le).add (wp.covers hu' ha'.le)).le he
      (by rw [show a+a=(d*t)^2 by unfold a; rw [add_halves]])
    obtain ⟨u,h,hh⟩ := hD.post V.dec.mer
    exact ⟨u,h, (hc'.post V.dec.mer).le hh.le le_rfl⟩
  · intro hub
    obtain ⟨u,h,h₁,hv₁⟩ := hb hub
    refine ⟨_,h,h₁,fun i => ?_⟩
    rw [show i = 0 from Subsingleton.elim .., hv₁]
    obtain ⟨_,_,_,_,p₁,p₂,p₃,p₄,p₅,p₆⟩ := vp
    exact ⟨hu,_,_,_,_,p₁,p₂,p₃,p₄,p₅,p₆.trans (mul_le_mul_of_nonneg_left
      (half_le_self (sq_nonneg _)) (Cost.nonneg _))⟩
  · rw [one_smul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]
