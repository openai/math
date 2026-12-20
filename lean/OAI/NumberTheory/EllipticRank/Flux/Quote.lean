module
public import OAI.NumberTheory.EllipticRank.FQ.Ore
public import OAI.NumberTheory.EllipticRank.Flux.Rich

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open _root_.OAI.NumberTheory.EllipticRank.Inv Palette OAI.NumberTheory.RankCircuits.Flow
open scoped BigOperators

namespace Quote
variable (F : Frame) {a b c : Shape F.g}

private abbrev keyOre (k : F.C.Key) (i : (F.C.shape k).Iso a) :=
  (Bundle.single F.C k).turn i

private abbrev seedOre (k : F.C.Key) (i : (F.C.shape k).Iso a) :=
  (Bundle.single F.C.tokens (.seed k)).turn i

private theorem ask_eq (k : F.C.Key) (i : (F.C.shape k).Iso a)
    (y : Bundle F.C b) (test : F.roll.Ω → (a.prod b).Hom c) (w : Oracle.World) :
    Coupon.ask ⟨a,b,y,fun _ => c,test,0⟩ F.C.offer (F.reader.table w) (seedOre F k i)
    = 𝔼 t, F.feeMap ((keyOre F k i).prod y) (test t) w := by
  let r : Ctx.Reindex
      ((seedOre F k i).ctx.prod (F.C.offer.ctx y.ctx))
      (F.C.offer.ctx ((keyOre F k i).prod y).ctx) :=
    ⟨Equiv.refl _, ⟨fun x j => (x.1 j, x.2 j), fun x => (fun j => (x j).1,fun j => (x j).2),
      fun _ => rfl, fun _ => rfl⟩,
      by rintro (_ | _) <;> rfl, by rintro (_ | _) x <;> rfl⟩
  unfold Coupon.ask
  refine Finset.expect_congr rfl (fun t _ => ?_)
  have hd := (F.reader.blanket w).reindex r none 0
    (Test.exact 1 (fun x j => test t (x j)))
  rw [Test.exact_pull] at hd
  exact hd

private theorem conc (d : Coupon F.C F.roll) (x : Bundle F.C.tokens d.src)
    (k : F.C.Tok) (B S : ℝ) :
    Convex ℝ {p : F.Table | S ≤ F.s.L * p.rkey k - 2 * F.s.L * d.ask F.C.offer p x - B + F.s.dust} := by
  intro p hp q hq u v hu hv e
  simp only [Set.mem_ofPred_eq] at *
  rw [show Db.rkey (u • p + v • q) k = u * p.rkey k + v * q.rkey k by rfl,
    show d.ask F.C.offer (u • p + v • q) x = u * d.ask F.C.offer p x + v * d.ask F.C.offer q x by
      simp [Coupon.ask, Db.ent, Finset.expect_add_distrib, ← Finset.mul_expect]]
  linear_combination u*hp + v*hq + (F.s.dust-B-S) * e

private theorem feeMap_bound (x : Bundle F.C a) (f : a.Hom b) (w : Oracle.World) :
    |F.feeMap x f w| ≤ 1 * (F.s.M : ℝ) ^ 20 := by
  apply (F.reader.blanket w).bound none
    ⟨F.C.offer.ctx x.ctx,0,Test.exact 1 (fun y j => f (y j))⟩ (by norm_num)
  exact ⟨by simp, fun r hr => (show r = _ from Finset.mem_singleton.mp hr) ▸ le_rfl⟩

open scoped NNRat in
private theorem affine {I : Type} [Fintype I] [Nonempty I] (f : I → Oracle.Reader)
    {σ : Oracle.Form} {P} (hs : Oracle.Supports σ P) {B r s : ℝ}
    (h : ∀ i w, |f i w| ≤ B)
    (pos : ∀ w, P w → r * (𝔼 i, f i w) ≤ s) :
    r * (𝔼 i, σ (f i)) ≤ s := by
  have t := hs.positive ((fun _ => s) - r • (𝔼 i, f i)) (|s|+|r| * B)
  have ex : σ (𝔼 i, f i) = 𝔼 i, σ (f i) :=
    map_expect (σ.restrictScalars ℚ≥0) _ _
  simpa only [map_sub, hs.const, map_smul, ex, smul_eq_mul, sub_nonneg] using t
    (fun w => by
      rw [Pi.sub_apply,Pi.smul_apply,Finset.expect_apply,smul_eq_mul]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      have := Finset.abs_expect_le Finset.univ (fun i => f i w)
      gcongr
      exact this.trans (Finset.expect_le Finset.univ_nonempty fun i _ => h i w))
    (fun w hw => by
      rw [Pi.sub_apply,Pi.smul_apply,Finset.expect_apply,smul_eq_mul]
      exact sub_nonneg.mpr (pos w hw))

variable (y : Bundle F.C b) (test : F.roll.Ω → (a.prod b).Hom c)

/-- A certificate: readers satisfy a bound in any realization at the given ticket. -/
def Cert (S : ℝ) (x : Bundle F.C a) (k : Oracle.Ticket) : Prop :=
  ∀ σ, Oracle.Supports σ (fun w => w.card ≤ F.s.M ∧ k ∈ w) →
    2 * F.s.L * (𝔼 t, σ (F.feeMap (x.prod y) (test t))) ≤
      F.s.L * (F.normOre x + (F.s.M : ℝ)⁻¹) - F.feeOre x + F.s.dust - S

/-- Achievable sandwich certificate: acceptance plus a certified winner. -/
def Posted (S : ℝ) :=
  F.accept ⟨a,b,y,fun _ => c,test,S⟩ ∧
  ∃ x : Bundle F.C a, x.l.size = 1 ∧ ∃ k, Cert F y test S x k

/-- From richness to Posted: promote the winner clause from extra tables
  along convexity and ticket realization. -/
theorem posted_of_richAt
    (h : RichAt F.extra ⟨a,b,y,fun _ => c,test,0⟩) : ∃ S, Posted F y test S := by
  obtain ⟨S,k,i,acc,win⟩ := h
  let x := keyOre F k i
  let d : Coupon F.C F.roll := ⟨a,b,y,fun _ => c,test,0⟩
  let m : F.Menu := ⟨∅,by simp,by simp⟩
  obtain ⟨q,hq⟩ := F.reader.honors (.menu m) trivial
  refine ⟨S,acc,x,?_,q,fun σ hs => ?_⟩
  · change Fintype.card Unit = 1
    simp
  apply affine _ hs (fun i w => feeMap_bound ..)
  intro w hw
  have extra : F.reader.table w ∈ convexHull ℝ (F.extra m) :=
    (show Palette.Prices F.extra m _ from hq w hw.1 hw.2).extra
  have cv := conc F d (seedOre F k i) (.seed k) (F.cost (.key k)) S
  have ax {S : Set F.Table} (hs : Convex ℝ S) (he : F.extra m ⊆ S) : F.reader.table w ∈ S :=
    convexHull_min he hs extra
  have t := ax cv (fun p hp => win m p hp)
  simp only [d,Set.mem_ofPred_eq] at t
  rw [ask_eq] at t
  have en : F.normOre x = F.rate (.key k) := by
    change ∑ _ : Unit, F.rate (.key k) = _
    simp
  have ec : F.feeOre x = F.cost (.key k) := by
    change ∑ _ : Unit, F.cost (.key k) = _
    simp
  have le : (F.reader.table w).rkey (.seed k) - F.rate (.key k) ≤ (F.s.M : ℝ)⁻¹ :=
    (abs_le.mp ((F.reader.blanket w).fresh (.key k))).2
  have : 0 ≤ F.s.L := le_trans (by positivity) F.s.l_le
  rw [en,ec]
  unfold x
  linear_combination t + F.s.L * le
