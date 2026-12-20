module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Resolution
public import OAI.NumberTheory.EllipticRank.Oscillator.Body.Roast

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Arena.Pt Radio

namespace Skim

variable {E : EC.Env} {A : Arena topS} {V : A.Obj} {B C : Obj.{0}}

@[internal] def junk (n : Coin ⟶ᵢ C) : Draw E C := ★(fun z => n z.2.2.1)

@[internal] def Left (s : Draw E B) := ★(Factors s (fun z => (z.1,z.2.1)))

private abbrev I := HFin slips

@[internal] private def stock (E : EC.Env) :
    Source E ⟶ᵢ (Packet E ×ᵢ (I ⟶ᵢ HalfSlip)) ×ᵢ Rooms E :=
  ★(fun z => ((z.1.1,fun i => (z.1.2 i).1),z.2))

@[internal] private def rackNoise (n : Coin ⟶ᵢ C) : Source E ⟶ᵢ I ⟶ᵢ C :=
  ★(fun z i => n (z.1.2 i).2.1)

variable {s : Draw E B} {n : Coin ⟶ᵢ C}

private theorem left_stock (h : Left s) (j) :
    hFactors (primary (coupons s j)) (stock E) := by
  standardize with h; intro _ _ e
  obtain ⟨a,b⟩ := Prod.mk.inj (Prod.mk.inj e).1
  exact h (Prod.ext a (by split; exact congrFun b _; rfl))

private theorem rack_mutual : hMutual (rackNoise (E:=E) n) := by
  standardize
  exact (Mutual.pi.pull (Uniform.fst.comp Uniform.snd)).of
    (fun _ _ _ e => congrArg (fun z => n z.2.1) e)

private theorem rack_indep : hIndep (rackNoise n) (stock E) := by
  have h : hIndep (P:=Coupon) (B:=C) ★(fun z => n z.2.1) (★(Prod.fst) : Coupon ⟶ᵢ HalfSlip) := by
    standardize; exact Indep.fst_snd.symm.of (fun _ _ e => congrArg (fun z => n z.1) e) (.refl _)
  standardize with h
  exact ((h.iid _).reveal.pull (Uniform.equiv (Equiv.prodComm ..))).reveal.of
    (.refl _) (fun _ _ e => Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).2 (Prod.mk.inj (Prod.mk.inj e).1).1) (Prod.mk.inj e).2)

private theorem rack_entropy (i : I) :
    hH (coord (rackNoise (E:=E) n) i) = hH (junk (E:=E) n) := by
  have b : hval i < slips := by standardize; exact i.isLt
  rw [← coupon_h _ (by rwa [← spool_count] : hval i < 2^spool),← primary_h]
  standardize with b; simp only [dite_eq_left b]

@[internal] private def oneMask (j : ℕˢ) : IPred I := ★(fun i => i.val = j)

private theorem rack_face {j : ℕˢ} (hj : j < 2^spool) :
    hSame (primary (coupons (junk n) j)) (face (rackNoise (E:=E) n) (oneMask j)) := by
  rw [← spool_count] at hj
  standardize with hj; simp only [dite_eq_left hj]
  constructor <;> intro _ _ e
  · exact congrFun e ⟨⟨j,hj⟩,rfl⟩
  · funext ⟨⟨k,_⟩,p⟩; change k = j at p; subst k; exact e

@[internal] private def pins : ℕˢ ⟶ᵢ Vec I := opack fun j => bulb (oneMask j)
private theorem pins_val (j) : pins j = bulb (oneMask j) := by standardize; rfl

private def mean := roast spool pins
private theorem mean_apply (i : I) : mean i = (slips:ℝˢ)⁻¹ := by
  unfold mean; have h := spool_count
  standardize with h
  beta_reduce
  rw [Tree.avg_uniform]
  rw [Finset.sum_eq_single_of_mem i.val]
  · simp [h]
  · exact Finset.mem_range.mpr (i.isLt.trans_eq h)
  · intro j _ k; exact ite_eq_right (Ne.symm k)

private theorem pins_box (j) (_ : j < 2^spool) : InBox (pins j) := by
  rw [pins_val]; exact bulb_inBox _

variable {c : Console E V}

private theorem mean_near (w : Wick c.toGourd (rackNoise n) (stock E)) : (w.run mean).Near sampleS 0 := by
  rw [Arena.Pt.Near,d_zero]
  have r : (w.run mean).norm ^ 2 = topS.res (W*((slips:ℝˢ)⁻¹ * hH (junk (E:=E) n))) := by
    have h : InBox mean := roast_box _ pins_box
    rw [← pair_self, w.pair h h]
    congr 2
    have p := mean_apply; have q := rack_entropy (E:=E) (n:=n)
    standardize with p q
    simp only [p,q,FMeasure.eval_count,Finset.sum_const]
    simp
    rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _), Nat.card_fin, ← mul_assoc]
    congr 1
    grind
  rtrop [info_draw (E:=E)]

theorem skim [Oven V] (c : Console E V)
    (x : WideArrow s) (h : Left s) (y : WideArrow n) :
    (c.sample (joint s (junk n))).Near sampleS (c.sample s) := by
  have ic : hcard I = slips := by standardize; simp
  obtain ⟨w⟩ := c.gold.wick (by rw [ic]; trop) (by brief)
    (rack_indep (n:=n)) rack_mutual (by brief) (by brief) (by brief)
  have a := mean_near w
  suffices c.sample (joint s (junk n)) = c.sample s + w.run mean by
    rw [this]
    simpa using (Near.refl (c.sample s)).add a

  have u : c.Warm (stock E) c.center := c.warm.mono (by
    standardize; exact fun _ _ e => (Prod.mk.inj e).2)
  have v (j) (hj : j < 2^spool) : c.Warm (stock E) (c.note (coupons s j)) :=
    (c.warm_pos _ (primary_wide (coupon_wide x hj))).mono (left_stock h _)

  unfold Console.sample Console.play mean
  rw [← w.roast spool_full _ (by legal)
    (fun j hj _ => (u.add (v j hj)).split w) _ pins_box]
  refine bake_congr (by legal) (by legal) fun j hj => ?_

  rw [← (u.split w (pins_box _ hj)).assoc ((v j hj).split w (pins_box _ hj)),
    pins_val,w.bulb,← c.pos_same (rack_face hj)]
  unfold Quarry.note
  rw [← c.pos_joint _ (primary_wide (coupon_wide x hj))
    (primary_wide (coupon_wide (by brief) hj))]
  · congr 2; standardize; rfl
  · refine rack_indep (n:=n) |>.symm.of (left_stock h _) ?_
    refine ((hSame_iff ..).mp (rack_face hj)).1.trans ?_
    standardize; exact fun _ _ e => funext fun _ => congrFun e _
