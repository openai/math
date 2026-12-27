module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Rect

/-!
# Product laws and interchange for rectangles
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open SharedCat
open scoped Classical

variable {L K M : Type*} [Lattice L] [BoundedOrder L] [Lattice K] [BoundedOrder K]
  [Lattice M] [BoundedOrder M]
variable {b : L → ℝ} {c : K → ℝ} {d : M → ℝ} (r : Rect b c d)
variable (B : Band L)


namespace Rect
variable (f : SimpleScore L) (g : SimpleScore K)

lemma scale_sum (a) : (r.sum f g).scale a = r.sum (f.scale a) (g.scale a) := by
  simp [sum,scale_add]

lemma pair_left (f' : SimpleScore L) :
    (f.pushL r.left).pair (f'.pushL r.left) d = c ⊤ • f.pair f' b := by
  rw [pair_pushL, ← pair_mul_fn]
  simp [r.left_volume,mul_comm]

lemma law_left :
    (f.pushL r.left).law d = c ⊤ • f.law b := by
  rw [law_pushL, ← law_mul_fn]
  simp [r.left_volume,mul_comm]

lemma pair_right (g' : SimpleScore K) :
    (g.pushL r.right).pair (g'.pushL r.right) d = b ⊤ • g.pair g' c :=
  r.swap.pair_left ..

lemma law_right : (g.pushL r.right).law d = b ⊤ • g.law c := r.swap.law_left _

lemma localLaw_corner (x y) :
    (f.pushL r.left).localLaw d (r.left x ⊓ r.right y) =
      c y • f.localLaw b x := by
  rw [localLaw,law_pushL,localLaw,← law_mul_fn]
  simp [← inf_assoc,← map_inf,r.volume,mul_comm]

lemma localLaw_left (x) :
    (f.pushL r.left).localLaw d (r.left x) = c ⊤ • f.localLaw b x := by
  simpa using r.localLaw_corner f x ⊤

lemma localLaw_right (y) :
    (f.pushL r.left).localLaw d (r.right y) = c y • f.law b := by
  simpa using r.localLaw_corner f ⊤ y

lemma pair_product (hb : IsVol b) (hc : IsVol c) :
    (f.pushL r.left).pair (g.pushL r.right) d = (f.law b).prod (g.law c) := by
  apply FiniteLaw.ext_rect
  intro x y
  have hd : d ⊥ = 0 := by simpa [hb.bot] using r.left_volume ⊥
  rw [pair_rect,level_pushL,level_pushL,r.volume,hd,sub_zero,FiniteLaw.prod_apply]
  rw [show b (f.level x) = f.law b (fun z => if x ≤ z then 1 else 0) from
    by rw [law_tail,hb.bot,sub_zero], ← FiniteLaw.eval_mul_const]
  exact FiniteLaw.eval_congr _ fun u => by by_cases h : x ≤ u <;> simp [h,law_tail,hc.bot]

variable [IsModularLattice M]

lemma law_mixed (hb : IsVol b) (hc : IsVol c) (hd : IsMod d)
    {f : SimpleScore L} {g : SimpleScore K} {u : SimpleScore M} {φ}
    (hu : Reads (f.pushL r.left) (g.pushL r.right) u φ) :
    u.law d = ((f.law b).prod (g.law c)).map φ := by
  rw [hu.law hd,r.pair_product _ _ hb hc]

lemma law_sum (hb : IsVol b) (hc : IsVol c) (hd : IsMod d) :
    (r.sum f g).law d = ((f.law b).prod (g.law c)).map (fun z => z.1+z.2) :=
  r.law_mixed hb hc hd (Reads.fst.add Reads.snd)

lemma law_sum_exp (hb : IsVol b) (hc : IsVol c) (hd : IsMod d) (a) :
    (r.sum f g).law d (fun t => Real.exp (a*t)) =
      f.law b (fun t => Real.exp (a*t)) * g.law c (fun t => Real.exp (a*t)) := by
  simp [r.law_sum f g hb hc hd,mul_add,Real.exp_add,FiniteLaw.eval_const_mul,FiniteLaw.eval_mul_const]

section Mixed
variable {f g} {u : SimpleScore M} {φ : ℝ × ℝ → ℝ}
  (hb : IsVol b) (hc : IsVol c) (hd : IsSize d)
  (hu : Reads (f.pushL r.left) (g.pushL r.right) u φ)
include hb hc hd hu

lemma mixed_left (x) :
    u.localLaw d (r.left x) = ((f.localLaw b x).prod (g.law c)).map φ := by
  let B : Band L := ⟨⊥,x,bot_le⟩
  have h := (r.band B hc.modular hd).law_mixed (hb.grFn B) hc (hd.grFn _).modular
    (r.band_reads B hb.modular hc.modular hd hu)
  rw [Band.law_gr _ _ hd.modular,Band.law_gr _ _ hb.modular] at h
  simpa [B] using h

lemma mixed_right (y) :
    u.localLaw d (r.right y) = ((f.law b).prod (g.localLaw c y)).map φ := by
  apply (r.swap.mixed_left hc hb hd hu.swap y).trans
  ext p
  simp only [FiniteLaw.map_apply,FiniteLaw.prod_apply]
  exact FiniteLaw.swap _ _ (fun v w => p (φ (w,v)))

lemma mixed_corner (x y) :
    u.localLaw d (r.left x ⊓ r.right y) =
      ((f.localLaw b x).prod (g.localLaw c y)).map φ := by
  let B : Band L := ⟨⊥,x,bot_le⟩
  have h := (r.band B hc.modular hd).mixed_right (hb.grFn B) hc (hd.grFn _)
    (r.band_reads B hb.modular hc.modular hd hu) y
  rw [Band.localLaw_gr _ _ hd.modular,Band.law_gr _ _ hb.modular,band_right] at h
  rw [inf_comm]
  simpa [B] using h

end Mixed

omit [IsModularLattice M] in
lemma inf_le_sum (a e) :
    r.left (f.level a) ⊓ r.right (g.level e) ≤ (r.sum f g).level (a+e) :=
  inf_le_level_add (f := f.pushL r.left) (g := g.pushL r.right) le_rfl

omit [IsModularLattice M] in
lemma right_add_induction (hc : IsMod c) (hd : IsSize d)
    {g g' : SimpleScore K} {x y t}
    (h : ∀ a e, t ≤ a+e → r.left x ⊓ r.right (g.level a ⊓ g'.level e) ≤ y) :
    r.left x ⊓ r.right ((g+g').level t) ≤ y :=
  level_add_induction (fun k => r.left x ⊓ r.right k ≤ y) (by simp)
    (fun _ _ ha he => (r.inf_sup hc hd ..).le.trans (sup_le ha he)) h

/-- Interchange law, despite lack of general associativity. -/
lemma sum_add (f' : SimpleScore L) (g' : SimpleScore K)
    (hb : IsMod b) (hc : IsMod c) (hd : IsSize d) :
    r.sum (f+f') (g+g') = r.sum f g + r.sum f' g' := by
  apply strict_eq_of_le (lovasz_strictMono hd.strictMono)
  · apply add_le_iff'.mpr
    intro x y
    rw [level_pushL,level_pushL]
    apply r.right_add_induction hc hd
    intro e e' he
    rw [inf_comm]
    apply r.swap.right_add_induction hb hd
    intro a a' ha
    rw [swap_left,swap_right,inf_comm,map_inf,map_inf,inf_inf_inf_comm]
    exact (inf_le_inf (r.inf_le_sum f g ..) (r.inf_le_sum f' g' ..)).trans
      (inf_le_level_add (by linarith only [ha,he]))
  · simp only [sum,pushL_add,lovasz_add _ _ _ hd.modular]
    exact (add_add_add_comm ..).le

section PairSum
variable [IsModularLattice L] [IsModularLattice K]
variable (f' : SimpleScore L) (g' : SimpleScore K)
variable (hb : IsVol b) (hc : IsVol c) (hd : IsSize d)
include hb hc hd

/-- Pair law product via the laws of all positive combinations. -/
lemma pair_sum :
    (r.sum f g).pair (r.sum f' g') d = ((f.pair f' b).prod (g.pair g' c)).map
      (fun z => (z.1.1 + z.2.1, z.1.2 + z.2.2)) := by
  apply FiniteLaw.ext_combo
  intro t ht
  rw [← (Reads.fst.add (Reads.snd.scale ht.le)).law hd.modular,scale_sum,
    ← r.sum_add _ _ _ _ hb.modular hc.modular hd,r.law_sum _ _ hb hc hd.modular,
    (Reads.fst.add (Reads.snd.scale ht.le)).law hb.modular,
    (Reads.fst.add (Reads.snd.scale ht.le)).law hc.modular]
  ext φ
  simp only [FiniteLaw.map_apply,FiniteLaw.prod_apply]
  exact FiniteLaw.eval_congr _ fun _ => FiniteLaw.eval_congr _ fun _ =>
    congrArg φ (by ring)

lemma displacement_sum :
    (r.sum f g).displacement (r.sum f' g') d =
      ((f.displacement f' b).prod (g.displacement g' c)).map fun z => z.1 + z.2 := by
  ext φ
  simp only [displacement,r.pair_sum f g f' g' hb hc hd,FiniteLaw.map_apply,FiniteLaw.prod_apply]
  exact FiniteLaw.eval_congr _ fun _ => FiniteLaw.eval_congr _ fun _ =>
    congrArg φ (by ring)

lemma mgf_sum :
    (r.sum f g).mgf (r.sum f' g') d = f.mgf f' b * g.mgf g' c := by
  rw [← displacement_exp,← displacement_exp,← displacement_exp,
    r.displacement_sum f g f' g' hb hc hd]
  simp [Real.exp_add,FiniteLaw.eval_const_mul,FiniteLaw.eval_mul_const]

lemma displacement_same_left :
    (r.sum f g).displacement (r.sum f g') d = b ⊤ • g.displacement g' c := by
  ext
  rw [r.displacement_sum f g f g' hb hc hd]
  simp [displacement,pair_self,law_constant,hb.bot]

lemma dsq_same_left :
    (r.sum f g).dsq (r.sum f g') d = b ⊤ * g.dsq g' c := by
  simpa [displacement,dsq] using congrArg (fun E : FiniteLaw ℝ => E (fun x => x^2))
    (r.displacement_same_left f g g' hb hc hd)

lemma dsq_same_right :
    (r.sum f g).dsq (r.sum f' g) d = c ⊤ * f.dsq f' b := by
  simpa [swap_sum] using r.swap.dsq_same_left g f f' hc hb hd

end PairSum
end Rect

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
