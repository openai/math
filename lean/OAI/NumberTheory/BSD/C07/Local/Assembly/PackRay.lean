module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.FocusRay
public import OAI.NumberTheory.BSD.C07.Local.Assembly.Detect

/-!
# Choosing rays and common base width
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}

open Filter

private theorem large (B : Box) (e : ℝ) (he : 0 < e) :
    ∀ᶠ q : ℚ in atTop, e ≤ Ray.cap B q q := by
  obtain ⟨a,ha⟩ := exists_rat_gt (2*e / B.band.lower)
  obtain ⟨c,hc⟩ := exists_rat_gt (2*e)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop c] with q hq hq'
  have v := ha.trans_le (Rat.cast_le.mpr hq)
  have w := hc.trans_le (Rat.cast_le.mpr hq')
  rw [div_lt_iff₀ B.band.lower_pos, mul_comm (q : ℝ)] at v
  have eq : harm (2*e) (2*e) = e := by rw [harm_self]; ring
  exact eq.ge.trans (harm_mono (by positivity) (by positivity) v.le w.le)

namespace Beacon

variable (b : Beacon S E p ω)

theorem pack_rays (B : Box) (m : ℚ) :
    ∃ q, 0 < q ∧ m ≤ q ∧
    ∃ n : ℕ, 0 < n ∧ (q : ℝ) ≤ n ∧
    ∃ r : Fin n → Ray, Function.Injective (fun i => (r i).τ) ∧
      ∀ i, Deep (r i) B ∧ (r i).Fits B q q ∧
        (b.skew (r i)).Fits (B.shift (logp p)) q q := by
  let B' := B.shift (logp p)
  let l := B.band.upper
  let e := l * B.h + (l * 1 + 1)
  have hl : 0 < l := B.band.upper_pos
  have he : 0 < e :=
    add_pos (mul_pos hl B.pos) (add_pos (mul_pos hl zero_lt_one) zero_lt_one)
  have he' : 0 < p.val.val * e := mul_pos (Nat.cast_pos.mpr p.val.2.pos) he
  obtain ⟨q,hq,hm,h,h'⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop m).and ((large B _ he).and (large B' _ he')))).exists
  obtain ⟨n,hn⟩ := exists_nat_gt (q : ℝ)
  let τ : Fin n ↪ Dyad := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  refine ⟨q,hq,hm,n,Nat.cast_pos.mp ((Rat.cast_pos.mpr hq).trans hn),hn.le,
    (fun i => ⟨l,e,τ i⟩),τ.injective,fun i =>
      ⟨le_rfl,⟨⟨hq,hq⟩,le_rfl,he,h⟩,⟨hq,hq⟩,?_,he',h'⟩⟩
  rw [Box.shift_band, Band.shift_upper, exp_logp, mul_comm]
  exact le_rfl

end Beacon
end OAI.NumberTheory.BSD.C07.Local
