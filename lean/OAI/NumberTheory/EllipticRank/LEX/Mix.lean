module

public import Mathlib.Analysis.Convex.Continuous
public import OAI.NumberTheory.EllipticRank.LEX.Stamp
public import OAI.NumberTheory.RankCircuits.DeskTheory.Current

/-!
# Stitching raw prices

Extends Kit convexity from OAI.NumberTheory.RankCircuits (same proofs with all depths varying).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Flow.Test

variable {P : Ports} {Ω : Type} {s : ℝ} {X Y T : Test P Ω}

/-- Mix the depths. -/
inductive Mix (s : ℝ) : Test P Ω → Test P Ω → Test P Ω → Prop
  | shift (T : Test P Ω) (a b) :
      Mix s (T.shift a) (T.shift b) (T.shift ((1-s)*a + s*b))
  | add {X Y T X' Y' T'} :
      Mix s X Y T → Mix s X' Y' T' → Mix s (X + X') (Y + Y') (T + T')

lemma Mix.refl (T : Test P Ω) : Mix s T T T := by simpa using Mix.shift (s := s) T 0 0

lemma Mix.read (k : Band P) (f : Ω → k.Val) (a b) :
    Mix s {⟨a,k,f⟩} {⟨b,k,f⟩} {⟨(1-s)*a+s*b,k,f⟩} := by
  simpa [Read.retime] using Mix.shift (s := s) ({⟨0,k,f⟩} : Test P Ω) a b

lemma mix_dil (T : Test P Ω) (s a b) :
    Mix s (T.dil a) (T.dil b) (T.dil ((1-s)*a+s*b)) := by
  induction T using Test.induction with
  | zero => exact Mix.refl 0

  | step r T ih =>
    rw [add_dil, add_dil, add_dil]
    refine Mix.add ?_ ih
    simpa [Read.retime, add_mul, mul_assoc] using
      Mix.read (s := s) r.band r.fn (a*r.depth) (b*r.depth)

lemma Mix.tape (m : Mix s X Y T) :
    DeskTheory.Proof.Tape.Mix s (DeskTheory.Proof.tape X)
      (DeskTheory.Proof.tape Y) (DeskTheory.Proof.tape T) := by
  induction m with
  | shift => exact DeskTheory.Proof.tape_mix ..
  | add _ _ i j => simpa using i.add j

end Flow.Test

namespace DeskTheory.Proof

open Config Clock Filter
open scoped Topology NumberField
open Flow (Test Ctx Ports)

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω α : Type}

namespace Lab

variable {P : Ports} {v : Flavor K} {s : ℝ} {X Y T : Test P α}

omit [NumberField K] in
lemma manifest_mix (m : Test.Mix s X Y T) :
    Mix s (manifest S K X) (manifest S K Y) (manifest S K T) := by
  induction m with
  | shift => simp only [manifest_shift]; exact mix_shift_same ..
  | add _ _ i j => simpa using i.add j

variable [Finite Ω] [Nonempty Ω] (L : Lab C v P)

lemma meter_mix {x y z : Config S K Ω} {h p}
    (hx : Plug h x p) (hy : Plug h y p) (hz : Plug h z p)
    (hs : s ∈ Set.Icc 0 1) (m : Mix s x y z) (mt : Test.Mix s X Y T) :
    L.meter h z p T ≤ (1-s)*L.meter h x p X + s*L.meter h y p Y :=
  L.convex ((hx.stage _).legit _) ((hy.stage _).legit _) ((hz.stage _).legit _) hs
    (m.add ((manifest_mix mt).pull p)) (mt.tape.pull p)

lemma mount_mix {x y z : Reel C Ω α} (hx : x.Roll) (hy : y.Roll) (hz : z.Roll)
    (hs : s ∈ Set.Icc 0 1) (w : Reel.Blend s x y z) (mt : Test.Mix s X Y T) (h : ℝ) :
    L.mount z h T ≤ (1-s)*L.mount x h X + s*L.mount y h Y := by
  apply le_of_tendsto_of_tendsto (L.tendsto_mount hz h _)
    (((L.tendsto_mount hx h _).const_mul _).add ((L.tendsto_mount hy h _).const_mul _))
  filter_upwards [Clock.eventually_ge 0] with d hd
  unfold raw
  rw [w.left,w.right,w.q hd, mul_sub, mul_sub, ← add_sub_add_comm]
  exact sub_le_sub (L.meter_mix
    (mount_plug (hx.valid hd) h _) (mount_plug (hy.valid hd) h _) (mount_plug (hz.valid hd) h _)
    hs ((w.mix hd).add (.refl _)) mt) le_rfl

lemma pay_mix {x y z : Reel C Ω α} (hx : x.Run) (hy : y.Run) (hz : z.Run)
    (hs : s ∈ Set.Icc 0 1) (w : Reel.Blend s x y z)
    (p : x.price v 0 = z.price v 0) (q : y.price v 0 = z.price v 0)
    (mt : Test.Mix s X Y T) :
    L.pay z T ≤ (1-s)*L.pay x X + s*L.pay y Y := by
  obtain ⟨h,i,j,k⟩ := (hx.anchors.and (hy.anchors.and hz.anchors)).exists
  rw [L.pay_eq hx i, L.pay_eq hy j, L.pay_eq hz k,p,q,mul_sub,mul_sub,
    ← add_sub_add_comm, ← add_mul, sub_add_cancel, one_mul]
  exact sub_le_sub (L.mount_mix hx.toRoll hy.toRoll hz.toRoll hs w mt h) le_rfl

end Lab

namespace Kit
variable {k : Kit C} (c : Ctx k.flow) (v : Option (FinPlace K))
  {X Y T : Test (ports S v) c.Ω}

lemma Q_mix {s : ℝ} (hs : s ∈ Set.Icc 0 1) (m : Test.Mix s X Y T) (a b) :
    c.Q v ((1-s) • a + s • b) T ≤ (1-s)*c.Q v a X + s*c.Q v b Y := by
  rw [Q_eq, Q_eq, Q_eq]
  exact (k.lab v).pay_mix (rig_run c a) (rig_run c b) (rig_run c _) hs
    (Reel.Blend.rename
      (Reel.Blend.pi fun i => (Reel.Blend.refl _ s).placeAt (a i) (b i)) _ _)
    (by rw [rig_base,rig_base]) (by rw [rig_base,rig_base]) m

lemma continuous_dil (T : Test (ports S v) c.Ω) (b) :
    Continuous fun a => c.Q v (a • b) (T.dil a) := by
  suffices h : ConvexOn ℝ Set.univ (fun a => c.Q v (a • b) (T.dil a)) from
    continuousOn_univ.mp (h.continuousOn isOpen_univ)
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp hq e
  obtain rfl : p = 1 - q := eq_sub_of_add_eq e
  simpa only [smul_eq_mul, add_smul, mul_smul] using
    Q_mix c v ⟨hq, sub_nonneg.mp hp⟩ (T.mix_dil _ x y) (x • b) (y • b)

lemma mix_stitch {Y : Exact c.Ω} (h : X.Stitch Y T) {s u w : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (eu : (1-s)*u = 1) (ew : s*w = 1) :
    ∃ A B D, Test.Mix s A B D ∧ A ≤ X.dil u ∧ B ≤ widen (Y.dil w) ∧ T ≤ D := by
  induction h with
  | zero => exact ⟨_,_,_,.refl 0, Test.nonneg, Test.nonneg, le_rfl⟩
  | down _ l ih =>
    obtain ⟨_,_,_,m,a,b,t⟩ := ih
    exact ⟨_,_,_,m,a,b,l.trans t⟩

  | add _ _ i j =>
    obtain ⟨_,_,_,m,a,b,t⟩ := i
    obtain ⟨_,_,_,m',a',b',t'⟩ := j
    exact ⟨_,_,_,m.add m', Test.add_le.mpr ⟨a,a'⟩, Test.add_le.mpr ⟨b,b'⟩, add_le_add t t'⟩
  | @give k f d e l r =>
    refine ⟨_,_,_,.read k f (u*d) (w*e),
      Test.dil_mono _ hu (Test.singleton_le.mpr l), ?_, ?_⟩
    · have j : Test.exact (w*e) f ≤ widen (J := ports S v) (Y.dil w) :=
        Test.widen_mono (Test.dil_mono _ hw r)
      exact Test.singleton_le.mpr (.determined (Test.exact_le.mp j))
    · rw [← mul_assoc, ← mul_assoc s, eu, ew, one_mul, one_mul]

lemma limit_widen (Y : Exact c.Ω) (b) :
    Tendsto (fun w : ℝ => w⁻¹ * c.Q v (w • b) (widen (Y.dil w)))
      atTop (𝓝 (c.Q none b Y)) := by
  cases v with
  | some v => simpa [div_eq_inv_mul, Test.dil] using cold_limit c v b Y
  | none =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with w hw
    rw [Test.widen_plain, Test.dil, cold_scale _ _ _ hw.le, inv_mul_cancel_left₀ hw.ne']

lemma Q_stitch {Y : Exact c.Ω} (h : X.Stitch Y T) (a b) :
    c.Q v (a + b) T ≤ c.Q v a X + c.Q none b Y := by
  let p (w : ℝ) := 1 - w⁻¹
  have tp : Tendsto p atTop (𝓝 1) := by
    simpa [p] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  have ti : Tendsto (fun w => (p w)⁻¹) atTop (𝓝 1) := by simpa using tp.inv₀ one_ne_zero
  have t : Tendsto (fun w => p w * c.Q v ((p w)⁻¹ • a) (X.dil (p w)⁻¹))
      atTop (𝓝 (c.Q v a X)) := by
    simpa [Function.comp_def] using tp.mul (((continuous_dil c v X a).tendsto 1).comp ti)

  apply ge_of_tendsto (t.add (limit_widen c v Y b))
  filter_upwards [tp.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop 0] with w hp hw
  change 0 < p w at hp
  obtain ⟨_,_,D,m,x,y,t⟩ := mix_stitch c v h
    (inv_nonneg.mpr hp.le) hw.le (mul_inv_cancel₀ hp.ne') (inv_mul_cancel₀ hw.ne')
  have j := Q_mix c v ⟨inv_nonneg.mpr hw.le, sub_nonneg.mp hp.le⟩ m
    ((p w)⁻¹ • a) (w • b)
  rw [smul_smul, show 1-w⁻¹ = p w from rfl,
    mul_inv_cancel₀ hp.ne', one_smul,
    smul_smul, inv_mul_cancel₀ hw.ne', one_smul] at j
  exact (mono c v _ (t.trans Test.fst_le)).trans
    (j.trans (add_le_add
      (mul_le_mul_of_nonneg_left (mono c v _ (x.trans Test.fst_le)) hp.le)
      (mul_le_mul_of_nonneg_left (mono c v _ (y.trans Test.fst_le)) (inv_nonneg.mpr hw.le))))

end Kit
end DeskTheory.Proof
end OAI.NumberTheory.RankCircuits
