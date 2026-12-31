module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Chain
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PacketAmplitudeRecordsAndPrices
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.LPStatement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Raw.Leaks
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.FrozenKernel
import OAI.Analysis.NormEstimates.Triangle


open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Filter Set Metric _root_.MeasureTheory
open scoped Topology ContDiff

namespace VorticityPreparation.LayerGeneration.Purify.Raw

open Amp Brush
open scoped FastVector

variable {p : TierBudgets} {A : Set R3} {d : Log} {o : Op} {t : ℝ} {X : R3}

/-! ## Transport estimates from leading wash -/

section Stroke

@[expose] public def Protect (A S : Set R3) := ∀ x ∈ A, closedBall x 500 ⊆ S

/-- Working with a single tape and protected region. -/
structure Stroke (p : TierBudgets) (A : Set R3) (d : Log) (o : Op) : Prop where
  raw : d.tape.Raw p o false d.fog
  protect : Protect A d.tape.dom
  op : o ≠ .finish

lemma stroke {S : Set R3} (hd : d.Good p o S) (hA : Protect A S) (ho : o ≠ .finish) :
    Stroke p A d o :=
  ⟨hd.report.toRaw, fun x hx => (hA x hx).trans hd.subset, ho⟩

/-- Input-output relation by leading wash, up to small error. -/
structure Shipped (p : TierBudgets) (A : Set R3) (d : Log) (t : ℝ) (f g : Packet) : Prop where
  cont : Continuous f
  wash : ∀ X ∈ A, ‖g X - act (d.fog X d.tape.a t) f X‖ ≤ p.D ^ 20

structure TinyAct (p : TierBudgets) (f : R3 → ℝ) : Prop where
  wash : Wash f (p.b ^ (0.8 : ℝ)) 1
  mass : ∫ w, f w = 1

lemma mist_le (p : TierBudgets) : p.mist ≤ 1 := by payfund []

lemma radius_le (p : TierBudgets) (o : Op) : o.radius p ≤ 1 := by
  unfold Op.radius
  split
  · payfund []
  · payfund []
  · exact mist_le p

section
variable {f : R3 → ℝ} {r : ℝ} {u v : Packet}

lemma wash_close (h : Wash f 1 1) (hu : Continuous u) (hv : Continuous v) (hr : 0 ≤ r)
    (hc : Close (closedBall X 1) u v r) :
    ‖act f u X - act f v X‖ ≤ r := by
  rw [← h.act_sub hu.continuousOn hv.continuousOn]
  exact (h.norm_act hr (fun _ hy => hc _ (ball_subset_closedBall hy))).trans_eq (one_mul _)

lemma TinyAct.unit (h : TinyAct p f) : Wash f 1 1 :=
  h.wash.mono (by payfund []) le_rfl

lemma TinyAct.test (h : TinyAct p f) (hv : Test p X v) :
    ‖act f v X - v X‖ ≤ p.D ^ 20 := by
  have hc : act f (fun _ => v X) X = v X := by rw [act_const, h.mass, one_smul]
  rw [← hc, ← h.wash.act_sub hv.cont.continuousOn continuousOn_const]
  refine (h.wash.norm_act (C := p.D ^ 20) (by payfund []) (fun y hy => ?_)).trans_eq (one_mul _)
  have hy' : y ∈ closedBall X 1 :=
    closedBall_subset_closedBall (by payfund []) (ball_subset_closedBall hy)
  refine (hv.lip y hy' X (mem_closedBall_self zero_le_one)).trans ?_
  rw [mem_ball, dist_eq_norm] at hy
  payfund [hy.le]

end

namespace Stroke

variable (h : Stroke p A d o)
include h

lemma room (hX : X ∈ A) : d.tape.Room X :=
  fun _ hy => h.protect X hX (closedBall_subset_closedBall (by norm_num)
    (ball_subset_closedBall hy))

lemma smooth (ht : t ∈ d.tape.I) (j : Bool) :
    ContDiff ℝ 1 ((d.tape.Z t).get j) :=
  (h.raw.global h.op ht j).of_le (by decide)

lemma cont (ht : t ∈ d.tape.I) (j : Bool) :
    Continuous ((d.tape.Z t).get j) :=
  (h.smooth ht j).continuous

lemma bound (ht : t ∈ d.tape.I) (j : Bool) {y} (hy : y ∈ d.tape.dom) :
    ‖(d.tape.Z t).get j y‖ ≤ p.D⁻¹ :=
  (h.raw.bound ht j hy).trans (show p.D ^ (-0.08 : ℝ) ≤ _ by payfund [])

lemma entrance : Entrance p A d.start :=
  ⟨h.smooth h.raw.left false, fun _ hx => h.bound h.raw.left false
    (h.room hx (mem_ball_self (by norm_num)))⟩

lemma kernel (hX : X ∈ A) (ht : t ∈ d.tape.I) :
    Wash (d.fog X d.tape.a t) (o.radius p) 1 :=
  (h.raw.kernel (h.room hX) ht (left_mem_Icc.mpr ht.1)).1

lemma tiny (ho : o.radius p ≤ p.b ^ (0.8 : ℝ))
    (hX : X ∈ A) (ht : t ∈ d.tape.I) {u} (hu : u ∈ Icc d.tape.a t) :
    TinyAct p (d.fog X u t) := by
  have hh := h.raw.kernel (h.room hX) ht hu
  exact ⟨hh.1.mono ho le_rfl, hh.2⟩

variable {f g : Packet}

lemma transmit {T : Packet → Packet} (ht : t ∈ d.tape.I) (hs : Shipped p A d t f g)
    (hT : ∀ x ∈ A, ∀ v, Test p x v → ‖act (d.fog x d.tape.a t) v x - T v x‖ ≤ p.D ^ 20) :
    Transmits p A T f g := by
  intro x hx v hv r hr hc
  have hw := (h.kernel hx ht).mono (radius_le p o) le_rfl
  refine err_chain (hs.wash x hx)
    (err_link (wash_close hw hs.cont hv.cont hr hc) (hT x hx v hv)) ?_
  rw [add_left_comm]
  exact add_le_add (le_mul_of_one_le_left hr (by payfund [])) (by payfund [])

lemma still (ho : o.radius p ≤ p.b ^ (0.8 : ℝ))
    (ht : t ∈ d.tape.I) (hs : Shipped p A d t f g) :
    Transmits p A id f g :=
  h.transmit ht hs (fun _ hx _ hv => (h.tiny ho hx ht (left_mem_Icc.mpr ht.1)).test hv)

omit h in
lemma heat (h : Stroke p A d .heat) (hs : Shipped p A d d.tape.b f g) :
    Transmits p A p.heatY f g := by
  refine h.transmit h.raw.right hs (fun x hx v hv => ?_)
  have hm : ball x p.mist ⊆ closedBall x 1 :=
    (ball_subset_ball (mist_le p)).trans ball_subset_closedBall
  exact (h.raw.heat rfl (h.room hx) (by payfund [])
    (fun _ hy _ hz => hv.lip _ (hm hy) _ (hm hz))).trans (by payfund [])

end Stroke
end Stroke

/-! ## Ordinary packet propagation -/

section Run

/-- The ordinary projection propagates by leading wash; impulse or vortex.
Allow tiny normalization on impulse. -/
structure Run (p : TierBudgets) (A : Set R3) (d : Log) (o : Op) (k a : ℝ) (j : Bool) : Prop
    extends Stroke p A d o where
  scale : j = true → a = 1
  ship : ∀ t ∈ d.tape.I, Shipped p A d t
    (proj p k a (d.start.get j)) (proj p k a ((d.tape.Z t).get j))

namespace Stroke

variable (h : Stroke p A d o)
include h

lemma leading_cont (hX : X ∈ A) (ht : t ∈ d.tape.I) (j : Bool) :
    Continuous (act (d.fog X d.tape.a t) (d.start.get j)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    ((h.kernel hX ht).contDiffAt_act (h.cont h.raw.left j).continuousOn).continuousAt

lemma residue_cont (hX : X ∈ A) (ht : t ∈ d.tape.I) (j : Bool) :
    Continuous (d.tape.residue d.fog X t j) :=
  (h.cont ht j).sub (h.leading_cont hX ht j)

variable [LPGood p]

lemma run {k a : ℝ} {j : Bool} (ha : j = true → a = 1)
    (he : ∀ X ∈ A, ∀ t ∈ d.tape.I, ‖proj p k a (d.tape.residue d.fog X t j) X‖ ≤ p.b) :
    Run p A d o k a j := by
  refine ⟨h, ha, fun t ht => ⟨continuous_proj p k a (h.cont h.raw.left j), fun X hX => ?_⟩⟩
  rw [← proj_act p k a (h.kernel hX ht) (h.cont h.raw.left j),
    ← proj_sub p k a (h.cont ht j) (h.leading_cont hX ht j)]
  exact (he X hX t ht).trans (by payfund [])

lemma one (k : ℝ) (j : Bool) : Run p A d o k 1 j := by
  refine h.run (fun _ => rfl) (fun X hX t ht => ?_)
  refine (norm_proj_one_le p k (fun u hu => h.raw.coarse (h.room hX) ht j ?_)).trans ?_
  · simp only [add_sub_cancel_left, Op.offset]
    refine ⟨?_, by simp⟩
    simpa [norm_smul] using hu.trans (by norm_num : (1 : ℝ) / 8 ≤ 100)
  · unfold Op.fee
    split <;> payfund []

lemma signal {Λ : Finset ℝ} (hl : ListOK p Λ) {k : ℝ} (hk : k ∈ Λ)
    {s : Setting p} (hs : LegalPath s) (j : ℕ) {i : ℕ}
    (he : ∀ X ∈ A, d.SmallLeak s i X) :
    Run p A d o (carrier p j k) (signal s (carrier p j k) i) false := by
  unfold Amp.signal
  split
  · exact h.one _ _
  · rename_i hne
    exact h.run (by simp) (fun X hX t ht => small_proj (paid_level hs i)
      (high_gap hl hk hne) (h.residue_cont hX ht false) (he X hX t ht))

end Stroke

namespace Run

variable {k a : ℝ} {j : Bool}

lemma talk (h : Run p A d .talk k a j) (ht : t ∈ d.tape.I) :
    Transmits p A id (proj p k a (d.start.get j)) (proj p k a ((d.tape.Z t).get j)) :=
  h.still le_rfl ht (h.ship _ ht)

lemma shear {g : Shear} (h : Run p A d (.shear g) k a j) :
    Transmits p A id (proj p k a (d.start.get j)) (proj p k a (d.stop.get j)) :=
  h.still (show p.E⁻¹ ≤ _ from by payfund []) h.raw.right (h.ship _ h.raw.right)

lemma heat (h : Run p A d .heat k a j) :
    Transmits p A p.heatY (proj p k a (d.start.get j)) (proj p k a (d.stop.get j)) :=
  h.toStroke.heat (h.ship _ h.raw.right)

lemma scrub_aux (h : Run p A d .scrub k a j) (hX : X ∈ A)
    (hb : ∀ y ∈ ball X p.mist, ‖proj p k a (d.start.get j) y‖ ≤ p.D ^ (-2 : ℝ)) :
    ‖proj p k a (d.stop.get j) X - p.scrub (proj p k a (d.start.get j)) X‖ ≤ p.D ^ 5 := by
  have hs := h.ship _ h.raw.right
  have hdiff := (h.raw.scrub rfl (h.room hX)).1.norm_act (by payfund []) hb
  have hw : Wash (d.fog X d.tape.a d.tape.b) p.mist 1 := h.kernel hX h.raw.right
  rw [hw.sub_act p.scrub_wash hs.cont.continuousOn] at hdiff
  exact err_chain (hs.wash X hX) hdiff (by payfund [])

variable [LPGood p]

lemma scrub (h : Run p A d .scrub k a j) :
    RawScrub p A j (proj p k a d.start.m) (proj p k a (d.stop.get j)) := by
  have hm : ContDiff ℝ 1 d.start.m := h.smooth h.raw.left false
  refine ⟨continuous_proj p k a hm.continuous, fun X hX hb => ?_⟩
  have hm' : ball X p.mist ⊆ closedBall X 1 :=
    (ball_subset_ball (mist_le p)).trans ball_subset_closedBall
  cases j
  · exact h.scrub_aux hX (fun _ hy => (hb _ (hm' hy)).trans (by payfund []))
  have ha := h.scale rfl
  subst a
  have hd {y} (hy : y ∈ ball X p.mist) : closedBall y (1 / 8) ⊆ d.tape.dom :=
    (cb_subset (hm' hy) (by norm_num)).trans (h.protect X hX)
  have he : curl (p.scrub (proj p k 1 d.start.m)) X =
      p.scrub (proj p k 1 (d.start.get true)) X := by
    change curl (act p.washK _) X = _
    rw [p.scrub_wash.curl_act (contDiff_proj p k 1 hm).contDiffOn, curl_proj p k hm]
    exact p.scrub_wash.act_congr (fun _ hy =>
      proj_congr p k 1 ((h.raw.curl_eq h.raw.left).mono (hd hy)))
  rw [ite_eq_left rfl, he]
  refine h.scrub_aux hX (fun y hy => ?_)
  exact (norm_proj_one_le p k (fun _ hu =>
    h.bound h.raw.left true (hd hy (mem_add_cb hu 0)))).trans (by payfund [])

end Run
end Run

/-! ## Splicing projected records -/

section Splice

variable {S : Set R3} {k a : ℝ} {s : Setting p} {j : Bool} {e : Log}

lemma end_eq (hA : Protect A S) (h : d.Then e S) :
    EqOn (proj p k a (d.stop.get j)) (proj p k a (e.start.get j)) A :=
  fun _ hx => proj_congr p k a ((h j).mono ((closedBall_subset_closedBall (by norm_num)).trans
    (hA _ hx)))

variable {T : Packet → Packet} {f : Packet}

lemma then_proj (hA : Protect A S) (h : d.Then e S)
    (ht : Transmits p A T f (proj p k a (d.stop.get j))) :
    Transmits p A T f (proj p k a (e.start.get j)) := by
  intro x hx g hg r hr hc
  rw [← end_eq hA h hx]
  exact ht x hx g hg r hr hc

lemma then_read (hA : Protect A S) (h : d.Then e S)
    (ht : Transmits p A T (read s k e.start.m) f) :
    Transmits p A T (read s k d.stop.m) f := by
  intro x hx g hg r hr hc
  refine ht x hx g hg r hr (fun y hy => ?_)
  have he : read s k d.stop.m y = read s k e.start.m y :=
    read_congr s k ((h false).mono ((cb_subset hy (by norm_num)).trans (hA x hx)))
  rw [← he]
  exact hc y hy

variable [LPGood p]

lemma run_scrub (hA : Protect A S) (h : d.Then e S) (hd : Run p A d .scrub k a j) :
    RawScrub p A j (proj p k a d.start.m) (proj p k a (e.start.get j)) := by
  refine ⟨hd.scrub.cont, fun x hx => ?_⟩
  rw [← end_eq hA h hx]
  exact hd.scrub.output x hx

lemma run_shear {g : Shear} {d' : Log} (hA : Protect A S)
    (hs : d.Swap d' s g S) (h : d'.Then e S)
    (hd : Run p A d (.shear g) k a j) (hd' : Run p A d' (.shear g) k a j) :
    RawShear s A g j (proj p k a (d.start.get j)) (proj p k a (e.start.get j)) := by
  refine ⟨_, _, hd.shear, fun x hx => ?_, then_proj hA h hd'.shear⟩
  let L := ofRealMat ℂ (g.mat s j x)
  let v (t : ℝ) := ofRealVec ℂ (d.stop.get j (g.back s x + t • unitVec 0))
  let w (t : ℝ) := ofRealVec ℂ (d'.start.get j (x + t • unitVec 0))
  change a⁻¹ • p.band1 k w = L (a⁻¹ • p.band1 k v)
  have hv : Continuous v :=
    (ofRealVec ℂ).continuous.comp ((hd.cont hd.raw.right j).comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hm (u : C3) : L (a⁻¹ • u) = a⁻¹ • L u := map_smul (L.restrictScalars ℝ) _ _
  rw [hm, ← p.band1_map k hv]
  refine congrArg _ (p.band1_congr k (fun t ht => ?_))
  have hx' := hA x hx (mem_add_cb (ht.trans (by norm_num)) 0)
  dsimp only [w, L, v]
  rw [hs.line hx', ofRealMat_ofRealVec]

end Splice

/-! ## Duhamel response for doubled packet -/

section Response

def src (d : Log) (t : ℝ) (x : R3) : R3 :=
  cross (d.tape.u t x) ((d.tape.Z t).W x)

def rate (s : Setting p) (k : ℝ) (d : Log) (X : R3) (t : ℝ) : C3 :=
  act (d.fog X t d.tape.b) (read s k (src d t)) X

namespace Stroke

variable (h : Stroke p A d o)
include h

lemma src_cont (ht : t ∈ d.tape.I) : Continuous (src d t) :=
  ((crossCLM ℝ).continuous.comp (h.raw.global_u h.op ht).continuous).clm_apply (h.cont ht true)

lemma unit_wash (hX : X ∈ A) (ht : t ∈ d.tape.I) :
    Wash (d.fog X t d.tape.b) 1 1 :=
  (h.raw.kernel (h.room hX) h.raw.right ht).1.mono (radius_le p o) le_rfl

lemma joint (hX : X ∈ A) :
    ContinuousOn (fun z => act (d.fog X z.1 d.tape.b) (src d z.1) z.2)
      (d.tape.I ×ˢ closedBall X (1 / 4)) :=
  (h.raw.joint (h.room hX) h.raw.right).mono
    (prod_mono Subset.rfl (closedBall_subset_closedBall (by norm_num)))

variable [LPGood p] (s : Setting p) (k : ℝ)

/-- Projected Duhamel formula for the doubled impulse packet,
on strokes with the PM response estimate. -/
lemma response (hp : Paid p s.μ) (ho : o.amp = false) (hX : X ∈ A) :
    ContinuousOn (rate s k d X) d.tape.I ∧
    ‖(read s k d.stop.m X - act (d.fog X d.tape.a d.tape.b) (read s k d.start.m) X) -
      ∫ t in d.tape.a..d.tape.b, rate s k d X t‖ ≤ p.b := by
  have ha : Continuous d.start.m := h.cont h.raw.left false
  have hb : Continuous d.stop.m := h.cont h.raw.right false
  have eres : read s k d.stop.m X - act (d.fog X d.tape.a d.tape.b) (read s k d.start.m) X
      = read s k (d.tape.residue d.fog X d.tape.b false) X := by
    rw [← read_act s k (h.kernel hX h.raw.right) ha]
    exact (read_sub s k hb (h.leading_cont hX h.raw.right false) X).symm
  rw [eres, intervalIntegral.integral_of_le h.raw.order, ← integral_Icc_eq_integral_Ioc]
  refine (read_response volume isCompact_Icc (d := p.V ^ (-0.0001 : ℝ))
    (f := fun t => act (d.fog X t d.tape.b) (src d t))
    (h.joint hX) ?_ (h.residue_cont hX h.raw.right false) ?_).imp_right (fun he => he.trans ?_)
  · intro t ht
    rw [read_act s k (h.unit_wash hX ht) (h.src_cont ht)]
    rfl
  · intro y hy
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.raw.order]
    apply h.raw.response ho (h.room hX) h.raw.right
    rw [← dist_eq_norm]
    exact (mem_closedBall.mp hy).trans (by norm_num)
  · rw [abs_of_pos (inv_pos.mpr hp.pos)]
    unfold Paid at hp
    payfund [hp]

end Stroke
end Response

/-! ## Integrating test comparisons over talk halves -/

section Duhamel

variable {s : Setting p} {k e : ℝ} {v : Packet}

namespace Stroke

variable (h : Stroke p A d .talk) [LPGood p]
include h

lemma test_rate (hX : X ∈ A) (ht : t ∈ d.tape.I) (hv : Test p X v)
    {g G : ℝ} (hg : |g| ≤ G) (he : 0 ≤ e)
    (hc : Close (closedBall X 1) (read s k (src d t)) (g • v) (G * e + p.D ^ 9)) :
    ‖rate s k d X t - g • v X‖ ≤ G * (e + p.D ^ 20) + p.D ^ 9 := by
  have hG := (abs_nonneg _).trans hg
  have hw := h.tiny le_rfl hX h.raw.right ht
  have h₁ := wash_close hw.unit (continuous_read s k (h.src_cont ht)) (hv.cont.const_smul g)
    (add_nonneg (mul_nonneg hG he) (by payfund [])) hc
  rw [act_smul, Pi.smul_apply] at h₁
  rw [mul_add, add_right_comm]
  refine err_link h₁ ?_
  rw [← smul_sub, norm_smul]
  exact mul_le_mul hg (hw.test hv) (norm_nonneg _) hG

lemma half (hX : X ∈ A) (hf : ContinuousOn (rate s k d X) d.tape.I)
    (hv : Test p X v) (he : 0 ≤ e) {l r}
    (hl : d.tape.a ≤ l) (hlr : l ≤ r) (hr : r ≤ d.tape.b)
    (hc : ∃ g G : ℝ → ℝ, ContinuousOn g (Icc l r) ∧ ContinuousOn G (Icc l r) ∧
      |(∫ t in l..r, g t) - 1| ≤ p.D ^ 10 ∧ (∫ t in l..r, G t) ≤ p.hard ∧
      ∀ t ∈ Icc l r, |g t| ≤ G t ∧
        Close (closedBall X 1) (read s k (src d t)) (g t • v) (G t * e + p.D ^ 9)) :
    ‖(∫ t in l..r, rate s k d X t) - v X‖ ≤ p.hard * e + p.D ^ 8 := by
  obtain ⟨g, G, hg, hG, hg', hG', hc⟩ := hc
  have hi : IntervalIntegrable (fun t => G t * (e + p.D ^ 20)) volume l r :=
    (hG.mul continuousOn_const).intervalIntegrable_of_Icc hlr
  have h₁ : ‖(∫ t in l..r, rate s k d X t) - (∫ t in l..r, g t) • v X‖ ≤
      ∫ t in l..r, G t * (e + p.D ^ 20) + p.D ^ 9 := by
    rw [← intervalIntegral.integral_smul_const,
      ← intervalIntegral.integral_sub (g := fun t => g t • v X)
        ((hf.mono (Icc_subset_Icc hl hr)).intervalIntegrable_of_Icc hlr)
        ((hg.smul continuousOn_const).intervalIntegrable_of_Icc hlr)]
    refine intervalIntegral.norm_integral_le_of_norm_le hlr (.of_forall fun t ht => ?_)
      (hi.add intervalIntegrable_const)
    have ht' := Ioc_subset_Icc_self ht
    exact h.test_rate hX (Icc_subset_Icc hl hr ht') hv (hc t ht').1 he (hc t ht').2
  rw [intervalIntegral.integral_add hi intervalIntegrable_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const, smul_eq_mul] at h₁
  have hr' : r - l ≤ 1 := (sub_le_sub hr hl).trans h.raw.time.2
  have h₂ : ‖(∫ t in l..r, g t) • v X - v X‖ ≤ p.D ^ 9 := by
    nth_rw 2 [← one_smul ℝ (v X)]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    payfund [hg', hv.small X (mem_closedBall_self zero_le_one)]
  refine err_chain h₁ h₂ ?_
  refine (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_right hG' (add_nonneg he (by payfund [])))
    (mul_le_mul_of_nonneg_right hr' (by payfund []))) _).trans ?_
  rw [mul_add, add_assoc, add_assoc]
  exact add_le_add le_rfl (by payfund [])

lemma duhamel (hp : Paid p s.μ) (k : ℝ) {c} (ht : c ∈ d.tape.I) :
    Duhamel s A d.tape.a c d.tape.b k d.tape.Z d.tape.u := by
  intro X hX h0 v hv e he hc
  have h₀ : ‖act (d.fog X d.tape.a d.tape.b) (read s k d.start.m) X‖ ≤ 1 * p.D ^ 10 := by
    refine (h.unit_wash hX h.raw.left).norm_act (by payfund []) (fun y hy => ?_)
    simpa using h0 y (ball_subset_closedBall hy)
  obtain ⟨hf, h₁⟩ := h.response s k hp rfl hX
  rw [sub_right_comm] at h₁
  have h₂ := norm_link h₁ h₀
  have h₃ : ‖(∫ t in d.tape.a..d.tape.b, rate s k d X t) - (v false X + v true X)‖ ≤
      (p.hard * e + p.D ^ 8) + (p.hard * e + p.D ^ 8) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      ((hf.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2),
      add_sub_add_comm]
    exact (norm_add_le ..).trans (add_le_add
      (h.half hX hf (hv _) he le_rfl ht.1 ht.2 (hc false))
      (h.half hX hf (hv _) he ht.1 ht.2 le_rfl (hc true)))
  refine err_chain h₂ h₃ ?_
  rw [← two_mul (p.hard * e + _), mul_add, ← mul_assoc, add_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right (by payfund []) he) (by payfund [])

end Stroke
end Duhamel

/-! ## Doubled packet conclusions -/

section Air

namespace Stroke

variable {s : Setting p} {Λ : Finset ℝ} {j : ℕ} {k : ℝ}

lemma scan (h : Stroke p A d o) (hX : X ∈ A) {y} (hy : y ∈ closedBall X 2) {keep}
    (hs : d.SourceSieve s y keep) (ht : t ∈ d.tape.I) :
    Scanned s y keep (d.tape.u t) (d.tape.Z t).W where
  w_sieve := (hs t ht).1
  u_sieve := (hs t ht).2.1
  u_bound := (hs t ht).2.2
  w_bound _ hz := (h.bound ht true (h.protect X hX (cb_subset hy (by norm_num) hz))).trans
    (by payfund [])
  u_cont := (h.raw.global_u h.op ht).continuous
  w_cont := h.cont ht true

variable [LPGood p]

lemma air (h : Stroke p A d .talk) (hp : Paid p s.μ) (hl : ListOK p Λ)
    (hk : k ∈ Λ) (hne : carrier p j k ≠ 0)
    {c F} (ht : Channel s A d.tape.a c d.tape.b d.tape.Z d.tape.u F)
    (hb : ∀ x ∈ A, Sieve p .xy x d.start.m (OffDouble p Λ j) (s.μ * p.b ^ 10))
    (hs : ∀ x ∈ A, d.SourceSieve s x (OnEither p Λ j)) :
    Air s A d.tape.a c d.tape.b (carrier p j k) d.tape.Z d.tape.u F where
  toChannel := ht
  raw _ hτ := (h.one _ true).talk hτ
  duhamel := h.duhamel hp _ ht.times
  inlet x hx := by
    rw [Pi.zero_apply, sub_zero]
    exact off hp hk hne (h.cont h.raw.left false) (hb x hx)
  match_leak _ hτ x hx := leak_talk hp hl hk hne
    (h.scan hx (mem_closedBall_self (by norm_num)) (hs x hx) hτ)

lemma read_heat (h : Stroke p A d .heat) (hp : Paid p s.μ) (hl : ListOK p Λ)
    (hk : k ∈ Λ) (hne : carrier p j k ≠ 0)
    (hs : ∀ x ∈ A, ∀ y ∈ closedBall x 2, ∃ b, d.SourceSieve s y (OnDiag p Λ j b)) :
    Transmits p A p.heatY (read s (carrier p j k) d.start.m) (read s (carrier p j k) d.stop.m) := by
  refine h.heat ⟨continuous_read s _ (h.cont h.raw.left false), fun x hx => ?_⟩
  have h₁ : ‖∫ t in d.tape.a..d.tape.b, rate s (carrier p j k) d x t‖ ≤
      (1 * p.b) * |d.tape.b - d.tape.a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    rw [uIoc_of_le h.raw.order]
    intro t ht
    have ht' := Ioc_subset_Icc_self ht
    refine (h.unit_wash hx ht').norm_act (by payfund []) (fun y hy => ?_)
    have hy' : y ∈ closedBall x 2 :=
      ball_subset_closedBall (ball_subset_ball (by norm_num) hy)
    obtain ⟨b, hb⟩ := hs x hx y hy'
    exact leak_heat hp hl hk hne (h.scan hx hy' hb ht')
  have hlen : |d.tape.b - d.tape.a| ≤ 1 :=
    (abs_of_nonneg h.raw.time.1).trans_le h.raw.time.2
  exact norm_chain (h.response s _ hp rfl hx).2 h₁ (by payfund [hlen])

end Stroke
end Air

/-! ## Assembly -/

section
variable [LPGood p] {s : Setting p} (hs : LegalPath s)
  {Λ : Finset ℝ} (hl : ListOK p Λ)

variable {S : Set R3} (hA : Protect A S)

include hs hl hA in
public lemma amp {d : AmpLog} {i : ℕ} (hd : d.Good s i S)
    (he : ∀ x ∈ A, d.Sieved s i x)
    {k : ℝ} (hk : k ∈ Λ) (j : ℕ) :
    RawAmp s A (oddFlag i) (carrier p j k) (signal s (carrier p j k) i) d.start d.stop := by
  have hs₀ := (stroke hd.scrub hA (by simp)).signal hl hk hs j (fun x hx => (he x hx).scrub)
  have ha₀ := (stroke hd.amp hA (by simp)).signal hl hk hs j (fun x hx => (he x hx).amp)
  have ha₁ := (stroke hd.amp' hA (by simp)).signal hl hk hs j (fun x hx => (he x hx).amp')
  have hs₁ := (stroke hd.scrub' hA (by simp)).signal hl hk hs j (fun x hx => (he x hx).scrub')
  exact ⟨hs₀.entrance, _, _, run_scrub hA hd.to_amp hs₀,
    run_shear hA hd.swap_amp hd.to_scrub' ha₀ ha₁, hs₁.scrub⟩

variable {j : ℕ} {d : SortLog} (hd : d.Good s j S)
include hA hd

lemma start (k : ℝ) (v : Bool) :
    RawStart s A (oddFlag j) v (proj p k 1 d.start.m) (proj p k 1 (d.talk.start.get v)) :=
  ⟨_, _, _,
    run_scrub hA hd.to_mask ((stroke hd.scrub hA (by simp)).one k v),
    run_shear hA hd.swap_mask hd.to_heat
      ((stroke hd.mask hA (by simp)).one k v)
      ((stroke hd.mask' hA (by simp)).one k v),
    then_proj hA hd.to_tilt ((stroke hd.heat hA (by simp)).one k v).heat,
    run_shear hA hd.swap_tilt hd.to_talk
      ((stroke hd.tilt hA (by simp)).one k v)
      ((stroke hd.tilt' hA (by simp)).one k v)⟩

include hs hl

public lemma sort
    (he : ∀ x ∈ A, ∀ y ∈ closedBall x 2, d.Sieved s Λ j y)
    {c F} (ht : Channel s A d.talk.tape.a c d.talk.tape.b d.talk.tape.Z d.talk.tape.u F)
    {k : ℝ} (hk : k ∈ Λ) :
    RawSort s A (oddFlag j) (carrier p j k) d.start d.stop := by
  let K := carrier p j k
  have h₀ := stroke hd.talk hA (by simp)
  have h₁ := stroke hd.heat' hA (by simp)
  have hv (x) (hx : x ∈ A) := he x hx x (mem_closedBall_self (by norm_num))
  have hp := paid_mu hs
  refine ⟨(stroke hd.scrub hA (by simp)).entrance, ?_, ?_⟩
  · exact fun _ => ⟨_, _, start hA hd K false,
      then_proj hA hd.to_heat' ((h₀.one K false).talk h₀.raw.right), (h₁.one K false).heat⟩
  · intro hne
    refine ⟨d.talk.tape.a, c, d.talk.tape.b, d.talk.tape.Z, d.talk.tape.u, F,
      start hA hd K true, ?_, ?_, ?_⟩
    · exact h₀.air hp hl hk hne ht
        (fun x hx => (hv x hx).before) (fun x hx => (hv x hx).talk)
    · exact then_read hA hd.to_heat'
        (h₁.read_heat hp hl hk hne (fun x hx y hy => (he x hx y hy).heat))
    · exact fun x hx => read_close hp K (h₁.cont h₁.raw.right false) (hv x hx).after

end

end VorticityPreparation.LayerGeneration.Purify.Raw

end

end OAI.MathematicalPhysics.NavierStokes
