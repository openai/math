module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.LocalCoordinatesAndGeometricData
public import OAI.Analysis.AsymptoticField.ConormalBounds.Flow
public import OAI.Analysis.AsymptoticField.Signature.Sig.Schedule
public import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Weak.EstimatesOnPatches
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pull
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.CoLocal
import OAI.Analysis.AsymptoticField.Hyperfinite.SumAnalysis
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Tip.Data

open Analysis.AsymptoticField Set Filter
open scoped FastCol FastMatrix Topology

variable [Scale]

/-! The Jacobian multiplier -/

private def jac (g : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) := (jacobianWithin univ g x).det

private theorem chain {g : AsymptoticVector3 → AsymptoticVector3} (hg : Regular g)
    {f : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f) (x) :
    jac (g ∘ f) x = jac g (f x) * jac f x := by
  unfold jac
  rw [jacobianWithin_comp hg.atPoint.diff hf.atPoint.diff, Matrix.det_mul]

public section

/-! ## Disk algebra -/

section
variable [Params] {s : Shape} {d d' : Data} {A B A' B' : ℝ}

theorem Fits.le (h : Fits s A B d) (x : AsymptoticVector3) : ‖d x‖ ≤ A := by
  by_cases hx : d x = 0
  · simpa only [hx, norm_zero] using h.nonneg
  exact (h.co x (h.support x hx)).le

theorem Fits.mono (h : Fits s A B d) (ha : A ≤ A') (hb : B ≤ B') :
    Fits s A' B' d :=
  ⟨h.nonneg.trans ha, h.weak_nonneg.trans hb, h.reg, h.support, h.equiv,
   fun x hx => (h.co x hx).mono ha,
   fun x hx hc => (h.weak x hx hc).mono hb⟩

theorem Fits.outside (h : Fits s A B d) {x} (hx : ¬ s.mark x) : d x = 0 :=
  not_ne_iff.mp (mt (h.support x) hx)

theorem Fits.zero (s : Shape) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Fits s A B 0 where
  nonneg := ha
  weak_nonneg := hb
  reg := RegularOn.const _
  support := by simp
  equiv := by simp
  co _ _ := .zero ha
  weak _ _ _ := Weak.zero hb

theorem Fits.add (h : Fits s A B d) (h' : Fits s A B d') :
    Fits s A B (d + d') where
  nonneg := h.nonneg
  weak_nonneg := h.weak_nonneg
  reg := h.reg.add h'.reg
  support x := by
    contrapose!
    exact fun hx => by rw [Pi.add_apply, h.outside hx, h'.outside hx, add_zero]
  equiv g x := by rw [Pi.add_apply, Pi.add_apply, h.equiv, h'.equiv, map_add]
  co _ hx := (h.co _ hx).add_same (h'.co _ hx)
  weak _ hx hc := (h.weak _ hx hc).add (h'.weak _ hx hc)

theorem Fits.smul (h : Fits s A B d) (c : 𝓡) :
    Fits s (‖c‖ * A) (‖c‖ * B) (c • d) where
  nonneg := mul_nonneg (norm_nonneg _) h.nonneg
  weak_nonneg := mul_nonneg (norm_nonneg _) h.weak_nonneg
  reg := (RegularOn.const _).smul h.reg
  support x := by
    contrapose!
    exact fun hx => by rw [Pi.smul_apply, h.outside hx, smul_zero]
  equiv g x := by rw [Pi.smul_apply, Pi.smul_apply, h.equiv, map_smul]
  co _ hx := (h.co _ hx).const_smul c
  weak _ hx hc := (h.weak _ hx hc).smul (Short.const Metric.isOpen_ball c)

theorem Fits.smul_of_le_one (h : Fits s A B d) {c : 𝓡} (hc : ‖c‖ ≤ 1) :
    Fits s A B (c • d) :=
  (h.smul c).mono (mul_le_of_le_one_left h.nonneg hc)
    (mul_le_of_le_one_left h.weak_nonneg hc)

theorem Fits.neg (h : Fits s A B d) : Fits s A B (-d) := by
  simpa only [neg_one_smul] using h.smul_of_le_one (c := -1) (by simp)

theorem Fits.sub (h : Fits s A B d) (h' : Fits s A B d') :
    Fits s A B (d - d') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem Base.total [FarApart] (h : Base s d) : Total s d :=
  h.mono le_rfl (by trop [])

theorem Err.total [FarApart] (h : Err s d) : Total s d :=
  h.mono (by trop []) le_rfl

theorem Splits.total [FarApart] (h : Splits s d) : Total s d := by
  obtain ⟨_, hb, he⟩ := h
  simpa only [sub_add_cancel] using he.total.add hb.total

omit [Params]

@[simp] theorem reset_id (d : Data) : d.reset id = d := by
  ext x : 1; simp [reset, b, tag, jacobianWithin_id]

theorem reset_comp (d : Data) {f g : AsymptoticVector3 → AsymptoticVector3}
    (hf : Regular f) (hg : Regular g) :
    d.reset (f ∘ g) = (d.reset f).reset g := by
  ext x : 1
  simp only [reset, b, tag, Function.comp_apply]
  rw [← jac, ← jac, ← jac, chain hf hg, mul_comm (jac f _), mul_assoc]

theorem reset_eq (d : Data) {g : AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ x, (jacobianWithin Set.univ g x).det = 1) :
    d.reset g = d ∘ g := by
  ext x : 1; simp [reset, h, b, tag]

end

section
variable [Params] [FarApart]

/-- Transfer along nominal flow (plain composition; used with volume-preserving map). -/
theorem Fits.transfer {s t : Shape}
    {back : AsymptoticVector3 → AsymptoticVector3} {A B : ℝ} {d : Data}
    (hd : Fits s A B d) (hs : s.Good) (ht : t.Good) (hp : s.Transfer t back) :
    Fits t A B (d ∘ back) where
  nonneg := hd.nonneg
  weak_nonneg := hd.weak_nonneg
  reg := hd.reg.comp hp.reg (Set.mapsTo_univ ..)
  support y h := (hp.mark _).mp (hd.support (back y) h)
  equiv g y := by simp only [Function.comp_apply, hp.equiv, hd.equiv]
  co y hy :=
    have hx := (hp.mark _).mpr hy
    (hd.co _ hx).pull (hs.box hx) ht hy (hp.pull hy)
  weak y hy hc :=
    have hx := (hp.mark _).mpr hy
    Weak.pull (f := d.b) (hd.weak _ hx (mt (hp.pull hy).cap hc)) hs ht hx hy hc (hp.pull hy)

end

/-! ## Closure and sums -/

section
variable [Params] {s : Shape} {A B : ℝ}

variable [FarApart]

theorem box (hs : s.Good) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Sig.BoxOn univ (Fits s A B) where
  zero := Fits.zero _ ha hb
  add _ _ := Fits.add
  smul _ _ hc hu := hu.smul_of_le_one hc
  bound := ⟨A, fun _ hu x _ => hu.le x⟩
  closed {u v} hu hl := by
    have ht (x) : Tendsto (fun n => u n x) atTop (𝓝 (v x)) := hl.tendsto_at trivial
    have ho (x) (hx : ¬ s.mark x) : v x = 0 :=
      tendsto_nhds_unique (ht x) (tendsto_const_nhds.congr (fun n => ((hu n).outside hx).symm))
    have hc (x) (hx : s.mark x) := Shape.Co.of_limit hs hx (fun n => (hu n).co _ hx) hl
    refine ⟨ha, hb, Shape.Co.global_regular hs
      (niOn_of_tendstoUniformlyOn (fun n => (hu n).reg.ni) hl) ho hc,
      fun x hn => by_contra fun hx => hn (ho x hx), ?_, hc, ?_⟩
    · intro g x
      exact tendsto_nhds_unique (ht _)
        (((Payload.act g).continuous.continuousAt.tendsto.comp (ht x)).congr
          (fun n => ((hu n).equiv g x).symm))
    · intro x hx hs
      refine Weak.of_approx (hc x hx).reg.fst fun ε he => ?_
      obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hl _ he).exists
      exact ⟨_, (hu n).weak _ hx hs, fun y _ =>
        (norm_fst_le _).trans (by simpa [dist_eq_norm] using (hn (pos x y) trivial).le)⟩

theorem hyperSum (hs : s.Good) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {S : Hyper (Finset ℕ)} (hS : S.card.Small) {d : Hyper ℕ → Data}
    (hd : ∀ j ∈ S, Fits s A B (d j))
    (hni : NearlyInternalOn (fun p => d p.1 p.2) (S.carrier ×ˢ univ)) :
    Fits s A B (fun x => S.sum (fun j => d j x)) := by
  have hp := hS.poly
  have ho x (hx : ¬ s.mark x) : S.sum (fun j => d j x) = 0 :=
    (Hyper.sum_congr hp (fun j hj => (hd j hj).outside hx)).trans (Hyper.sum_zero hp)
  have hn x : NearlyInternalOn (fun j => d j x) S.carrier :=
    hni.comp (NearlyInternalOn.id.prod (.const x)) (fun _ h => ⟨h, trivial⟩)
  have hc x (hx : s.mark x) :=
    Shape.Co.hyperSum hs hx hS ha (fun j hj => (hd j hj).co x hx) hni
  refine ⟨ha, hb, Shape.Co.global_regular hs (NearlyInternalOn.hyperSum hp ?_) ho hc,
    fun x h => by_contra fun hx => h (ho x hx), ?_, hc, ?_⟩
  · exact hni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) (fun _ h => ⟨h.2, h.1⟩)
  · intro g x
    exact (Hyper.sum_congr hp (fun j hj => (hd j hj).equiv g x)).trans
      (Hyper.sum_linear hp (hn x) (Payload.act g).toLinearMap)
  intro x hx hc'
  refine ⟨(hc x hx).reg.fst, hb, ?_⟩
  intro γ l M ψ hg ht
  let f t j := ψ t • (d j).b (pos x (γ t))
  have hf : NearlyInternalOn (fun p => f p.1 p.2) (uIcc 0 1 ×ˢ S.carrier) :=
    (ht.reg.ni.comp NearlyInternalOn.id.fst (fun _ h => Weak.interval_sub h.1)).smul
      (hni.comp (NearlyInternalOn.id.snd.prod ((regular_pos x).ni.comp
        (hg.reg.ni.comp NearlyInternalOn.id.fst (fun _ h => Weak.interval_sub h.1)) (mapsTo_univ ..)))
        (fun _ h => ⟨h.2, trivial⟩)).fst
  have e t : S.sum (f t) =
      ψ t • b (fun y => S.sum (fun j => d j y)) (pos x (γ t)) :=
    Hyper.sum_linear hp (hn _) (ψ t • LinearMap.fst _ _ _)
  simp only [← e]
  rw [intervalIntegral_hyperSum hp hf]
  exact hS.norm_sum_le
    (NearlyInternalOn.intervalIntegral_const
      (hf.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) (fun _ h => ⟨h.2, h.1⟩)))
    (div_nonneg (mul_nonneg ht.nonneg hb) (sq_nonneg _))
    (fun j hj => ((hd j hj).weak x hx hc').test hg ht)

end

end

/-! ## Resetting operation -/

namespace ResetEntry

variable {x v : AsymptoticVector3} {g : AsymptoticVector3 → AsymptoticVector3}

private theorem regular_jac (hg : Regular g) : Regular (jac g) :=
  (hg.cjac uniqueDiffOn_univ).det

private def gap (g : AsymptoticVector3 → AsymptoticVector3)
    (x v : AsymptoticVector3) := boxMap x x g v - v

private theorem regular_move (hg : Regular g) : Regular (boxMap x x g) :=
  (regular_coord x).comp (hg.comp (regular_pos x) (mapsTo_univ ..)) (mapsTo_univ ..)

variable [Params] {s : Shape} {d : Data}

private theorem equiv (hd : Total s d) (hg : Close s g) (o : O2) (x : AsymptoticVector3) :
    d.reset g (o.act x) = Payload.act o (d.reset g x) := by
  have he := o.jacobianWithin_cov (x := x) (Eventually.of_forall (hg.equiv o))
  simp only [reset, he, O2.conjugate_det, hg.equiv, b, tag, hd.equiv]
  rfl

private theorem off (hd : Total s d) (hg : Close s g) (hx : ¬ s.mark x) :
    d.reset g x = 0 := by
  simp [reset, b, tag, hd.outside (mt (hg.mark _) hx)]

private abbrev axis := {w : AsymptoticVector3 | ‖w‖ ≤ te (-1)}

/-- Very close to identity on marked cells. -/
private structure Near (s : Shape) (g : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular g
  jet : ∀ ⦃x⦄, s.mark x → ∀ v ∈ small, JetBound axis (gap g x) v (de (-1.10))

variable [FarApart]

private def enlarge (g : AsymptoticVector3 → AsymptoticVector3)
    (a : 𝓡) (y : AsymptoticVector3) := y + a • (g y - y)

private theorem enlarge_near (hs : s.Good) (hg : Close s g) {a : 𝓡}
    (ha : ‖a‖ ≤ de 0.5) : Near s (enlarge g a) where
  reg := RegularOn.id.add ((RegularOn.const _).smul (hg.reg.sub RegularOn.id))
  jet {x} hx v hv := by
    have e : gap (enlarge g a) x = fun w => a • gap g x w := by
      funext w
      have e := (hs.box hx).coord_pos w
      unfold gap boxMap enlarge
      simp only [coord_eq] at e ⊢
      rw [map_add, map_smul, map_sub, add_sub_right_comm, e, add_sub_cancel_left]
      rw [sub_sub, ← (sub_eq_iff_eq_add'.mp e)]
    rw [e]
    refine (((JetBound.const a).smul (hg.jet _ hx v (mem_small.mp hv))).mono_set ?_).mono ?_
    · exact fun _ h => le_trans h (show te (-1) ≤ te (-0.5) by trop [])
    · trop [ha]

private theorem near (hs : s.Good) (hg : Close s g) : Near s g := by
  have e : enlarge g 1 = g := by ext y : 1; simp [enlarge]
  rw [← e]; exact enlarge_near hs hg (by trop [])

section

variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-- Analyticity along a disc, with an additional fine-scale shift. -/
private theorem shifted {f : 𝓡 → AsymptoticVector3 → Y} {A : ℝ}
    (hr : ∀ z, ‖z‖ < 1 → Regular (f z))
    (hf : ∀ z, ‖z‖ < 1 → s.Co x (f z) A)
    {c : 𝓡 → AsymptoticVector3} (hc : ∀ z, ‖z‖ < 1 → ‖c z‖ < 1)
    (test : ∀ w, ‖w‖ ≤ de (-1.05) → Disc (fun z => f z (pos x (c z + w))))
    {p : 𝓡 → AsymptoticVector3} (hp : Disc p) (hb : ∀ z, ‖z‖ < 1 → ‖p z‖ ≤ de (-1.10)) :
    Disc (fun z => f z (pos x (c z + p z))) := by
  have h₀ := hb 0 (by simp)
  have hw {w} (h : w ∈ Metric.ball (p 0) (de (-1.05))) : ‖w‖ ≤ de (-1.05) := by
    rw [Metric.mem_ball, dist_eq_norm] at h
    trop [h, h₀]
  refine hp.compose_cjet_param (by trop []) (fun z hz => by trop [h₀, hb z hz]) ?_
    (fun _ h => test _ (hw h)) ?_
  · exact fun z hz => ((hr z hz).comp (regular_pos x) (mapsTo_univ ..)).comp
      ((RegularOn.const _).add RegularOn.id) (mapsTo_univ ..)
  · intro z hz
    refine ⟨A, fun w h => ((hf z hz).cjet_box ?_).comp_affine (c z) (ContinuousLinearMap.id ..) ?_⟩
    · change ‖c z + w‖ < 1
      trop [hc z hz, hw h]
    · exact fun _ h => le_trans h (show de (-1.05) ≤ ‖fineAxis‖ by trop [])

end

/-- Dependence on external disc parameters; used also to price
resetting differences by the Schwarz lemma. -/
private theorem analytic (hs : s.Good) {g : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {d : 𝓡 → Data}
    (hd : ∀ z, ‖z‖ < 1 → Total s (d z))
    (hg : ∀ z, ‖z‖ < 1 → Near s (g z))
    (dp : ∀ x, Disc (fun z => d z x))
    (gp : ∀ x, s.mark x → Disc (fun z => g z x))
    (hx : s.mark x) :
    Disc (fun z => (d z).reset (g z) x) := by
  let p z := coord x (g z x)
  have hp : Disc p := by
    simp only [p, coord_eq]
    exact ((Disc.const (Sinv x)).clm_apply (gp _ hx)).sub (.const _)
  have hb z (hz : ‖z‖ < 1) : ‖p z‖ ≤ de (-1.10) := by
    simpa [p, gap, boxMap] using ((hg z hz).jet hx 0 (by simp [small])).norm
  have h := shifted (fun z hz => (hd z hz).reg) (fun z hz => (hd z hz).co _ hx)
    (c := fun _ => 0) (by simp) (fun _ _ => dp _) hp hb
  simp only [p, zero_add, (hs.box hx).pos_coord] at h
  have hj : Disc (fun z => jac (g z) x) := by
    open scoped Matrix.Norms.Elementwise in
      exact (Disc.cjac ((hs.open_mark.eventually_mem hx).mono gp)
        (fun z hz => (hg z hz).reg.atPoint)).det
  exact (hj.mul h.fst).prodMk h.snd

private theorem move_small (hg : Near s g) (hx : s.mark x) (hv : v ∈ small) :
    boxMap x x g v ∈ small := by
  have h := (hg.jet hx _ hv).norm
  unfold gap at h
  exact mem_small.mpr (by trop [mem_small.mp hv, h])

omit [Params] [FarApart] in
private theorem jac_move (hx : Spot x) (hg : Regular g) (w) :
    jac g (pos x w) = jac (boxMap x x g) w := by
  change _ = jac (coord x ∘ (g ∘ pos x)) w
  have h y : jac (coord x) y = jac (coord x) (pos x w) := by
    unfold jac; congr 1; ext; simp [jacobianWithin_apply]
  have r : Regular (g ∘ pos x) := hg.comp (regular_pos _) (mapsTo_univ ..)
  rw [chain (regular_coord x) r,
    chain hg (regular_pos _), mul_left_comm, h, ← chain (regular_coord _) (regular_pos _),
    show coord x ∘ pos x = id from funext hx.coord_pos]
  simp [jac]

private theorem jac_jet (hs : s.Good) (hg : Near s g) (hx : s.mark x) (hv : v ∈ small) :
    JetBound axis (fun w => jac g (pos x w)) v (te 3) := by
  have hm : JetBound axis (boxMap x x g) v 1 := by
    have hi : JetBound axis id v 1 :=
      JetBound.id (mem_small.mp hv).le (fun _ h => le_trans h (show te (-1) ≤ 1 by trop []))
    simpa [gap] using ((hg.jet hx _ hv).add hi).mono (show _ ≤ 1 by trop [])
  rw [funext (jac_move (hs.box hx) hg.reg)]
  open scoped Matrix.Norms.Elementwise in
    exact (hm.cjac (show 0 < te (-1) by trop [])
      (fun _ => mem_closedBall_zero_iff.mp)).det.mono (by trop [])

/-- Weak preservation for resets, even enlarged, with a
minor cost for the Jacobian weight. -/
private theorem weak (hs : s.Good) (hd : Total s d) (hg : Near s g)
    (hx : s.mark x) (hc : ¬ s.cap x) :
    Weak ((s.patch x).n 0) (fun v => (d.reset g).b (pos x v)) (te 5 * de (-1.82)) := by
  have hp : 0 < te (-1) := by trop []
  have hp' : te (-1) ≤ 1 := by trop []
  have sub : Metric.closedBall 0 (te (-1)) ⊆ axis :=
    fun _ => mem_closedBall_zero_iff.mp
  have gm := regular_move (x := x) hg.reg
  have hm : Short 3 small (boxMap x x g) 1 := by
    have h₁ : Short 3 small id 1 :=
      Short.of_cjet Metric.isOpen_ball RegularOn.id zero_le_one
        (fun _ h => JetBound.id (mem_small.mp h).le (fun _ => mem_closedBall_zero_iff.mp))
    have h₂ := Short.of_cjet_radius (k := 3) Metric.isOpen_ball
      ((gm.sub RegularOn.id).mono (subset_univ small)) (Real.exp_pos _).le hp hp'
      (fun _ h => (hg.jet hx _ h).mono_set sub)
    simpa using (h₂.add h₁).mono (show _ ≤ 1 by trop [])
  have hj : Short 2 small (fun v => jac g (pos x v)) (te 5) :=
    (Short.of_cjet_radius Metric.isOpen_ball
      (((regular_jac hg.reg).comp (regular_pos x) (mapsTo_univ ..)).mono (subset_univ small))
      (Real.exp_pos _).le hp hp' (fun _ h => (jac_jet hs hg hx h).mono_set sub)).mono (by trop [])
  refine (((hd.weak x hx hc).comp hm (fun _ h => move_small hg hx h) ?_).smul hj).congr ?_
  · intro y hy v r hv he
    have hn := ((hs.slope hx hc).co (v := 0) (by simp)).le
    have h := ((hg.jet hx _ hy).dirDerivWithin_of_ball_subset hp sub v).norm
    unfold gap at h
    rw [gm.atPoint.cdr.dirDerivWithin_sub (RegularAt.id).cdr,
      dirDerivWithin_id (uniqueDiffOn_univ _ trivial)] at h
    have hi := norm_dotProduct_le ((s.patch x).n 0) (dirDerivWithin univ v (boxMap x x g) y - v)
    rw [dotProduct_sub] at hi
    trop [hv, he, hn, h, hi]
  · intro y hy
    simp only [boxMap, (hs.box hx).pos_coord]
    rfl

/-! ### Preserving conormal regularity -/

section Conormal

variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {f : AsymptoticVector3 → Y} {A : ℝ}

/-- Along a conormal test disc, further shifts at the fine scale
are allowed. First fixed shifts, by Taylor. -/
private theorem fixed (hx : Spot x) (hr : Regular f) (hf : s.Co x f A)
    {c : 𝓡 → AsymptoticVector3} (hc : ∀ z, ‖z‖ < 1 → ‖c z‖ < 1)
    (test : ∀ h : AsymptoticVector3 → Y, s.Co x h A → Disc (fun z => h (pos x (c z))))
    {w : AsymptoticVector3} (hw : ‖w‖ ≤ de (-1.05)) :
    Disc (fun z => f (pos x (c z + w))) := by
  let u := ds (-0.01)
  let v := u⁻¹ • w
  let a k := cds univ (List.replicate k (S x v)) f
  have hu : ‖u‖ < 1 := by trop []
  have he : u • v = w := smul_inv_smul₀ (norm_ne_zero_iff.mp (by trop [])) _
  have hv : ‖v‖ ≤ ‖fineAxis‖ := by trop [hw]
  have ha k : s.Co x (a k) A := by
    induction k with
    | zero => exact hf
    | succ k ih => exact (ih.dirDerivWithin_box hx v).mono (by trop [hv, hf.nonneg])
  have hp (y : AsymptoticVector3) (t : 𝓡) : pos x y + t • S x v = pos x (y + t • v) := by
    simp [pos, add_assoc]
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine Disc.of_tendsto (l := atTop) (fun n => Disc.sum (Finset.range n)
    (fun k _ => (Disc.const (u ^ k / k.factorial)).smul (test _ (ha k)))) ?_
  intro z hz
  rw [← he, ← hp]
  apply hr.tendsto_taylor_open isOpen_univ hu (fun _ _ => trivial)
  intro t ht n
  rw [hp]
  exact ((ha n).jets (by trop [hc z hz, dc_norm_step ht, hu, hv])).le

/-- Even though the resets don't preserve the leaves exactly,
we can still afford to shift transverse to the leaves on conormal
tests by the previous lemmas. -/
private theorem compose (hs : s.Good) (hg : Near s g) (hx : s.mark x)
    (hr : Regular f) (hf : s.Co x f A) :
    s.Co x (f ∘ g) A := by
  have h := (hr.comp (hg.reg.comp (regular_pos x) (mapsTo_univ ..)) (mapsTo_univ ..)).mono
    (subset_univ small)
  have hc := hs.coChart hx
  have e v : pos x (boxMap x x g v) = g (pos x v) := (hs.box hx).pos_coord _
  refine ⟨h, fun _ hx' => hc.of_disc
    (fun _ hw => ⟨_, fun _ h => hs.field_co hx hw (mem_small.mp h)⟩) h
    (fun y hy => ?_) ?_ (mem_small.mpr hx')⟩
  · simpa only [e, Function.comp_apply] using (hf.jets (mem_small.mp (move_small hg hx hy))).le
  intro w hw y hy
  let c z := coFlow w z y
  have hb z (hz : ‖z‖ < 1) : c z ∈ small := (hc.bijOn hw hz).mapsTo hy
  let f₀ v := gap g x (coord x v)
  have h₀ : s.Co x f₀ (de (-1.10)) := by
    apply Shape.Co.of_box_jet hs hx
    · simp only [f₀, (hs.box hx).coord_pos]
      exact ((regular_move hg.reg).sub RegularOn.id).mono (subset_univ _)
    · simp only [f₀, (hs.box hx).coord_pos]
      exact fun v hv => hg.jet hx v (mem_small.mpr hv)
  have hp := hc.disc h₀.reg (fun _ hv => h₀.jets (mem_small.mp hv)) hw hy
  simp only [f₀, (hs.box hx).coord_pos] at hp
  have cm z hz := mem_small.mp (hb z hz)
  have hp' := shifted (fun _ _ => hr) (fun _ _ => hf) cm
    (fun _ => fixed (hs.box hx) hr hf cm
      (fun _ ht => hc.disc ht.reg (fun _ hv => ht.jets (mem_small.mp hv)) hw hy))
    hp (fun z hz => (hg.jet hx _ (hb z hz)).norm)
  simpa only [gap, c, add_sub_cancel, e, Function.comp_apply] using hp'

end Conormal

private theorem co (hs : s.Good) (hd : Total s d) (hg : Near s g) (hx : s.mark x) :
    s.Co x (d.reset g) (te 3 * pe 1) := by
  have hj := Shape.Co.of_box_jet hs hx
    (((regular_jac hg.reg).comp (regular_pos x) (mapsTo_univ ..)).mono (subset_univ _))
    (fun _ hv => jac_jet hs hg hx (mem_small.mpr hv))
  have hc := compose hs hg hx hd.reg (hd.co _ hx)
  exact (hj.mul hc.fst).prodMk_same (hc.snd.mono (by trop []))

/-! ### Small discrepancy by analytic interpolation -/

omit [Params] [FarApart] in
private theorem schwarz {n : AsymptoticVector3} {f : 𝓡 → AsymptoticVector3 → 𝓡} {A : ℝ}
    (hf : ∀ z, ‖z‖ < 1 → Weak n (f z) A)
    (hp : ∀ x ∈ small, Disc (fun z => f z x)) {z} (hz : ‖z‖ < 1) :
    Weak n (fun x => f z x - f 0 x) (‖z‖ * A) where
  reg := (hf z hz).reg.sub (hf 0 (by simp)).reg
  nonneg := mul_nonneg (norm_nonneg _) (hf z hz).nonneg
  test {γ l B ψ} hg ht := by
    let v w := intervalIntegral 0 1 (fun t => ψ t • f w (γ t))
    have hv w hw := Weak.ni_test (hf w hw).reg hg ht
    have h : Disc v :=
      Disc.ci (fun _ h => (Disc.const _).smul (hp _ (hg.maps (Weak.interval_sub h)))) hv
    simp only [smul_sub, intervalIntegral_sub (hv _ hz) (hv 0 (by simp))]
    rw [mul_left_comm B, mul_div_assoc]
    simpa [v] using (h.bdisc (fun w hw => (hf w hw).test hg ht)).norm_sub_le hz
      (show ‖(0 : 𝓡)‖ < 1 by simp)

private theorem delta (hs : s.Good) (hd : Total s d) (hg : Close s g) :
    Fits s (de (-0.45)) (de (-2)) (d.reset g - d) := by
  have hu := near hs hg
  let q := ds (-0.5)
  let G z := enlarge g (z / q)
  let P z := d.reset (G z)
  have hq : ‖q‖ < 1 := by trop []
  have hq' : q ≠ 0 := norm_ne_zero_iff.mp (by trop [])
  have pq : P q = d.reset g :=
    congrArg (d.reset ·) (funext fun y => by simp [G, enlarge, hq'])
  have pz : P 0 = d :=
    (congrArg (d.reset ·) (funext fun y => by simp [G, enlarge])).trans (reset_id d)
  have hG z (hz : ‖z‖ < 1) : Near s (G z) := enlarge_near hs hg (by trop [hz])
  have hp x (hx : s.mark x) : Disc (fun z => P z x) := by
    refine analytic hs (fun _ _ => hd) hG (fun _ => Disc.const _) ?_ hx
    intro y _
    simp only [G, enlarge, div_eq_mul_inv]
    exact (Disc.const _).add ((Disc.id.mul (Disc.const _)).smul (Disc.const _))
  have h := hd.reg.comp hg.reg (mapsTo_univ ..)
  have hr : Regular (d.reset g) := ((regular_jac hg.reg).mul h.fst).prod h.snd
  refine ⟨by trop [], by trop [], hr.sub hd.reg, ?_, ?_, ?_, ?_⟩
  · intro x
    contrapose!
    exact fun hx => by rw [Pi.sub_apply, off hd hg hx, hd.outside hx, sub_self]
  · intro o x
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, equiv hd hg, hd.equiv]
  · intro x hx
    refine ((co hs hd hu hx).sub (hd.co _ hx)).interp hs hx fun v hv => ?_
    have hy := hs.full hx hv
    have b := ((hp _ hy).bdisc (fun z hz => (co hs hd (hG z hz) hy).le)).norm_sub_le
      hq (show ‖(0 : 𝓡)‖ < 1 by simp)
    rw [pq, pz, sub_zero] at b
    exact b.trans (by trop [])
  · intro x hx hc
    have h z (hz : ‖z‖ < 1) : Weak _ (fun v => (P z).b (pos x v)) _ :=
      weak hs hd (hG z hz) hx hc
    have h' := schwarz h (fun _ hv => (hp _ (hs.full hx (mem_small.mp hv))).fst) hq
    rw [pq, pz] at h'
    exact h'.mono (by trop [])

end ResetEntry

open ResetEntry

variable [Params] [FarApart] {s : Shape}

/-- Analytic dependence of resetting at Close parameters. -/
public theorem disc (hs : s.Good)
    {d : 𝓡 → Data} (hd : ∀ z, ‖z‖ < 1 → Total s (d z))
    {g : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (hg : ∀ z, ‖z‖ < 1 → Close s (g z))
    (dp : ∀ x, Disc (fun z => d z x))
    (gp : ∀ x, s.mark x → Disc (fun z => g z x))
    (x : AsymptoticVector3) :
    Disc (fun z => (d z).reset (g z) x) := by
  by_cases hx : s.mark x
  · exact analytic hs hd (fun _ hz => near hs (hg _ hz)) dp gp hx
  · exact (Disc.const 0).congr fun _ hz => (off (hd _ hz) (hg _ hz) hx).symm

/-- Strict gain in err-disk units for reset discrepancy. -/
public theorem diff (hs : s.Good)
    {d : Data} (hd : Total s d) {g : AsymptoticVector3 → AsymptoticVector3} (hg : Close s g) :
    Err s ((ds (-0.02))⁻¹ • (d.reset g - d)) :=
  ((ResetEntry.delta hs hd hg).smul _).mono (by trop []) (by trop [])

end HarmonicTransfer.Tip.Data

end

end OAI.MathematicalPhysics.NavierStokes
