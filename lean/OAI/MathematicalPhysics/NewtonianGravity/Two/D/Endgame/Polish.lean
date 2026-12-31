module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Transfer
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Approx
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Session
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import OAI.MathematicalPhysics.NewtonianGravity.CConv.Partial
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Scripts
import OAI.MathematicalPhysics.NewtonianGravity.Two.KickBasic
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Generate
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame

open Symp Metric Set Filter
open scoped Topology ContDiff
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

/-! ## A single positive-factor panel, and normalizing to factor one -/

variable {d : ℕ} {K : Set (PC d)} {F : PC d → PC d}

/-- A positive-factor symplectic embedding on one compact convex set. -/
public structure Panel (K : Set (PC d)) (F : PC d → PC d) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  smooth : ∀ᶠ x in 𝓝ˢ K, ContDiffAt ℝ ∞ F x
  injOn : K.InjOn F
  preserves : ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝ˢ K, Preserves (c • std d) (std d) (fderiv ℝ F x)

lemma Panel.rank (h : Panel K F) {x : PC d} (hx : x ∈ K) :
    Function.Injective (fderiv ℝ F x) := by
  obtain ⟨c, hc, hf⟩ := h.preserves
  exact (hf.self_of_nhdsSet _ hx).injective ((isSymp_std d).smul hc.ne')

lemma Panel.normalize (h : Panel K F) :
    ∃ r > (0 : ℝ), PatchEmb (std d) K (fun x => r⁻¹ • F x) := by
  obtain ⟨c, hc, hf⟩ := h.preserves
  let r := √c
  have hr : 0 < r := Real.sqrt_pos.mpr hc
  let C := (scaleCLE (PC d) r⁻¹ (inv_ne_zero hr.ne')).toEquiv
  have hC : IsChart (std d) (std d) C c⁻¹ := by
    have h₀ : r ^ 2 = c := Real.sq_sqrt hc.le
    simpa only [inv_pow, h₀] using
      IsChart.scale (std d) (inv_ne_zero hr.ne')
  refine ⟨r, hr, (show PatchEmb _ _ (C ∘ F) from
    ⟨h.compact, h.convex, h.smooth.mono (fun x hx => hC.contDiff.contDiffAt.comp x hx),
      fun _ hx _ hy e => h.injOn hx hy (C.injective e), ?_⟩)⟩
  filter_upwards [h.smooth, hf] with x hs hp
  rw [fderiv_comp _ (hC.differentiable _) (hs.differentiableAt (by simp))]
  simpa only [inv_mul_cancel₀ hc.ne', one_smul] using (hC.preserves (F x)).comp_scaled hp

lemma idPatch (h : Panel K F) : PatchEmb (std d) K id :=
  (IsChart.refl (std d)).patch h.compact h.convex

lemma onePatch (h : PatchEmb (std d) K F) :
    Patches (std d) (fun _ : Unit => K) (fun _ => F) :=
  ⟨fun _ => h, fun _ _ h => (h (Subsingleton.elim ..)).elim⟩

variable {ι : Type} {l : Filter ι}

lemma unnormalize {r : ℝ} {W : ι → PC d → PC d} {a : ι → ℝ}
    (hr : 0 < r) (ha : Tendsto a l (𝓝 r))
    (h : CConvOn ∞ l K W (fun x => r⁻¹ • F x)) :
    CConvOn ∞ l K (fun i x => a i • W i x) F := by
  intro x hx
  simpa only [smul_inv_smul₀ hr.ne'] using (cConv_const ha).smul (h x hx)

lemma Panel.round (h : Panel K F) (kick : KickApprox) (hd : 2 ≤ d) :
    ∃ C : ℕ → PC d ≃ PC d, (∀ i, DyadicChart (C i)) ∧
      CConvOn ∞ atTop K (fun i => ⇑(C i)) F := by
  obtain ⟨r, hr, hp⟩ := h.normalize
  obtain ⟨w, hw, hc⟩ := kick.approx hd (onePatch (idPatch h)) (onePatch hp)
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp
    (isOpen_Ioi.inter_closure (s := Ioi (0 : ℝ)) ⟨hr, IsDyad.dense r⟩)
  refine ⟨fun i => (w i).equiv.trans (scaleCLE _ (a i) (ha i).1.ne').toEquiv, fun i => ?_,
    unnormalize hr hlim (hc ())⟩
  refine ⟨a i, w i, (ha i).1, (ha i).2, hw i, fun _ => rfl, ?_⟩
  simpa only [one_mul] using (w i).isChart.trans (IsChart.scale _ (ha i).1.ne')

/-! ## Following a local inverse branch -/

section

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {f : ι → E → E} {f₀ : E → E} {g : ι → P → E} {g₀ q : P → E} {x : P} {k : ℕ∞ω}

/-- A near-`q` solution to `f ∘ _ = g`. The definition is pointwise
so solutions are consistent as we vary base points. -/
public def pullTo (f : E → E) (g q : P → E) (x : P) :=
  rootNear (fun y => f y - g x) (q x)

public lemma pullTo_spec (hk : 1 ≤ k)
    (hf : CConv k l (q x) f f₀) (hd : Function.Injective (fderiv ℝ f₀ (q x)))
    (hg : CConv k l x g g₀)
    (hq : ContinuousAt q x) (he : f₀ ∘ q =ᶠ[𝓝 x] g₀) :
    CConv k l x (fun i => pullTo (f i) (g i) q) q ∧
    (∀ᶠ z in l ×ˢ 𝓝 x, f z.1 (pullTo (f z.1) (g z.1) q z.2) = g z.1 z.2) ∧
    (∀ᶠ z in l ×ˢ 𝓝 (x, q x), f z.1 z.2.2 = g z.1 z.2.1 →
      z.2.2 = pullTo (f z.1) (g z.1) q z.2.1) := by
  have hi := cConv_id (l := l) (k := k) (x := (x, q x))
  have hc := (chainConv hi.snd hf).sub (chainConv hi.fst hg)
  have ht : (fderiv ℝ (fun y => f₀ y - g₀ x) (q x)).IsInvertible := by
    rw [fderiv_sub_const]
    exact isInvertible_of_injective hd rfl
  have hs := hc.implicit_graph hk hq (he.mono fun _ h => sub_eq_zero.mpr h) ht
  exact ⟨hs.conv, hs.solves.mono (fun _ h => sub_eq_zero.mp h),
    hs.unique.mono (fun _ h hz => h (sub_eq_zero.mpr hz))⟩

lemma pull_equiv {f : ι → E ≃ E} (hk : 1 ≤ k)
    (hf : CConv k l (q x) (fun i => ⇑(f i)) f₀)
    (hd : Function.Injective (fderiv ℝ f₀ (q x)))
    (hg : CConv k l x g g₀)
    (hq : ContinuousAt q x) (he : f₀ ∘ q =ᶠ[𝓝 x] g₀) :
    CConv k l x (fun i => (f i).symm ∘ g i) q := by
  obtain ⟨hc, hs, -⟩ := pullTo_spec hk hf hd hg hq he
  exact hc.congr (hs.mono fun z hz => (f z.1).symm_apply_eq.mpr hz.symm)
    (Eventually.of_forall fun _ => rfl)

end

/-- Immersion test: perturb a non-shrinking derivative by less than one. -/
public lemma injective_close {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} {r : ℝ} {L : E →L[ℝ] F}
    (h : CBound 1 (fun y => f y - g y) x r) (hr : r < 1)
    (hd : HasFDerivAt g L x) (hl : ∀ v, ‖v‖ ≤ ‖L v‖) :
    Function.Injective (fderiv ℝ f x) := by
  let M := fderiv ℝ (fun y => f y - g y) x
  have hm : ‖M‖ < 1 := (h.norm_fderiv_le le_rfl).trans_lt hr
  have hs : HasFDerivAt f (M + L) x := by
    simpa only [sub_add_cancel] using!
      ((h.contDiffAt.differentiableAt (by simp)).hasFDerivAt.fun_add hd)
  rw [hs.fderiv, injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  have e : M v = -L v := eq_neg_of_add_eq_zero_left hv
  have ht := (M.le_opNorm v).trans_lt
    (mul_lt_mul_of_pos_right hm (norm_pos_iff.mpr hne))
  rw [one_mul, e, norm_neg] at ht
  exact (hl v).not_gt ht

/-! ## Disk transfer -/

variable {δ a b : ℝ} {e : Rn d → PC d} {x : Rn d}

public lemma aim_bound (h : Aimed δ a e) (hx : x ∈ closedBall 0 δ) :
    CBound 1 e x (a + max 1 δ) := by
  have hi : CBound 1 (fun y : Rn d => ((0 : Rn d), y)) x (max 1 δ) :=
    (CBound.zero.prodMk CBound.id).mono (max_le
      (zero_le_one.trans (le_max_left ..))
      (max_le_max le_rfl (mem_closedBall_zero_iff.mp hx)))
  exact ((h x hx).add hi).congr (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

lemma aim_norm (h : Aimed δ a e) (hx : x ∈ closedBall 0 δ) :
    ‖e x‖ ≤ a + δ := by
  have hi : ‖((0 : Rn d), x)‖ = ‖x‖ :=
    max_eq_right (by simpa only [norm_zero] using norm_nonneg x)
  exact (norm_le_norm_sub_add (e x) (0, x)).trans
    (add_le_add (h x hx).norm_le (hi.trans_le (mem_closedBall_zero_iff.mp hx)))

public lemma aim_mem (h : Aimed δ a e) (ha : a ≤ δ) (hx : x ∈ closedBall 0 δ) :
    e x ∈ closedBall 0 (2 * δ) :=
  mem_closedBall_zero_iff.mpr ((aim_norm h hx).trans
    (by rw [two_mul]; exact add_le_add ha le_rfl))

/-- Transfer a disk written in perturbed coordinates to a disk in
the original coordinates. Importantly, this works uniformly over the class
of aimed disks, so a single chart perturbation will work for the entire
access statement. -/
lemma transfer {g : ι → PC d → PC d} {f : PC d → PC d}
    (hc : CConvOn 2 l (closedBall 0 (2 * δ)) g f)
    (hd : ∀ x ∈ closedBall 0 (2 * δ), Function.Injective (fderiv ℝ f x))
    (ha : a ≤ δ) (hab : a < b) :
    ∀ᶠ i in l, ∀ e, Aimed δ a e →
      ∃ e', Aimed δ b e' ∧ EqOn (f ∘ e') (g i ∘ e) (closedBall 0 δ) ∧
        ∀ x ∈ closedBall 0 δ, ContDiffAt ℝ 2 e x → ContDiffAt ℝ 2 e' x := by
  let M := max 1 (a + max 1 δ)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  let T i := pullTo f (g i) id
  have ev : ∀ᶠ z in l ×ˢ 𝓝ˢ (closedBall 0 (2 * δ)), ContDiffAt ℝ 2 (T z.1) z.2 ∧
      f (T z.1 z.2) = g z.1 z.2 ∧ CBound 1 (T z.1 - id) z.2 ((b - a) / M) := by
    refine (isCompact_closedBall ..).mem_prod_nhdsSet_of_forall fun x hx => ?_
    have hg := hc x hx
    have hf : CConv 2 l (id x) (fun _ => f) f :=
      cConv_fixed (hg.contDiffAt.eventually (by simp))
    obtain ⟨ht, hs, -⟩ := pullTo_spec (q := id) (by decide) hf (hd x hx) hg
      continuousAt_id (Eventually.of_forall fun _ => rfl)
    exact ht.eventually_contDiffAt.and (hs.and (ht.eventually_sub 1 (by decide)
      (div_pos (sub_pos.mpr hab) hM)))
  refine ev.curry.mono fun i hi e he => ?_
  have ht (x) (hx : x ∈ closedBall 0 δ) := hi.self_of_nhdsSet _ (aim_mem he ha hx)
  refine ⟨T i ∘ e, fun x hx => ?_, fun x hx => (ht x hx).2.1,
    fun x hx hr => (ht x hx).1.comp x hr⟩
  have h₁ : CBound 1 (fun y => T i (e y) - e y) x (b - a) :=
    ((ht x hx).2.2.comp (f := e) (x := x) (aim_bound he hx)).mono (by
      rw [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, div_mul_cancel₀ _ hM.ne'])
  exact ((h₁.add (he x hx)).mono (sub_add_cancel b a).le).congr
    (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm)

/-! ## Rounding the final realization -/

variable {s : Size d} {G : GateTest d} {k : ℕ} {ε R : ℝ}

public structure Room (G : GateTest d) (R : ℝ) : Prop where
  le : 1 ≤ R
  box (b : Bool) : MapsTo (G.box b) (G.D ×ˢ G.A) (closedBall 0 R)
  g (i : G.ι) : MapsTo (G.g i) (G.K i) (closedBall 0 R)
  output (i : G.ι) : MapsTo (G.h i) (G.K i) (closedBall 0 (R - 1))

lemma room (G : GateTest d) (r : ℝ) : ∃ R, Room G R ∧ r ≤ R := by
  let T := (⋃ b, G.box b '' (G.D ×ˢ G.A)) ∪ (⋃ i, G.g i '' G.K i) ∪ (⋃ i, G.h i '' G.K i)
  have cp {K F} (h : PatchEmb (std d) K F) : IsCompact (F '' K) :=
    h.compact.image_of_continuousOn fun _ hx =>
      (h.smooth.self_of_nhdsSet _ hx).continuousAt.continuousWithinAt
  have hT : IsCompact T := ((isCompact_iUnion fun b => cp (G.box_patch b)).union
    (isCompact_iUnion fun i => cp (G.inputs.patch i))).union
    (isCompact_iUnion fun i => cp (G.outputs.patch i))
  obtain ⟨n, hn⟩ := hT.isBounded.subset_closedBall 0
  let R := max (max 1 r) (n + 1)
  have ht : T ⊆ closedBall 0 (R - 1) :=
    hn.trans (closedBall_subset_closedBall (le_sub_iff_add_le.mpr (le_max_right ..)))
  have ht' : T ⊆ closedBall 0 R :=
    ht.trans (closedBall_subset_closedBall (sub_le_self _ zero_le_one))
  refine ⟨R, ⟨(le_max_left ..).trans (le_max_left ..), ?_, ?_, ?_⟩,
    (le_max_right ..).trans (le_max_left ..)⟩
  · exact fun b x hx => ht' (.inl (.inl (mem_iUnion.mpr ⟨b, x, hx, rfl⟩)))
  · exact fun i x hx => ht' (.inl (.inr (mem_iUnion.mpr ⟨i, x, hx, rfl⟩)))
  · exact fun i x hx => ht (.inr (mem_iUnion.mpr ⟨i, x, hx, rfl⟩))

/-- We will first produce this preliminary realization. -/
@[expose] public def First (av : Token → Prop) (s : Size d) : Prop :=
  ∀ (G : GateTest d) (k : ℕ) (ε δ R : ℝ), 0 < ε → BoxRadius G δ → Room G R →
    ∃ t, av t ∧ t.Valid ∧ ∃ (C : PC d ≃ PC d) (n : ℕ), Panel (closedBall 0 R) C ∧
      Realization t s G k ε δ R (δ / 5) C n

/-- Move a compact family into an open target eventually. -/
public lemma map_open {k : ℕ∞ω} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {U : Set F}
    {f : ι → E → F} {g : E → F}
    (hf : CConvOn k l K f g) (hK : IsCompact K) (hU : IsOpen U) (hg : MapsTo g K U) :
    ∀ᶠ i in l, MapsTo (f i) K U := by
  have h : ∀ᶠ z in l ×ˢ 𝓝ˢ K, f z.1 z.2 ∈ U :=
    hK.mem_prod_nhdsSet_of_forall fun _ hx => (hf _ hx).tendsto (hU.mem_nhds (hg hx))
  exact h.curry.mono fun _ hi => hi.self_of_nhdsSet

lemma access_congr {f g : Rn d → PC d} {t : Token} {b : Bool} {A}
    (h : t.Access s b f A) (he : EqOn f g A) : t.Access s b g A := by
  obtain ⟨e, h₀, h⟩ := h
  refine ⟨e, h₀, fun x hx => ?_⟩
  obtain ⟨p, h₁, h₂, h₃, H, h₄, U, h₅, h⟩ := h x hx
  refine ⟨p, h₁, h₂, h₃, H, h₄, U, h₅, h.mono fun i hi => ?_⟩
  obtain ⟨k, n, hi⟩ := hi
  refine ⟨k, n, fun y hy => ?_⟩
  rw [← he (hi y hy).2.1]
  exact hi y hy

variable {c : PC d ≃ PC d} {C : ι → PC d ≃ PC d} {n : ℕ} {t : Token}

lemma persist_test
    (box : BoxRadius G δ) (room : Room G R)
    (h : Panel (closedBall 0 R) c)
    (hr : Realization t s G k ε δ R (δ / 5) c n)
    (hc : CConvOn ∞ l (closedBall 0 R) (fun i => ⇑(C i)) c) (b : Bool) :
    ∀ᶠ i in l, ∀ e, Aimed δ (δ / 10) e →
      (∀ x ∈ closedBall 0 δ, ContDiffAt ℝ 2 e x) →
      t.Access s b (C i ∘ G.box b ∘ e) (ball 0 δ) := by
  have hcomp : CConvOn 2 l (closedBall 0 (2 * δ))
      (fun i => C i ∘ G.box b) (c ∘ G.box b) :=
    ((hc.comp (G.cConv_box b) (room.box b)).mono box.sub).of_le (by decide)
  have hd (x) (hx : x ∈ closedBall 0 (2 * δ)) :
      Function.Injective (fderiv ℝ (c ∘ G.box b) x) := by
    have hb := box.sub hx
    have hy := room.box b hb
    have hp := G.box_patch b
    rw [fderiv_comp x ((h.smooth.self_of_nhdsSet _ hy).differentiableAt (by simp))
      ((hp.smooth.self_of_nhdsSet _ hb).differentiableAt (by simp))]
    exact (h.rank hy).comp ((hp.preserves.self_of_nhdsSet _ hb).injective (isSymp_std d))
  refine (transfer hcomp hd (div_le_self box.pos.le (by norm_num))
    (show δ / 10 < δ / 5 from div_lt_div_of_pos_left box.pos (by norm_num) (by norm_num))).mono
      fun i hi e he hs => ?_
  obtain ⟨e', he', heq, h'⟩ := hi e he
  exact access_congr (hr.access b e' he' (fun x hx => h' x hx (hs x hx)))
    (heq.mono ball_subset_closedBall)

lemma persist (box : BoxRadius G δ) (room : Room G R)
    (h : Panel (closedBall 0 R) c)
    (ht : t.Valid) (he : ε ≤ 1)
    (hr : Realization t s G k ε δ R (δ / 5) c n)
    (hc : CConvOn ∞ l (closedBall 0 R) (fun i => ⇑(C i)) c) :
    ∀ᶠ i in l, Realization t s G k ε δ R (δ / 10) (C i) n := by
  let S := t.slice s
  have hs : S.Valid := ht.slice s
  have input (j : G.ι) : CConvOn ∞ l (G.K j)
      (fun i => C i ∘ G.g j) (c ∘ G.g j) :=
    hc.comp (fun _ hx => cConv_fixed ((G.inputs.patch j).smooth.filter_mono (nhds_le_nhdsSet hx)))
      (room.g j)
  let T (B : PC d ≃ PC d) := B.symm ∘ S.step^[n] ∘ B
  have gate : ∀ᶠ i in l, G.Matches k ε (T (C i)) := by
    refine eventually_all.mpr fun j => ?_
    have hmatch : Small k (G.K j) ε (T c ∘ G.g j - G.h j) := hr.approx j
    refine hmatch.eventually (G.inputs.patch j).compact fun x hx => ?_
    have hout : CConv ∞ l x (fun _ => G.h j) (G.h j) :=
      cConv_fixed ((G.outputs.patch j).smooth.filter_mono (nhds_le_nhdsSet hx))
    have hx' := hr.dom j hx
    have hy : (T c ∘ G.g j) x ∈ closedBall 0 R := by
      apply mem_closedBall_zero_iff.mpr
      exact (norm_le_norm_sub_add _ (G.h j x)).trans ((add_le_add
        ((hmatch.norm_lt hx).le.trans he)
        (mem_closedBall_zero_iff.mp (room.output j hx))).trans_eq (add_sub_cancel ..))
    have hq : ContinuousAt (T c ∘ G.g j) x := by
      rw [← sub_add_cancel (T c ∘ G.g j) (G.h j)]
      exact (hmatch.bound hx).1.continuousAt.add hout.contDiffAt.continuousAt
    have hs' : CConv ∞ l ((c ∘ G.g j) x) (fun _ => S.step^[n]) (S.step^[n]) :=
      cConv_fixed (by
        filter_upwards [(hs.open_dom n).mem_nhds hx'] with z hz
        exact (hs.analytic_iterate hz).of_le le_top)
    have hm := pull_equiv (f := C) (by decide : (1 : ℕ∞ω) ≤ ∞) (q := T c ∘ G.g j)
      (hc _ hy) (h.rank hy) (chainConv (input j x hx) hs') hq
      (Eventually.of_forall fun _ => c.apply_symm_apply _)
    exact (hm.sub hout).of_le (WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞))))
  filter_upwards [map_open hc h.compact hs.cut_open hr.cut,
    eventually_all.mpr (fun j => map_open (input j) (G.inputs.patch j).compact
      (hs.open_dom n) (hr.dom j)), gate, eventually_all.mpr (persist_test box room h hr hc)]
    with i h₁ h₂ h₃ h₄
  exact ⟨h₁, hr.pos, h₂, h₃, h₄⟩

public theorem rounded (kick : KickApprox)
    (first : ∀ av, Supply av → ∀ {d} (s : Size d), First av s) : Spec := by
  intro av ha d s G k ε δ r hε box
  obtain ⟨R, hr, hR⟩ := room G r
  obtain ⟨t, ht, hv, c, n, hp, h⟩ :=
    first av ha s G k _ δ R (lt_min hε zero_lt_one) box hr
  obtain ⟨C, hd, hc⟩ := hp.round kick (by cases s <;> decide)
  obtain ⟨i, hi⟩ := (persist box hr hp hv (min_le_right ..) h hc).exists
  exact ⟨t, ht, hv, C i, n, hd i,
    hi.cut.mono_left (closedBall_subset_closedBall hR),
    hi.pos, hi.dom, fun j => (hi.approx j).mono (min_le_left ..), hi.access⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame

open Symp Force Filter Function
open scoped Topology ContDiff

local notation "Ω" => std 3

namespace Generators

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

/-! ## Availability of elementary Hamiltonians -/

def words : Set (PC 3 → PC 3) := {f | ∃ l : Script, l.Valid ∧ l.testMap = f}

local notation "Av" => Available Ω words

lemma closed_words : ClosedComp words := by
  rintro _ _ ⟨l, hl, rfl⟩ ⟨k, hk, rfl⟩
  refine ⟨k ++ l, (k.valid_append l).mpr ⟨hk, hl⟩, funext fun z => ?_⟩
  simp only [Script.testMap, comp_apply, Script.act_append,
    ContinuousLinearEquiv.apply_symm_apply]

lemma testNil : Script.testMap [] = id :=
  funext pcSplit.symm_apply_apply

lemma id_words : InClosure words id :=
  .of_mem ⟨[], Script.valid_nil, testNil⟩ contDiff_id

section

variable (g : Cmd)

def move (t : ℝ) (z : PC 3) : PC 3 :=
  pcSplit.symm (g.step t (pcSplit z))

lemma smooth {r : ℕ∞ω} : ContDiff ℝ r (uncurry (move g)) :=
  pcSplit.symm.contDiff.comp (g.contDiff_step.comp
    (contDiff_fst.prodMk (pcSplit.contDiff.comp contDiff_snd)))

lemma smooth_slice {r : ℕ∞ω} (t : ℝ) : ContDiff ℝ r (move g t) := by
  change ContDiff ℝ r (uncurry (move g) ∘ fun z => (t, z))
  exact (smooth g).comp (contDiff_const.prodMk contDiff_id)

lemma zero : move g 0 = id :=
  funext fun z => by rw [move, Cmd.step_zero]; exact pcSplit.symm_apply_apply z

lemma ham_nat (z : PC 3) :
    ham (fun _ => Ω) (g.H ∘ pcSplit) z = pcSplit.symm (vh g.H (pcSplit z)) := by
  apply pcSplit.injective
  rw [pcSplit.apply_symm_apply]
  change pcSplit.toContinuousLinearMap _ = _
  rw [← pcSplit.fderiv (x := z)]
  apply Preserves.map_ham (σ := fun _ => form) _ (isSymp_std 3) isSymp_form _ _
    ((g.contDiff_H (r := 1)).differentiable one_ne_zero _)
  · rw [pcSplit.fderiv]
    intro a b
    change Ω (pcSplit.symm (pcSplit a)) (pcSplit.symm (pcSplit b)) = _
    rw [pcSplit.symm_apply_apply, pcSplit.symm_apply_apply]
  · rw [pcSplit.fderiv]; exact pcSplit.surjective
  · exact pcSplit.differentiableAt

lemma deriv_move (t : ℝ) (z : PC 3) :
    HasDerivAt (fun s => move g s z) (ham (fun _ => Ω) (g.H ∘ pcSplit) (move g t z)) t := by
  rw [ham_nat, move, pcSplit.apply_symm_apply]
  exact pcSplit.symm.hasFDerivAt.comp_hasDerivAt t (g.hasDerivAt t _)

lemma available : Av (g.H ∘ pcSplit) := by
  refine .velocity (velocity_complete (isSymp_std 3) (g.contDiff_H.comp pcSplit.contDiff)
    (smooth g) (zero g) (deriv_move g) ?_ ?_)
  · intro t z
    rw [move, move, pcSplit.apply_symm_apply, Cmd.step_neg_step, pcSplit.symm_apply_apply]
  · intro t
    obtain ⟨a, ha, hta⟩ := mem_closure_iff_seq_limit.mp (IsDyad.dense t)
    refine InClosure.limit_param (smooth g) hta fun n =>
      .of_mem ⟨[(g, a n)], ?_, rfl⟩ (smooth_slice g _)
    exact (Script.valid_cons _ []).mpr ⟨ha n, Script.valid_nil⟩

lemma step_chart (t : ℝ) : ∃ C : PC 3 ≃ PC 3, IsChart Ω Ω C 1 ∧ ⇑C = move g t := by
  let C := Equiv.ofBijective (move g t)
    (pcSplit.symm.bijective.comp ((g.step_bijective t).comp pcSplit.bijective))
  have hd : Differentiable ℝ (g.H ∘ pcSplit) :=
    ((g.contDiff_H (r := 1)).comp pcSplit.contDiff).differentiable one_ne_zero
  refine ⟨C, ⟨one_ne_zero, smooth_slice g _, ?_⟩, rfl⟩
  rw [one_smul]
  exact preserves_complete (isSymp_std 3) hd (smooth g) (zero g) (deriv_move g) t

end

lemma word_chart (l : Script) : ∃ C : PC 3 ≃ PC 3, IsChart Ω Ω C 1 ∧ ⇑C = l.testMap := by
  induction l with
  | nil => exact ⟨_, .refl _, testNil.symm⟩
  | cons a l ih =>
    obtain ⟨C, hC, eC⟩ := ih
    obtain ⟨B, hB, eB⟩ := step_chart a.1 a.2
    refine ⟨_, hB.trans_one hC, ?_⟩
    rw [Equiv.coe_trans, eC, eB]
    exact funext fun z => by
      simp only [Script.testMap, comp_apply, Script.act_cons, move, pcSplit.apply_symm_apply]

/-! ## Linear coordinates -/

local notation "Cov" => PC 3 →L[ℝ] ℝ
local notation "σ₀" => pcRefl.toContinuousLinearMap

open ContinuousLinearMap in
def r (i : Fin 3) : Cov := proj i ∘L fst ..

open ContinuousLinearMap in
def s (i : Fin 3) : Cov := proj i ∘L snd ..

local notation "x" => r 0
local notation "y" => r 1
local notation "u" => r 2
local notation "p" => s 0
local notation "q" => s 1
local notation "v" => s 2

lemma x_even : x ∈ evenDual σ₀ := fun _ => rfl
lemma y_even : y ∈ evenDual σ₀ := fun _ => rfl
lemma p_even : p ∈ evenDual σ₀ := fun _ => rfl
lemma q_even : q ∈ evenDual σ₀ := fun _ => rfl
lemma u_odd : u ∈ oddDual σ₀ := fun _ => rfl
lemma v_odd : v ∈ oddDual σ₀ := fun _ => rfl

lemma dual_rs (i : Fin 3) : dualPair Ω (r i) (s i) = 1 := by
  have e : Ω (eQ i) = s i := ContinuousLinearMap.ext (std_eQ i)
  rw [← e, (isSymp_std 3).dualPair_right]
  exact Pi.single_eq_same i _

lemma r_ne (i : Fin 3) : r i ≠ 0 := by
  have e : r i (eQ i) = 1 := Pi.single_eq_same i _
  intro h
  rw [h, zero_apply] at e
  exact zero_ne_one e

lemma dual_orth {a b : Cov} (ha : a ∈ oddDual σ₀) (hb : b ∈ evenDual σ₀) :
    dualPair Ω a b = 0 := by
  rw [(isSymp_std 3).dualPair.skew,
    dualPair_even_odd (σ := σ₀) (isSymp_std 3) std_refl pcRefl_refl hb ha,
    neg_zero]

lemma coords (a : Cov) :
    ∃ A B C D U V : ℝ, (∀ z,
      a z = A * x z + B * p z + C * y z + D * q z + (U * u z + V * v z)) ∧
      ∀ z, a (σ₀ z) = A * x z + B * p z + C * y z + D * q z - (U * u z + V * v z) := by
  obtain ⟨w, rfl⟩ := show ∃ w, Ω w = a from ⟨_, (isSymp_std 3).apply_inverse _⟩
  have h (z) : Ω w z =
      -p w * x z + x w * p z + -q w * y z + y w * q z + (-v w * u z + u w * v z) := by
    rw [std_apply, dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    change x w * p z + y w * q z + u w * v z - (x z * p w + y z * q w + u z * v w) = _
    vector
  refine ⟨_, _, _, _, _, _, h, fun z => ?_⟩
  rw [h, x_even z, p_even z, y_even z, q_even z, u_odd z, v_odd z]
  vector

/-! ## Planar quadratics

For an even covector `a`, we have `xa` since `x²`, `xy`, `xq`
are generators and we obtain `xp` from `x²`, `p²`.
Then `{xa,p²}` gives `pa`; finally `{xa,pa}` gives `a²`.
-/

lemma av_xx : Av (fun z => x z ^ 2) :=
  have h : Av (fun z => x z ^ 2 / 2) := available (.planar .xx)
  (h.const_mul 2).congr fun _ => by vector

lemma av_pp : Av (fun z => p z ^ 2) :=
  have h : Av (fun z => p z ^ 2 / 2) := available (.planar .pp)
  (h.const_mul 2).congr fun _ => by vector

lemma av_xp : Av (fun z => x z * p z) :=
  av_xx.mixed av_pp ((dual_rs 0).symm ▸ one_ne_zero)

lemma av_xa {a : Cov} (ha : a ∈ evenDual σ₀) : Av (fun z => x z * a z) := by
  obtain ⟨A, B, C, D, U, V, h, h'⟩ := coords a
  have hxy : Av (fun z => x z * y z) := available (.planar .xy)
  have hxq : Av (fun z => x z * q z) := available (.planar .xq)
  exact (((av_xx.const_mul A).add (av_xp.const_mul B)).add
    ((hxy.const_mul C).add (hxq.const_mul D))).congr fun z => by
      simp only [Pi.add_apply]
      vector [h z, h' z, ha z]

lemma av_even (a : Cov) (ha : a ∈ evenDual σ₀) : Av (fun z => a z ^ 2) := by
  have hxa := av_xa ha
  have hpa : Av (fun z => p z * a z) :=
    (((hxa.bracket av_pp).const_mul (1 / 2)).sub (av_xp.const_mul (dualPair Ω a p))).congr
      fun z => by
        rw [Pi.sub_apply]
        poisson_expand
        vector [dual_rs 0]
  exact (((hxa.bracket hpa).sub (hxa.const_mul (dualPair Ω a p))).sub
    (hpa.const_mul (dualPair Ω x a))).congr fun z => by
      rw [Pi.sub_apply, Pi.sub_apply]
      poisson_expand
      vector [dual_rs 0, (isSymp_std 3).dualPair.self a]

/-! ## Normal quadratics and mixed seed

From `xuv` we get `uv` by bracketing with `p`; then
`{uv,x(v²-u²)}` gives `x(v²+u²)`. Thus `xu²` is available.
Brackets with `p` yield all normal quadratics.
-/

lemma av_p : Av p := available (.planar .p)

lemma av_xuv : Av (fun z => x z * (u z * v z)) :=
  (available (.mixed .re)).congr fun z => by
    change x z * Q 1 ⟨u z, v z⟩ = _
    unfold Q
    vector

lemma av_diff : Av (fun z => x z * (v z ^ 2 - u z ^ 2)) :=
  ((available (.mixed .im)).const_mul 2).congr fun z => by
    change 2 * (x z * Q Complex.I ⟨u z, v z⟩) = _
    unfold Q
    vector

lemma av_uv : Av (fun z => u z * v z) :=
  (av_xuv.bracket av_p).congr fun z => by
    poisson_expand
    vector [dual_rs 0, dual_orth u_odd p_even, dual_orth v_odd p_even]

lemma av_xuu : Av (fun z => x z * u z ^ 2) :=
  (((av_uv.bracket av_diff).const_mul (1 / 4)).sub (av_diff.const_mul (1 / 2))).congr fun z => by
    rw [Pi.sub_apply]
    poisson_expand
    have hd := (isSymp_std 3).dualPair
    vector [hd.skew v u, dual_rs 2, dual_orth u_odd x_even, dual_orth v_odd x_even,
      hd.self u, hd.self v]

lemma av_odd (a : Cov) (ha : a ∈ oddDual σ₀) : Av (fun z => a z ^ 2) := by
  obtain ⟨A, B, C, D, U, V, h, h'⟩ := coords a
  have haa : Av (fun z => x z * a z ^ 2) :=
    (((av_xuu.const_mul (U ^ 2 + V ^ 2)).add (av_xuv.const_mul (2 * U * V))).add
      (av_diff.const_mul (V ^ 2))).congr fun z => by
        have e : a z = U * u z + V * v z := by vector [h z, h' z, ha z]
        rw [Pi.add_apply, Pi.add_apply, e]
        vector
  exact (haa.bracket av_p).congr fun z => by
    poisson_expand
    vector [dual_rs 0, dual_orth ha p_even]

theorem generates : Generates Ω words σ₀ := by
  have hx : Av x := available (.planar .x)
  have hx3 : Av (fun z => x z ^ 3) :=
    have h : Av (fun z => x z ^ 3 / 3) := available (.planar .xxx)
    (h.const_mul 3).congr fun z => by vector
  exact generates_of_quadratic (σ := σ₀) (isSymp_std 3) std_refl pcRefl_refl
    av_even av_odd ⟨x, x_even, r_ne _, hx⟩ ⟨x, x_even, r_ne _, hx3⟩
    (fun _ => ⟨x, x_even, r_ne _, u, u_odd, r_ne _, av_xuu⟩)

end Generators

open Generators

/-- Scripts act as equivariant analytic symplectic charts. -/
theorem script_chart (l : Script) :
    ∃ C, MirrorChart C ∧ ⇑C = l.testMap := by
  obtain ⟨C, hC, e⟩ := word_chart l
  refine ⟨C, ⟨⟨1, zero_lt_one, hC⟩, ?_⟩, e⟩
  rw [e]
  intro z
  apply pcSplit.injective
  simp only [Script.testMap, comp_apply, split_refl, pcSplit.apply_symm_apply, l.act_mirror]

/-- One valid script can simultaneously approximate all prescriptions. -/
public theorem script_approx (ha : EquivApprox) {ι : Type} [Finite ι] {ρ : ι → ι}
    {K : ι → Set (PC 3)} {f g : ι → PC 3 → PC 3}
    (hρ : Involutive ρ) (hf : Patches Ω K f) (hg : Patches Ω K g)
    (hfσ : PatchesSym pcRefl.toContinuousLinearMap ρ K f)
    (hgσ : PatchesSym pcRefl.toContinuousLinearMap ρ K g) :
    ∃ l : ℕ → Script, (∀ n, (l n).Valid) ∧
      ∀ i, CConvOn ∞ atTop (K i) (fun n => (l n).testMap ∘ f i) (g i) := by
  obtain ⟨W, hW, hc⟩ := ha.approx (σ := pcRefl.toContinuousLinearMap)
    (isSymp_std 3) std_refl pcRefl_refl hρ closed_words id_words generates hf hg hfσ hgσ
  choose l hl he using hW
  exact ⟨l, hl, by simpa only [he] using hc⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame

open Symp Metric Set Filter Function
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

/-! ## Polishing an implementation -/

namespace Polish

variable {A : Set (PC 3)} {q : Job} {R : Rate} {K θ₀ : ℝ}
  {w : Impl} {C : ℕ → PC 3 ≃ PC 3}

lemma panel (h : w.Coords q R K A) : Panel A w.χ :=
  ⟨h.compact, h.convex, h.smooth, h.injOn, h.preserves⟩

/-- Approximate on the given compact convex symmetric set. -/
lemma approximation (ha : EquivApprox) (h : w.Coords q R K A) :
    ∃ C : ℕ → PC 3 ≃ PC 3, (∀ i, MirrorChart (C i)) ∧
      CConvOn ∞ atTop A (fun i => ⇑(C i)) w.χ := by
  obtain ⟨r, hr, hp⟩ := (panel h).normalize
  obtain ⟨l, -, hc⟩ := script_approx ha (ρ := id) (fun _ => rfl)
    (onePatch (idPatch (panel h))) (onePatch hp)
    ⟨fun _ => h.symm, fun _ => Eventually.of_forall fun _ => rfl⟩
    ⟨fun _ => h.symm, fun _ => h.refl.mono fun x he => by rw [map_smul]; exact congrArg _ he⟩
  choose D hD e using fun i => script_chart (l i)
  refine ⟨fun i => (D i).trans (scaleCLE _ r hr.ne').toEquiv, fun i => ?_,
    unnormalize (W := fun i => ⇑(D i)) hr tendsto_const_nhds (by simp only [e]; exact hc ())⟩
  obtain ⟨a, ha₀, hc₀⟩ := (hD i).chart
  refine ⟨⟨_, mul_pos ha₀ (pow_pos hr _), hc₀.trans (.scale _ hr.ne')⟩, fun x => ?_⟩
  exact (map_smul pcRefl r _).trans (congrArg _ ((hD i).refl x))

def replace (w : Impl) (c : PC 3 ≃ PC 3) : Return :=
  ⟨w.token, c, w.θ, w.ε, w.a⟩

lemma tube_cp : IsCompact (q.tube R K) :=
  pcSplit.toHomeomorph.isCompact_preimage.mpr
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..))

lemma conv_step (hw : w.Witness q R K θ₀) (h : w.Coords q R K A)
    (hc : CConvOn ∞ atTop A (fun i => ⇑(C i)) w.χ) :
    CConvOn ∞ atTop (q.tube R K) (fun i => (replace w (C i)).P) w.P := by
  intro x hx
  have hy := h.image hx
  have ht : CConv ∞ (atTop (α := ℕ)) (w.χ x) (fun _ => w.token.step) w.token.step :=
    cConv_fixed (by
      filter_upwards [hw.valid.src_open.mem_nhds (hw.src hx)] with y hy
      exact (hw.valid.analytic y hy).of_le le_top)
  have hs := chainConv (hc _ (h.sub hx)) ht
  exact pull_equiv (f := C) (q := w.P) (by decide) (hc _ hy) ((panel h).rank hy)
    hs (hw.bounds.bound.bound hx).1.continuousAt
    ((hw.intertwine.filter_mono (nhds_le_nhdsSet hx)).mono fun _ h => h.symm)

section

variable {l : Filter ℕ} {F : ℕ → PC 3 → PC 3} {f : PC 3 → PC 3} {x : PC 2}

lemma conv_planar (h : CConv ∞ l (pcUp x) F f) :
    CConv ∞ l x (fun i => planar (F i)) (planar f) :=
  (((h.comp_clm pcUp).clm pcSplit.toContinuousLinearMap).fst :)

lemma conv_normal (h : CConv ∞ l (pcUp x) F f) :
    CConv ∞ l x (fun i => normal (F i)) (normal f) := by
  have hs := ((h.comp_clm (z := (x, 0)) pcSplit.symm.toContinuousLinearMap).clm
    pcSplit.toContinuousLinearMap).snd
  have hd := hs.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  exact (hd.comp_clm (z := x) (ContinuousLinearMap.inl ℝ (PC 2) ℂ) :)

end

lemma nat_inf (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞)))

lemma persist_sub {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {X : Set E} {ε : ℝ} {g : ℕ → E → F} {f b : E → F}
    (h : Small k X ε (f - b)) (hx : IsCompact X)
    (hc : CConvOn ∞ atTop X g f) :
    ∀ᶠ i in atTop, Small k X ε (g i - b) := by
  refine h.eventually hx fun x hx => ?_
  have hf := (hc x hx).of_le (nat_inf k)
  have hb : ContDiffAt ℝ k b x := by
    rw [← sub_sub_cancel f b]
    exact hf.contDiffAt.sub (h.bound hx).1
  exact hf.sub (cConv_fixed (hb.eventually (by simp)))

lemma persist_bounds (hw : w.Witness q R K θ₀) (h : w.Coords q R K A)
    (hc : CConvOn ∞ atTop A (fun i => ⇑(C i)) w.χ) :
    ∀ᶠ i in atTop, (replace w (C i)).impl.Bounds q R K θ₀ := by
  have H := hw.bounds
  have hs := conv_step hw h hc
  let P i := (replace w (C i)).P
  have cp : IsCompact q.disk := isCompact_closedBall ..
  filter_upwards [
    H.bound.eventually tube_cp (hs.of_le (nat_inf _)),
    persist_sub (g := fun i => planar (P i)) H.plane cp
      (fun x hx => conv_planar (hs _ (Job.up_tube hx))),
    persist_sub (g := fun i => normal (P i)) H.normal cp
      (fun x hx => conv_normal (hs _ (Job.up_tube hx)))]
    with i hi hp hn
  exact ⟨H.angle, H.unit, H.lower, H.upper, hp, hn, hi⟩

/-- All aimed disks in the new coordinates still hit the target. -/
lemma disk_transfer (hq : q.Ok) (hw : w.Witness q R K θ₀) (h : w.Coords q R K A)
    (hc : CConvOn ∞ atTop A (fun i => ⇑(C i)) w.χ) (b : Bool) :
    ∀ᶠ i in atTop, ∀ e, Aimed q.model.δ (q.model.δ / 4) e →
      ∃ e', w.token.Test e' ∧ EqOn (w.token.target b ∘ e')
        (planar (C i) ∘ q.model.target b ∘ e) (ball 0 q.model.δ) := by
  let μ := q.model.target b
  have hy {x} (hx : x ∈ q.model.box) : pcUp (μ x) ∈ A :=
    h.sub (Job.up_tube (hq.covers b hx))
  have hμ := hq.valid.smooth b
  have hcμ : CConvOn 2 atTop q.model.box (fun i => planar (C i) ∘ μ) (planar w.χ ∘ μ) :=
    fun x hx => (chainConv (cConv_fixed (hμ.filter_mono (nhds_le_nhdsSet hx)))
      (conv_planar (hc _ (hy hx)))).of_le (by decide)
  have hd (x) (hx : x ∈ q.model.box) : Injective (fderiv ℝ (planar w.χ ∘ μ) x) := by
    obtain ⟨c, hpos, hp⟩ := h.preserves
    have hs := h.smooth.self_of_nhdsSet _ (hy hx)
    have ht := preserves_planar (hs.differentiableAt (by simp))
      (h.refl.filter_mono (nhds_le_nhdsSet (hy hx))) (hp.self_of_nhdsSet _ (hy hx))
    rw [fderiv_comp _ ((contDiffAt_planar hs).differentiableAt (by simp))
      ((hμ.self_of_nhdsSet _ hx).differentiableAt (by simp))]
    exact (ht.injective ((isSymp_std 2).smul hpos.ne')).comp (hq.valid.rank b x hx)
  have h34 : q.model.δ / 4 < q.model.δ / 3 :=
    div_lt_div_of_pos_left hq.valid.δ_pos (by norm_num) (by norm_num)
  have h3 : q.model.δ / 3 ≤ q.model.δ :=
    div_le_self hq.valid.δ_pos.le (by norm_num)
  refine (transfer hcμ hd (h34.le.trans h3) h34).mono fun i hi e he => ?_
  obtain ⟨e', he', eqn, -⟩ := hi e he
  refine ⟨e', by rw [Token.Test, hw.δ_eq]; exact he', fun x hx => ?_⟩
  have hx' := ball_subset_closedBall hx
  exact (hw.target b (aim_mem he' h3 hx')).trans (eqn hx')

end Polish

open Polish in
public theorem polish (ha : EquivApprox) {av} (hs : Supply av) : Polished av := by
  intro low
  obtain ⟨R, hR, hlo, s⟩ := hs low
  refine ⟨R, hR, hlo, fun q hq => (s q hq).mono fun K hK θ₀ hθ => ?_⟩
  obtain ⟨w, hav, hw⟩ := hK θ₀ hθ
  obtain ⟨A, h⟩ := hw.coords
  obtain ⟨C, hC, hc⟩ := approximation ha h
  have hv : ∀ᶠ i in atTop, (replace w (C i)).Valid q R K θ₀ := by
    filter_upwards [persist_bounds hw h hc,
      map_open (hc.mono h.sub) tube_cp hw.valid.src_open hw.src,
      eventually_all.mpr (disk_transfer hq hw h hc)] with i h₁ h₂ h₃
    exact ⟨hw.valid, hC i, h₁, h₂, hw.δ_eq, h₃⟩
  obtain ⟨i, hi⟩ := hv.exists
  exact ⟨_, hav, hi⟩

/-! ## Plane: direct access -/

namespace Plane

variable {w : Return} {R : Rate} {K θ₀ : ℝ} {q : Job} {e : Rn 2 → PC 2}

/-- A plane disk gives access with no steps required. -/
lemma access (hw : w.Valid q R K θ₀) (hq : q.Ok) (b : Bool)
    (he : Aimed q.model.δ (q.model.δ / 5) e)
    (hs : ∀ x ∈ closedBall 0 q.model.δ, ContDiffAt ℝ 2 e x) :
    w.token.Access .plane b (hw.chart.plane ∘ q.model.target b ∘ e) (ball 0 q.model.δ) := by
  have hv := hq.valid
  have hd : q.model.δ / 5 ≤ q.model.δ / 4 :=
    (div_lt_div_of_pos_left hv.δ_pos (by norm_num) (by norm_num)).le
  obtain ⟨e', he', h⟩ := hw.transfer b e (fun x hx => (he x hx).mono hd)
  let f := hw.chart.plane ∘ q.model.target b ∘ e
  let S := w.token.slice .plane
  have hbox {x} (hx : x ∈ closedBall 0 q.model.δ) : e x ∈ q.model.box :=
    aim_mem he (div_le_self hv.δ_pos.le (by norm_num)) hx
  have hcut : MapsTo f (ball 0 q.model.δ) S.cut := fun x hx =>
    (hw.valid.slice .plane).src_sub
      (hw.src_plane (hq.covers b (hbox (ball_subset_closedBall hx))))
  refine ⟨e', he', ?_⟩
  rw [hw.δ_eq]
  intro x hx
  have hx' := ball_subset_closedBall hx
  obtain ⟨_, -, hc⟩ := hw.chart.plane_chart
  have ht := (hv.smooth b).self_of_nhdsSet _ (hbox hx')
  have hte := (ht.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).comp x (hs x hx')
  have hf : ContDiffAt ℝ 2 f x := hc.contDiff.contDiffAt.comp x hte
  refine ⟨f, ⟨hf, ?_, Eventually.of_forall fun y => (pcRefl_up _).symm⟩, hcut hx, ?_, ?_⟩
  · change Injective (fderiv ℝ f x)
    unfold f
    rw [fderiv_comp x (hc.differentiable _) (hte.differentiableAt (by decide)),
      fderiv_comp x (ht.differentiableAt (by simp)) ((hs x hx').differentiableAt (by decide))]
    refine (hc.isInvertible (isSymp_std 2) _).injective.comp ((hv.rank b _ (hbox hx')).comp ?_)
    have hr : q.model.δ / 5 < 1 :=
      (div_lt_one (by norm_num)).mpr (hv.δ_le.trans_lt (by norm_num))
    exact injective_close (he x hx') hr (ContinuousLinearMap.inr ℝ (Rn 2) (Rn 2)).hasFDerivAt
      (fun _ => le_max_right ..)
  · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact congrArg pcUp (h hy).symm
  · have h1 := hf.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
    exact ⟨fun _ => f, cConv_fixed (h1.eventually (by simp)), _, isOpen_ball.mem_nhds hx,
      Eventually.of_forall fun _ => ⟨id, 0, fun y hy => ⟨contDiffAt_id, hy, .zero b (hcut hy)⟩⟩⟩

/-! ## Plane: gate return

Have the soft model realize the gate. Take a sequence of polished
returns with growing working radii. The finite-step gate requirement
persists automatically; access as above is even exact at a finite stage.
-/

variable {av : Token → Prop} {M : Model}

/-- Request the sequence of polished returns. -/
lemma trials (pol : Polished av) (h : M.Valid) (k : ℕ) :
    ∃ (R : Rate) (r K : ℕ → ℝ) (w : ℕ → Return),
      Tendsto r atTop atTop ∧ Tendsto (fun i => R.err (K i)) atTop (𝓝 0) ∧
      (∀ i, Job.Ok ⟨M, r i, k⟩) ∧ (∀ i, av (w i).token) ∧
      ∀ i, (w i).Valid ⟨M, r i, k⟩ R (K i) (Real.pi / 2) := by
  obtain ⟨R, hR, -, s⟩ := pol 0
  have hlim : Tendsto R.err atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hR.h_pos))
  choose r hr hok using fun i : ℕ =>
    ((eventually_ge_atTop (i : ℝ)).and (h.eventually_job k)).exists
  have ha : ∀ᶠ K in atTop, Real.pi / 2 ∈ R.angles K := by
    refine (hlim.eventually_le_const zero_lt_one).mono fun K hK => ⟨⟨le_rfl, ?_⟩, ?_⟩
    · exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_left Real.pi_pos.le (by norm_num)) (by norm_num)
    · simpa only [mem_ofPred, Real.sin_pi_div_two, abs_one] using hK
  have req (i : ℕ) : ∃ (K : ℝ) (w : Return), (i : ℝ) ≤ K ∧ av w.token ∧
      w.Valid ⟨M, r i, k⟩ R K (Real.pi / 2) := by
    obtain ⟨K, hK, hθ, hi⟩ := ((s _ (hok i)).and_eventually
      (ha.and (eventually_ge_atTop (i : ℝ)))).exists
    obtain ⟨w, hw⟩ := hK _ hθ
    exact ⟨K, w, hi, hw⟩
  choose K w hi hav hw using req
  exact ⟨R, r, K, w, tendsto_atTop_mono hr tendsto_natCast_atTop_atTop,
    hlim.comp (tendsto_atTop_mono hi tendsto_natCast_atTop_atTop), hok, hav, hw⟩

/-- For each fixed step count we have convergence of the corresponding iterate
and the trajectory stays in the required domain eventually. -/
lemma steps {r K : ℕ → ℝ} {w : ℕ → Return} {k : ℕ}
    (hw : ∀ i, (w i).Valid ⟨M, r i, k⟩ R (K i) θ₀)
    (hr : Tendsto r atTop atTop) (he : Tendsto (fun i => R.err (K i)) atTop (𝓝 0))
    (n : ℕ) (x : PC 2) :
    let B i := (hw i).chart.plane
    let S i := (w i).token.slice .plane
    CConv k atTop x (fun i => (B i).symm ∘ (S i).step^[n] ∘ B i) M.T^[n] ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 x, B z.1 z.2 ∈ (S z.1).dom n := by
  intro B S
  have hc (y : PC 2) : CConv k atTop y (fun i => (w i).Q) M.T := by
    obtain ⟨d, hd⟩ := exists_gt ‖y‖
    have ht : ContDiff ℝ ω M.T := U.Soft.analytic_T ..
    refine cConv_nat.mpr ⟨(ht.of_le le_top).contDiffAt, closedBall 0 d,
      closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hd), fun ε hε => ?_⟩
    filter_upwards [hr.eventually (eventually_ge_atTop d), he.eventually_le_const hε] with i hi hi'
    exact fun _ hz => ((hw i).approximation.bound (closedBall_subset_closedBall hi hz)).mono hi'
  have stays (j : ℕ) : ∀ᶠ z in atTop ×ˢ 𝓝 x,
      (w z.1).Q^[j] z.2 ∈ closedBall 0 (r z.1) := by
    obtain ⟨d, hd⟩ := exists_gt ‖M.T^[j] x‖
    filter_upwards [(cConv_iterate hc j x).tendsto.norm.eventually_le_const hd,
      tendsto_fst.eventually (hr.eventually (eventually_ge_atTop d))] with z hz hd
    exact mem_closedBall_zero_iff.mpr (hz.trans hd)
  have ev : ∀ᶠ z in atTop ×ˢ 𝓝 x,
      (S z.1).Goes n (B z.1 z.2) (B z.1 ((w z.1).Q^[n] z.2)) := by
    filter_upwards [stays 0, eventually_all.mpr (fun j : Fin n => stays j)] with z hz h
    exact (hw z.1).plane_goes hz (fun j hj => h ⟨j, hj⟩)
  exact ⟨(cConv_iterate hc n x).congr
    (ev.mono fun z hz => (B z.1).symm_apply_eq.mpr hz.2) .rfl, ev.mono fun _ hz => hz.1⟩

lemma panel {c : PC 2 ≃ PC 2} {a : ℝ} (ha : 0 < a) (hc : IsChart (std 2) (std 2) c a)
    (r : ℝ) : Panel (closedBall 0 r) c :=
  ⟨isCompact_closedBall .., convex_closedBall ..,
    Eventually.of_forall fun _ => hc.contDiff.contDiffAt, c.injective.injOn,
    a, ha, Eventually.of_forall hc.preserves⟩

end Plane

open Plane in
public theorem plane (ms : ModelSupply) {av} (pol : Polished av) : First av .plane := by
  intro G k ε δ radius hε hδ room
  obtain ⟨M, hM, rfl, C, ⟨⟨a, ha, hC⟩, n, hn, hg⟩, ht⟩ := ms G k ε δ hε hδ
  obtain ⟨R, r, K, w, hr, he, hok, hav, hw⟩ := trials pol hM k
  let B i := (hw i).chart.plane
  let S i := (w i).token.slice .plane
  let D i := C.trans (B i)
  have dom : ∀ᶠ i in atTop, MapsTo (D i) (closedBall 0 radius) ((S i).dom n) := by
    have cp := (isCompact_closedBall 0 radius).image hC.analytic.continuous
    have ev : ∀ᶠ z in atTop ×ˢ 𝓝ˢ (C '' closedBall 0 radius), B z.1 z.2 ∈ (S z.1).dom n :=
      cp.mem_prod_nhdsSet_of_forall fun x _ => (steps hw hr he n x).2
    exact ev.curry.mono fun i hi x hx => hi.self_of_nhdsSet _ (mem_image_of_mem _ hx)
  have gate : ∀ᶠ i in atTop,
      G.Matches k ε ((D i).symm ∘ (S i).step^[n] ∘ D i) := by
    refine hg.eventually fun _ x _ => ?_
    have f := chainConv (fixed_cConv hC.contDiff x) (steps hw hr he n (C x)).1
    exact (chainConv f (fixed_cConv (hC.symm (isSymp_std 2)).contDiff _) :)
  obtain ⟨i, hdom, hgate⟩ := (dom.and gate).exists
  obtain ⟨_, hb, hB⟩ := (hw i).chart.plane_chart
  refine ⟨_, hav i, (hw i).valid, D i, n, panel (mul_pos ha hb) (hC.trans hB) _,
    fun x hx => (hdom hx).1, hn, fun j x hx => hdom (room.g j hx), hgate, ?_⟩
  intro b e h hs
  change (w i).token.Access .plane b (B i ∘ (C ∘ G.box b) ∘ e) _
  rw [← ht]
  exact access (hw i) (hok i) b h hs

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame
