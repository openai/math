module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoScalarPrism

/-!
# Zoom Weyl fields at the wall

Apply the short echo to matched half-fields. They have the projective
symmetry even without any a priori time periodicity. Use spatial
multiplier and half-space IBP over K to show injectivity of wall trace.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Set Matrix WCart Echo.Carillon

variable [Zoom]

local notation "FW" => KESU → M3 KC
variable {p m : FW}

lemma kTrace_flip (f) : kTrace (kFlip f) = kTrace f := by
  funext x
  simp only [kTrace,kFlip_eq,kO_equator]
  have e := kMirror_wall (kZ_embed x)
  unfold kEmbed at e
  rw [e]
  exact congrArg _ (atf_pull x.2.prop _)

lemma kTrace_bar (f) : kTrace (kBar f) = kBar (kTrace f) :=
  funext fun _ => (map_scaled_atf (starRingEnd KC) (fun x => by simp) _).symm

def kScaled (n : Fin 3 → K) : M3 KC →ₗ[KC] M3 KC where
  toFun A := (2/3 : KC) • atf n A
  map_add' _ _ := by rw [atf_add,smul_add]
  map_smul' c _ := by rw [atf_smul,smul_comm _ c]; rfl

def kTraceL : (FW) →ₗ[KC] (KCyl → M3 KC) where
  toFun := kTrace
  map_add' _ _ := funext fun x => map_add (kScaled x.2.val) _ _
  map_smul' _ _ := funext fun x => map_smul (kScaled x.2.val) _ _

lemma kScaled_neg (n) : kScaled (-n) = kScaled n := by
  apply LinearMap.ext
  intro A
  change (2/3 : KC) • atf (-n) A = (2/3 : KC) • atf n A
  have h : ATF.tang (algebraMap K KC ∘ (-n)) = ATF.tang (algebraMap K KC ∘ n) := by
    ext i j : 1
    simp [ATF.tang]
  simp only [atf,h]

lemma kOpp_mirror (x) :
    KESU.opposite (KESU.mirror x) = KESU.mirror (KESU.opposite x) := by
  let q := x.2
  refine Prod.ext rfl (Subtype.ext ?_)
  change - -kconjQ q.val = -kconjQ (-q.val)
  funext i
  fin_cases i <;> simp [kconjQ,packQ,imQ,reQ]

lemma kO_opp (q) : kFlipO (-q) = kFlipO q := by
  have h := Reads.rep q
  refine (reads_flipO h.ksph_neg).eq (reads_flipO h) (.of_forall ?_)
  intro
  rw [flipO_eq,flipO_eq]
  simp [Spin.rot3]
  exact congrArg (fun M => M.map Complex.ofReal) (S3.rotate_neg _)

lemma kEquator_neg (n) : KS3.equator (-n) = -KS3.equator n := by
  apply Subtype.ext
  change packQ (-n.val) 0 = -packQ n.val 0
  funext i
  fin_cases i <;> simp [packQ]

def kOther (m : FW) : FW := kFlip m ∘ KESU.opposite

lemma kOther_eq (m x) :
    kOther m x = pullCL (kFlipO x.2) (m (KESU.mirror (KESU.opposite x))) := by
  change pullC (kFlipO (-x.2)) _ = _
  rw [kO_opp]
  rfl

lemma kOther_invol (m x) : kOther (kOther m) x = m x := by
  have e : kFlipO (KESU.mirror (KESU.opposite x)).2 = kFlipO (KESU.mirror x).2 := by
    rw [← kOpp_mirror]; exact kO_opp _
  rw [kOther_eq,kOther_eq,e,kOpp_mirror,kMirror_invol,kOpp_invol]
  exact pullC_cancel (kO_cancel x) _

lemma kOther_mem {x} (hx : x ∈ KESU.half) : KESU.mirror (KESU.opposite x) ∈ KESU.half := by
  change 0 ≤ KESU.z _
  rw [kZ_mirror,kZ_opp,neg_neg]
  exact hx

lemma kOther_shift {p m : FW} {t : K}
    (h : ∀ y ∈ KESU.half, p (KESU.shift t y) = -kOther m y) :
    ∀ x ∈ KESU.half, kOther p (KESU.shift t x) = -m x := by
  intro x hx
  rw [← kOther_invol m x,kOther_eq p,kOther_eq (kOther m)]
  change pullCL (kFlipO x.2) (p (KESU.shift t (KESU.mirror (KESU.opposite x)))) = _
  rw [h _ (kOther_mem hx), map_neg]

lemma kPeriodic_all [IntegrationTheory] {T j : K} {s}
    (hp : SmoothZ p s) {x} (hx : ∀ t, KESU.shift t x ∈ s)
    (hT : ∀ y ∈ s, p (KESU.shift T y) = p y)
    (hj : IntK j) :
    p (KESU.shift (T*j) x) = p x := by
  let f (j : K) := p (KESU.shift (T*j) x)
  have hf : LiftsOn f univ :=
    hp.liftsOn.comp (((LiftsOn.const x.1).add ((LiftsOn.const T).mul .id)).pair (.const x.2))
      (fun _ _ => hx _)
  have e (k : K) : f (k+1) = f k := by
    have h : KESU.shift (T*(k+1)) x = KESU.shift T (KESU.shift (T*k) x) := by
      simp [KESU.shift,mul_add,add_assoc]
    dsimp only [f]
    rw [h,hT _ (hx _)]
  have l {a b} (ha : IntK a) (hb : IntK b) (hab : a ≤ b) : f b = f a := by
    rw [← sub_eq_zero, ← gridBoxZ_telescope ha hb hab (hf.mono (subset_univ _))]
    simp only [e,sub_self,integralZ_zero]
  have he : f j = f 0 := (le_total 0 j).elim (l .zero hj) (fun h => (l hj .zero h).symm)
  simpa [f,KESU.shift] using he

lemma kOther_shift' {t : K}
    (h : ∀ y ∈ KESU.half, kOther m (KESU.shift t y) = -p y) :
    ∀ x ∈ KESU.half, m (KESU.shift t x) = -kOther p x := by
  intro x hx
  rw [← kOther_invol m]
  exact kOther_shift (fun y hy => by rw [kOther_invol,h _ hy]) x hx

lemma kShift_twice (x) :
    KESU.shift (2*K.pi) x = KESU.shift K.pi (KESU.shift K.pi x) := by
  simp [KESU.shift,two_mul,add_assoc]

lemma kHalf_cover {x} : x ∈ KESU.half ∨ KESU.opposite x ∈ KESU.half := by
  change 0 ≤ KESU.z x ∨ 0 ≤ KESU.z _
  rw [kZ_opp,neg_nonneg]
  exact le_total ..

section
variable [KmanTheory] [KBridgeTheory] [DiracTheory]

lemma kD_flip_zero {χ x} (hp : SmoothZ p {KESU.mirror x})
    (hs : Stf (p (KESU.mirror x))) (hd : kD (-χ) p (KESU.mirror x) = 0) :
    kD χ (kFlip p) x = 0 := by
  rw [kD_flip hp hs,kFlipB,hd]
  exact map_zero (pullBL _)

lemma KFree.half (h : KFree p) : KHalfFree p (kFlip p) where
  smooth_plus := h.smooth.mono (subset_univ _)
  smooth_minus := (smooth_kFlip h.smooth).mono (fun _ _ => trivial)
  stf_plus x _ := h.stf x
  stf_minus x _ := pullC_stf (kO_orth _) (h.stf _)
  plus x _ := congrFun h.dirac x
  minus x _ := kD_flip_zero (h.smooth.mono (subset_univ _)) (h.stf _)
    (by rw [neg_neg,h.dirac]; rfl)
  matching _ _ := by rw [kFlip_flip]

variable [RenderIntegrationTheory] [KS3.SineTheory] [GenericTheory] [Gate] [HalfTheory] [ArcTheory]

open scoped Matrix.Norms.Elementwise
namespace KHalfFree

lemma echo (h : KHalfFree p m) (x) (hx : x ∈ KESU.half) :
    kOther m (KESU.shift K.pi x) = -p x ∧ p (KESU.shift K.pi x) = -kOther m x := by
  have hs := smooth_kFlip h.smooth_minus
  have he (i) := short_echo (b := kDuo p (kOther m)) ?_ ?_ ?_ ?_ i x hx
  · exact ⟨he false,he true⟩
  · exact fun
      | false => h.smooth_plus
      | true => hs.pre (tightZ_kesu_opposite.mono (subset_univ _)) (fun _ => kOther_mem)
  · exact fun
      | false => h.stf_plus
      | true => fun y hy => pullC_stf (kO_orth _) (h.stf_minus _ (kOther_mem hy))
  · intro i
    cases i
    · exact h.plus
    intro y hy
    have hz := kOther_mem hy
    have hs' : SmoothZ (kFlip m) {KESU.opposite y} := hs.mono (singleton_subset_iff.mpr hz)
    change kD KC.I (kFlip m ∘ KESU.opposite) y = 0
    rw [kD,kJet_opp hs', Function.comp_apply]
    exact kD_flip_zero (h.smooth_minus.mono (singleton_subset_iff.mpr hz))
      (h.stf_minus _ hz) (h.minus _ hz)
  · intro y hy
    change p y = kFlip m (KESU.opposite (KESU.opposite y))
    rw [kOpp_invol,h.matching _ hy]

lemma echo' (h : KHalfFree p m) (x) (hx : x ∈ KESU.half) :
    kOther p (KESU.shift K.pi x) = -m x ∧ m (KESU.shift K.pi x) = -kOther p x :=
  ⟨kOther_shift (fun y hy => (h.echo y hy).2) x hx,
   kOther_shift' (fun y hy => (h.echo y hy).1) x hx⟩

lemma period (h : KHalfFree p m) (x) (hx : x ∈ KESU.half) :
    p (KESU.shift (2*K.pi) x) = p x ∧ m (KESU.shift (2*K.pi) x) = m x := by
  have hs : KESU.shift K.pi x ∈ KESU.half := hx
  rw [kShift_twice,(h.echo _ hs).2,(h.echo' _ hs).2,(h.echo _ hx).1,(h.echo' _ hx).1,
    neg_neg,neg_neg]
  exact ⟨rfl,rfl⟩

lemma periodic [IntegrationTheory] (h : KHalfFree p m) j (hj : IntK j) (x)
    (hx : x ∈ KESU.half) :
    p (KESU.shift (2*K.pi*j) x) = p x ∧ m (KESU.shift (2*K.pi*j) x) = m x :=
  ⟨kPeriodic_all h.smooth_plus (fun _ => hx) (fun y hy => (h.period y hy).1) hj,
    kPeriodic_all h.smooth_minus (fun _ => hx) (fun y hy => (h.period y hy).2) hj⟩

lemma trace_projective (h : KHalfFree p m) x :
    kTrace p (x.1 + K.pi,-x.2) = -kTrace p x := by
  have hx := kZ_embed x
  have hy : KESU.opposite (kEmbed x) ∈ KESU.half := by
    change 0 ≤ KESU.z _
    rw [kZ_opp,hx,neg_zero]
  change kScaled (-x.2.val) (p (x.1 + K.pi,KS3.equator (-x.2))) =
    -kScaled x.2.val (p (kEmbed x))
  have e : (x.1 + K.pi,-KS3.equator x.2) =
      KESU.shift K.pi (KESU.opposite (kEmbed x)) := rfl
  rw [kScaled_neg,kEquator_neg,e,(h.echo _ hy).2,map_neg,kOther,Function.comp_apply,
    kOpp_invol,h.matching _ hx]

end KHalfFree

namespace KFree

lemma projective (h : KFree p) x : p (KESU.shift K.pi (KESU.opposite x)) = -p x := by
  have e y : kOther (kFlip p) y = p (KESU.opposite y) := by
    rw [kOther,kFlip_flip]; rfl
  rcases kHalf_cover (x := x) with hx | hx
  · have he := (h.half.echo x hx).1
    rw [e] at he
    exact he
  · rw [(h.half.echo _ hx).2,e,kOpp_invol]

lemma periodic [IntegrationTheory] (h : KFree p) j (hj : IntK j) x :
    p (KESU.shift (2*K.pi*j) x) = p x := by
  refine kPeriodic_all h.smooth (fun _ => trivial) (fun y _ => ?_) hj
  have e : KESU.shift K.pi y =
      KESU.opposite (KESU.shift K.pi (KESU.opposite y)) :=
    congrArg (KESU.shift K.pi) (kOpp_invol y).symm
  rw [kShift_twice,e,h.projective,h.projective,neg_neg]

end KFree
end

/-! ## Multiplier identity on the half-cylinder -/

namespace Stress

section

variable [IntegrationTheory]

private lemma k_deriv_zero {f f' : K → K} {T : K} (hT : 0 < T) (hf : LiftsOn f univ)
    (hp : ∀ j, IntK j → ∀ t, f (t + T*j) = f t)
    (hd : ∀ t, HasDifZ f t 1 (f' t)) (hn : ∀ t, 0 ≤ f' t) (t) : f' t = 0 := by
  have hm : Monotone f := by
    intro a b h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    obtain ⟨x,_,e⟩ := mean_valueZ h (hf.mono (subset_univ _)) (fun x _ => hd x)
    rw [← sub_nonneg,e]
    exact mul_nonneg (hn x) (sub_nonneg.mpr h.le)
  have h a b : f a ≤ f b := by
    rw [← hp _ (.floor ((b-a)/T)) a]
    exact hm (by linarith only [(le_div_iff₀ hT).mp (K.floor_le ((b-a)/T))])
  have e : f = fun _ => f t := funext fun _ => le_antisymm (h ..) (h ..)
  rw [← (hd t).difZ,e]
  exact (HasDifZ.const _).difZ

variable [KmanTheory] [KBridgeTheory] [GenericTheory] [ArcTheory]

lemma k_div_zero {J : Fin 4 → KESU → K}
    (hj : ∀ a, SmoothZ (J a) KESU.half)
    (hd : ∀ x ∈ KESU.half, 0 ≤ ∑ a, kEderiv a (J a) x)
    (hw : ∀ t (u : KS2), ∑ i, u.val i • J i.succ (t, KS3.equator u) ≤ 0)
    (hp : ∀ j, IntK j → ∀ x ∈ KESU.half, J 0 (KESU.shift (2*K.pi*j) x) = J 0 x)
    (x) (hx : x ∈ KESU.half) : ∑ a, kEderiv a (J a) x = 0 := by
  let d (a) := kEderiv a (J a)
  let g t q := ∑ a, d a (t,q)
  let F t := ∫ᶻ q, J 0 (t,q) ∂kHalf3
  let F' t := ∫ᶻ q, d 0 (t,q) ∂kHalf3
  have hd' (a) : LiftsOn (d a) KESU.half := ((hj a).op (kEderiv a)).liftsOn
  have hg (t) : LiftsOn (g t) KS3.half :=
    .sum fun a _ => (hd' a).comp (.pair (.const t) .id) (fun _ h => h)
  have h0 t : 0 ≤ integralZ kHalf3 (g t) :=
    integralZ_nonneg (hg t).integrableZ (fun q h => hd (t,q) h)
  have hl t : integralZ kHalf3 (g t) ≤ F' t := by
    let w (i : Fin 3) (u : KS2) := u.val i • J i.succ (t, KS3.equator u)
    have he (i : Fin 3) : (∫ᶻ q, d i.succ (t,q) ∂kHalf3) = integralZ kArea2 (w i) := by
      simp only [d,kEderiv_succ]
      exact kHalf3_kQderiv _ ((hj _).pre (.pair (.const t) .id) (fun _ h => h))
    have hs : LiftsOn (fun u => ∑ i, w i u) univ :=
      .sum fun i _ => ((tightZ_ksph_val 2).smoothZ.liftsOn.apply i).smul
        ((hj _).liftsOn.comp (.pair (.const t) tightZ_equator.smoothZ.liftsOn)
          (fun u _ => half_mem (kZ_embed (t,u))))
    unfold g
    rw [integralZ_sum, Fin.sum_univ_succ]
    apply add_le_of_nonpos_right
    simp_rw [he]
    rw [← integralZ_sum, ← neg_nonneg, ← integralZ_neg]
    exact integralZ_nonneg hs.neg.integrableZ fun u _ => neg_nonneg.mpr (hw t u)
  have e : F' x.1 = 0 := by
    have hf := (hj 0).liftsOn.mono (V := univ ×ˢ kHalf3.set) (fun _ h => h.2)
    apply k_deriv_zero (f := F) (mul_pos (by norm_num : (0:K)<2) K.pi_pos)
      (.integralZ_finite hf) (fun j h t => integralZ_congr fun q hq => hp j h (t,q) hq)
      _ (fun t => (h0 t).trans (hl t))
    intro t
    refine hasDifZ_integralZ (μ := kHalf3)
      (f := fun t q => J 0 (t,q)) (g := fun t q => d 0 (t,q))
      .univ hf ((hd' 0).mono (fun _ h => h.2))
      (fun y _ q hq => ?_)
    have hs : SmoothZ (fun t => J 0 (t,q)) univ :=
      (hj 0).pre (.pair .id (.const q)) (fun _ _ => hq)
    obtain ⟨r,hs⟩ := hs
    unfold d
    rw [kEderiv_zero]
    exact HolAt.hasDifZ ⟨_,hs.hol y trivial⟩ 1
  by_contra hn
  exact ((hl x.1).trans_eq e).not_gt (kHalf3_pos (hg _) (fun q => hd (x.1,q)) hx
    ((hd x hx).lt_of_ne (Ne.symm hn)))

end

local notation "N" => Echo.ChimeK.normal

section

open scoped ContDiff

variable [KBridgeTheory]

lemma jet_stationary {R M : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [AddCommGroup M] [Module K M] [Prices M] [Arcs M] [Cart M]
    [Reps M R] [RepsCart M R] {g : ESU → R} {f : KESU → M}
    (hg : Cm ESU ∞ g) (hs : ∀ t x, g (ESU.shift t x) = g x) (hm : ModelsOn f g univ)
    {x} {y : Hy ESU} (hy : Reads x y) (a) :
    Reads (kJet f x a) (jet g y a) := by
  have ht : TameE g univ := by
    intro x _ y _ k
    have hc := hg.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    obtain ⟨C,_,hC⟩ := ESU.isCylFrame.frNorm_bound_stationary isCompact_univ
      (fun x _ => hc (0,x)) hs
    exact ⟨.of_forall (hc y), (Moderate.const C).of_bound
      (.of_le (.of_forall frNorm_nonneg) (.of_forall (hC y trivial)))⟩
  exact ht.reads hm (subset_univ (kBall 0 _)) hy [a]

lemma kJet_N (x) : Multiplier (KESU.z x : KC) (kJet N x) := by
  have hx := Reads.rep x
  have hm : ModelsOn N normal univ :=
    fun _ _ _ h i => (h.snd.xyz.apply i).ofK
  have hj := jet_stationary (fun y => (jet_normal y).1) (fun _ _ => rfl) hm hx
  exact
    { time := (hj 0).eq .zero (.of_forall (jet_normal _).2.time)
      diag := fun i => ((hj _).apply i).eq hx.kesu_z.ofK (.of_forall ((jet_normal _).2.diag i))
      off := fun i j h => (((hj _).apply j).add ((hj _).apply i)).eq .zero
        (.of_forall ((jet_normal _).2.off i j h)) }

lemma kJet_z (x) (i : Fin 3) :
    kJet KESU.z x i.succ = -KS3.xyz x.2 i := by
  have hx := Reads.rep x
  have hm : ModelsOn KESU.z ESU.z univ := fun _ _ _ h => h.kesu_z
  have hj := jet_stationary ESU.cm_z (fun _ _ => rfl) hm hx
  refine (hj _).eq (hx.snd.xyz.apply i).neg (.of_forall ?_)
  intro
  rw [jet, Ederiv_space ESU.cm_z.cmAt]
  exact Qderiv_z i _

end
variable [KmanTheory]

lemma smooth_N : SmoothZ N KESU.half := by
  have h := (tightZ_ksph_val 3).smoothZ.pre_snd (mapsTo_univ Prod.snd KESU.half)
  exact .pi fun i => (h.apply i.castSucc).ofK

variable [ArcTheory]

lemma jet_has {M R : Type} [AddCommGroup M] [Module K M] [Prices M] [Arcs M] [Cart M] [Reps M R]
    {f : KESU → M} {s} (hf : SmoothZ f s) {x} (hx : x ∈ s) (a) :
    HasDifZ (fun y : K × (Fin 4 → K) => f (y.1, KSph.toSph y.2))
      (x.1, x.2.val) (kEframe a x) (kJet f x a) :=
  let ⟨_,h⟩ := hf
  (h.hol _ hx).has_kEderiv a

lemma remove_z [KBridgeTheory] (hp : SmoothZ p KESU.half)
    (h : ∀ x ∈ KESU.half, KESU.z x • p x = 0) :
    ∀ x ∈ KESU.half, p x = 0 := by
  intro x hx
  by_contra hn
  have hz := (smul_eq_zero.mp (h x hx)).resolve_right hn
  have hs : SmoothZ KESU.z KESU.half := tightZ_kesu_z.smoothZ.mono (subset_univ _)
  have he : KS3.xyz x.2 = 0 := by
    funext i
    have hd := ((jet_has hs hx i.succ).smul (jet_has hp hx i.succ)).difZ
    rw [kJet_z,KSph.toSph_val_self,Prod.mk.eta,hz,zero_smul,add_zero] at hd
    have hu : (- KS3.xyz x.2 i) • p x = 0 :=
      hd.symm.trans ((kD_congr (hs.smul hp) (.const 0) (fun _ => h _) i.succ hx).trans
        ((HasDifZ.const _).difZ))
    exact neg_eq_zero.mp ((smul_eq_zero.mp hu).resolve_right hn)
  obtain ⟨u,rfl⟩ := kEmbed_surj hz
  have hv : u.2.val = 0 := (imQ_packQ u.2.val 0).symm.trans he
  have h1 := u.2.prop
  rw [hv,zero_dotProduct] at h1
  exact zero_ne_one h1

def adjK : M3 KC →ₗ[K] M3 KC where
  toFun A := Aᴴ
  map_add' _ _ := conjTranspose_add ..
  map_smul' _ _ := by simp

def component (a : Fin 4) (i : Fin 3) : M3 KC →ₗ[K] KC :=
  ((Matrix.entryLinearMap KC KC a i).comp (tensor KC.I)).restrictScalars K

def currentK (p : FW) (a : Fin 4) (x : KESU) : K :=
  ((tensor KC.I (p x * (p x)ᴴ) *ᵥ N x) a).re

omit [ArcTheory] in
lemma smooth_currentK (hp : SmoothZ p KESU.half) (a : Fin 4) :
    SmoothZ (currentK p a) KESU.half := by
  have hc := hp.mul (hp.linear adjK)
  unfold currentK mulVec dotProduct
  apply SmoothZ.re
  exact .sum (fun i _ => (hc.linear (component a i)).mul (smooth_N.apply i))

lemma jet_currentK (hp : SmoothZ p KESU.half) {x} (hx : x ∈ KESU.half) (a : Fin 4) :
    kEderiv a (currentK p a) x =
      ((tensor KC.I (kJet p x a * (p x)ᴴ + p x * (kJet p x a)ᴴ) *ᵥ N x +
        tensor KC.I (p x * (p x)ᴴ) *ᵥ kJet N x a) a).re := by
  have hd := jet_has hp hx a
  have hn := jet_has smooth_N hx a
  have hc := hd.mul (hd.linear adjK)
  rw [KSph.toSph_val_self, Prod.mk.eta] at hc
  simp only [Pi.add_apply,mulVec,dotProduct,← Finset.sum_add_distrib]
  unfold kEderiv currentK mulVec dotProduct
  apply HasDifZ.difZ
  refine HasDifZ.linear ?_ KC.reₗ
  apply HasDifZ.sum
  intro i _
  have hu := (hc.linear (component a i)).mul (hn.linear (LinearMap.proj i))
  rw [KSph.toSph_val_self, Prod.mk.eta] at hu
  exact hu

lemma columnsK (h : KHalfFree p m) {x} (hx : x ∈ KESU.half) :
    Columns KC.I (p x) (kJet p x) := by
  refine of_dirac KC.I_mul_I (fun a => ?_) (h.plus _ hx)
  rw [← flaw_eq]
  exact kD_linear_vanish h.smooth_plus _ (fun y hy => (flaw_eq _).mpr (h.stf_plus y hy))
    a x hx

lemma div_currentK [KBridgeTheory] (h : KHalfFree p m) {x} (hx : x ∈ KESU.half) :
    ∑ a, kEderiv a (currentK p a) x = KESU.z x * ∑ i, ∑ j, (p x i j).normSq := by
  have hc := columnsK h hx
  have hb := hc.bar
  rw [KC.star_def,KC.conj_I] at hb
  simp_rw [jet_currentK h.smooth_plus hx]
  rw [← KC.re_sum]
  refine (congrArg KC.re (multiplier_identity hc hb (kJet_N x) (N x))).trans ?_
  change ((KESU.z x : KC) * (p x * (p x)ᴴ).trace).re = _
  simp [Matrix.trace,mul_apply,KC.mul_conj]

omit [KmanTheory] [ArcTheory] in
lemma flux_currentK (h : KHalfFree p m) (ht : kTrace p = 0) (t : K) (u : KS2) :
    ∑ i, u.val i • currentK p i.succ (t,KS3.equator u) ≤ 0 := by
  let x := kEmbed (t,u)
  have h' : (2/3 : KC) • atf u.val (p x) = 0 := congrFun ht (t,u)
  have hn : N x = algebraMap K KC ∘ u.val := normal_embed (t,u)
  have e (i) (z : KC) : u.val i • z.re = (N x i * z).re := by simp [hn]
  have hf := flux_zero u.property hn (fun i => by simp [hn]) KC.I
    (h.stf_plus x (half_mem (kZ_embed (t,u))))
    ((smul_eq_zero.mp h').resolve_left (by norm_num))
  change ∑ i, u.val i • currentK p i.succ x ≤ 0
  simp only [currentK,e,← KC.re_sum,hf,KC.star_def,KC.mul_conj]
  have hw (y : K) : ((y : KC) / 2) = ↑(y / 2) := by simp
  rw [hw,KC.neg_re,KC.ofK_re,neg_nonpos]
  exact div_nonneg (KC.normSq_nonneg _) (by norm_num)

end Stress

section

open Stress

variable [KmanTheory] [ArcTheory]

lemma kD_sub {s} (hp : SmoothZ p s) (hm : SmoothZ m s) {x} (hx : x ∈ s) (χ) :
    kD χ (p - m) x = kD χ p x - kD χ m x := by
  have e : kJet (p-m) x = kJet p x - kJet m x :=
    funext fun a => ((jet_has hp hx a).sub (jet_has hm hx a)).difZ
  rw [kD,e]
  exact map_sub (diracL χ) (p x,kJet p x) (m x,kJet m x)

namespace KHalfFree

variable {p' m' : FW}

lemma sub (h : KHalfFree p m) (h' : KHalfFree p' m') : KHalfFree (p-p') (m-m') where
  smooth_plus := h.smooth_plus.sub h'.smooth_plus
  smooth_minus := h.smooth_minus.sub h'.smooth_minus
  stf_plus x hx := (h.stf_plus x hx).sub (h'.stf_plus x hx)
  stf_minus x hx := (h.stf_minus x hx).sub (h'.stf_minus x hx)
  plus x hx := by
    rw [kD_sub h.smooth_plus h'.smooth_plus hx,h.plus _ hx,h'.plus _ hx,sub_self]
  minus x hx := by
    rw [kD_sub h.smooth_minus h'.smooth_minus hx,h.minus _ hx,h'.minus _ hx,sub_self]
  matching x hx := by
    rw [Pi.sub_apply,h.matching _ hx,h'.matching _ hx]
    exact (map_sub (pullCL (kFlipO x.2)) _ _).symm

end KHalfFree

end

section

open Stress
variable [KmanTheory] [IntegrationTheory] [DiracTheory] [KBridgeTheory]
variable [RenderIntegrationTheory] [KS3.SineTheory] [GenericTheory] [Gate] [HalfTheory] [ArcTheory]

lemma KHalfFree.zero_of_trace (h : KHalfFree p m) (ht : kTrace p = 0) :
    EqOn p 0 KESU.half ∧ EqOn m 0 KESU.half := by
  have hn x i : 0 ≤ ∑ j, (p x i j).normSq :=
    Finset.sum_nonneg fun _ _ => KC.normSq_nonneg _
  have hz : ∀ x ∈ KESU.half, p x = 0 := by
    apply remove_z h.smooth_plus
    intro x hx
    have hd := k_div_zero (smooth_currentK h.smooth_plus)
      (fun x hx => by
        rw [div_currentK h hx]
        exact mul_nonneg hx (Finset.sum_nonneg fun i _ => hn x i))
      (flux_currentK h ht)
      (fun j hj x hx => by
        rw [currentK,(h.periodic j hj x hx).1]; rfl)
      x hx
    rw [div_currentK h hx,mul_eq_zero] at hd
    rw [smul_eq_zero]
    apply hd.imp_right
    intro hs
    refine Matrix.ext fun i j => (KC.normSq_eq_zero _).mp ?_
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn x i)).mp hs i (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => KC.normSq_nonneg _)).mp hi j
      (Finset.mem_univ _)
  refine ⟨fun _ => hz _, fun x hx => ?_⟩
  have he := (h.echo' x hx).1
  rw [kOther_eq, hz _ (kOther_mem (x := KESU.shift K.pi x) hx),map_zero] at he
  exact neg_eq_zero.mp he.symm

lemma KHalfFree.trace_inj {p' m'} (h : KHalfFree p m) (h' : KHalfFree p' m')
    (ht : kTrace p = kTrace p') :
    EqOn p p' KESU.half ∧ EqOn m m' KESU.half :=
  let ⟨hz,he⟩ := (h.sub h').zero_of_trace ((map_sub kTraceL _ _).trans (sub_eq_zero.mpr ht))
  ⟨fun _ hx => sub_eq_zero.mp (hz hx), fun _ hx => sub_eq_zero.mp (he hx)⟩

lemma KFree.trace_inj (hp : KFree p) (hm : KFree m) (ht : kTrace p = kTrace m) : p = m := by
  have he := (hp.half.trace_inj hm.half ht).1
  funext x
  rcases kHalf_cover (x := x) with hx|hx
  · exact he hx
  · have hs : KESU.shift K.pi (KESU.opposite x) ∈ KESU.half := hx
    rw [← neg_inj,← hp.projective,← hm.projective]
    exact he hs

end

/-! ## Weyl tensor conventions -/

def kChiralL (χ : KC) : R4 KC →ₗ[KC] M3 KC where
  toFun := chiral χ
  map_add' := chiral_add χ
  map_smul' := chiral_smul χ

def kBothL (χ : KC) : M3 KC × M3 KC →ₗ[KC] R4 KC where
  toFun v := WCart.both χ v.1 v.2
  map_add' _ _ := both_add ..
  map_smul' _ _ := both_smul ..

variable {w v : KESU → R4 KC}

section
variable [DiracTheory]

lemma KWeakFree.half (h : KWeakFree w) :
    KHalfFree (chiral KC.I ∘ w) (chiral (-KC.I) ∘ w) where
  smooth_plus := kSmooth_linear h.smooth (kChiralL _)
  smooth_minus := kSmooth_linear h.smooth (kChiralL _)
  stf_plus _ hx := chiral_stf (h.isW _ hx) _
  stf_minus _ hx := chiral_stf (h.isW _ hx) _
  plus := h.plus
  minus := h.minus
  matching := h.matching

lemma KFree.pack [KmanTheory] [KBridgeTheory] (h : KFree p) : KWeakFree (kPack p) := by
  have hg := h.half
  have hp : chiral KC.I ∘ kPack p = p := funext fun _ => chiral_both KC.I_sq ..
  have hm : chiral (-KC.I) ∘ kPack p = kFlip p := funext fun _ => neg_chiral_both KC.I_sq ..
  refine ⟨kSmooth_linear (hg.smooth_plus.pair hg.smooth_minus) (kBothL _),
    fun _ hx => isW_both (hg.stf_plus _ hx) (hg.stf_minus _ hx) _, ?_,?_,?_⟩
  · rw [hp]; exact hg.plus
  · rw [hm]; exact hg.minus
  · intro x hx
    rw [hm,kPack,chiral_both KC.I_sq,hg.matching x hx]

end

namespace KWeakFree

lemma ext_k [DiracTheory] (hw : KWeakFree w) (hv : KWeakFree v)
    {x y} (hx : x ∈ KESU.half) (hy : y ∈ KESU.half)
    (hp : chiral KC.I (w x) = chiral KC.I (v y))
    (hm : chiral (-KC.I) (w x) = chiral (-KC.I) (v y)) : w x = v y := by
  have h := both_chiral KC.I_sq (hw.isW _ hx)
  rw [hp,hm,both_chiral KC.I_sq (hv.isW _ hy)] at h
  exact h.symm

variable [KmanTheory] [IntegrationTheory] [DiracTheory] [KBridgeTheory]
variable [RenderIntegrationTheory] [KS3.SineTheory] [GenericTheory] [Gate] [HalfTheory] [ArcTheory]

lemma periodic (h : KWeakFree w) j (hj : IntK j) (x) (hx : x ∈ KESU.half) :
    w (KESU.shift (2*K.pi*j) x) = w x :=
  let ⟨hp,hm⟩ := h.half.periodic j hj x hx
  h.ext_k h hx hx hp hm

lemma trace_inj (hw : KWeakFree w) (hv : KWeakFree v)
    (ht : kTrace (chiral KC.I ∘ w) = kTrace (chiral KC.I ∘ v)) : EqOn w v KESU.half :=
  let ⟨hp,hm⟩ := hw.half.trace_inj hv.half ht
  fun _ hx => hw.ext_k hv hx hx (hp hx) (hm hx)

end KWeakFree

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT
