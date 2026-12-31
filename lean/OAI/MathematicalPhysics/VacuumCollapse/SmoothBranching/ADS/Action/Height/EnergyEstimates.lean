module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastActionEnergyDecode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonRMicroCapsLocalPW
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP

/-!
# Height estimates

The spatial estimate starts with a current paying all first derivatives.
To advance, apply the estimate of one lower order first on the time
derivative and then on tangential derivatives (corrected to preserve
the wall condition). Recover the remaining order algebraically.

We keep estimates uniform by working with arbitrary families; at the
end use the family indexed by all admissible inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Height

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open CEFE Set Filter MeasureTheory SlabLaw
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Fields with parameters -/

structure Strip (ι : Type) where
  r : ι → ℝ
  s : ι → ℝ

structure Fam (ι : Type) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  val : ι → ESU → X
  smooth : ∀ t, Cm ESU ∞ (val t)

variable {ι : Type} {I J K : Strip ι} {k j : ℕ} {R S : ι → ℝ}

def Strip.atm (I : Strip ι) (t : ι) := Icc (I.r t) (I.s t)

abbrev price (I : Strip ι) (k : ℕ) (f : Fam ι E) (t : ι) :=
  cost k (I.atm t) (f.val t)

namespace Fam

instance : CoeFun (Fam ι E) (fun _ => ι → ESU → E) := ⟨val⟩

lemma ext {f g : Fam ι E} (h : ∀ t p, f t p = g t p) : f = g := by
  cases f; cases g; congr
  exact funext fun t => funext (h t)

lemma good (f : Fam ι E) (I : Strip ι) (k : ℕ) (t) :
    DGood k (iSlabVol (I.atm t)) (f t) :=
  .of_iSlab isCompact_Icc fun p _ => (f.smooth t p).of_le (WithTop.coe_le_coe.mpr le_top)

instance : Add (Fam ι E) :=
  ⟨fun f g => ⟨_, fun t => (f.smooth t).add (g.smooth t)⟩⟩

instance : Sub (Fam ι E) :=
  ⟨fun f g => ⟨_, fun t => (f.smooth t).sub (g.smooth t)⟩⟩

def prod (f : Fam ι E) (g : Fam ι F) : Fam ι (E × F) :=
  ⟨_, fun t => (f.smooth t).prodMk (g.smooth t)⟩

end Fam

def times (j : ℕ) (u : ESU → E) := Ederivs (List.replicate j 0) u

def d (i : Fin 4) (f : Fam ι E) : Fam ι E :=
  ⟨_, fun t => (f.smooth t).Ederiv i⟩

def time (j : ℕ) (f : Fam ι E) : Fam ι E :=
  ⟨fun t => times j (f t), fun t => (f.smooth t).Ederivs _⟩

lemma time_zero (f : Fam ι E) : time 0 f = f := rfl

lemma time_d (j) (f : Fam ι E) : time (j+1) f = time j (d 0 f) := by
  apply Fam.ext; intro t p
  change times (j+1) (f t) p = _
  rw [times, List.replicate_succ', Fine.snoc]
  rfl

lemma d_time (j) (f : Fam ι E) : time (j+1) f = d 0 (time j f) := by
  apply Fam.ext; intro t p
  change times (j+1) (f t) p = _
  rw [times, List.replicate_succ]
  rfl

def cl (L : E →L[ℝ] F) (f : Fam ι E) : Fam ι F := ⟨_, fun t => cm_map L (f.smooth t)⟩

def app (L : Fam ι (E →L[ℝ] F)) (f : Fam ι E) : Fam ι F :=
  ⟨_, fun t => (L.smooth t).clm_apply (f.smooth t)⟩

def four (f : Fin 4 → Fam ι E) : Fam ι E :=
  ⟨fun t p => ∑ i, f i t p, fun t => Cm.sum fun i _ => (f i).smooth t⟩

def gather (f : Fin 4 → Fam ι E) : Fam ι (Fin 4 → E) :=
  ⟨fun t p i => f i t p, fun t => cm_pi.mpr fun i => (f i).smooth t⟩

/-- `Bd I k R f` means the k-cost of f is at most a uniform constant
times the budget R. -/
def Bd (I : Strip ι) (k : ℕ) (R : ι → ℝ) (f : Fam ι E) :=
  ∃ C : ℝ, 0 < C ∧ ∀ t, price I k f t ≤ C * R t

namespace Bd

variable {f g : Fam ι E}

lemma of_le (h : ∀ t, price I k f t ≤ R t) : Bd I k R f :=
  ⟨1, one_pos, fun t => (one_mul (R t)).symm ▸ h t⟩

lemma self (I : Strip ι) (k : ℕ) (f : Fam ι E) : Bd I k (price I k f) f := of_le fun _ => le_rfl

lemma nonneg (h : Bd I k R f) (t) : 0 ≤ R t := by
  obtain ⟨C,c,h⟩ := h
  exact nonneg_of_mul_nonneg_right (dNorm_nonneg.trans (h t)) c

lemma pay {D : ℝ} (h : Bd I k R f) (hD : 0 < D) (he : ∀ t, R t ≤ D * S t) : Bd I k S f := by
  obtain ⟨C,c,h⟩ := h
  refine ⟨C*D,mul_pos c hD, fun t => ?_⟩
  rw [mul_assoc]
  exact (h t).trans (mul_le_mul_of_nonneg_left (he t) c.le)

lemma grow (h : Bd I k R f) (he : ∀ t, R t ≤ S t) : Bd I k S f :=
  h.pay one_pos (by simpa using he)

lemma eq (h : Bd I k R f) (he : ∀ t p, g t p = f t p) : Bd I k R g := Fam.ext he ▸ h

lemma less {g : Fam ι F} (h : Bd I k R f) (he : ∀ t, price J j g t ≤ price I k f t) :
    Bd J j R g := by
  obtain ⟨C,c,h⟩ := h; exact ⟨C,c,fun t => (he t).trans (h t)⟩

lemma scale {g : Fam ι F} {D : ℝ} (h : Bd I k R f) (hD : 0 < D)
    (he : ∀ t, price J j g t ≤ D * price I k f t) :
    Bd J j R g := by
  obtain ⟨C,c,h⟩ := h
  refine ⟨D*C, mul_pos hD c, fun t => ?_⟩
  rw [mul_assoc]
  exact (he t).trans (mul_le_mul_of_nonneg_left (h t) hD.le)

lemma restrict (h : Bd I k R f) (hs : ∀ t, J.atm t ⊆ I.atm t) : Bd J k R f :=
  h.less fun t => (f.good I k t).dNorm_mono_measure (Measure.restrict_mono
    (show iSlab _ ⊆ iSlab _ from fun _ hx => ⟨hs t hx.1,hx.2⟩) le_rfl)

lemma down (h : Bd I k R f) (hle : j ≤ k) : Bd I j R f := h.less fun _ => dNorm_order hle

lemma base (h : Bd I k R f) : Bd I 0 R f := h.down k.zero_le

lemma deriv (h : Bd I (k+1) R f) (i) : Bd I k R (d i f) :=
  h.less fun _ => dNorm_eds (is := [i]) le_rfl

lemma dt {l : ℕ} (h : Bd I k R f) (he : j+l ≤ k) : Bd I j R (time l f) :=
  h.less fun _ => dNorm_eds (is := List.replicate l 0) (by simpa using he)

lemma split {u : Fam ι E} (hf : Bd I k R f) (hg : Bd J k R g)
    (he : ∀ t, price K k u t ≤ price I k f t + price J k g t) : Bd K k R u := by
  obtain ⟨C,c,hf⟩ := hf
  obtain ⟨D,d',hg⟩ := hg
  exact ⟨C+D, add_pos c d', fun t => by rw [add_mul]; exact (he t).trans (add_le_add (hf t) (hg t))⟩

lemma glue (hf : Bd I k R f) (hg : Bd J k R f)
    (he : ∀ t, K.atm t ⊆ I.atm t ∪ J.atm t) : Bd K k R f :=
  hf.split hg fun t => Northern.band (f.good _ _ _) (f.good _ _ _) (he t)

lemma add (hf : Bd I k R f) (hg : Bd I k R g) : Bd I k R (f+g) :=
  hf.split hg fun t => (f.good I k t).dNorm_add (g.good _ _ _)

lemma sub (hf : Bd I k R f) (hg : Bd I k R g) : Bd I k R (f-g) :=
  hf.split hg fun t => (f.good I k t).dNorm_sub (g.good _ _ _)

lemma resolve (h : Bd I k R (f-g)) (hg : Bd I k R g) : Bd I k R f :=
  (h.add hg).eq fun _ _ => (sub_add_cancel _ _).symm

lemma sum {f : Fin 4 → Fam ι E} (h : ∀ i, Bd I k R (f i)) : Bd I k R (four f) :=
  ((((h 0).add (h 1)).add (h 2)).add (h 3)).eq fun t p => Fin.sum_univ_four fun i => f i t p

lemma map (h : Bd I k R f) (L : E →L[ℝ] F) : Bd I k R (cl L f) :=
  h.scale (add_pos_of_nonneg_of_pos (norm_nonneg L) one_pos) fun t =>
    ((f.good I k t).dNorm_clm L).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      zero_le_one) dNorm_nonneg)

open ContinuousLinearMap

lemma prod {g : Fam ι F} (hf : Bd I k R f) (hg : Bd I k R g) : Bd I k R (f.prod g) := by
  apply ((hf.map (inl ℝ E F)).add (hg.map (inr ℝ E F))).eq
  intro t p
  change (f t p, g t p) = (f t p,0)+(0,g t p)
  simp

lemma vec {f : Fin 4 → Fam ι E} (h : ∀ i, Bd I k R (f i)) : Bd I k R (gather f) := by
  apply (sum fun i => (h i).map (single ℝ (fun _ => E) i)).eq
  intro t p
  change (fun i => f i t p) = (∑ i, Pi.single i (f i t p))
  ext
  simp [Finset.sum_apply, Pi.single_apply]

end Bd

lemma uniform {α : Type} (s : Finset α) (P : α → ℝ → Prop)
    (hex : ∀ i ∈ s, ∃ C, 0 < C ∧ P i C)
    (hmono : ∀ i ∈ s, Monotone (P i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ s, P i C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨c,hc,h⟩ := hex j (Finset.mem_insert_self _ _)
    obtain ⟨d,_,g⟩ := ih (fun i hi => hex i (Finset.mem_insert_of_mem hi))
      (fun i hi => hmono i (Finset.mem_insert_of_mem hi))
    refine ⟨max c d, hc.trans_le (le_max_left ..), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi'
    · exact hmono i hi (le_max_left ..) h
    · exact hmono i hi (le_max_right ..) (g i hi')

lemma Bd.next {f : Fam ι E} (hf : Bd I 0 R f) (hd : ∀ i, Bd I k R (d i f)) :
    Bd I (k+1) R f := by
  let P (w : List (Fin 4)) (C : ℝ) :=
    ∀ t, lpNorm (Ederivs w (f t)) 2 (iSlabVol (I.atm t)) ≤ C * R t
  have hex w (hw : w ∈ frameWords (k+1)) : ∃ C, 0 < C ∧ P w C := by
    cases w using List.reverseRecOn with
    | nil =>
      obtain ⟨C,c,h⟩ := hf
      exact ⟨C,c,fun t => dNorm_zero.ge.trans (h t)⟩
    | append_singleton w i =>
      have hw' : w.length ≤ k := by simpa using hw
      obtain ⟨C,c,h⟩ := hd i
      refine ⟨C,c,fun t => ?_⟩
      rw [Fine.snoc]
      exact (dNorm_bound hw').trans (h t)
  obtain ⟨C,c,h⟩ := uniform _ P hex (fun _ _ _ _ H h t =>
    (h t).trans (mul_le_mul_of_nonneg_right H (hf.nonneg t)))
  refine ⟨∑ _ ∈ frameWords (k+1), C, Finset.sum_pos (fun _ _ => c) ⟨[],by simp⟩, fun t => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun w hw => h w hw t

lemma Bd.bracket {f : Fam ι E} (hf : Bd I (k+1) R f) (i j) :
    Bd I k R (d i (d j f) - d j (d i f)) :=
  (sum fun n => (hf.deriv n).map
    (bracketE i j n • ContinuousLinearMap.id ℝ E)).eq fun t p =>
      Ederiv_bracket ((f.smooth t p).of_le (by decide)) i j

def applyStatic {L : ESU → E →L[ℝ] F} (hL : Stationary L) (f : Fam ι E) : Fam ι F :=
  ⟨_, fun t => hL.smooth.clm_apply (f.smooth t)⟩

lemma Bd.static {L : ESU → E →L[ℝ] F} {f : Fam ι E} (h : Bd I k R f)
    (hL : Stationary L) : Bd I k R (applyStatic hL f) := by
  have hc : Cm S3 k (fun q => L (0,q)) :=
    (hL.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (cd_const.prodMk S3.reg)
  obtain ⟨C,c,he⟩ := exists_dNorm_stationary_clm k hc
  apply h.scale c
  intro t
  have eq : (applyStatic hL f) t = fun p => L (0,p.2) (f t p) :=
    funext fun p => by rw [hL.slice]; rfl
  unfold price
  rw [eq]
  exact (he (f.good I k t)).2

lemma val_d (f : Fam ι E) (i t) : d i f t = Ederiv i (f t) := rfl

lemma val_four (f : Fin 4 → Fam ι E) (t) : four f t = fun p => ∑ n, f n t p := rfl

lemma val_add (f g : Fam ι E) (t) : (f+g) t = fun p => f t p + g t p := rfl

lemma val_sub (f g : Fam ι E) (t) : (f-g) t = fun p => f t p - g t p := rfl

lemma val_cl (L : E →L[ℝ] F) (f : Fam ι E) (t) : cl L f t = fun p => L (f t p) := rfl

lemma val_app (L : Fam ι (E →L[ℝ] F)) (f : Fam ι E) (t) :
    app L f t = fun p => L t p (f t p) := rfl

lemma val_static {L : ESU → E →L[ℝ] F} (hL : Stationary L) (f : Fam ι E) (t) :
    applyStatic hL f t = fun p => L p (f t p) := rfl

lemma val_d_four (f : Fin 4 → Fam ι E) (i t p) :
    Ederiv i (four f t) p = ∑ n, Ederiv i (f n t) p :=
  ed_sum (fun n => (f n).smooth t) Finset.univ i p

/-! ## Tangential fields -/

section

variable [GeoExterior] {f : Fam ι Signal}

lemma prStatic (i j) :
    Stationary (fun p => pr i j p • ContinuousLinearMap.id ℝ Signal) :=
  (stationary_pr i j).post (g := fun x => x • ContinuousLinearMap.id ℝ Signal)
    (by fun_prop)

def lead (i : Fin 4) (f : Fam ι Signal) :=
  four fun n => applyStatic (prStatic i n) (d n f)

def tailOp (i : Fin 4) (f : Fam ι Signal) :=
  four fun n => applyStatic (prStatic i n) (applyStatic (stationary_hook n) f)

def T (i : Fin 4) (f : Fam ι Signal) : Fam ι Signal :=
  ⟨fun t => along i (f t), fun t => cm_along (f.smooth t) i⟩

lemma along_decomp (i) (f : Fam ι Signal) :
    T i f = lead i f + tailOp i f := by
  apply Fam.ext
  intro t p
  change along i (f t) p = _
  simp only [along, cov, smul_add, Finset.sum_add_distrib]
  rfl

namespace Bd

lemma tail_bound (h : Bd I k R f) (i) : Bd I k R (tailOp i f) :=
  sum fun n => (h.static (stationary_hook n)).static _

lemma tang (h : Bd I (k+1) R f) (i) : Bd I k R (T i f) := by
  rw [along_decomp]
  exact (sum fun n => (h.deriv n).static (prStatic i n)).add
    ((h.down k.le_succ).tail_bound i)

lemma d_tang_high (h : Bd I (k+1) R f) (j i) :
    Bd I k R (d j (T i f) -
      four fun n => applyStatic (prStatic i n) (d j (d n f))) := by
  apply ((sum fun n => (h.deriv n).static ((prStatic i n).ed j)).add
    ((h.tail_bound i).deriv j)).eq
  intro t p
  simp only [val_sub, val_add, val_d, along_decomp]
  rw [ed_add ((lead i f).smooth t) ((tailOp i f).smooth t), add_sub_right_comm]
  apply congrArg (· + _)
  rw [lead, val_d_four]
  simp only [val_four, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [val_static, ed_app (prStatic i n).smooth ((d n f).smooth t)]
  exact add_sub_cancel_right ..

lemma comm_tang (h : Bd I (k+1) R f) (j i) :
    Bd I k R (d j (T i f) - T i (d j f)) := by
  apply (((h.d_tang_high j i).add (sum fun n => (h.bracket j n).static (prStatic i n))).sub
    ((h.deriv j).tail_bound i)).eq
  intro t p
  rw [along_decomp i (d j f)]
  simp only [val_sub, val_add, lead, val_four, val_static, map_sub, Finset.sum_sub_distrib]
  abel

end Bd

end

/-! ## Products on wide strips -/

def Wide (I : Strip ι) := ∀ t, 1/4 ≤ I.s t - I.r t

lemma price_mono {f : Fam ι E} {g : Fam ι F} {C : ℝ} {t : ι}
    (hc : 0 ≤ C) (h : ∀ p ∈ iSlab (I.atm t), ‖f t p‖ ≤ C * ‖g t p‖) :
    price I 0 f t ≤ C * price I 0 g t := by
  rw [show price I 0 f t = _ from dNorm_zero, show price I 0 g t = _ from dNorm_zero]
  have hp := ((g.good I 0 t).const_smul C).mem
  refine (ltwo_mono hp ((ae_restrict_mem (ms_half measurableSet_Icc)).mono
    (fun p hp => ?_))).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg hc]
    exact h p hp
  · change lpNorm (C • g t) 2 _ ≤ _
    rw [ltwo_smul, abs_of_nonneg hc]

namespace Bd

lemma pointwise {f : Fam ι E} {g : Fam ι F} {C : ℝ}
    (hg : Bd I 0 R g) (hc : 0 < C)
    (h : ∀ t p, p ∈ iSlab (I.atm t) → ‖f t p‖ ≤ C * ‖g t p‖) :
    Bd I 0 R f :=
  hg.scale hc fun t => price_mono hc.le (h t)

variable [RM.LocalPWAPI]

lemma point_prod [FiniteDimensional ℝ E] {f : Fam ι E} {g : Fam ι F} {u : Fam ι G}
    (w : Wide I) (hf : Bd I 3 R f) (hg : Bd I 0 S g)
    (h : ∀ t p, ‖u t p‖ ≤ ‖f t p‖ * ‖g t p‖) : Bd I 0 (R*S) u := by
  obtain ⟨C,c,hc⟩ := RM.slabEstimates E 3 0
  have c' := one_pos.trans_le c
  have rn := hf.nonneg
  obtain ⟨A,a,hf⟩ := hf
  obtain ⟨B,b,hg⟩ := hg
  refine ⟨C*A*B,by positivity,fun t => ?_⟩
  have hp : 0 ≤ C*A*R t := mul_nonneg (by positivity) (rn t)
  rw [Pi.mul_apply, mul_mul_mul_comm (C*A)]
  refine (price_mono hp ?_).trans (mul_le_mul_of_nonneg_left (hg t) hp)
  intro p hp
  have he : I.r t + 1/4 ≤ I.s t := by rw [add_comm]; exact le_sub_iff_add_le.mp (w t)
  apply (h t p).trans
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hf t) c'.le)
  exact (hc he).1.sup (w := []) (fun x _ => (f.smooth t x).of_le (by decide)) le_rfl hp

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma act (w : Wide I) {m n : ℕ} {L : Fam ι (E →L[ℝ] F)} {f : Fam ι E}
    (hL : Bd I m R L) (hf : Bd I n S f) (hm : j ≤ m) (hn : j ≤ n) (h : j+6 ≤ m+n) :
    Bd I j (R*S) (app L f) := by
  induction j generalizing m n f L with
  | zero =>
    by_cases hm' : 3 ≤ m
    · exact point_prod w (hL.down hm') hf.base fun t p => (L t p).le_opNorm _
    · rw [mul_comm]
      apply point_prod w (hf.down (by omega)) hL.base
      intro t p; rw [mul_comm]; exact (L t p).le_opNorm _
  | succ j ih =>
    refine (ih hL hf (by omega) (by omega) (by omega)).base.next fun i => ?_
    cases m with | zero => omega | succ m =>
    cases n with | zero => omega | succ n =>
    have x := ih (hL.deriv i) hf (by omega) (by omega) (by omega)
    have y := ih hL (hf.deriv i) (by omega) (by omega) (by omega)
    exact (x.add y).eq fun t p => ed_app (L.smooth t) (f.smooth t) i p

end Bd

def dev (f : Fam ι E) {φ : E → F} (hφ : ContDiff ℝ ∞ φ) : Fam ι F :=
  ⟨_, fun t => ((f.smooth t).postcomp hφ).sub (cm_const (y := φ 0))⟩

lemma Bd.compose [RM.LocalPWAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (w : Wide I) {f : Fam ι E} {band : ℝ} (hb : 0 ≤ band)
    (hs : ∀ t p, p ∈ iSlab (I.atm t) → ‖f t p‖ ≤ band)
    (hk : 7 ≤ k) (hf : Bd I k R f) (h1 : Bd I k 1 f)
    (hj : j ≤ k) {φ : E → F} (hφ : ContDiff ℝ ∞ φ) :
    Bd I j R (dev f hφ) := by
  induction j generalizing F with
  | zero =>
    obtain ⟨C,hC⟩ := hφ.contDiffOn.exists_lipschitzOnWith (by decide)
      (convex_closedBall (0:E) band) (isCompact_closedBall ..)
    apply hf.base.pointwise (C := C+1) (by positivity)
    intro t p hp
    have he : f t p ∈ Metric.closedBall (0:E) band := by simpa using hs t p hp
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    simpa [dist_eq_norm, dev] using hC.dist_le_mul _ he 0 (Metric.mem_closedBall_self hb)
  | succ j ih =>
    refine (ih (by omega) hφ).base.next fun i => ?_
    cases k with | zero => omega | succ k =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by decide)
    have x := act w (ih (by omega) hd) (h1.deriv i) le_rfl (by omega) (by omega)
    rw [mul_one] at x
    apply (x.add (((hf.deriv i).down (by omega)).map (fderiv ℝ φ 0))).eq
    intro t p
    simp only [val_d, val_add, val_app, val_cl, dev, sub_apply, sub_add_cancel]
    rw [ed_sub ((f.smooth t).postcomp hφ) cm_const]
    exact (sub_eq_self.mpr (frD_const ..)).trans
      (frD_postcomp _ (cm1 (f.smooth t) p) (hφ.differentiable (by decide) _) i)

/-! The multiplier field of the interface, extracted on the universal
family of inputs. -/

structure PairData (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  r : ℝ
  s : ℝ
  width : 1/4 ≤ s-r
  u : ESU → E
  v : ESU → F
  hu : Cm ESU ∞ u
  hv : Cm ESU ∞ v

lemma multiplier [RM.LocalPWAPI] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (hk : 6 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ k, ∀ r s : ℝ, 1/4 ≤ s-r →
      ∀ {u v}, Cm ESU ∞ u → Cm ESU ∞ v →
      cost j (Icc r s) (fun p => L (u p) (v p)) ≤
        C * cost k (Icc r s) u * cost j (Icc r s) v := by
  let I : Strip (PairData E F) := ⟨PairData.r,PairData.s⟩
  let u : Fam _ E := ⟨_, (PairData.hu (F := F))⟩
  let v : Fam _ F := ⟨_, (PairData.hv (E := E))⟩
  have w : Wide I := PairData.width
  have h (j) (hj : j ∈ Finset.range (k+1)) :
      Bd I j (price I k u * price I j v) (app (cl L u) v) := by
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    exact Bd.act w ((Bd.self _ _ _).map L) (Bd.self ..) hj le_rfl (by omega)
  unfold Bd at h
  obtain ⟨C,c,h⟩ := uniform _ _ h (fun _ _ _ _ h g t =>
    (g t).trans (mul_le_mul_of_nonneg_right h (mul_nonneg dNorm_nonneg dNorm_nonneg)))
  refine ⟨C,c,fun j hj r s hw _ _ hu hv => ?_⟩
  rw [mul_assoc]
  exact h j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)) ⟨r,s,hw,_,_,hu,hv⟩

/-! ## Commutators for the principal operator -/

section

variable [System]

/-- Coefficient setup on an ambient strip. -/
structure Room (ι : Type) (k : ℕ) where
  code : Chosen
  big : 12 ≤ k
  C : ℝ
  full : Strip ι
  a : Fam ι Gap
  control : ∀ t, Control k C (full.r t) (full.s t) (a t)

namespace Room

variable (P : Room ι k)

include P

lemma wide : Wide P.full := fun t => (P.control t).width

lemma small (t) : ∀ p ∈ iSlab (P.full.atm t), ‖P.a t p‖ ≤ band := (P.control t).small

lemma pos : 0 < band := P.code.band_pos

def gap := price P.full k P.a

lemma bound : Bd P.full k 1 P.a := by
  refine ⟨max 1 P.C,one_pos.trans_le (le_max_left ..), fun t => ?_⟩
  rw [Pi.one_apply, mul_one]
  exact (P.control t).bound.trans (le_max_right ..)

lemma smooth (i : Fin 4) : ContDiff ℝ ∞ (fun x => sym x i) :=
  contDiff_pi.mp P.code.toLaws.smooth_sym i

def A (i : Fin 4) : Fam ι Op :=
  ⟨fun t => coeff i (P.a t), fun t => P.code.toLaws.cm_coeff (P.a.smooth t) i⟩

def D (f : Fam ι Signal) := four fun i => app (P.A i) (d i f)

def rhs (f : Fam ι Signal) := P.D f - cl B₀ f

variable {f : Fam ι Signal}

lemma d_D (f : Fam ι Signal) (i) : d i (P.D f) =
    four (fun n => app (d i (P.A n)) (d n f)) +
    four (fun n => app (P.A n) (d i (d n f))) := by
  apply Fam.ext; intro t p
  rw [D, val_d, val_d_four]
  simp only [val_add, val_four, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ =>
    ed_app ((P.A n).smooth t) ((d n f).smooth t) i p

section

variable [RM.LocalPWAPI]

lemma perturb (h : Bd P.full k R P.a) (i) :
    Bd P.full k R (dev P.a (P.smooth i)) :=
  Bd.compose P.wide P.pos.le P.small (le_trans (by decide) P.big) h P.bound le_rfl _

lemma act (hj : j ≤ k) (hf : Bd P.full j R f) (i) :
    Bd P.full j R (app (P.A i) f) := by
  have hk := P.big
  have x := Bd.act P.wide (P.perturb P.bound i) hf hj le_rfl (by omega)
  rw [one_mul] at x
  apply (x.add (hf.map (sym 0 i))).eq
  intro t p
  simp only [val_add, val_app, dev, sub_apply, val_cl, sub_add_cancel]
  rfl

lemma dA (ha : Bd P.full k S P.a) (hj : j < k) (hf : Bd P.full j R f) (i n) :
    Bd P.full j (S*R) (app (d i (P.A n)) f) := by
  have hk := P.big
  have x := (P.perturb ha n).down (show k-1+1 ≤ k by omega)
  apply Bd.act P.wide _ hf (show j ≤ k-1 by omega) le_rfl (by omega)
  apply (x.deriv i).eq
  intro t p
  simp only [val_d, dev]
  rw [ed_sub ((P.a.smooth t).postcomp (P.smooth n)) cm_const]
  exact (sub_eq_self.mpr (frD_const ..)).symm

lemma derive (hj : j < k) (hf : Bd P.full (j+1) R f)
    (hD : Bd P.full (j+1) R (P.D f)) (i) :
    Bd P.full j R (P.D (d i f)) := by
  have x := Bd.sum fun n => P.dA P.bound hj (hf.deriv n) i n
  rw [one_mul] at x
  have y := Bd.sum fun n => P.act hj.le (hf.bracket i n) n
  apply (((hD.deriv i).sub x).sub y).eq
  intro t p
  simp only [d_D, val_sub, val_add, add_sub_cancel_left]
  simp only [D, val_four, val_app, val_sub, map_sub, Finset.sum_sub_distrib, sub_sub_cancel]

lemma deriv_tang [GeoExterior] (hj : j < k) (hf : Bd P.full (j+1) R f)
    (hD : Bd P.full (j+1) R (P.D f)) (i) :
    Bd P.full j R (P.D (T i f)) := by
  have x := Bd.sum fun n => P.act hj.le (hf.d_tang_high n i) n
  have y := Bd.sum fun m => (P.derive hj hf hD m).static (prStatic i m)
  apply (x.add y).eq
  intro t p
  simp only [D, val_four, val_add, val_static, val_app, val_sub, map_sub, map_sum,
    Finset.sum_sub_distrib, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rw [Finset.sum_comm, sub_add_cancel]

omit [RM.LocalPWAPI] in
lemma rhs_eq (f : Fam ι Signal) :
    P.rhs (d 0 f) = d 0 (P.rhs f) - four (fun n => app (d 0 (P.A n)) (d n f)) := by
  have eq : d 0 (P.rhs f) = d 0 (P.D f) - cl B₀ (d 0 f) := by
    apply Fam.ext; intro t p
    rw [val_d, rhs, val_sub, ed_sub ((P.D f).smooth t) ((cl _ f).smooth t),
      val_cl, ed_map _ (f.smooth t)]
    rfl
  have hd (n) : d 0 (d n f) = d n (d 0 f) :=
    Fam.ext fun t p => Ederiv_time_comm ((f.smooth t p).of_le (by decide)) n
  rw [eq, d_D]
  simp only [hd]
  apply Fam.ext; intro t p
  simp only [rhs, D, val_sub, val_add]
  abel

lemma time_force (hj : j ≤ k) (hI : ∀ t, I.atm t ⊆ P.full.atm t)
    (he : ∀ t, P.gap t * S t ≤ R t)
    (hf : Bd P.full j S f) (h : Bd I j R (P.rhs f)) :
    Bd I 0 R (P.rhs (time j f)) := by
  induction j generalizing f with
  | zero => rw [time_zero]; exact h
  | succ j ih =>
    rw [time_d]
    apply ih (by omega) (hf.deriv 0)
    rw [rhs_eq]
    apply (h.deriv 0).sub
    exact Bd.sum fun n => (((P.dA (Bd.self ..) hj (hf.deriv n) 0 n).grow he).restrict hI)

end

def loss (f : Fam ι Signal) :=
  P.rhs f + P.rhs f + four (fun n => app (d n (P.A n)) f)

lemma loss_bound [RM.LocalPWAPI] (hj : j ≤ k) (hI : ∀ t, I.atm t ⊆ P.full.atm t)
    (f : Fam ι Signal) :
    Bd I 0 (price I j (P.rhs f) + P.gap * price P.full j f) (P.loss (time j f)) := by
  let R := price I j (P.rhs f) + P.gap * price P.full j f
  have he (t) : P.gap t * price P.full j f t ≤ R t :=
    le_add_of_nonneg_left dNorm_nonneg
  have h := P.time_force hj hI he (Bd.self ..) (Bd.of_le fun _ =>
    le_add_of_nonneg_right (mul_nonneg dNorm_nonneg dNorm_nonneg))
  apply (h.add h).add
  apply Bd.sum
  intro n
  have hk : 0 < k := lt_of_lt_of_le (by decide) P.big
  have x : Bd P.full 0 _ (time j f) := (Bd.self P.full j f).dt (by omega)
  exact ((P.dA (Bd.self ..) hk x n n).grow he).restrict hI

end Room

/-! ## Integral tools -/

variable {x y : ℝ}

section

omit [System]

lemma integral_divergence (h : x ≤ y) (V : Fin 4 → ESU → ℝ)
    (hV : ∀ i, Cm ESU ∞ (V i))
    (hw : ∀ p : ESU, p.1 ∈ Icc x y → ESU.z p = 0 → ∑ i, nu p i * V i p = 0) :
    ∫ p, ∑ i, Ederiv i (V i) p ∂iSlabVol (Icc x y) =
      (∫ q in north, V 0 (y,q) ∂area3) - ∫ q in north, V 0 (x,q) ∂area3 := by
  rw [integral_Ediv_iSlab h (fun i p _ => cm1 (hV i) p),
    intervalIntegral.integral_of_le h]
  refine add_eq_left.mpr (setIntegral_eq_zero_of_forall_eq_zero ?_)
  intro t ht
  have he (z : S2) := hw (t, S3.equator z) (Ioc_subset_Icc_self ht) (S3.z_equator z)
  have he' (z : S2) : ∑ i, z.val i • V i.succ (t,S3.equator z) = 0 := by
    specialize he z
    rw [Fin.sum_univ_succ, nu_zero, zero_mul, zero_add] at he
    change ∑ i : Fin 3, vecT 0 (-S3.xyz (S3.equator z)) i.succ *
      V i.succ (t,S3.equator z) = 0 at he
    simpa only [S3.xyz_equator, vecT_succ, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
      neg_eq_zero, smul_eq_mul] using he
  simp_rw [he', integral_zero]

end

lemma walls_pec (L : Laws) {u : ESU → Signal}
    (hp : ∀ p ∈ iSlab (Icc x y), pec p (u p)) : Walls x y u :=
  fun p ht hz => L.wall (hp p ⟨ht,hz.ge⟩) hz

section

omit [System]

lemma int {f : ESU → ℝ} (hf : Continuous f) :
    Integrable f (iSlabVol (Icc x y)) :=
  hf.continuousOn.integrableOn_compact (compact_half isCompact_Icc)

lemma run {f g : ESU → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p ∈ iSlab (Icc x y), f p ≤ g p) :
    ∫ p, f p ∂iSlabVol (Icc x y) ≤ ∫ p, g p ∂iSlabVol (Icc x y) :=
  integral_mono_ae (int hf) (int hg) ((ae_restrict_mem (ms_half measurableSet_Icc)).mono h)

lemma root_cost {f : ESU → E} (hf : Continuous f) :
    cost 0 (Icc x y) f = (∫ p, ‖f p‖ ^ (2:ℝ) ∂iSlabVol (Icc x y)) ^ (1/2:ℝ) := by
  rw [cost, dNorm_zero, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]

lemma sq_cost {f : ESU → E} (hf : Continuous f) :
    cost 0 (Icc x y) f ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂iSlabVol (Icc x y) := by
  rw [root_cost hf, ← Real.sqrt_eq_rpow]
  norm_num
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma int_pair {u v : ESU → Signal} (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v) :
    |∫ p, pair (u p) (v p) ∂iSlabVol (Icc x y)| ≤
      (‖pair‖+1) * (cost 0 (Icc x y) u * cost 0 (Icc x y) v) := by
  have lp {w : ESU → Signal} (hw : Cm ESU ∞ w) :
      MemLp w (ENNReal.ofReal 2) (iSlabVol (Icc x y)) := by
    rw [ENNReal.ofReal_ofNat]
    exact (DGood.of_iSlab (k := 0) isCompact_Icc fun p _ =>
      (hw p).of_le (by norm_num)).mem
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (run (cm_pair hu hv).continuous.norm
    ((continuous_const (y := ‖pair‖+1)).mul (hu.continuous.norm.mul hv.continuous.norm))
    (fun p _ => ?_)).trans
  · simp only [Pi.mul_apply]
    rw [integral_const_mul, root_cost hu.continuous, root_cost hv.continuous]
    exact mul_le_mul_of_nonneg_left
      (integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (lp hu) (lp hv)) (by positivity)
  · apply (pair.le_opNorm₂ _ _).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end

/-! ## Time energy -/

namespace Chosen

variable (L : Chosen) {a : ESU → Gap} {u : ESU → Signal}
include L

lemma cont (j) (ha : Continuous a) (hu : Cm ESU ∞ u) :
    Continuous (fun p => fuel (a p) (times j u p)) :=
  L.toLaws.smooth_fuel.continuous.comp (ha.prodMk ((hu.Ederivs _).continuous))

lemma continuous_tank (j) (ha : Continuous a) (hu : Cm ESU ∞ u) :
    Continuous (tank j a u) := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support isCompact_univ
    (L.cont j ha hu).continuousOn (fun _ _ _ h => (h trivial).elim)

lemma tank_nonneg {t} (ha : ∀ q ∈ north, ‖a (t,q)‖ ≤ band) (j u) :
    0 ≤ tank j a u t := by
  obtain ⟨C,c,h⟩ := L.fuel_bounds
  exact integral_nonneg_of_ae ((ae_restrict_mem S3.compact_hemi.measurableSet).mono
    fun q hq => nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h _ (ha q hq) _).2) c)

lemma tank_spacetime (j) (ha : Continuous a) (hu : Cm ESU ∞ u) :
    ∫ t in Icc x y, tank j a u t =
      ∫ p, fuel (a p) (times j u p) ∂iSlabVol (Icc x y) := by
  have hi := int (x := x) (y := y) (L.cont j ha hu)
  rw [iSlabVol_eq_prod] at hi ⊢
  exact (integral_prod _ hi).symm

lemma tank_cost : ∃ C : ℝ, 0 < C ∧ ∀ j {a u}, Continuous a → Cm ESU ∞ u →
    ∀ r s, (∀ p ∈ iSlab (Icc r s), ‖a p‖ ≤ band) →
    (∫ t in Icc r s, tank j a u t) ≤ C * cost 0 (Icc r s) (times j u)^2 ∧
    cost 0 (Icc r s) (times j u)^2 ≤ C * ∫ t in Icc r s, tank j a u t := by
  obtain ⟨C,c,h⟩ := L.fuel_bounds
  refine ⟨C,c,fun j a u ha hu r s hs => ?_⟩
  have ht : Continuous (times j u) := (hu.Ederivs _).continuous
  rw [L.tank_spacetime _ ha hu, sq_cost ht, ← integral_const_mul, ← integral_const_mul]
  have hn := ht.norm.pow 2
  exact ⟨run (L.cont j ha hu) (continuous_const.mul hn) (fun p hp => (h _ (hs p hp) _).1),
    run hn (continuous_const.mul (L.cont j ha hu)) (fun p hp => (h _ (hs p hp) _).2)⟩

variable [GeoExterior]

omit L [System] in
lemma times_walls (h : x < y) (hu : Cm ESU ∞ u) (hw : Walls x y u) (j) :
    Walls x y (times j u) := by
  induction j with
  | zero => exact hw
  | succ j ih =>
    rw [times, List.replicate_succ]
    exact ih.time h (hu.Ederivs _)

lemma balance (j) (hxy : x ≤ y) (ha : Cm ESU ∞ a) (hu : Cm ESU ∞ u)
    (hs : ∀ p ∈ iSlab (Icc x y), ‖a p‖ ≤ band)
    (hal : ∀ p ∈ iSlab (Icc x y), aligned p (a p))
    (hp : ∀ p ∈ iSlab (Icc x y), pec p (u p)) :
    |tank j a u y - tank j a u x| ≤
      (‖pair‖+1) * (cost j (Icc x y) u * cost 0 (Icc x y) (leak a (times j u))) := by
  have hq : 0 ≤ ‖pair‖+1 := by positivity
  rcases hxy.eq_or_lt with rfl|h
  · rw [sub_self, abs_zero]; exact mul_nonneg hq (mul_nonneg dNorm_nonneg dNorm_nonneg)
  have hw := times_walls h hu (walls_pec L.toLaws hp) j
  have ht : Cm ESU ∞ (times j u) := hu.Ederivs _
  have he := integral_divergence hxy (current a (times j u)) (L.toLaws.cm_current ha ht)
    fun p ht hz => L.toLaws.current_wall p hz (hs p ⟨ht,hz.ge⟩) (hal p ⟨ht,hz.ge⟩) (hw p ht)
  simp_rw [L.toLaws.current_divergence ha ht, L.toLaws.current_time] at he
  change _ = tank j a u y - tank j a u x at he
  rw [← he]
  exact (int_pair ht (L.toLaws.cm_leak ha ht)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (dNorm_eds (is := List.replicate j 0) (by simp)) dNorm_nonneg) hq)

end Chosen

variable {C₀ : ℝ}

structure Tests (k : ℕ) (C₀ : ℝ) where
  r : ℝ
  s : ℝ
  a : ESU → Gap
  ctl : Control k C₀ r s a
  u : ESU → Signal
  hu : Cm ESU ∞ u
  x : ℝ
  rx : r ≤ x

def testsRoom (ι : Type) (L : Chosen) (hk : 12 ≤ k) (t : ι → Tests k C₀) :
    Room ι k where
  code := L
  big := hk
  C := C₀
  full := ⟨fun i => (t i).r,fun i => (t i).s⟩
  a := ⟨fun i => (t i).a,fun i => (t i).ctl.smooth⟩
  control i := (t i).ctl

structure TimeTest (k : ℕ) (C₀ : ℝ) extends Tests k C₀ where
  y : ℝ
  ys : y ≤ s

omit [System] in
lemma pool (s : Finset ℕ) {k : ℕ → ℕ} {R : ℕ → ι → ℝ} {f : ℕ → Fam ι E}
    (h : ∀ j ∈ s, Bd I (k j) (R j) (f j)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ∈ s, ∀ t, price I (k j) (f j) t ≤ C * R j t := by
  have h' := h
  unfold Bd at h'
  obtain ⟨C,_,g⟩ := uniform s _ h' fun j hj _ _ hle h' t =>
    (h' t).trans (mul_le_mul_of_nonneg_right hle ((h j hj).nonneg t))
  exact ⟨max 1 C, le_max_left .., fun j hj t => (g j hj t).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) ((h j hj).nonneg t))⟩

lemma temporal [RM.LocalPWAPI] [GeoExterior] (L : Chosen) {k : ℕ} (hk : 12 ≤ k) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ k, ∀ {r s a u},
      Control k C₀ r s a → Cm ESU ∞ u →
      ∀ x y, r ≤ x → x ≤ y → y ≤ s →
      (∀ p ∈ iSlab (Icc x y), aligned p (a p)) →
      (∀ p ∈ iSlab (Icc x y), pec p (u p)) →
      |tank j a u y - tank j a u x| ≤
        C * cost j (Icc x y) u * (cost j (Icc x y) (force a u) +
          cost k (Icc r s) a * cost j (Icc r s) u) := by
  let ι := TimeTest k C₀
  let P := testsRoom ι L hk TimeTest.toTests
  let I : Strip ι := ⟨fun t => t.x,TimeTest.y⟩
  let f : Fam ι Signal := ⟨fun t => t.u, fun t => t.hu⟩
  have hi (t : ι) : I.atm t ⊆ P.full.atm t := Icc_subset_Icc t.rx t.ys
  have h (j) (hj : j ∈ Finset.range (k+1)) :=
    P.loss_bound (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hi f
  obtain ⟨C,c,he⟩ := pool _ h
  refine ⟨(‖pair‖+1)*C,mul_pos (by positivity) (one_pos.trans_le c), ?_⟩
  intro j hj r s a u ha hu x y rx xy ys hal hp
  let t : ι := ⟨⟨r,s,a,ha,u,hu,x,rx⟩,y,ys⟩
  have hle := he j (by simpa using hj) t
  apply (L.balance j xy ha.smooth hu (fun p h => ha.small p
    ⟨Icc_subset_Icc rx ys h.1,h.2⟩) hal hp).trans
  rw [mul_assoc, mul_assoc, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle dNorm_nonneg) (by positivity)

/-! ## Spatial estimate -/

section

omit [System]

lemma sq_run {f : ESU → E} {g : ESU → F} {v : ESU → ℝ} {C : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hv : Continuous v)
    (hz : ∫ p, v p ∂iSlabVol (Icc x y) = 0) (hc : 0 ≤ C)
    (h : ∀ p ∈ iSlab (Icc x y), ‖f p‖^2 + C * v p ≤ C^2 * ‖g p‖^2) :
    cost 0 (Icc x y) f ≤ C * cost 0 (Icc x y) g := by
  apply le_of_sq_le_sq _ (mul_nonneg hc dNorm_nonneg)
  rw [mul_pow, sq_cost hf, sq_cost hg, ← integral_const_mul]
  have he := run (f := fun p => ‖f p‖^2 + C * v p) (g := fun p => C^2 * ‖g p‖^2)
    ((hf.norm.pow 2).add (continuous_const.mul hv)) (continuous_const.mul (hg.norm.pow 2)) h
  have cq : Continuous (fun p => ‖f p‖^2) := hf.norm.pow 2
  rwa [integral_add (int cq) ((int hv).const_mul C), integral_const_mul C,
    hz, mul_zero, add_zero] at he

lemma jet_part (u : ESU → Signal) (i) (p) :
    ‖Ederiv i u p‖^2 ≤ ‖jet u p‖^2 :=
  pow_le_pow_left₀ (norm_nonneg _)
    ((norm_le_pi_norm ((jet u p).2) i).trans (le_max_right ..)) _

lemma continuous_dens [GeoExterior] {u : ESU → Signal} (hu : Cm ESU ∞ u) :
    Continuous (fun p => dens p (jet u p)) := by
  simp_rw [← divergence hu]
  exact continuous_finsetSum _ fun i _ => ((cm_flux hu i).Ederiv i).continuous

lemma total_dens [GeoExterior] {u : ESU → Signal} (h : x < y)
    (hu : Cm ESU ∞ u) (hw : Walls x y u) :
    ∫ p, dens p (jet u p) ∂iSlabVol (Icc x y) = 0 := by
  simp_rw [← divergence hu]
  rw [integral_divergence h.le _ (cm_flux hu) (flux_wall hu h hw)]
  simp [flux_time]

lemma Bd.solve {f g : Fam ι E} (h : Bd I k R (f-g)) (hf : Bd I k R f) : Bd I k R g :=
  (hf.sub h).eq fun _ _ => (sub_sub_cancel _ _).symm

end

namespace Room

variable [GeoExterior] (P : Room ι k) {f : Fam ι Signal}

lemma walls_one
    (hi : ∀ t, I.atm t ⊆ P.full.atm t)
    (hlt : ∀ t, I.r t < I.s t)
    (hw : ∀ t, Walls (I.r t) (I.s t) (f t))
    (h : Bd I 0 R f)
    (ht : Bd I 0 R (d 0 f))
    (hD : Bd I 0 R (P.D f)) :
    Bd I 1 R f := by
  obtain ⟨C,c,hC⟩ := P.code.senses
  let g := f.prod ((P.D f).prod (d 0 f))
  refine h.next fun i => (h.prod (hD.prod ht)).scale c fun t =>
    sq_run ((d i f).smooth t).continuous (g.smooth t).continuous
      (continuous_dens (f.smooth t)) (total_dens (hlt t) (f.smooth t) (hw t)) c.le ?_
  intro p hp
  have hs := P.small t p ⟨hi t hp.1,hp.2⟩
  have he := hC _ hs p (jet (f t) p)
  rw [P.code.toLaws.topRead_jet] at he
  exact (add_le_add (jet_part _ i _) le_rfl).trans he

variable [RM.LocalPWAPI]

/-- Algebraic recovery through higher order, given tangential estimates. -/
lemma recover (hj : j ≤ k)
    (h : Bd P.full j R f)
    (hT : ∀ i, Bd P.full j R (T i f))
    (hD : Bd P.full j R (P.D f)) :
    Bd P.full (j+1) R f := by
  induction j generalizing f with
  | zero =>
    obtain ⟨C,c,hC⟩ := P.code.recovers
    refine h.next fun i => (h.prod (hD.prod (Bd.vec hT))).pointwise c ?_
    intro t p hp
    apply le_of_sq_le_sq _ (mul_nonneg c.le (norm_nonneg _))
    rw [mul_pow]
    have he := hC _ (P.small t p hp) p (jet (f t) p)
    rw [P.code.toLaws.fullRead_jet] at he
    exact (jet_part _ i _).trans he
  | succ j ih =>
    exact h.base.next fun i => ih (by omega) (h.deriv i)
      (fun n => (h.comm_tang i n).solve ((hT n).deriv i))
      (P.derive hj h hD i)

/-- Prefix `I` and physical suffix `J` cover the ambient interval.
Wall condition needed only on the latter. -/
lemma climb
    (hi : ∀ t, J.atm t ⊆ P.full.atm t)
    (cover : ∀ t, P.full.atm t ⊆ I.atm t ∪ J.atm t)
    (hlt : ∀ t, J.r t < J.s t)
    (hj : j < k)
    (hw : ∀ t, Walls (J.r t) (J.s t) (f t))
    (ht : Bd P.full 0 R (time (j+1) f))
    (h : Bd P.full j R f)
    (hD : Bd P.full j R (P.D f))
    (hpre : Bd I (j+1) R f) :
    Bd P.full (j+1) R f := by
  induction j generalizing f with
  | zero =>
    rw [d_time, time_zero] at ht
    exact hpre.glue (P.walls_one hi hlt hw
      (h.restrict hi) (ht.restrict hi) (hD.restrict hi)) cover
  | succ j ih =>
    have hk : j < k := by omega
    -- First recover on the time derivative.
    rw [time_d] at ht
    have htime := ih (f := d 0 f) hk (fun t => (hw t).time (hlt t) (f.smooth t)) ht
      (h.deriv 0) (P.derive hk h hD 0) (hpre.deriv 0)
    -- Then on all the tangential derivatives, yielding full control.
    refine P.recover hj.le h (fun i => ?_) hD
    refine ih (f := T i f) hk (fun t => (hw t).along (hlt t) (f.smooth t) i) ?_
      (h.tang i) (P.deriv_tang hk h hD i) (hpre.tang i)
    rw [time_d]
    exact ((h.comm_tang 0 i).resolve (htime.tang i)).dt (by omega)

end Room

structure SpaceTest (k : ℕ) (C₀ : ℝ) extends Tests k C₀ where
  xs : x < s
  walls : Walls x s u

lemma spatial [RM.LocalPWAPI] [GeoExterior] (L : Chosen) {k : ℕ} (hk : 12 ≤ k) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j < k, ∀ {r s a u},
      Control k C₀ r s a → Cm ESU ∞ u →
      ∀ x, r ≤ x → x ≤ s →
      (∀ p ∈ iSlab (Icc x s), pec p (u p)) →
      cost (j+1) (Icc r s) u ≤ C *
        (cost 0 (Icc r s) (Ederivs (List.replicate (j+1) 0) u) +
        cost j (Icc r s) u + cost j (Icc r s) (dir a u) +
        cost (j+1) (Icc r x) u) := by
  let ι := SpaceTest k C₀
  let P := testsRoom ι L hk SpaceTest.toTests
  let I : Strip ι := ⟨fun t => t.r, fun t => t.x⟩
  let J : Strip ι := ⟨fun t => t.x, fun t => t.s⟩
  let f : Fam ι Signal := ⟨fun t => t.u, fun t => t.hu⟩
  let R j := price P.full 0 (time (j+1) f) + price P.full j f +
    price P.full j (P.D f) + price I (j+1) f
  have hi (t : ι) : J.atm t ⊆ P.full.atm t := Icc_subset_Icc t.rx le_rfl
  have cover (t : ι) : P.full.atm t ⊆ I.atm t ∪ J.atm t :=
    fun x hx => (le_total x t.x).imp (fun h => ⟨hx.1,h⟩) fun h => ⟨h,hx.2⟩
  have h j (hj : j ∈ Finset.range k) : Bd P.full (j+1) (R j) f := by
    apply P.climb (f := f) (I := I) (J := J) hi cover (fun t => t.xs) (Finset.mem_range.mp hj)
      (fun t => t.walls)
    all_goals
      apply Bd.of_le; intro t
      simp only [R, Pi.add_apply]
    · exact ((le_add_of_nonneg_right dNorm_nonneg).trans
        (le_add_of_nonneg_right dNorm_nonneg)).trans (le_add_of_nonneg_right dNorm_nonneg)
    · exact ((le_add_of_nonneg_left dNorm_nonneg).trans
        (le_add_of_nonneg_right dNorm_nonneg)).trans (le_add_of_nonneg_right dNorm_nonneg)
    · exact (le_add_of_nonneg_left (add_nonneg dNorm_nonneg dNorm_nonneg)).trans
        (le_add_of_nonneg_right dNorm_nonneg)
    · exact le_add_of_nonneg_left (add_nonneg (add_nonneg dNorm_nonneg dNorm_nonneg) dNorm_nonneg)
  obtain ⟨C,c,he⟩ := pool _ h
  refine ⟨C, one_pos.trans_le c, ?_⟩
  intro j hj r s a u ha hu x rx xs hp
  rcases xs.eq_or_lt with rfl|hlt
  · exact (le_mul_of_one_le_left dNorm_nonneg c).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (add_nonneg (add_nonneg dNorm_nonneg dNorm_nonneg) dNorm_nonneg))
        (zero_le_one.trans c))
  · let t : ι := ⟨⟨r,s,a,ha,u,hu,x,rx⟩,hlt,walls_pec L.toLaws hp⟩
    exact he j (Finset.mem_range.mpr hj) t

/-! ## Assembly -/

variable [GeoExterior] [RM.LocalPWAPI] [Adapter.RawAPI] [Adapter.SplitAPI] [EdgeAPI]

lemma make_of_chosen (h : Chosen) : API where
  band_pos := h.band_pos
  smooth_encode := h.toLaws.smooth_encode
  smooth_reco := h.toLaws.smooth_reco
  smooth_sym := h.toLaws.smooth_sym
  smooth_low := h.toLaws.smooth_low
  pec_sub := h.toLaws.pec_sub
  smooth_fuel := h.toLaws.smooth_fuel
  fuel_bounds := h.fuel_bounds
  continuous_tank j := h.continuous_tank j
  tank_nonneg := h.tank_nonneg
  tank_cost := h.tank_cost
  book := h.toLaws.book (fun hlt => thick_iSlab (by rw [interior_Icc, closure_Ioo hlt.ne]))
  background := h.toLaws.background
  temporal hk C₀ := by
    obtain ⟨C,hC,f⟩ := temporal h hk C₀
    refine ⟨C,hC,?_⟩
    intro j hj r s a u hc hu x y rx xy ys ha hp
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (f j hj hc hu x y rx xy ys ha hp))
  spatial := spatial h
  pumpError := Fine.pumpError h.toLaws
  cm_W := Laws.cm_W
  cm_Z := h.toLaws.cm_Z
  cm_B := h.toLaws.cm_B
  cm_recoError := h.toLaws.cm_recoError
  cm_dirError := h.toLaws.cm_dirError
  cm_dir := h.toLaws.cm_dir
  cm_force := h.toLaws.cm_force
  multiplier L _ hk := multiplier L hk

end

public theorem make [GeoExterior] [RM.LocalPWAPI] [Adapter.RawAPI] [Adapter.SplitAPI] [EdgeAPI] :
    @API model :=
  letI := model
  make_of_chosen model_ok

/-- Additional handle on the realization used here, and the corresponding
two-sided balance, for ADP's lifespan argument. -/
public class Plus [System] : Prop where
  chosen : Chosen
  temporal {k : ℕ} (hk : 12 ≤ k) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ k, ∀ {r s a u},
      Control k C₀ r s a → Cm ESU ∞ u →
      ∀ x y, r ≤ x → x ≤ y → y ≤ s →
      (∀ p ∈ iSlab (Icc x y), aligned p (a p)) →
      (∀ p ∈ iSlab (Icc x y), pec p (u p)) →
      |tank j a u y - tank j a u x| ≤
        C * cost j (Icc x y) u * (cost j (Icc x y) (force a u) +
          cost k (Icc r s) a * cost j (Icc r s) u)

public theorem makePlus [GeoExterior] [RM.LocalPWAPI] : @Plus model :=
  letI := model
  ⟨model_ok,temporal model_ok⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Height.make
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Height.makePlus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Height
