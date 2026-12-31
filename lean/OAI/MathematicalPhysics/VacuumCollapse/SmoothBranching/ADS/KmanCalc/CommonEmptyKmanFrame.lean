module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Smooth transfer for frames

The transfer dictionary is natural under restriction and extension for
embedded geometry. We use a tight projection back to the geometry,
so that we can work on a *single full disc* in Cartesian space. This
yields values, derivatives and reconstruction, and the equivalence of
disc analyticity and order-by-order raw estimates.

Also, periodization (to impose exact periodicity).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KmanCalc

set_option autoImplicit false

noncomputable section

section

open Ultra ZoomCalc
open scoped ContDiff

local macro "∀NS " S:ident ", " t:term : term =>
  `(∀ {$S : Type} [NormedAddCommGroup $S] [NormedSpace ℝ $S], $t)

/-! ## Retraction with raw frame

We will establish raw uniform jet comparison estimates; these are the input. -/

variable {d m : ℕ} {M : Mfd d}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Compare (fr : M → Mat d m) (E : M → Y) (P : Y → M) (D : Set Y) : Prop where
  left : Function.LeftInverse P E
  cm : Cm M ∞ E
  extension : ∀NS S, ∀ k : ℕ, ∃ C : ℝ, ∀ y ∈ D, ∀ g : M → S, CmAt M k g (P y) →
    ContDiffAt ℝ k (g ∘ P) y ∧ jnorm k (g ∘ P) y ≤ C * frNorm M fr k g (P y)
  restriction : ∀NS S, ∀ k : ℕ, ∃ C : ℝ, ∀ x (g : Y → S), ContDiffAt ℝ k g (E x) →
    frNorm M fr k (g ∘ E) x ≤ C * jnorm k g (E x)

section

variable [Zoom]
  {X A : Type}
  [Arcs X] [KClose X] [Reps X M]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A Y]

structure Tunnel (F : FrameBridge X M m)
    (e : X → A) (p : A → X) (E : M → Y) (P : Y → M) (D : Set Y)
    (v : Fin m → X → A) : Prop where
  ret : Ret e p
  compare : Compare F.fr E P D
  embed : ∀ {x} {u : Hy M}, Reads x u → Reads (e x) (E u)
  proj : ∀ {x a} {y : Hy Y}, a ∈ disc 0 (e x) → Reads a y → Reads (p a) (P y) ∧ Ev (y ∈ D)
  vec : ∀ i {x} {u : Hy M}, Reads x u → Reads (v i x) (frD M F.fr i E u)
  deriv : ∀ {B : Type} [Sub B] [SMul K B] [Prices B] i (f : X → B) x,
    F.kD i f x = difZ (f ∘ p) (e x) (v i x)
  realize : ∀NS S, ∀ s (g : M → S), F.realize s g = realizeRaw s (g ∘ P) ∘ E

namespace Tunnel

variable {F : FrameBridge X M m}
  {e : X → A} {p : A → X} {E : M → Y} {P : Y → M} {D : Set Y} {v : Fin m → X → A}
  (T : Tunnel F e p E P D v)
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  {U : Set X} {V : Set A} {g : Hy (M → S)} {h : Hy (Y → S)} {r q : ℝ}

omit [Zoom] in
lemma jbound {y : Hy Y} {b : Budget} {w : Hy ℝ} (k : ℕ)
    (hv : ∀ i ≤ k, ‖iteratedFDeriv ℝ i h y‖ ≲[b] w) :
    jnorm k h y ≲[b] w := by
  induction k with
  | zero => simpa only [jnorm_zero, norm_iteratedFDeriv_zero] using hv 0 le_rfl
  | succ k ih =>
    simp only [jnorm_succ]
    exact .max (ih fun i hi => hv i (hi.trans k.le_succ)) (hv _ le_rfl)

include T

lemma extend_point {x a} {y : Hy Y} (ha : a ∈ disc 0 (e x)) (hy : Reads a y)
    {b : Budget} {w : Hy ℝ} {k : ℕ}
    (hv : ∀ ⦃u : Hy M⦄, Reads (p a) u →
      Ev (CmAt M k g u) ∧ frNorm M F.fr k g u ≲[b] w) :
    Ev (ContDiffAt ℝ k (g ∘ P) y) ∧ ‖iteratedFDeriv ℝ k (g ∘ P) y‖ ≲[b] w := by
  obtain ⟨C, hC⟩ := T.compare.extension (S := S) k
  obtain ⟨hu, hD⟩ := T.proj ha hy
  obtain ⟨hc, hb⟩ := hv hu
  refine ⟨(hc.and hD).mono (fun hi => (hC y hi.2 _ hi.1).1),
    Budget.Bound.trans (b.of_at (b.const C) ?_) hb⟩
  filter_upwards [hc, hD] with i hc hD
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg frNorm_nonneg]
  exact (iteratedFDeriv_le_jnorm le_rfl).trans (hC y hD _ hc).2

lemma restrict_point {x} {u : Hy M} (hu : Reads x u)
    {b : Budget} {w : Hy ℝ} {k : ℕ}
    (hv : ∀ ⦃y : Hy Y⦄, Reads (e x) y → ∀ i ≤ k,
      Ev (ContDiffAt ℝ i h y) ∧ ‖iteratedFDeriv ℝ i h y‖ ≲[b] w) :
    Ev (CmAt M k (h ∘ E) u) ∧ frNorm M F.fr k (h ∘ E) u ≲[b] w := by
  obtain ⟨C, hC⟩ := T.compare.restriction (S := S) k
  have hc := (hv (T.embed hu) k le_rfl).1
  have hb := jbound k (fun i hi => (hv (T.embed hu) i hi).2)
  refine ⟨hc.mono (fun hi => ((T.compare.cm u).of_le
    (show (k : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).postcomp hi),
    Budget.Bound.trans (b.of_at (b.const C) ?_) hb⟩
  filter_upwards [hc] with i hc
  rw [abs_of_nonneg frNorm_nonneg, abs_of_nonneg (jnorm_nonneg ..)]
  exact hC u _ hc

lemma restrict_tame (M : Set.MapsTo e U V) (ht : TameZ h V) :
    F.Tame (h ∘ E) U :=
  fun _ hx _ hu _ => T.restrict_point hu fun _ hy i _ => ht (M hx) hy i

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
lemma sec (g : M → S) : (g ∘ P) ∘ E = g :=
  funext fun x => congrArg g (T.compare.left x)

lemma tame_iff : F.Tame g U ↔ TameZ (g ∘ P) (e '' U) := by
  constructor
  · rintro ht _ ⟨x, hx, rfl⟩ y hy k
    exact T.extend_point (x := x) mem_kBall hy fun _ hu =>
      ht (by rwa [T.ret.left]) hu k
  · intro ht
    simpa only [T.sec] using T.restrict_tame (U := U) (V := e '' U) (fun _ hx => ⟨_, hx, rfl⟩) ht

variable {x : X}

lemma extend_tame (hr : 0 ≤ r) (ht : F.Tame g (kBall r x)) :
    TameZ (g ∘ P) (disc r (e x)) :=
  fun _ ha _ hy k => T.extend_point (kBall_anti hr ha) hy
    fun _ hu => ht (T.ret.out_maps hr x ha) hu k

lemma rate_iff (hr : 0 ≤ r) :
    F.Rate g (kBall r x) q r ↔ RateZ (g ∘ P) (disc r (e x)) q r := by
  refine ⟨fun ht _ ha _ hy k => T.extend_point (kBall_anti hr ha) hy
    (fun _ hu => ht (T.ret.out_maps hr x ha) hu k), fun ht => ?_⟩
  suffices F.Rate ((g ∘ P) ∘ E) (kBall r x) q r by simpa only [T.sec] using this
  intro z hz u hu k
  apply T.restrict_point hu
  intro y hy i hi
  obtain ⟨hc, hb⟩ := ht (T.ret.in_maps hr x hz) hy i
  exact ⟨hc, hb.trans (stepR_thin_iff.mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hr) _))⟩

variable {B : Type} [Reps B S]
variable {f : X → B}

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
lemma extend_models (hr : 0 ≤ r) (hm : ModelsOn f g (kBall r x)) :
    ModelsOn (f ∘ p) (g ∘ P) (disc r (e x)) :=
  fun _ ha _ hy => hm (T.ret.out_maps hr x ha) (T.proj (kBall_anti hr ha) hy).1

variable [RepsCart A Y]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [RepsCart B S]

lemma shadow [TransferTheory] (ht : F.Tame g U) :
    ModelsOn (shadowZ X B g) g U := by
  let f := shadowZ A B (g ∘ P)
  have hm : ModelsOn (f ∘ e) g U := fun _ hx _ hu =>
    ((T.tame_iff.mp ht).models_shadowZ ⟨_, hx, rfl⟩ (T.embed hu)).congr
      (.of_forall (congrArg g (T.compare.left _)))
  intro x hx
  rw [hm.shadowZ_eq hx]
  exact hm hx

lemma deriv_models [TransferTheory]
    (hm : ModelsOn f g (kBall r x)) (ht : F.Tame g (kBall r x)) (i) :
    ModelsOn (F.kD i f) (frD M F.fr i g) (kBall r x) := by
  intro z hz u hu
  rw [T.deriv]
  have hr : 0 ≤ max r 0 := le_max_right ..
  have hsub : kBall (max r 0) z ⊆ kBall r x :=
    fun _ ha => kBall_trans (kBall_anti (le_max_left ..) ha) hz
  have hm' := T.extend_models hr (fun _ ha => hm (hsub ha))
  have ht' := T.extend_tame hr (ht.mono hsub)
  refine (hm'.reads_difZ ht' (.disc ..) (T.embed hu) (T.vec i hu)).congr ?_
  filter_upwards [ht'.differentiable mem_kBall (T.embed hu)] with _ hd
  have he : CmAt M 1 E u := (T.compare.cm u).of_le (by simp)
  exact (frD_postcomp F.fr he hd i).symm.trans
    (congrArg (fun f => frD M F.fr i f u) (T.sec g))

lemma rateHol [TransferTheory]
    (hm : ModelsOn f g (kBall r x)) (ht : F.Tame g (kBall r x)) (hr : 0 ≤ r) :
    F.Rate g (kBall r x) q r ↔ Hol f (kBall r x) ∧ ∀ z ∈ kBall r x, Price q (f z) := by
  have hm' := T.extend_models hr hm
  constructor
  · intro h
    have hh := hm'.hol_of_rate ((T.rate_iff hr).mp h)
    have hh' := hh.comp ((T.ret.embed.regularZ hr).hol x (Set.mem_univ _)) (T.ret.in_maps hr x)
    exact ⟨hh'.congr fun z _ => congrArg f (T.ret.left z), fun _ hz => h.price hm hz⟩
  · rintro ⟨hh, hp⟩
    exact (T.rate_iff hr).mpr (hm'.rate_of_hol (T.extend_tame hr ht)
      (T.ret.pull hr hh) fun _ ha => hp _ (T.ret.out_maps hr x ha))

lemma realizeCm [FilterTheory] [FiniteDimensional ℝ S] (s : ℝ) (g : M → S) :
    Cm M ∞ (F.realize s g) := by
  have : FiniteDimensional ℝ Y := RepsCart.finiteDimensional (A := A)
  rw [T.realize]
  exact fun x => (T.compare.cm x).postcomp (realizeRaw_spec _ _).1.contDiffAt

lemma realized [FilterTheory] {s : Hy ℝ} {t}
    (hm : ModelsOn f g (kBall r x)) (hh : Hol f (kBall r x))
    (ht : max r 0 < t) (hp : Ev (0 < s)) (hs : s ≐[thin] stepR t) :
    ModelsOn f (F.realize s g) (kBall r x) ∧ F.Tame (F.realize s g) (kBall r x) := by
  simp only [T.realize]
  have hr : 0 ≤ max r 0 := le_max_right ..
  have ht' : max (max r 0) 0 < t := by rwa [max_eq_left hr]
  have H (z : X) (hz : z ∈ kBall r x) :=
    let hsub : kBall (max r 0) z ⊆ kBall r x :=
      fun _ ha => kBall_trans (kBall_anti (le_max_left ..) ha) hz
    (T.extend_models hr (fun _ ha => hm (hsub ha))).realized
      (T.ret.pull hr (hh.mono hsub)) ht' hp hs
  constructor
  · intro z hz u hu
    exact T.ret.left z ▸ (H z hz).1 mem_kBall (T.embed hu)
  · exact fun z hz => T.restrict_tame (T.ret.in_maps hr z) (H z hz).2 mem_kBall

lemma law [TransferTheory] [FilterTheory] : F.Law where
  shadow := T.shadow
  deriv := T.deriv_models
  rateHol := T.rateHol
  realizeCm := T.realizeCm
  realized := T.realized

end Tunnel
end

/-! ### Uniform comparison -/

section
variable {fr : M → Mat d m} {co : M → Mat m d} (h : IsDFrame M fr co)
variable {l : ℕ} (L : Y ≃L[ℝ] V l)
include h L

lemma compact_Ext {D : Set Y} (hD : IsCompact D)
    (S : Type) [NormedAddCommGroup S] [NormedSpace ℝ S] (k : ℕ) {P : Y → M}
    (hp : ∀ y ∈ D, CdAt (flat l) M k (P ∘ L.symm) (L y)) :
    ∃ C : ℝ, ∀ y ∈ D, ∀ g : M → S, CmAt M k g (P y) →
      ContDiffAt ℝ k (g ∘ P) y ∧ jnorm k (g ∘ P) y ≤ C * frNorm M fr k g (P y) := by
  obtain ⟨C, -, hc⟩ := (isDFrame_flat l).exists_frNorm_comp h S (P := P ∘ L.symm) (k := k)
    (hD.image L.continuous) (by rintro _ ⟨_, hy, rfl⟩; exact hp _ hy)
  let a := max 1 ‖L.toContinuousLinearMap‖ ^ k
  let b := max 1 (l : ℝ) ^ k
  refine ⟨a * b * C, fun y hy g hg => ?_⟩
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  let f := g ∘ (P ∘ L.symm)
  have eqn : g ∘ P = f ∘ L := funext (fun _ => by
    simp only [f, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply])
  have hg' : CmAt M k g ((P ∘ L.symm) (L y)) := by
    rwa [Function.comp_apply, L.symm_apply_apply]
  have hf : ContDiffAt ℝ k f (L y) := cmAt_flat_iff.mp (hg'.comp _ (hp y hy))
  rw [eqn]
  refine ⟨hf.comp y L.contDiff.contDiffAt, (jnorm_comp_clm L.toContinuousLinearMap hf).trans ?_⟩
  have ht := hc (L y) ⟨_, hy, rfl⟩ g hg'
  rw [Function.comp_apply, L.symm_apply_apply] at ht
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((jnorm_le_frNorm_flat hf).trans
    (mul_le_mul_of_nonneg_left ht hb)) ha

lemma compact_Res {D : Set M} (hD : IsCompact D)
    (S : Type) [NormedAddCommGroup S] [NormedSpace ℝ S] (k : ℕ)
    {E : M → Y} (he : Cm M k E) :
    ∃ C : ℝ, ∀ x ∈ D, ∀ g : Y → S, ContDiffAt ℝ k g (E x) →
      frNorm M fr k (g ∘ E) x ≤ C * jnorm k g (E x) := by
  obtain ⟨C, hC, hc⟩ := h.exists_frNorm_comp (isDFrame_flat l) S (P := L ∘ E) (k := k)
    hD (fun x _ => ((he x).postcomp L.contDiff.contDiffAt).cdAt _)
  refine ⟨C * max 1 ‖L.symm.toContinuousLinearMap‖ ^ k, fun x hx g hg => ?_⟩
  have hg' : ContDiffAt ℝ k g (L.symm (L (E x))) := by rwa [L.symm_apply_apply]
  have hf := hg'.comp _ L.symm.contDiff.contDiffAt
  have ht := hc x hx _ (cmAt_flat_iff.mpr hf)
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at ht
  refine ht.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((frNorm_flat_le_jnorm hf).trans ?_) hC.le
  exact (jnorm_comp_clm L.symm.toContinuousLinearMap hg').trans
    (le_of_eq (congrArg (fun y => _ * jnorm k g y) (L.symm_apply_apply _)))

end

variable {n : ℕ}

def belt (n : ℕ) : Set (V (n+1)) := {y | rad y ∈ Set.Icc (1 / 2) 2}

lemma compact_belt : IsCompact (belt n) :=
  (isCompact_rad_le 2).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    fun _ hy => hy.2

lemma belt_ne {y} (hy : y ∈ belt n) : y ≠ 0 := by
  rintro rfl
  have hp := hy.1
  rw [rad_zero] at hp
  norm_num at hp

lemma compare_sph {fr : sph n → Mat n m} {co}
    (h : IsDFrame (sph n) fr co) :
    Compare (M := sph n) fr sph.incl sph.toSph (belt n) where
  left := sph.toSph_incl
  cm := sph.cm_incl
  extension := fun {S} _ _ k =>
    compact_Ext h (.refl ..) compact_belt S k fun _ hy => sph.cdAt_toSph (belt_ne hy)
  restriction := fun {S} _ _ k =>
    let ⟨C, hc⟩ := compact_Res h (.refl ..) isCompact_univ S k sph.cm_incl
    ⟨C, fun x => hc x (Set.mem_univ _)⟩

abbrev CY (n : ℕ) := ℝ × V (n+1)

def cE (x : ℝ × sph n) : CY n := (x.1, x.2.1)
def cP (y : CY n) : ℝ × sph n := (y.1, sph.toSph y.2)
def cD (n : ℕ) : Set (CY n) := {y | y.2 ∈ belt n}
abbrev cM (n : ℕ) := line ×ᵐ sph n

lemma cm_cE {k} : Cm (cM n) k cE :=
  (cd_fst reg_line).cm.prodMk (sph.cm_incl.comp (cd_snd (sph.reg _ _)))

lemma cdAt_cP {l k} (L : CY n ≃L[ℝ] V l) (y) (hy : y ∈ cD n) :
    CdAt (flat l) (cM n) k (cP ∘ L.symm) (L y) := by
  have h := cmAt_flat_iff.mpr (L.symm.contDiff.contDiffAt (x := L y) (n := k))
  have hn : (L.symm (L y)).2 ≠ 0 := by
    rw [L.symm_apply_apply]
    exact belt_ne hy
  have hs := CdAt.comp (M := flat l) (N := flat (n+1)) (P := sph n)
    (f := fun z => (L.symm z).2) (g := sph.toSph) (L y) (sph.cdAt_toSph hn) (h.snd.cdAt _)
  exact (h.fst.cdAt line).prodMk hs

lemma cd_cP {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {l k} (L : CY n ≃L[ℝ] V l) (y) (hy : y ∈ cD n) (g : cM n → S)
    (hg : CmAt (cM n) k g (cP y)) : ContDiffAt ℝ k (g ∘ cP) y := by
  have hg' : CmAt (cM n) k g ((cP ∘ L.symm) (L y)) := by
    rwa [Function.comp_apply, L.symm_apply_apply]
  have hv := (cmAt_flat_iff.mp (hg'.comp (L y) (M := flat l) (N := cM n) (p := cP ∘ L.symm)
    (cdAt_cP L y hy))).comp y L.contDiff.contDiffAt
  have eqn : g ∘ cP = (g ∘ (cP ∘ L.symm)) ∘ L :=
    funext fun _ => by simp only [Function.comp_apply, L.symm_apply_apply]
  rwa [eqn]

lemma jnorm_shift {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (a : ℝ) (k : ℕ) (f : CY n → S) (z : CY n) :
    jnorm k (fun y => f (prodTimeShift a y)) z = jnorm k f (prodTimeShift a z) := by
  have h (y : CY n) : prodTimeShift a y = y + (a, 0) := Prod.ext rfl (add_zero _).symm
  simp only [h, jnorm_comp_add_right]

lemma shift_zero {X : Type} (t : ℝ) (x : X) : (t, x) = prodTimeShift t (0, x) :=
  Prod.ext (zero_add _).symm rfl

lemma compare_cyl {fr co R} (h : IsCylFrame (sph n) fr co R) :
    Compare (M := cM n) R cE cP (cD n) := by
  let L : CY n ≃L[ℝ] V (Module.finrank ℝ (CY n)) :=
    (Module.finBasis ℝ (CY n)).equivFun.toContinuousLinearEquiv
  refine ⟨fun _ => Prod.ext rfl (sph.toSph_incl _), cm_cE, ?_, ?_⟩
  · intro S _ _ k
    obtain ⟨C, hc⟩ := compact_Ext h.frame L
      (compact_belt.image ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)) S k
      (P := cP) (by rintro _ ⟨_, hy, rfl⟩; exact cdAt_cP L _ hy)
    refine ⟨C, ?_⟩
    rintro ⟨t, y⟩
    rw [shift_zero t y]
    intro hy g hg
    refine ⟨cd_cP L _ hy _ hg, ?_⟩
    change _ ≤ C * frNorm (cM n) R k g (prodTimeShift t (cP (0, y)))
    rw [← h.frNorm_shift, ← jnorm_shift]
    exact (hc (0, y) ⟨y, hy, rfl⟩ (g ∘ prodTimeShift t)
      (hg.comp (cP (0, y)) (M := cM n) (N := cM n) (p := prodTimeShift t)
        (cd_prodTimeShift (sph.reg _ _) t _))).2
  · intro S _ _ k
    obtain ⟨C, hc⟩ := compact_Res h.frame L
      (isCompact_univ.image ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))
      S k cm_cE
    refine ⟨C, ?_⟩
    rintro ⟨t, x⟩
    rw [shift_zero t x]
    intro g hg
    change _ ≤ C * jnorm _ _ (prodTimeShift t (cE (0, x)))
    rw [← h.frNorm_shift, ← jnorm_shift]
    have hd : ContDiff ℝ k (prodTimeShift t : CY n → CY n) :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    exact hc (0, x) ⟨x, Set.mem_univ _, rfl⟩ (g ∘ prodTimeShift t)
      (hg.comp (cE (0, x)) hd.contDiffAt)

/-! ### Readings and assembly -/

section
variable [Zoom]

lemma reads_proj {x : KSph n} {a} {y : Hy (V (n+1))}
    (ha : a ∈ disc 0 x.1) (hy : Reads a y) :
    Reads (KSph.toSph a) (sph.toSph y) ∧ Ev (y ∈ belt n) := by
  have hh : High 0 (krad a - 1) :=
    let ⟨_, hp, hk⟩ := ha
    ⟨_, hp, KSph.krad_val x ▸ Price.krad_sub hk⟩
  have hb := (hh.add hh).abs_lt ExactPrice.one.low
  rw [abs_one] at hb
  constructor
  · refine hy.toSph ?_
    rintro rfl
    norm_num [krad_zero] at hb
  · have hr := hy.krad.sub .one
    filter_upwards [(hr.add hr).abs.ev_lt .one hb] with i hi
    rw [abs_lt] at hi
    constructor <;> linarith only [hi.1, hi.2]

lemma reads_single (i : Fin n) :
    Reads (Pi.single i 1 : Fin n → K) (fun [_] => Pi.single i 1) := by
  intro j
  simp only [Pi.single_apply]
  by_cases h : j = i
  · simpa only [ite_eq_left h] using Reads.one
  · simpa only [ite_eq_right h] using (Reads.zero : Reads (0 : K) 0)

def ce (x : K × KSph n) := (x.1, x.2.1)
def cp (a : K × (Fin (n+1) → K)) := (a.1, KSph.toSph a.2)

lemma reads_cproj {x} {a} {y : Hy (CY n)}
    (ha : a ∈ disc 0 (ce x)) (hy : Reads a y) :
    Reads (cp a) (cP y) ∧ Ev (y ∈ cD n) :=
  let ⟨hu, hb⟩ := reads_proj (x := x.2) (mem_kBall_prod.mp ha).2 hy.snd
  ⟨hy.fst.pair hu, hb⟩

lemma reads_cvec {fr co R} (h : IsCylFrame (sph n) fr co R)
    {v : Fin 3 → KSph n → Fin (n+1) → K}
    (hv : ∀ i {x} {u : Hy (sph n)}, Reads x u →
      Reads (v i x) (frD (sph n) fr i sph.incl u))
    (i : Fin 4) {x : K × KSph n} {u : Hy (cM n)} (hu : Reads x u) :
    Reads (Fin.cases (motive := fun _ => K × (Fin (n+1) → K))
      (1, 0) (fun j => (0, v j x.2)) i) (frD (cM n) R i cE u) := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cases_zero]
    refine (Reads.one.pair Reads.zero).congr (.of_forall ?_)
    intro _
    conv_rhs => arg 5; rw [← Prod.eta u]
    rw [h.frD_time (cm_cE _)]
    exact ((hasDerivAt_id' u.1).prodMk (hasDerivAt_const u.1 u.2.1)).deriv.symm
  | succ i =>
    rw [Fin.cases_succ]
    refine (Reads.zero.pair (hv i hu.snd)).congr (.of_forall ?_)
    intro _
    conv_rhs => arg 5; rw [← Prod.eta u]
    rw [h.frD_space (cm_cE _)]
    change _ = frD _ _ _ (fun x => (u.1, sph.incl x)) _
    rw [frD_prodMk _ cmAt_const (sph.cm_incl _), frD_const]

variable [KGeom]

lemma qTunnel :
    Tunnel qBridge (fun x => x.1) KSph.toSph sph.incl sph.toSph (belt 3) kQframe where
  ret := Ret.sphere 3
  compare := compare_sph qBridge.frame
  embed h := h
  proj := reads_proj
  vec i _ _ hu := (hu.basisAt (reads_single i)).congr (.of_forall (Qderiv_incl i _).symm)
  deriv _ _ _ := rfl
  realize _ _ := rfl

lemma rTunnel :
    Tunnel rBridge (fun x => x.1) KSph.toSph sph.incl sph.toSph (belt 2) kRframe where
  ret := Ret.sphere 2
  compare := compare_sph rBridge.frame
  embed h := h
  proj := reads_proj
  vec i _ _ hu := ((reads_single i).cross3 hu.ksph_val).congr (.of_forall (Rderiv_incl i _).symm)
  deriv _ _ _ := rfl
  realize _ _ := rfl

lemma eTunnel :
    Tunnel eBridge ce cp cE cP (cD 3) kEframe where
  ret := (Ret.sphere 3).withTime
  compare := compare_cyl ESU.isCylFrame
  embed h := h
  proj := reads_cproj
  vec := reads_cvec ESU.isCylFrame qTunnel.vec
  deriv _ _ _ := rfl
  realize _ _ := rfl

lemma bTunnel :
    Tunnel bBridge ce cp cE cP (cD 2) kBframe where
  ret := (Ret.sphere 2).withTime
  compare := compare_cyl BCyl.isCylFrame
  embed h := h
  proj := reads_cproj
  vec := reads_cvec BCyl.isCylFrame rTunnel.vec
  deriv _ _ _ := rfl
  realize _ _ := rfl

end

public theorem frame [KGeom] [TransferTheory] [FilterTheory] : KFrameTransfer :=
  ⟨qTunnel.law, rTunnel.law, eTunnel.law, bTunnel.law⟩

/-! ## Periodization

Two time shifts suffice; the blend formula agrees exactly on the
overlap for two choices of neighboring shifts. For smooth transfer,
use locally constant shifts, not differentiation of floor.
-/

namespace Blend

section
variable {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  {V X : Type} [AddCommGroup V] [Module k V]

def blend (l : k) (χ : k → k) (f : k × X → V) (x : X) (t : k) :=
  (1 - χ (t - 1)) • f (t, x) + χ (t - 1) • f (t - l, x)

lemma overlap {l : k} (hl : 3 < l) {χ : k → k} (h0 : ∀ ⦃a⦄, a ≤ 0 → χ a = 0)
    (h1 : ∀ ⦃a⦄, 1 ≤ a → χ a = 1) (I : k → Prop)
    (step : ∀ i j, I i → I j → i < j → j = i + 1 ∨ i + 2 ≤ j)
    (f : k × X → V) (x : X) (z : k) {i j} (hi : I i) (hj : I j)
    (ha : z - l*i ∈ Set.Icc (-1) (l+1)) (hb : z - l*j ∈ Set.Icc (-1) (l+1)) :
    blend l χ f x (z - l*i) = blend l χ f x (z - l*j) := by
  wlog h : i ≤ j generalizing i j
  · exact (this hj hi hb ha (le_of_not_ge h)).symm
  rcases h.eq_or_lt with rfl|h
  · rfl
  rcases step _ _ hi hj h with rfl|h
  · have he : z - l*(i+1) = (z - l*i) - l := by ring
    rw [blend, blend, h1 (by linarith only [hb.1, hl]), h0 (by linarith only [ha.2]), he,
        sub_self, zero_smul, zero_add, sub_zero, zero_smul, add_zero]
  · have hm := mul_le_mul_of_nonneg_left h (show (0:k) ≤ l by linarith only [hl])
    linarith only [hm, hb.1, ha.2, hl]

lemma floor_bound {l z a : k} (hl : 3 < l) (ha : a ≤ z/l) (hb : z/l < a+1) :
    z - l*a ∈ Set.Icc 0 l := by
  have hp : 0 < l := by linarith only [hl]
  constructor
  · linarith only [(le_div_iff₀ hp).mp ha]
  · linarith only [(div_lt_iff₀ hp).mp hb]

lemma wider {l t : k} (h : t ∈ Set.Icc 0 l) : t ∈ Set.Ioo (-1) (l+1) :=
  ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (lt_add_one _)⟩

end

variable {X V : Type}

local notation "L" => (2 * Real.pi)
local notation "LK" => (2 * K.pi)

lemma big : 3 < L := by linarith [Real.two_le_pi]

lemma residue (z : ℝ) : z - L*⌊z / L⌋ ∈ Set.Icc 0 L :=
  floor_bound big (Int.floor_le _) (Int.lt_floor_add_one _)

lemma realEq [AddCommGroup V] [Module ℝ V] (f : ℝ × X → V) (z : ℝ × X) (j : ℤ)
    (hj : z.1 - L*j ∈ Set.Icc (-1) (L+1)) :
    periodizeTime f z = blend L Real.smoothTransition f z.2 (z.1 - L*j) := by
  refine overlap big @Real.smoothTransition.zero_of_nonpos @Real.smoothTransition.one_of_one_le
    (fun x => ∃ i : ℤ, x = i) ?_ f z.2 z.1 ⟨_, rfl⟩ ⟨j,rfl⟩
      (Set.Ioo_subset_Icc_self (wider (residue _))) hj
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ h
  have hc : i < j := by exact_mod_cast h
  exact_mod_cast (show j = i+1 ∨ i+2 ≤ j by omega)

lemma period [AddCommGroup V] [Module ℝ V] (f : ℝ × X → V) (z : ℝ) (x : X) :
    periodizeTime f (z + L,x) = periodizeTime f (z,x) := by
  let i := ⌊z / L⌋
  have he : z + L - L*↑(i+1) = z - L*i := by push_cast; ring
  have hb : z + L - L*↑(i+1) ∈ Set.Icc (-1) (L+1) :=
    he.symm ▸ Set.Ioo_subset_Icc_self (wider (residue z))
  rw [realEq _ _ (i+1) hb]
  exact congrArg (blend L Real.smoothTransition f x) he

section
variable [Zoom]

lemma readsL : Reads LK L := (Reads.ofNat 2).mul .pi_const

lemma kbig : 3 < LK := lt_of_lt_of_le (show (3 : K) < 4 by norm_num)
  ((Reads.ofNat 4).le readsL (.of_forall (by intro _; linarith [Real.two_le_pi])))

def floorK (z : K) := (IntK.exists_floor (z / LK)).choose

lemma floorK_int (z) : IntK (floorK z) := (IntK.exists_floor (z / LK)).choose_spec.1

lemma kresidue (z : K) : z - LK*floorK z ∈ Set.Icc 0 LK :=
  let ⟨_, h, g⟩ := (IntK.exists_floor (z / LK)).choose_spec
  floor_bound kbig h g

variable [AddCommGroup V] [Module K V]

lemma kEq (f : K × X → V) (z : K × X) {j} (hi : IntK j)
    (hj : z.1 - LK*j ∈ Set.Icc (-1) (LK+1)) :
    kPeriodizeTime f z = blend LK K.smoothTransition f z.2 (z.1 - LK*j) := by
  refine overlap kbig (fun _ => K.smoothTransition.zero_of_nonpos)
    (fun _ => K.smoothTransition.one_of_one_le)
    IntK ?_ f z.2 z.1 (floorK_int _) hi (Set.Ioo_subset_Icc_self (wider (kresidue _))) hj
  intro i j hi hj h
  rcases (hi.add_one_le hj h).eq_or_lt with he|h
  · exact .inl he.symm
  · exact .inr (by simpa only [← one_add_one_eq_two, ← add_assoc] using
      (hi.add .one).add_one_le hj h)

lemma kperiod (f : K × X → V) (z : K) (x : X) {j} (hj : IntK j) :
    kPeriodizeTime f (z + LK*j,x) = kPeriodizeTime f (z,x) := by
  let i := floorK z
  have he : z + LK*j - LK*(i+j) = z - LK*i := by ring
  have hb := he.symm ▸ Set.Ioo_subset_Icc_self (wider (kresidue z))
  rw [kEq _ _ ((floorK_int _).add hj) hb]
  exact congrArg (blend LK K.smoothTransition f x) he

end

/-! ### Through representatives -/

section
variable [Zoom] {A : Type}

lemma shifts {t : K} {x : A} {j} (hj : IntK j) (Q : K × A → Prop)
    (h : ∀ i : K, IntK i → Q (t + LK*i, x)) :
    Q (t - LK*j, x) ∧ Q (t - LK*j - LK, x) :=
  ⟨by simpa only [sub_eq_add_neg, mul_neg] using h _ hj.neg,
   by rw [show t - LK*j - LK = t + LK*(-j-1) by ring]; exact h _ (hj.neg.sub .one)⟩

variable {U : Set (K × A)}

lemma inShifts (hc : ClosedPeriodTime U) {z} (hz : z ∈ U) {j} (hj : IntK j) :
    (z.1 - LK*j, z.2) ∈ U ∧ (z.1 - LK*j - LK, z.2) ∈ U :=
  shifts hj (· ∈ U) (hc _ _ hz)

lemma fixed {f : K × A → V} [AddCommGroup V] [Module K V] {z}
    (h : ∀ j, IntK j → f (z.1 + LK*j, z.2) = f z) :
    kPeriodizeTime f z = f z := by
  obtain ⟨h1,h2⟩ := shifts (floorK_int z.1) (fun x => f x = f z) h
  change blend LK K.smoothTransition f z.2 (z.1 - LK*floorK z.1) = _
  rw [blend,h1,h2,← add_smul,sub_add_cancel,one_smul]

lemma residue_ev {z : K} {u : Hy ℝ} (hu : Reads z u) {i : Hy ℤ}
    (hi : Reads (floorK z) (↑i)) :
    Ev (u - L*i ∈ Set.Ioo (-1) (L+1)) := by
  have hr := hu.sub (readsL.mul hi)
  exact (Reads.one.neg.ev_lt hr (wider (kresidue z)).1).and
    (hr.ev_lt (readsL.add .one) (wider (kresidue z)).2)

variable {S : Type} [Reps A X] [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V S] [AddCommGroup S] [Module ℝ S] [RepsCart V S]
  {f : K × A → V} {g : Hy (ℝ × X → S)}

lemma models (hm : ModelsOn f g U) (hc : ClosedPeriodTime U) :
    ModelsOn (kPeriodizeTime f) (periodizeTime g) U := by
  intro z hz u hu
  obtain ⟨ha,hb⟩ := inShifts hc hz (floorK_int z.1)
  obtain ⟨i, hi⟩ := floorK_int z.1
  have hr := hu.fst.sub (readsL.mul hi)
  have hw := (hr.sub .one).smoothTransition
  refine (((Reads.one.sub hw).smul (hm ha (hr.pair hu.snd))).add
    (hw.smul (hm hb ((hr.sub readsL).pair hu.snd)))).congr ?_
  exact (residue_ev hu.fst hi).mono fun h => (realEq _ _ _ (Set.Ioo_subset_Icc_self h)).symm

lemma models_fixed (hm : ModelsOn f g U) (hc : ClosedPeriodTime U)
    (hp : ∀ t x, (t, x) ∈ U → ∀ j, IntK j → f (t + LK*j, x) = f (t, x)) :
    ModelsOn f (periodizeTime g) U :=
  fun z hz _ hu => fixed (z := z) (hp _ _ hz) ▸ models hm hc hz hu

omit [Reps A X] in
lemma models_disk {U : Set (KV (n+1))} {f : KV (n+1) → V} {g : Hy (SmoothBranching.V (n+1) → S)}
    (hm : ModelsOn f g U) (hc : ClosedPeriodDisk U)
    (hp : ∀ t x, ktx t x ∈ U → ∀ j, IntK j → f (ktx (t + LK*j) x) = f (ktx t x)) :
    ModelsOn f (periodizeDisk g) U := by
  have hm' : ModelsOn (fun p : K × KV n => f (ktx p.1 p.2)) (fun p => g (tx p.1 p.2))
      {p | ktx p.1 p.2 ∈ U} :=
    fun _ hz _ hu => hm hz (hu.fst.ktx hu.snd)
  intro z hz u hu
  rw [← ktx_ksp z]
  exact models_fixed hm' hc hp (a := (z 0, ksp z))
    (show ktx (z 0) (ksp z) ∈ U by rwa [ktx_ksp]) ((hu.apply 0).pair hu.ksp)

variable [Arcs A] [KClose A] {r : ℝ}

omit [Reps A X] [Arcs A] in
lemma shift_mem {z z' : K × A} (h : z' ∈ kBall r z) (a : K) :
    (z'.1 - a, z'.2) ∈ kBall r (z.1 - a, z.2) := by
  obtain ⟨ht,hx⟩ := mem_kBall_prod.mp h
  refine mem_kBall_prod.mpr ⟨?_,hx⟩
  show High r ((z'.1 - a) - (z.1 - a))
  rwa [sub_sub_sub_cancel_right]

omit [Reps A X] [Arcs A] in
lemma thick_closed (hc : ClosedPeriodTime U) (r) : ClosedPeriodTime (kThick r U) := by
  rintro t x ⟨z,hz,h⟩ i hi
  refine ⟨_, hc _ _ hz i hi, ?_⟩
  simpa only [sub_neg_eq_add] using shift_mem h (-(LK*i))

lemma regular [ElemTheory] (hf : RegularZ r f U) (hc : ClosedPeriodTime U) (hr : 0 ≤ r) :
    RegularZ r (kPeriodizeTime f) U := by
  constructor
  · obtain ⟨_, hm⟩ := hf.lifts
    exact ⟨_, models hm (thick_closed hc _)⟩
  intro z hz
  let a := LK * floorK z.1
  obtain ⟨ha,hb⟩ := inShifts hc hz (floorK_int z.1)
  have ht : Hol (fun y => y.1 - a) (kBall r z) := Hol.id.fst.sub (.const a)
  have hw := (hol_smoothTransition _).comp (ht.sub (.const 1))
    (fun _ hy => kBall_anti hr (mem_kBall_prod.mp (shift_mem (shift_mem hy a) 1)).1)
  have h1 := (hf.hol _ ha).comp (ht.pair Hol.id.snd) (fun _ hy => shift_mem hy a)
  have h2 := (hf.hol _ hb).comp ((ht.sub (.const LK)).pair Hol.id.snd)
    (fun _ hy => shift_mem (shift_mem hy a) LK)
  refine ((((Hol.const 1).sub hw).smul h1).add (hw.smul h2)).congr fun y hy =>
    (kEq f y (floorK_int z.1) ?_).symm
  have hd : High 0 (y.1 - z.1) := (mem_kBall_prod.mp (kBall_anti hr hy)).1
  have hl := hd.abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at hl
  obtain ⟨h₁,h₂⟩ := kresidue z.1
  constructor <;> linarith only [hl.1, hl.2, h₁, h₂]

end

/-! ### Smooth raw fields -/

open Filter Topology

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

lemma localEq [TopologicalSpace X] (g : ℝ × X → S) {z : ℝ × X} {j : ℤ}
    (hj : z.1 - L*j ∈ Set.Ioo (-1) (L+1)) :
    periodizeTime g =ᶠ[𝓝 z] fun y => blend L Real.smoothTransition g y.2 (y.1 - L*j) := by
  have ht : ContinuousAt (fun y => y.1 - L*j) z := continuousAt_fst.sub continuousAt_const
  filter_upwards [ht.eventually (isOpen_Ioo.eventually_mem hj)] with y hy
  exact realEq g y j (Set.Ioo_subset_Icc_self hy)

lemma cm {g : ℝ × M → S} (hg : Cm (line ×ᵐ M) ∞ g) (h : Reg M ∞) :
    Cm (line ×ᵐ M) ∞ (periodizeTime g) := by
  intro z
  let a := L * ⌊z.1 / L⌋
  have ht : CmAt (line ×ᵐ M) ∞ (fun y => y.1 - a) z :=
    ((cd_fst reg_line).cm z).sub cmAt_const
  have hw := (ht.sub (cmAt_const (y := 1))).postcomp Real.smoothTransition.contDiff.contDiffAt
  have h1 := (hg _).comp z ((ht.cdAt line).prodMk (cd_snd h z))
  have h2 := (hg _).comp z (((ht.sub (cmAt_const (y := L))).cdAt line).prodMk (cd_snd h z))
  exact (((cmAt_const.sub hw).smul h1).add (hw.smul h2)).congr_of_eventuallyEq
    (localEq g (wider (residue z.1)))

lemma cont {g : ℝ × Y → S} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (periodizeTime g) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  let a := L * ⌊z.1 / L⌋
  have ht : ContDiff ℝ ∞ (fun y : ℝ × Y => y.1 - a) := contDiff_fst.sub contDiff_const
  have hw := Real.smoothTransition.contDiff.comp (ht.sub (contDiff_const (c := 1)))
  have h1 := hg.comp (ht.prodMk contDiff_snd)
  have h2 := hg.comp ((ht.sub (contDiff_const (c := L))).prodMk contDiff_snd)
  exact (((contDiff_const.sub hw).smul h1).add
    (hw.smul h2)).contDiffAt.congr_of_eventuallyEq (localEq g (wider (residue z.1)))

variable [Zoom]

def Jet (g : Hy (Y → S)) (y : Hy Y) : Prop :=
  ∀ k : ℕ, Ev (ContDiffAt ℝ k g y) ∧ Moderate (jnorm k g y)

section
open SmoothBranching.Extensions
variable {g h : Hy (Y → S)} {y : Hy Y}

lemma tame_jet {A : Type} [Reps A Y] {U : Set A} :
    TameZ g U ↔ ∀ a ∈ U, ∀ y : Hy Y, Reads a y → Jet g y :=
  ⟨fun ht _ ha _ hy k => ⟨(ht ha hy k).1, Tunnel.jbound k fun i _ => (ht ha hy i).2⟩,
    fun ht _ ha _ hy k =>
      let ⟨hc, hm⟩ := ht _ ha _ hy k
      ⟨hc, hm.of_bound (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (iteratedFDeriv_le_jnorm le_rfl)))⟩⟩

lemma Jet.congr (hg : Jet g y) (he : Ev (h =ᶠ[𝓝 y] g)) : Jet h y :=
  fun k =>
    let ⟨hc, hm⟩ := hg k
    ⟨(hc.and he).mono fun p => p.1.congr_of_eventuallyEq p.2,
      hm.of_bound (.of_le (.of_forall (jnorm_nonneg ..)) (he.mono fun hi => (jnorm_congr hi).le))⟩

lemma Jet.add (hg : Jet g y) (hh : Jet h y) : Jet (fun y => g y + h y) y :=
  fun k =>
    let ⟨hc, hm⟩ := hg k
    let ⟨hd, hn⟩ := hh k
    ⟨(hc.and hd).mono fun p => p.1.add p.2,
     (hm.add hn).of_bound (.of_le (.of_forall (jnorm_nonneg ..))
       ((hc.and hd).mono fun p => jnorm_add p.1 p.2))⟩

lemma Jet.smul {g : Hy (Y → ℝ)} (hg : Jet g y) (hh : Jet h y) :
    Jet (fun y => g y • h y) y :=
  fun k =>
    let ⟨hc, hm⟩ := hg k
    let ⟨hd, hn⟩ := hh k
    ⟨(hc.and hd).mono fun p => p.1.smul p.2,
     (((Moderate.const (2 ^ k)).mul hm).mul hn).of_bound (.of_le (.of_forall (jnorm_nonneg ..))
       ((hc.and hd).mono fun p => jnorm_smul p.1 p.2))⟩

lemma jet_clm {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {g : Hy (R → S)} (M : Y →L[ℝ] R) (hg : Jet g (M y)) :
    Jet (fun y => g (M y)) y :=
  fun k =>
    let ⟨hc, hm⟩ := hg k
    ⟨hc.mono fun hi => hi.comp y M.contDiff.contDiffAt,
     ((Moderate.const (max 1 ‖M‖ ^ k)).mul hm).of_bound (.of_le (.of_forall (jnorm_nonneg ..))
       (hc.mono fun hi => jnorm_comp_clm M hi))⟩

lemma jet_translate (a : Hy Y) (hg : Jet g (y + a)) : Jet (fun y => g (y + a)) y := by
  intro k
  simp only [jnorm_comp_add_right]
  exact ⟨(hg k).1.mono fun hi => hi.comp y (contDiffAt_id.add contDiffAt_const), (hg k).2⟩

lemma jet_compact {g : Y → S} (hg : ContDiff ℝ ∞ g)
    {D : Set Y} (hD : IsCompact D) (hy : Ev (y ∈ D)) : Jet (fun [_] => g) y := by
  intro k
  have hc := hg.of_le (show (k : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C, hb⟩ := (hD.image hc.continuous_jnorm).bddAbove
  exact ⟨.of_forall hc.contDiffAt, (Moderate.const C).of_bound
    (.of_le (.of_forall (jnorm_nonneg ..)) (hy.mono fun hi => hb ⟨_,hi,rfl⟩))⟩
end

lemma jet_shift {y : Hy (ℝ × Y)} {g : Hy (ℝ × Y → S)} (a : Hy ℝ)
    (hg : Jet g (y.1 - a, y.2)) : Jet (fun z => g (z.1 - a, z.2)) y := by
  have he [UIdx] (z : ℝ × Y) : (z.1 - a, z.2) = z + (-a, 0) :=
    Prod.ext (sub_eq_add_neg ..) (add_zero _).symm
  simp only [he] at hg ⊢
  exact jet_translate _ hg

lemma tame {A : Type} [Reps A Y] {g : Hy (ℝ × Y → S)} {U : Set (K × A)}
    (hg : TameZ g U) (hc : ClosedPeriodTime U) : TameZ (periodizeTime g) U := by
  rw [tame_jet] at hg ⊢
  intro z hz y hy
  obtain ⟨h1,h2⟩ := inShifts hc hz (floorK_int z.1)
  obtain ⟨i,hi⟩ := floorK_int z.1
  let a : Hy ℝ := L*i
  have he := residue_ev hy.fst hi
  have hr := hy.fst.sub (readsL.mul hi)
  have ha := hg _ h1 _ (hr.pair hy.snd)
  have hb := jet_shift (y := (y.1 - a,y.2)) L (hg _ h2 _ ((hr.sub readsL).pair hy.snd))
  have hw : ContDiff ℝ ∞ (fun t => Real.smoothTransition (t - 1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have u (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      Jet (fun z : ℝ × Y => f z.1) (y.1 - a, y.2) :=
    jet_clm (g := fun [_] => f) (ContinuousLinearMap.fst ℝ ℝ Y)
      (jet_compact hf isCompact_Icc (he.mono fun hi => Set.Ioo_subset_Icc_self hi))
  have j := ((u _ ((contDiff_const (c := 1)).sub hw)).smul ha).add ((u _ hw).smul hb)
  exact (jet_shift (y := y) a j).congr (he.mono fun h => localEq g h)

lemma tameDisk {g : Hy (SmoothBranching.V (n+1) → S)} {U : Set (KV (n+1))}
    (hg : TameZ g U) (hc : ClosedPeriodDisk U) : TameZ (periodizeDisk g) U := by
  rw [tame_jet] at hg ⊢
  have ht : TameZ (fun z => g (tx z.1 z.2)) {p : K × KV n | ktx p.1 p.2 ∈ U} :=
    tame_jet.mpr fun _ hz _ hy =>
      jet_clm (g := g) (txCLE n).toContinuousLinearMap (hg _ hz _ (hy.fst.ktx hy.snd))
  intro z hz y hy
  exact jet_clm (g := periodizeTime (fun z => g (tx z.1 z.2)))
    (txCLE n).symm.toContinuousLinearMap
    (tame_jet.mp (tame ht hc) (z 0, ksp z)
      (show ktx (z 0) (ksp z) ∈ U by rwa [ktx_ksp]) _ ((hy.apply 0).pair hy.ksp))

lemma closed_image {U : Set (K × KSph n)}
    (hc : ClosedPeriodTime U) : ClosedPeriodTime (ce '' U) := by
  rintro _ _ ⟨z, hz, he⟩ j hj
  exact ⟨_, hc _ _ hz j hj, congrArg (fun p => (p.1 + LK*j,p.2)) he⟩

end Blend

public theorem periodize [KGeom] [ElemTheory] : KPeriodize where
  kPeriodizeTime_eq := Blend.kEq
  periodizeTime_eq := Blend.realEq
  models_periodize := Blend.models
  regular_periodize := Blend.regular
  kPeriodizeTime_period := Blend.kperiod
  periodizeTime_period := Blend.period
  periodizeDisk_period g t x := by
    simpa only [periodizeDisk, tx_zero, sp_tx] using
      Blend.period (fun z => g (tx z.1 z.2)) t x
  cm_time := Blend.cm
  cont_time := Blend.cont
  cont_disk {n} := fun hg =>
    (Blend.cont (hg.comp (txCLE n).contDiff)).comp (txCLE n).symm.contDiff
  models_time := Blend.models_fixed
  models_disk := Blend.models_disk
  tame_time := Blend.tame
  tame_disk := Blend.tameDisk
  tame_e := fun h hc => by
    have ht := Blend.tame (eTunnel.tame_iff.mp h) (Blend.closed_image hc)
    exact eTunnel.tame_iff.mpr ht
  tame_b := fun h hc => by
    have ht := Blend.tame (bTunnel.tame_iff.mp h) (Blend.closed_image hc)
    exact bTunnel.tame_iff.mpr ht

end

public section

/- The projection instances from the bundled contract are useful for
ordinary TI. For assembly use the dedicated tactic; it sees only the
scoped providers (avoid simply opening the scope, which can introduce
TI cycles). -/

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.KmanCalc.frame
  SmoothBranching.ADS.KmanCalc.periodize

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KmanCalc
