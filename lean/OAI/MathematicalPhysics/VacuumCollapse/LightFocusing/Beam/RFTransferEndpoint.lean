module

public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Motion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignEgPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Change of variables for pseudodifferential operators via transport

Discharges `DeliveryAPI` assuming only `QTAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Motion
open SmoothBranching
open scoped Extensions.Matrix
open Function
open Set SmoothBranching.Micro SmoothBranching.Ultra Pack
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y]

/-!
## Symbol estimates under transport
-/

section
open SmoothBranching.Extensions

variable (i j : Disk Y) {I : Type} [Fintype I]
variable {b : Budget} {t : Hy ℝ}

open Classical

lemma periodic_sym {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → V 3 → E} (hc : ContDiff ℝ ∞ (uncurry f)) (hp : ∀ t, TPer (f t))
    (ht : Ev (t ∈ times)) :
    Symb b 1 0 0 (fun z => f t z.1) := by
  apply SymOn.position le_rfl (fun _ => .of_forall (hp _))
  intro x k _
  obtain ⟨C, hC⟩ := per_bound hc hp k
  exact JetAt.of_bound (.const C) (ht.mono fun h =>
    ⟨(slice_cd (hc.of_le (WithTop.coe_le_coe.mpr le_top)) _).contDiffAt, hC _ h _⟩)

private lemma dot_freq {f : Hy (PS 3 → V 3)}
    (hf : Symb b 1 0 0 f) :
    Symb b 1 0 1 (fun z => f z ⬝ᵥ z.2) := by
  have hv : Symb b 1 0 1 (fun z : PS 3 => z.2) := .frequency le_rfl
  exact SymOn.sum_apply (f := fun k z => f z k * z.2 k) fun k _ =>
    ((hf.apply k).mul (hv.apply k)).cong_order (zero_add _)

lemma gust_sym (ht : Ev (t ∈ times)) :
    Symb b 1 0 1 (gust i j I t) := by
  have h : Symb b 1 0 1 (action i j t) :=
    dot_freq (periodic_sym (wind_cd i j) (wind_per i j) ht)
  have hc := (h.map Complex.ofRealCLM).const_smul Complex.I
  exact (hc.smul (.const 1)).cong_order (add_zero _)

lemma carry_shift (ht : Ev (t ∈ times)) :
    Symb b 1 0 0 (fun z => (carry i j t z).1 - z.1) :=
  periodic_sym (f := fun t x => iso i j t x - x)
    ((iso_joint i j).sub contDiff_snd)
    (fun t x k => by simp only [iso_add, add_sub_add_right_eq_sub]) ht

lemma carried_freq (ht : Ev (t ∈ times)) :
    Symb b 1 0 1 (fun z => (carry i j t z).2) := by
  apply SymOn.pi
  intro k
  apply dot_freq (f := fun z => (jacIso j i t (iso i j t z.1))ᵀ k)
  apply periodic_sym (f := fun t x => (jacIso j i t (iso i j t x))ᵀ k) _ _ ht
  · exact contDiff_pi.mpr fun l =>
      ((jacIso_cd j i).comp (contDiff_fst.prodMk (iso_joint i j))).matrix_elem l k
  · intro t x l
    simp only [iso_add, jacIso_per _ _ _ _ l]

private lemma carry_bound (ht : Ev (t ∈ times)) (z : Hy (PS 3)) :
    brk (carry i j t z).2 ≲[b] brk z.2 := by
  have h := (carried_freq (b := b) i j ht).val z
  simp only [Real.rpow_one] at h
  exact .trans (.of_le (.of_forall (brk_pos _).le) (.of_forall (brk_le _)))
    ((one_bound_brk _).add (.mul_left (.const _) h))

lemma carry_same (ht : Ev (t ∈ times)) (z : Hy (PS 3)) :
    brk (carry i j t z).2 ≐[b] brk z.2 := by
  refine ⟨carry_bound i j ht z, ?_⟩
  simpa only [carry_inv] using carry_bound (b := b) j i ht (carry i j t z)

lemma carried {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℝ}
    {a : Hy (PS 3 → E)} (ha : Symb b 1 0 m a) (ht : Ev (t ∈ times)) :
    Symb b 1 0 m (a ∘ carry i j t) where
  periodic _ := ha.per.mono fun hp ξ x k => by
    simp only [comp_apply, carry_add]
    exact hp _ _ _
  jetAt z _ k hk := by
    have hs := carry_same (b := b) i j ht z
    refine (ha.test (w := carry i j t ∘ symZoom 1 0 z)
      trivial hk (.of_forall (by intro; rw [comp_apply, symZoom_zero])) ?_ ?_).mono (brk_pow_same hs _).1
    · have f := carry_shift (b := b) i j ht
      have h := (f.jet z k hk).sub (.const (f.val z))
      have g : JetAt b k 1 (fun x : PS 3 => x) 0 := .id (.const _)
      simp only [neg_zero, Real.rpow_zero] at h ⊢
      refine (h.add g.fst).congr (.of_forall (.of_forall fun v => ?_))
      simp only [comp_apply, symZoom, zoom, neg_zero, Real.rpow_zero, one_smul]
      abel
    · have f := carried_freq (b := b) i j ht
      exact ((f.jet z k hk).sub (.const (f.val z))).mono (brk_pow_same hs _).2

end

/-!
## Families of symbols

Varying smoothly (locally) and uniformly symbol bounded on times.
-/

section

open Classical MeasureTheory

abbrev Family (I J : Type) := ℝ → MSym 3 I J

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

structure Fleet (b : Budget) (m : ℝ) (f : Hy (Family I J)) : Prop where
  cd (k : ℕ) : Ev (ContDiff ℝ k (uncurry f))
  sym (t : Hy ℝ) (ht : Ev (t ∈ times)) : Symb b 1 0 m (f t)

variable (i j : Disk Y) {b : Budget} {m l : ℝ} {f g : Hy (Family I J)}

namespace Fleet

lemma zero : Fleet (I := I) (J := J) b m 0 :=
  ⟨fun _ => .of_forall contDiff_const, fun _ _ => .zero⟩

lemma const {a : Hy (MSym 3 I J)} (ha : Symb b 1 0 m a) :
    Fleet b m (fun _ => a) :=
  ⟨fun _ => (ha.cd le_top).mono fun h => h.comp contDiff_snd, fun _ _ => ha⟩

lemma gusts : Fleet b 1 (gust i j I) :=
  ⟨fun _ => .of_forall ((gust_cd ..).of_le (WithTop.coe_le_coe.mpr le_top)),
   fun _ ht => gust_sym i j ht⟩

lemma mono (hf : Fleet b m f) (h : m ≤ l) : Fleet b l f :=
  ⟨hf.cd, fun t ht => (hf.sym t ht).mono_order h⟩

lemma add (hf : Fleet b m f) (hg : Fleet b m g) : Fleet b m (f + g) :=
  ⟨fun k => ((hf.cd k).and (hg.cd k)).mono fun h => h.1.add h.2,
   fun t ht => (hf.sym t ht).add (hg.sym t ht)⟩

lemma sub (hf : Fleet b m f) (hg : Fleet b m g) : Fleet b m (f - g) :=
  ⟨fun k => ((hf.cd k).and (hg.cd k)).mono fun h => h.1.sub h.2,
   fun t ht => (hf.sym t ht).sub (hg.sym t ht)⟩

lemma aboard (hf : Fleet b m f) : Fleet b m (fun t => f t ∘ carry i j t) :=
  ⟨fun k => (hf.cd k).mono fun h =>
      h.comp (contDiff_fst.prodMk ((carry_cd ..).of_le (WithTop.coe_le_coe.mpr le_top))),
    fun t ht => carried i j (hf.sym t ht) ht⟩

private lemma pzs_joint {a : Family I J} {k : ℕ}
    (ha : ContDiff ℝ k (uncurry a)) (l : List (PhaseDir 3)) {h : ℕ}
    (hh : h + l.length ≤ k) :
    ContDiff ℝ h (uncurry fun t => pzs l (a t)) := by
  induction l generalizing h with
  | nil => exact ha.of_le (by exact_mod_cast (show h ≤ k by simpa using hh))
  | cons d l ih =>
    exact spatial_cd (ih (h := h+1) (by simp only [List.length_cons] at hh; omega))
      (by simp) (phaseVec d)

lemma mix {p : Hy (Family J K)} (hp : Fleet b l p) (hf : Fleet b m f)
    (σ : Mix) (d : ℕ) :
    Fleet b (l + m - d) (fun t => mixTerm σ d (p t) (f t)) where
  sym t ht := ((hp.sym t ht).mixTerm (hf.sym t ht) σ d).cong_order (by simp)
  cd k := by
    filter_upwards [hp.cd (k+2*d), hf.cd (k+2*d)] with _ ap af
    change ContDiff ℝ k (fun x : ℝ × PS 3 => mixTerm σ d (p x.1) (f x.1) x.2)
    simp only [mixTerm_eq]
    apply ContDiff.const_smul
    refine ContDiff.sum fun u _ => ?_
    apply ContDiff.const_smul
    have hl := pzs_joint ap u.left (Nat.add_le_add_left u.left_le k)
    have hr := pzs_joint af u.right (Nat.add_le_add_left u.right_le k)
    change ContDiff ℝ k (fun x : ℝ × PS 3 => fun k j => pzs u.left (p x.1) x.2 k j) at hl
    change ContDiff ℝ k (fun x : ℝ × PS 3 => fun j i => pzs u.right (f x.1) x.2 j i) at hr
    refine contDiff_pi.mpr fun k => contDiff_pi.mpr fun i => ?_
    exact ContDiff.sum fun j _ => (contDiff_pi.mp (contDiff_pi.mp hl k) j).mul
      (contDiff_pi.mp (contDiff_pi.mp hr j) i)

end Fleet

def primitive (a : Family I J) : Family I J :=
  fun t z => ∫ s in (0:ℝ)..t, a s z

private lemma primitive_eq (a : Family I J) (t z) :
    primitive a t z = t • ∫ s in times, a (t*s) z := by
  unfold primitive times
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.smul_integral_comp_mul_left (fun s => a s z), mul_zero, mul_one]

private lemma times_mul {s t : ℝ} (hs : s ∈ times) (ht : t ∈ times) : s*t ∈ times :=
  ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩

lemma Fleet.integrated (hf : Fleet b m f) : Fleet b m (primitive f) where
  cd k := (hf.cd k).mono fun h => by
    change ContDiff ℝ k (fun x : ℝ × PS 3 => primitive f x.1 x.2)
    simp only [primitive_eq]
    refine contDiff_fst.smul (contDiff_iff_contDiffAt.mpr fun x =>
      contDiffAt_setIntegral_compact isCompact_Icc (fun s _ =>
        (h.comp ((contDiff_fst.fst.mul contDiff_snd).prodMk contDiff_fst.snd)).contDiffAt)
        (by simp))
  sym t ht := by
    constructor
    · have hp : Ev (∀ s ∈ times, ∀ ξ, TPer fun x => f s (x, ξ)) :=
        ev_forall.mpr fun s => ev_imp.mpr fun hs => (hf.sym s hs).per
      intro _
      filter_upwards [hp, ht] with _ hp ht ξ x l
      simp only [primitive_eq]
      exact congrArg _ (setIntegral_congr_fun measurableSet_Icc
        (fun s hs => hp _ (times_mul ht hs) ξ x l))
    · intro z _ k hk
      have h : JetAt b k (brk z.2 ^ m * volume.real times)
          (fun x => ∫ s in times, f (t*s) (symZoom 1 0 z x)) 0 := by
        refine JetAt.setIntegral_compact' (.of_forall (fun [_] => isCompact_Icc)) ?_ ?_
        · exact fun s _ => (hf.cd k).mono fun h =>
            (h.comp ((contDiff_const.mul contDiff_snd).prodMk
              ((symZoom_cd ..).comp contDiff_fst))).contDiffAt
        · exact fun s hs => (hf.sym _ ((ht.and hs).mono fun p => times_mul p.1 p.2)).jet z k hk
      have hb : t ≲[b] 1 := .of_le (ht.mono fun h => h.1) (ht.mono fun h => h.2)
      have hv : volume.real times = 1 := by simp [times]
      simpa only [primitive_eq, hv, one_mul, mul_one] using h.const_smul hb

def carriedIntegral (f : Family I J) : Family I J :=
  fun t => primitive (fun s => f s ∘ carry j i s) t ∘ carry i j t

/-- A fleet confined to the transport of S. -/
structure Convoy (i j : Disk Y) (b : Budget) (m : ℝ) (S : Hy (Set (PS 3)))
    (f : Hy (Family I J)) : Prop extends Fleet b m f where
  ts : Ev (∀ t, tsupport (f t) ⊆ carry i j t ⁻¹' S)

namespace Convoy
variable {S : Hy (Set (PS 3))}

lemma start {a : Hy (MSym 3 I J)} (ha : Symb b 1 0 m a) :
    Convoy i j b m (tsupport a) (fun t => a ∘ carry i j t) :=
  ⟨(Fleet.const ha).aboard i j, .of_forall fun t =>
    tsupport_comp_subset_preimage _ (slice_cd (carry_cd i j) t).continuous⟩

variable {i j}

lemma zero : Convoy (I := I) (J := J) i j b m S 0 :=
  ⟨.zero, .of_forall fun _ => by simp⟩

lemma add (hf : Convoy i j b m S f) (hg : Convoy i j b m S g) :
    Convoy i j b m S (f + g) :=
  ⟨hf.toFleet.add hg.toFleet, (hf.ts.and hg.ts).mono fun h t =>
    (tsupport_add ..).trans (union_subset (h.1 t) (h.2 t))⟩

lemma mono (hf : Convoy i j b m S f) (h : m ≤ l) : Convoy i j b l S f :=
  ⟨hf.toFleet.mono h, hf.ts⟩

lemma sum {α : Type*} {s : Finset α} {u : Hy (α → Family I J)}
    (h : ∀ k ∈ s, Convoy i j b m S (u k)) : Convoy i j b m S (∑ k ∈ s, u k) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun l hl => h l (by simp [hl]))

lemma br (hf : Convoy i j b m S f) (d : ℕ) :
    Convoy i j b (1 + m - d) S (fun t => bracket i j d t (f t)) where
  toFleet := ((Fleet.gusts ..).mix hf.toFleet _ d).sub
    ((hf.toFleet.mix (.gusts ..) _ d).mono (by linarith))
  ts := hf.ts.mono fun h t => (tsupport_sub ..).trans
    ((union_subset ((tsupport_mix ..).trans inter_subset_right)
      ((tsupport_mix ..).trans inter_subset_left)).trans (h t))

lemma integrated (hf : Convoy i j b m S f) (hS : Ev (IsClosed S)) :
    Convoy i j b m S (carriedIntegral i j f) where
  toFleet := (hf.toFleet.aboard j i).integrated.aboard i j
  ts := by
    filter_upwards [hf.ts, hS] with _ h hc t
    apply closure_minimal _ (hc.preimage (slice_cd (carry_cd ..) t).continuous)
    intro z hz
    by_contra hnt
    have e (s) : f s (carry j i s (carry i j t z)) = 0 :=
      image_eq_zero_of_notMem_tsupport (mt (@h s _) (by rwa [mem_preimage, carry_inv]))
    apply hz
    simp [carriedIntegral, primitive, e]

end Convoy

end

/-!
## Transport iteration

Starting from an exact symbolic solution of the transport
equation, add symbol corrections of lower degree, so the quantized
family solves the operator commutator evolution up to any target
negative order. Keep support in the moving region.
-/

section

open Classical

variable (i j : Disk Y) {I J : Type} [Fintype I] [Fintype J]

/-- Exact transport equation with source. -/
def Transport (f s : Family I J) : Prop :=
  ∀ t z, HasDerivAt (fun u => f u (carry j i u z)) (s t (carry j i t z)) t

lemma transport_const (a : MSym 3 I J) :
    Transport i j (fun t => a ∘ carry i j t) 0 := by
  intro t z
  simp only [comp_apply, carry_inv]
  exact hasDerivAt_const _ _

lemma transport_integral {s : Family I J} (hs : Continuous (uncurry s)) :
    Transport i j (carriedIntegral i j s) s := by
  intro t z
  have hc : Continuous fun u => s u (carry j i u z) :=
    hs.comp (continuous_id.prodMk
      ((carry_cd ..).continuous.comp (continuous_id.prodMk continuous_const)))
  simp only [carriedIntegral, comp_apply, carry_inv]
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

def quant (f : Family I J) (t : ℝ) : FOp 3 I J := qt 0 (f t)

lemma transport_quant {f s : Family I J} (hf : ContDiff ℝ 1 (uncurry f))
    (h : Transport i j f s) :
    EntryDerivOn times (quant f) (fun t => quant s t + qt 0 (bracket i j 1 t (f t))) := by
  have hd := hf.differentiable one_ne_zero
  have e (t) : s t + bracket i j 1 t (f t) = dt f t := by
    funext z
    have he := (h t (carry i j t z)).unique (graph_has hd (carry_reverse_has ..))
    rw [carry_inv, map_neg] at he
    rw [Pi.add_apply, bracket_one, he]
    abel
  intro q p t ht
  simp only [quant, ← map_add, e]
  exact qt_param_deriv isPreconnected_Icc hf.continuous.continuousOn
    (dt_cd (n := 0) hf (by simp)).continuous.continuousOn
    (fun _ _ _ => (dt_has hd ..).hasDerivWithinAt) ht _ _ _

def comm (t : ℝ) (A : FOp 3 I J) :=
  gen i j t ∘ₗ A - A ∘ₗ gen i j t

/-- Approximate Heisenberg equation with source. -/
def March (b : Budget) (r : ℝ) (f s : Hy (Family I J)) : Prop :=
  ∃ R : Hy (ℝ → FOp 3 I J), OrdOn b r times R ∧
    Ev (EntryDerivOn times (quant f)
      (fun t => comm i j t (quant f t) + quant s t + R t))

variable {i j} {b : Budget} {m r : ℝ} {f g s e : Hy (Family I J)}

lemma March.correct (hf : March i j b r f (s - e)) (hg : March i j b r g e) :
    March i j b r (f + g) s := by
  obtain ⟨R, hR, hf⟩ := hf
  obtain ⟨S, hS, hg⟩ := hg
  refine ⟨R + S, fun t ht => (hR t ht).add (hS t ht), ?_⟩
  filter_upwards [hf, hg] with _ hf hg
  convert hf.add hg using 1
  · funext t
    exact map_add (qt 0) _ _
  · funext t
    simp only [quant, Pi.add_apply, Pi.sub_apply, map_add, map_sub, comm,
      LinearMap.comp_add, LinearMap.add_comp]
    abel

variable [QTAPI]

lemma Fleet.ord (hf : Fleet b m f) : OrdOn b m times (quant f) :=
  fun t ht => (hf.sym t ht).qt_order .standard 0

lemma March.stop (hs : Fleet b m s) (hm : m ≤ r) :
    March i j b r 0 s := by
  refine ⟨-(quant s), fun t ht => (hs.ord t ht).neg.mono_order hm, .of_forall ?_⟩
  intro _ q p t ht
  simp [comm, quant]
  exact (hasDerivAt_const _ _).hasDerivWithinAt

variable {S : Hy (Set (PS 3))}

/-- Exact transport implies quantized transport with an extra source of lower order. -/
lemma March.step (hf : Convoy i j b m S f) (h : Ev (Transport i j f s)) (r : ℝ) :
    ∃ w : Hy (Family I J), Convoy i j b (m-1) S w ∧ March i j b r f (s - w) := by
  obtain ⟨N, hN, hr⟩ := QTGood.standard.exists_deep (1+m) r 2
  let w : Hy (Family I J) := ∑ k ∈ Finset.Ico 2 N, fun t => bracket i j k t (f t)
  refine ⟨w, Convoy.sum (fun k hk => (hf.br k).mono ?_), ?_⟩
  · have : (2:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    linarith
  refine ⟨fun t => qt 0 (bracket i j 1 t (f t) + w t) - comm i j t (quant f t), ?_, ?_⟩
  · intro t ht
    have a := hf.sym t ht
    have l := (QTAPI.qt_comp (gust_sym i j ht) a .standard 0 0 0 N).mono_order hr
    rw [add_comm 1] at hr
    have u := (QTAPI.qt_comp a (gust_sym i j ht) .standard 0 0 0 N).mono_order hr
    refine (u.sub l).congr (.of_forall ?_)
    intro
    have eq : bracket i j 1 t (f t) + w t =
        ∑ k ∈ Finset.range N, bracket i j k t (f t) := by
      simp only [w, Finset.sum_apply]
      rw [← Finset.sum_range_add_sum_Ico _ hN]
      simp [Finset.sum_range_succ, bracket_zero]
    dsimp only
    rw [eq]
    simp only [quant, comm, gen, bracket, Finset.sum_sub_distrib, map_sub]
    abel
  · filter_upwards [hf.cd 1, h] with _ hc h
    rw [Nat.cast_one] at hc
    convert transport_quant i j hc h using 1
    funext t
    simp only [quant, Pi.sub_apply, map_sub, map_add]
    abel

lemma March.solve (hs : Convoy i j b m S s) (hS : Ev (IsClosed S)) (r : ℝ) :
    ∃ f : Hy (Family I J), Convoy i j b m S f ∧ Ev (f 0 = 0) ∧ March i j b r f s := by
  obtain ⟨k, hk⟩ := exists_nat_ge (m-r)
  induction k generalizing m s with
  | zero =>
    rw [Nat.cast_zero, sub_nonpos] at hk
    exact ⟨0, .zero, .of_forall rfl, .stop hs.toFleet hk⟩
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    have ha := hs.integrated hS
    obtain ⟨w, hw, hw'⟩ := step ha
      ((hs.cd 0).mono fun hc => transport_integral i j hc.continuous) r
    obtain ⟨g, hg, hz, hg'⟩ := ih hw (by linarith)
    refine ⟨_, ha.add (hg.mono (by linarith)), hz.mono fun hz => ?_, hw'.correct hg'⟩
    rw [Pi.add_apply, hz, add_zero]
    funext z
    simp [carriedIntegral, primitive]

lemma March.picard {a : Hy (MSym 3 I J)} (ha : Symb b 1 0 m a) (i j : Disk Y) (r : ℝ) :
    ∃ f : Hy (Family I J), Convoy i j b m (tsupport a) f ∧ Ev (f 0 = a) ∧
      Symb b 1 0 (m-1) (f 1 - a ∘ jumpP i j) ∧ March i j b r f 0 := by
  have hf := Convoy.start i j ha
  obtain ⟨w, hw, hw'⟩ := step hf (.of_forall (transport_const i j _)) r
  obtain ⟨g, hg, hz, hg'⟩ := solve hw (.of_forall (isClosed_tsupport _)) r
  refine ⟨_, hf.add (hg.mono (by linarith)), hz.mono fun hz => ?_, ?_, hw'.correct hg'⟩
  · rw [Pi.add_apply, hz, add_zero]
    funext z
    simp [carry_zero]
  · simpa only [Pi.add_apply, carry_one, add_sub_cancel_left]
      using hg.sym 1 (.of_forall ⟨zero_le_one, le_rfl⟩)

end

/-!
## Controlling the Egorov remainder by differentiation
-/

section

variable (i j : Disk Y) {I J : Type}
variable {b : Budget} {m r : ℝ} {A R : Hy (ℝ → FOp 3 I J)}

lemma mem0 : 0 ∈ times := ⟨le_rfl, zero_le_one⟩
lemma mem1 : 1 ∈ times := ⟨zero_le_one, le_rfl⟩

/-- Integrating an operator estimate (MVT). A itself needs only be
of *some* order, to allow passing from finite tests. -/
lemma endpoint (ha : OrdOn b m times A) (hr : OrdOn b r times R)
    (hd : Ev (EntryDerivOn times A R)) : OrdOp b r (A 1 - A 0) := by
  intro s
  obtain ⟨C, hc, hn, hR⟩ := hr.uniform (s+r) s le_rfl
  refine ⟨C, hc, ?_⟩
  filter_upwards [hn, hR, ha.maps_from (s+r), hd] with _ hn hR ha hd
  refine ⟨hn, ?_⟩
  intro x e hx
  refine .of_tendsto (hx.fits.tendsto_proj.map
    ((ha.maps mem1).sub (ha.maps mem0))).tendsto (.of_forall fun S => ?_)
  simpa only [LinearMap.sub_apply, sub_zero, abs_one, mul_one] using
    (hd.apFin (.proj_finset S x)).mean (convex_Icc ..) (fun _ ht =>
      (hR _ ht).ap (hx.proj S)) mem0 mem1

variable [Fintype I] [Fintype J]

lemma pull_ord : OrdOn b 0 times (pull (I := I) i j) := by
  intro t ht s
  obtain ⟨C, hc⟩ := bd_pull (I := I) i j s
  exact ⟨C, .const _, ht.mono fun h => by rw [add_zero]; exact hc _ h⟩

lemma delivery_ord : OrdOp b 0 (deliver (I := I) i j) := by
  simpa only [pull_one] using pull_ord (b := b) (I := I) i j 1 (.of_forall mem1)

variable [QTAPI]

lemma gen_ord : OrdOn b 1 times (gen (I := I) i j) :=
  Fleet.ord (.gusts i j)

omit [QTAPI] in
lemma sandwich_ord (ha : OrdOn b m times A) :
    OrdOn b m times (fun t => pull i j t ∘ₗ A t ∘ₗ pull j i t) :=
  fun t ht => ((pull_ord i j t ht).comp ((ha t ht).comp (pull_ord j i t ht))).cong_order (by simp)

lemma sandwich_deriv (ha : OrdOn b m times A) (hr : OrdOn b r times R)
    (hd : Ev (EntryDerivOn times A (fun t => comm i j t (A t) + R t))) :
    Ev (EntryDerivOn times (fun t => pull j i t ∘ₗ A t ∘ₗ pull i j t)
      (fun t => pull j i t ∘ₗ R t ∘ₗ pull i j t)) := by
  have hc : Ev (Convex ℝ times) := .of_forall (fun [_] => convex_Icc ..)
  have k : OrdOn b (max (1+m) r) times (fun t => gen i j t ∘ₗ A t + R t) :=
    fun t ht => (((gen_ord i j t ht).comp (ha t ht)).mono_order (le_max_left ..)).add
      ((hr t ht).mono_order (le_max_right ..))
  have ha' : OrdOn b (max (1+m) r) times (fun t => comm i j t (A t) + R t) := by
    simp only [comm, sub_add_eq_add_sub]
    exact fun t ht => (k t ht).sub (((ha t ht).comp (gen_ord i j t ht)).mono_order
      ((add_comm ..).le.trans (le_max_left ..)))
  have d : Ev (EntryDerivOn times (fun t => A t ∘ₗ pull i j t)
      (fun t => (gen i j t ∘ₗ A t + R t) ∘ₗ pull i j t)) := by
    have d := ha.comp_deriv ha' (pull_ord i j)
      (fun t ht => (gen_ord i j t ht).comp (pull_ord i j t ht))
      hc hd (.of_forall (fun [_] => pull_entry i j))
    simpa -implicitDefEqProofs only [comm, sub_add_eq_add_sub, LinearMap.sub_comp,
      LinearMap.comp_assoc, add_sub_cancel_right] using d
  have d' := (pull_ord j i).comp_deriv
    (fun t ht => ((pull_ord j i t ht).comp (gen_ord i j t ht)).neg)
    (fun t ht => (ha t ht).comp (pull_ord i j t ht))
    (fun t ht => (k t ht).comp (pull_ord i j t ht))
    hc (.of_forall (fun [_] => reverse_entry i j)) d
  simpa -implicitDefEqProofs only [LinearMap.neg_comp, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.comp_assoc, neg_add_cancel_left] using d'

lemma sandwich_est (ha : OrdOn b m times A) (hr : OrdOn b r times R)
    (hd : Ev (EntryDerivOn times A (fun t => comm i j t (A t) + R t))) :
    OrdOp b r (deliver i j ∘ₗ A 0 ∘ₗ deliver j i - A 1) := by
  have h := endpoint (sandwich_ord j i ha) (sandwich_ord j i hr)
    (sandwich_deriv i j ha hr hd)
  simp only [pull_zero, LinearMap.comp_id, LinearMap.id_comp] at h
  have k := (pull_ord i j 1 (.of_forall mem1)).comp
    (h.sub_symm.comp (pull_ord j i 1 (.of_forall mem1)))
  rw [add_zero, zero_add] at k
  simp only [← pull_one]
  apply k.congr_fits
  intro s
  filter_upwards [ha.maps_from s] with _ h x hx
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, pull_inv i j mem1 hx,
    pull_inv i j mem1 ((h.maps mem1).ap hx)]

/-- Symbol of a conjugated operator, to arbitrary order, with support. -/
lemma egorov {a : Hy (MSym 3 I J)} (ha : Symb b 1 0 m a) (r : ℝ) :
    ∃ c : Hy (MSym 3 I J), Symb b 1 0 m c ∧
      Ev (tsupport c ⊆ jumpP i j ⁻¹' tsupport a) ∧
      Symb b 1 0 (m-1) (c - a ∘ jumpP i j) ∧
      OrdOp b r (deliver i j ∘ₗ qt 0 a ∘ₗ deliver j i - qt 0 c) := by
  obtain ⟨f, hf, hz, hl, R, hr, hd⟩ := March.picard ha i j r
  refine ⟨f 1, hf.sym 1 (.of_forall mem1), hf.ts.mono (fun h => h 1), hl, ?_⟩
  refine (sandwich_est i j hf.toFleet.ord hr ?_).congr (hz.mono fun h => ?_)
  · simpa only [quant, Pi.zero_apply, map_zero, add_zero] using hd
  · simp only [quant, h]

variable {T : Hy (FOp 3 I J)}

lemma zone {s : Hy (Set (PS 3))} (h : PZone b m s T) :
    PZone b m (jumpP i j ⁻¹' s) (deliver i j ∘ₗ T ∘ₗ deliver j i) := by
  intro r
  obtain ⟨a, ha, hs, hu⟩ := h r
  obtain ⟨c, hc, hz, _, he⟩ := egorov i j ha r
  have hv := (delivery_ord i j).comp (hu.comp (delivery_ord j i))
  simp only [zero_add, add_zero, LinearMap.sub_comp, LinearMap.comp_sub] at hv
  exact ⟨c, hc, (hz.and hs).mono (fun p => p.1.trans (preimage_mono p.2)), hv.sub_trans he⟩

lemma leading {a : Hy (MSym 3 I J)} (h : Leading b m T a) :
    Leading b m (deliver i j ∘ₗ T ∘ₗ deliver j i) (a ∘ jumpP i j) := by
  have hu := (zone i j h.sub_qt.pzone).std
  simp only [LinearMap.sub_comp, LinearMap.comp_sub] at hu
  refine Leading.perturb (Leading.of_approx ?_) hu
  intro r
  obtain ⟨c, hc, _, hl, he⟩ := egorov i j h.sym r
  exact ⟨_, (hc.leading 0).change_sym hl, he⟩

end

end Motion
end

public section

open SmoothBranching Beam SmoothBranching.Micro Beam.Motion

theorem deliveryAPI [QTAPI] : DeliveryAPI where
  deliver_maps i j s := by rw [← pull_one]; exact pull_maps i j mem1 s
  deliver_vanalyze i j _ hc hp := by rw [← pull_one]; exact pull_vanalyze i j 1 hc hp
  vsynth_deliver i j _ hx := by rw [← pull_one]; exact vsynth_pull i j mem1 hx
  deliver_inv i j _ _ hx := by simp only [← pull_one]; exact pull_inv i j mem1 hx
  deliver_self i := by rw [← pull_one]; exact pull_self i 1
  adj_deliver i j _ _ hx := by simp only [← pull_one]; exact adj_pull i j mem1 hx
  deliver_real i j x := by rw [← pull_one]; exact pull_real i j 1 x
  pzone_deliver h i j := Motion.zone i j h
  leading_deliver h i j := Motion.leading i j h

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.deliveryAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
