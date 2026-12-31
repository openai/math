module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Toll.Ring

/-!
# Textures

Coefficient and other pointwise estimates used in the stability argument.

All include global smoothness (`Fine`), with estimates on the slab.
We will have linear classes throughout. See `Tube.Ply`.

* `mint B k A`: bounded by A (up to budget B), through k derivatives.
* `firm k`: through k uniformly bounded.
* `Evenly k v`: power bound through k.
* `Thin d v`: narrow localization, will give d powers
  upon paying one order of integration.
* Single-sheet wave summation: `Singing` hypotheses,
  `Singing.buzz_slide` etc for the sum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability

open Size.Extensions
open scoped Toll.Ring Toll.Tactic FilterAll RealArith Ultra.Grow

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Filter Topology
open scoped ContDiff FastInstances FastInstances.Normed Fleet

open Toll

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable {B : Budget} {A D : Hy ℝ}
  {j k : ℕ} {f g : HF E}

/-! ## Through a number of derivatives -/

variable [Setup]

def sheer (B : Budget) (A : Hy ℝ) : Ply where
  fits f := ∀ ⦃x : Hy (V 4)⦄, Ev (x ∈ slab) → ‖f x‖ ≲[B] A
  gather := {
    zero := by intro _ _; simp only [Pi.zero_apply, norm_zero]; ugrow []
    add hf hg _ hx := by
      simp only [Pi.add_apply]
      vgrow [hf hx, hg hx]
    congr hf e _ hx := .trans (.of_ev_eq (filter_all _ => congrArg norm (congrFun (¡e).symm _))) (hf hx) }
  map h hf x hx := by
    have hh := hf hx
    have le := h.tubeCL.le_opNorm
    change ‖h.tubeCL _‖ ≲[B] A
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le _)))
      (by ugrow [hh])

def mint (B : Budget) (k : ℕ) (A : Hy ℝ) : Ply :=
  Ply.jets k (fun _ => sheer B A)

lemma mint_mul :
    (mint B k A).MulTo (mint B k D) (mint B k (A*D)) := by
  refine Ply.jets_mul (fun _ _ _ => fun h hf hg => fun {_} hx => ?_)
  have le := h.toContinuousBilinearMap.le_opNorm₂
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le _ _)))
    (by ugrow [hf hx, hg hx])

lemma mint_relax (h : A ≲[B] D) (hk : j ≤ k) :
    (mint B k A).To (mint B j D) :=
  fun hf => ⟨hf.fine, fun l hl _ hx => (hf.est l (hl.trans hk) hx).trans h⟩

abbrev firm (k : ℕ) : Ply := mint Budget.base k 1

lemma mint_times_firm : (mint B k A).MulTo (firm k) (mint B k A) := by
  refine fun h f g => mint_relax (A := A*1) (by simp only [mul_one]; exact .refl _)
    le_rfl (mint_mul h f ⟨g.fine, fun l hl _ hx => ?_⟩)
  exact B.of_bound (Budget.bound_base.mp (g.est l hl hx))

@[toll_rule]
lemma mintTimesFirm : Times (mint B k A).basket (firm k).basket (mint B k A).basket :=
  Ply.MulTo.rule mint_times_firm

lemma mint_pd (i : Fin 4) (hk : j < k) (hf : (mint B k A).fits f) :
    (mint B j A).fits (pd i f) :=
  hf.diff [i] hk

lemma mint_parts (hk : j < k) (hf : (mint B k A).fits f) :
    (mint B j A).fits (CEFE.parts f) :=
  .pi (fun i => mint_pd i hk hf)

/-- Through k at size v. -/
abbrev Evenly (k : ℕ) (v : ℝ) : HF E → Prop := (mint loss k (w^v)).fits

variable {v v' : ℝ}

lemma firm_even : (firm k).To (mint loss k (w ^ (0:ℝ))) :=
  fun hf => ⟨hf.fine, fun l hl _ hx => by
    simp only [Real.rpow_zero]
    exact loss.of_bound (Budget.bound_base.mp (hf.est l hl hx))⟩

namespace Evenly

lemma peak (hf : Evenly k v f) : Peak slab v f := ⟨hf.fine, fun hx => hf.self hx⟩

lemma low (hf : Evenly k v f) (hk : j ≤ k) : Evenly j v f :=
  mint_relax (.refl _) hk hf

lemma pd (hf : Evenly (k+1) v f) (i : Fin 4) : Evenly k v (pd i f) :=
  mint_pd i (Nat.lt_succ_self _) hf

lemma bi {L : E → F → G} (h : IsBilinearMap ℝ L) (hf : Evenly k v f) {u : HF F}
    (hu : Evenly k v' u) :
    Evenly k (v+v') (fun x => L (f x) (u x)) := by
  simp only [Evenly, wp_add]; exact mint_mul h hf hu

end Evenly

lemma even_zero (hf : Peak slab v f) : Evenly 0 v f :=
  Ply.jets_start hf.fine (fun {_} hx => hf.val hx)

def even (k : ℕ) : Basket Site :=
  Ply.scale (fun v => mint loss k (w^v))
    (fun _ _ h => mint_relax (wp_bound h) le_rfl)

@[toll_rule]
lemma evenRule :
    SyntaxFor (Evenly (E := E) k) (even k) (fiber E) (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
lemma evenTimes : Times (even k) (even k) (even k) :=
  fun h hf hg => Evenly.bi h hf hg

@[toll_rule]
lemma evenPeak : Weaker (even k) (summit slab) :=
  fun hf => Evenly.peak hf

@[toll_rule]
lemma evenPeakTimes : Times (even k) (summit slab) (summit slab) :=
  fun h hf hg => Peak.bi h (Evenly.peak hf) hg

/-! ## Uniformly smooth coefficients -/

lemma firm_of_tame (hf : Ev (Fine f)) (ht : Tame slab f) (hk : k ≤ 20) :
    (firm k).fits f :=
  ⟨hf, fun l hl x hx => Budget.bound_base.mpr (by
    simpa only [Nat.sub_eq_zero_of_le (hl.trans hk), Nat.cast_zero, mul_zero,
      Real.rpow_zero] using ht l x hx)⟩

lemma firm_of_season {p : ℝ} (hf : Ev (Fine f))
    (h : ∀ x : Hy (V 4), Ev (x ∈ slab) → SeasonAt p k f x) :
    (firm k).fits f :=
  ⟨hf, fun l hl _ hx => (h _ hx l hl).val⟩

lemma firm_post (hf : (firm k).fits f) {φ : E → F} (hφ : ContDiff ℝ ∞ φ) :
    (firm k).fits (φ ∘ f) := by
  refine pdsPost_mem ?_ ?_ hf hφ
  · refine fun _ _ _ => fun h h₁ h₂ => fun {_} hx => ?_
    have le := h.toContinuousBilinearMap.le_opNorm₂
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le _ _)))
      (by ugrow [h₁ hx,h₂ hx])
  · intro _ _ _ _ g hg x hx
    obtain ⟨c,hc⟩ := bound_one_iff.mp (Budget.bound_base.mp (hf.self hx))
    have jg : AllJetAt Budget.base 1 g (f x) :=
      .of_compact (isCompact_closedBall (0:E) c) (fun _ _ => hg.contDiffAt) (by
        simpa only [Metric.mem_closedBall, dist_zero_right, abs_norm] using hc)
    exact (jg 0).val

omit [Setup] in
lemma short_word (l : Hy Word) (h : Ev (l.length ≤ k)) :
    ∃ L : Word, Ev (l = L) := by
  -- as in Ultra.Tilt
  have hf : Set.Finite {p : Word | p.length ≤ k} := by
    apply (Set.finite_iUnion (fun i : Fin (k + 1) =>
      Set.finite_range (fun g : Fin i → Fin 4 => List.ofFn g))).subset
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p.length, Nat.lt_succ_of_le hp⟩, p.get, List.ofFn_get p⟩
  exact std_zero_iff.mp (Std.of_mem_finite (.const _) (.of_forall hf) h)

omit [Setup] in
lemma uniform_ceiling {ι : Type} [Nonempty ι] {p : Hy (ι → Prop)} {u : Hy (ι → ℝ)}
    (h : ∀ i : Hy ι, Ev (p i) → u i ≲[B] A) :
    ∃ D : Hy ℝ, D ≲[B] A ∧ Ev (0 ≤ D) ∧ Ev (∀ i, p i → u i ≤ D) := by
  obtain ⟨C,hC,hCp,hu⟩ := B.uniform p u (fun _ => A) h
  have h1 := B.bound_one.mpr hC
  exact ⟨C * |A|, by ugrow [h1],
    hCp.mono (fun hc => mul_nonneg hc.le (abs_nonneg _)),
    hu.mono (fun hh i hi => (le_abs_self _).trans (hh i hi))⟩

lemma ceiling (hf : (mint B k A).fits f) :
    ∃ D : Hy ℝ, D ≲[B] A ∧ Ev (0 ≤ D) ∧
      Ev (∀ (l : Word), l.length ≤ k → ∀ x ∈ slab, ‖pds l f x‖ ≤ D) := by
  obtain ⟨D,hD,hn,h⟩ := uniform_ceiling (B := B) (A := A)
    (p := fun i : Word × V 4 => i.1.length ≤ k ∧ i.2 ∈ slab)
    (u := fun i => ‖pds i.1 f i.2‖)
    (by
      intro i hi
      obtain ⟨l,e⟩ := short_word _ ((ev_and.mp hi).1)
      have hl := ev_const.mp (show Ev (l.length ≤ k) from
        filter_all _ => by rw [← ¡e]; exact (¡hi).1)
      exact .trans (.of_ev_eq (filter_all _ => by rw [¡e]))
        (hf.est l hl (ev_and.mp hi).2))
  exact ⟨D,hD,hn,h.mono (fun hh l hl x hx => hh (l,x) ⟨hl,hx⟩)⟩

/-! ## Regions and sums -/

variable {S : Zone}

omit [FiniteDimensional ℝ E] in
lemma peak_congr (hf : Peak S v f) (e : Ev (f=g)) :
    Peak S v g :=
  hf.eqOn (filter_all _ => ¡e ▸ ¡hf.fine)
    (e.mono fun h _ _ => congrFun h _)

/-- Peak as a Ply. -/
def peakP (S : Zone) (v : ℝ) : Ply where
  fits := Peak S v
  gather := ⟨.zero, .add, peak_congr⟩
  map := Peak.map

omit [FiniteDimensional ℝ E] in
lemma peak_hsum {ι : Type} [Nonempty ι] {u : Hy (Finset ι)} {F₀ : Hy (ι → Fld E)}
    (hu : Size 0 (Nat.cast (R := ℝ) u.card))
    (h : ∀ i : Hy ι, Ev (i ∈ u) → Peak S v (F₀ i)) :
    Peak S v (∑ i ∈ u, F₀ i) := by
  have hf : Ev (∀ i ∈ u, Fine (F₀ i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).fine
  refine ⟨hf.mono (fun hh => Fine.sum hh), fun {x} hx => ?_⟩
  simp only [Finset.sum_apply]
  exact Size.hsum hu fun i hi => (h i hi).val hx

omit [FiniteDimensional ℝ E] in
lemma peak_const (S : Zone) {c : Hy E} (hc : Size v c) :
    Peak S v (fun _ => c) :=
  ⟨.of_forall (Fine.const _), fun _ => hc⟩

/-! ## Narrow localization -/

variable [Pick] {d d' : ℝ}

abbrev outskirt (c : ℝ) : Zone :=
  {x ∈ slab | Away c x}

lemma out_sub (c : ℝ) : Ev (outskirt c ⊆ slab) := .of_forall fun h => h.1

lemma out_mono {c c' : ℝ} (h : c ≤ c') :
    Ev (outskirt c ⊆ outskirt c') :=
  .of_forall (fun hx => ⟨hx.1, fun s ⟨z,hz,hx'⟩ =>
    hx.2 s ⟨z,(lt_of_lt_of_le hz (wple h)), hx'⟩⟩)

/-- Localization for which we will gain d powers with one order
of integration. -/
structure Thin (d v : ℝ) (f : HF E) : Prop where
  peak : Peak slab v f
  out (c : ℝ) : c < d → Peak (outskirt c) (v+d) f

def thin (d v : ℝ) : Ply where
  fits := Thin d v
  gather := {
    zero := ⟨.zero, fun _ _ => .zero⟩
    add hf hg := ⟨hf.peak.add hg.peak, fun c h => (hf.out c h).add (hg.out c h)⟩
    congr hf e := ⟨peak_congr hf.peak e, fun c h => peak_congr (hf.out c h) e⟩ }
  map h hf := ⟨hf.peak.map h, fun c hc => (hf.out c hc).map h⟩

namespace Thin

omit [FiniteDimensional ℝ E] in
lemma mono (hf : Thin d v f) (h : v' ≤ v) : Thin d v' f :=
  ⟨hf.peak.mono h, fun c hc => (hf.out c hc).mono (by rarith [h])⟩

omit [FiniteDimensional ℝ E] in
lemma widen (hf : Thin d v f) (h : d' ≤ d) : Thin d' v f :=
  ⟨hf.peak, fun c hc => (hf.out c (hc.trans_le h)).mono (by rarith [h])⟩

omit [FiniteDimensional ℝ E] in
lemma of_peak (hf : Peak slab v f) (h : v' ≤ v) (hd : v'+d ≤ v) :
    Thin d v' f :=
  ⟨hf.mono h, fun c _ => (hf.mono hd).shrink (out_sub c)⟩

omit [FiniteDimensional ℝ E] in
lemma congr (hf : Thin d v f) (e : Ev (f=g)) : Thin d v g :=
  ⟨peak_congr hf.peak e, fun c hc => peak_congr (hf.out c hc) e⟩

omit [FiniteDimensional ℝ G] in
lemma bi {L : E → F → G} (h : IsBilinearMap ℝ L)
    (hf : Thin d v f) {y : HF F} (hy : Peak slab v' y) :
    Thin d (v+v') (fun x => L (f x) (y x)) :=
  ⟨hf.peak.bi h hy, fun c hc =>
    ((hf.out c hc).bi h (hy.shrink (out_sub c))).mono (by rarith)⟩

omit [FiniteDimensional ℝ E] in
lemma hsum {ι : Type} [Nonempty ι] {u : Hy (Finset ι)} {F₀ : Hy (ι → Fld E)}
    (hu : Size 0 (Nat.cast (R := ℝ) u.card))
    (h : ∀ i : Hy ι, Ev (i ∈ u) → Thin d v (F₀ i)) :
    Thin d v (∑ i ∈ u, F₀ i) :=
  ⟨peak_hsum hu (fun i hi => (h i hi).peak), fun c hc =>
    peak_hsum hu (fun i hi => (h i hi).out c hc)⟩

end Thin

def narrow (d : ℝ) : Basket Site :=
  Ply.scale (thin d) (fun _ _ h => fun hf => Thin.mono hf h)

@[toll_rule]
lemma thinRule :
    SyntaxFor (Thin (E := E) d) (narrow d) (fiber E) (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
lemma thinPeak : Weaker (narrow d) (summit slab) :=
  fun hf => Thin.peak hf

@[toll_rule]
lemma thinPeakTimes : Times (narrow d) (summit slab) (narrow d) :=
  fun h hf hg => Thin.bi h hf hg

@[toll_rule]
lemma thinTimes : Times (narrow d) (narrow d) (narrow d) :=
  fun h hf hg => Thin.bi h hf (Thin.peak hg)

@[toll_rule]
lemma thinEvenTimes : Times (narrow d) (even k) (narrow d) :=
  fun h hf hg => Thin.bi h hf (Evenly.peak hg)

/-- Fields small with gradient localized (on an intermediate scale). -/
structure Cold (v : ℝ) (f : HF E) : Prop where
  peak : Peak slab (v+1) f
  pd (i : Fin 4) : Thin 0.1 v (pd i f)

def cold (v : ℝ) : Ply where
  fits := Cold v
  gather := {
    zero := ⟨.zero, fun i =>
      (thin _ _).gather.congr (thin _ _).gather.zero (.of_forall
        (funext fun _ => pd_zero.symm))⟩
    add hf hg := ⟨hf.peak.add hg.peak, fun i =>
      ((thin _ _).gather.add (hf.pd i) (hg.pd i)).congr
        (filter_all _ => ((¡hf.peak.fine).pdsAdd ¡hg.peak.fine [i]).symm)⟩
    congr hf e := ⟨peak_congr hf.peak e, fun i =>
      (hf.pd i).congr (filter_all _ => by rw [¡e])⟩ }
  map h hf := ⟨hf.peak.map h, fun i =>
    ((thin _ _).map h (hf.pd i)).congr
      (filter_all _ => ((¡hf.peak.fine).pdMap h i).symm)⟩

namespace Cold
open scoped DecArith

omit [FiniteDimensional ℝ E] in
lemma mono (hf : Cold v f) (h : v' ≤ v) : Cold v' f :=
  ⟨hf.peak.mono (by rarith [h]), fun i => (hf.pd i).mono h⟩

lemma even (hf : Cold v f) : Evenly 1 v f :=
  Ply.jets_step hf.peak.fine (fun {_} hx => (hf.peak.mono (by rarith)).val hx)
    (fun i => even_zero (hf.pd i).peak)

lemma of_even (hf : Evenly 1 v f) (h : v'+1 ≤ v) : Cold v' f :=
  ⟨hf.peak.mono h, fun i => .of_peak (hf.pd i).peak (by rarith [h]) (by darith [h])⟩

lemma bi {L : E → F → G} (h : IsBilinearMap ℝ L)
    (hf : Cold v f) {y : HF F} (hy : Evenly 1 v' y) :
    Cold (v+v') (fun x => L (f x) (y x)) := by
  refine ⟨by toll [h, hf.peak, hy], fun i => ?_⟩
  refine Thin.congr ?_
    (filter_all _ => ((¡hf.peak.fine).pdBi ¡hy.fine h i).symm)
  have hf₀ : Thin 0.1 v f := .of_peak hf.peak (by rarith) (by darith)
  toll [h, hf.pd i, hy, hf₀, hy.pd i]

end Cold

def frost : Basket Site :=
  Ply.scale cold (fun _ _ h => fun hf => Cold.mono hf h)

@[toll_rule]
lemma coldRule :
    SyntaxFor (Cold (E := E)) frost (fiber E) (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
lemma coldEven : Weaker frost (even 1) :=
  fun hf => Cold.even hf

@[toll_rule]
lemma coldPeak : Weaker frost (summit slab) (some 1) :=
  fun hf => Cold.peak hf

@[toll_rule]
lemma coldEvenTimes : Times frost (even 1) frost :=
  fun h hf hg => Cold.bi h hf hg

@[toll_rule]
lemma coldTimes : Times frost frost frost :=
  fun h hf hg => Cold.bi h hf (Cold.even hg)

@[toll_rule]
lemma thinColdTimes : Times (narrow d) frost (narrow d) (some 1) :=
  fun h hf hg => (Thin.bi h hf (Cold.peak hg)).mono (add_assoc ..).le

@[toll_rule]
lemma peakColdTimes : Times (summit slab) frost (summit slab) (some 1) :=
  fun h hf hg => (Peak.bi h hf (Cold.peak hg)).mono (add_assoc ..).le

/-! ## Single-sheet waves

For each sheet we have a list (`score`) of leading modes.
Only the already modulated waves and some simple estimates
on them are needed for stability. There is a real number
`freq k` for each mode, giving the signed frequency of size
w⁻² up to subpower factors. -/

abbrev outskirts (s : Bool) (c : ℝ) : Zone :=
  slab \ tube s (w ^ c)

/-- Wave-like support and size. -/
structure Shrill (s : Bool) (v : ℝ) (f : HF E) : Prop where
  peak : Peak slab v f
  supp : Ev (InTube s f)
  rapid (c : ℝ) : c < 1 → Ghost (Peak (outskirts s c)) f

variable {s : Bool}

namespace Shrill

omit [FiniteDimensional ℝ E] in
lemma mono (hf : Shrill s v f) (h : v' ≤ v) : Shrill s v' f :=
  ⟨hf.peak.mono h,hf.supp,hf.rapid⟩

omit [FiniteDimensional ℝ E] in
lemma congr (hf : Shrill s v f) (e : Ev (f=g)) : Shrill s v g :=
  ⟨peak_congr hf.peak e, filter_all _ => ¡e ▸ ¡hf.supp,
    fun c h _ => peak_congr (hf.rapid c h _) e⟩

omit [FiniteDimensional ℝ E] in
lemma thin (hf : Shrill s v f) : Thin 1 v f :=
  ⟨hf.peak, fun c h => (hf.rapid c h _).shrink (.of_forall fun hx => ⟨hx.1,hx.2 s⟩)⟩

omit [FiniteDimensional ℝ E] in
lemma zero : Shrill s v (E := E) 0 :=
  ⟨.zero, .of_forall (fun _ _ => rfl), fun _ _ _ => .zero⟩

omit [FiniteDimensional ℝ E] in
lemma add (hf : Shrill s v f) (hg : Shrill s v g) : Shrill s v (f+g) :=
  ⟨hf.peak.add hg.peak,
   filter_all _ => fun x hx => by rw [Pi.add_apply, (¡hf.supp) x hx, (¡hg.supp) x hx, zero_add],
   fun c h a => (hf.rapid c h a).add (hg.rapid c h a)⟩

omit [FiniteDimensional ℝ F] in
lemma map {L : E → F} (h : IsLinearMap ℝ L) (hf : Shrill s v f) :
    Shrill s v (fun x => L (f x)) :=
  ⟨hf.peak.map h,
   filter_all _ => fun x hx => by beta_reduce; rw [(¡hf.supp) x hx, h.map_zero],
   fun c hc a => (hf.rapid c hc a).map h⟩

lemma bi {L : E → F → G} (h : IsBilinearMap ℝ L)
    (hf : Shrill s v f) {y : HF F} (hy : Peak slab v' y) :
    Shrill s (v+v') (fun x => L (f x) (y x)) := by
  refine ⟨hf.peak.bi h hy,
    filter_all _ => fun x hx => by beta_reduce; rw [(¡hf.supp) x hx]; tollring [h],
    fun c hc => ?_⟩
  have sub : Ev (outskirts s c ⊆ slab) := .of_forall fun hx => hx.1
  toll [h, hf.rapid c hc, hy.shrink sub]

omit [FiniteDimensional ℝ E] in
lemma hsum {ι : Type} [Nonempty ι] {u : Hy (Finset ι)} {F₀ : Hy (ι → Fld E)}
    (hu : Size 0 (Nat.cast (R := ℝ) u.card))
    (h : ∀ i : Hy ι, Ev (i ∈ u) → Shrill s v (F₀ i)) :
    Shrill s v (∑ i ∈ u, F₀ i) := by
  have hs : Ev (∀ i ∈ u, InTube s (F₀ i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).supp
  exact ⟨peak_hsum hu (fun i hi => (h i hi).peak),
    hs.mono (fun hh x hx => by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi => hh i hi x hx),
    fun c hc a => peak_hsum hu (fun i hi => (h i hi).rapid c hc a)⟩

end Shrill

def loud (s : Bool) : Basket Site where
  test v f := Shrill s v (fun x => f (inferInstance,x))
  mono h hf := hf.mono h
  zero _ := Shrill.zero
  add hf hg := Shrill.add hf hg
  map h hf := Shrill.map h hf

@[toll_rule]
lemma shrillRule :
    SyntaxFor (Shrill (E := E) s) (loud s) (fiber E) (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
lemma loudPeakTimes : Times (loud s) (summit slab) (loud s) :=
  fun h hf hg => Shrill.bi h hf hg

@[toll_rule]
lemma loudPeak : Weaker (loud s) (summit slab) :=
  fun hf => Shrill.peak hf

@[toll_rule]
lemma loudThin : Weaker (loud s) (narrow 1) :=
  fun hf => Shrill.thin hf

/-- Frequencies used on one sheet. -/
structure Score where
  keys : Finset Charge
  /-- Signed frequency, of order w⁻². -/
  freq : Charge → ℝ

structure Scored (l : Hy Score) : Prop where
  card : Size 0 (Nat.cast (R := ℝ) l.keys.card)
  freq (k : Hy Charge) : Ev (k ∈ l.keys) → l.freq k ≐[loss] w^(-2 : ℝ)

def barLen [UIdx] : ℝ := w^(2:ℝ)

def buzz (l : Score) (X : Hard E) : Fld E :=
  ∑ k ∈ l.keys, fun x => (X k x).1

def trill [UIdx] (l : Score) (X : Hard E) : Fld E :=
  ∑ k ∈ l.keys, fun x => -(barLen • l.freq k • (X k x).2)

def hum (l : Score) (X : Hard E) : Fld E :=
  ∑ k ∈ l.keys, fun x => (l.freq k)⁻¹ • (X k x).2

def slide (p : Fld (V 4)) (m : ℝ) (i : Fin 4) (a : Fld (CX E)) : Fld (CX E) :=
  pd i a - fun x => m • p x i • (-(a x).2,(a x).1)

/-- Modulated waves. -/
structure Singing (s : Bool) (p : HF (V 4)) (l : Hy Score) (X : Hy (Hard E)) : Prop where
  note (k : Hy Charge) : Ev (k ∈ l.keys) → Shrill s 0 (X k)
  slide (k : Hy Charge) : Ev (k ∈ l.keys) →
    ∀ i, Shrill s (-1) (slide p (l.freq k) i (X k))

variable {l : Hy Score} {p : HF (V 4)} {X : Hy (Hard E)}

omit [Pick] in
lemma len_peak : Peak slab 2 (fun _ => barLen) :=
  peak_const _ (Size.wp _)

omit [Pick] in
lemma Scored.volume (hl : Scored l) (k : Hy Charge) (hk : Ev (k ∈ l.keys)) :
    Peak slab (-2) (fun _ => l.freq k) :=
  peak_const _ (Size.real.mpr (hl.freq k hk).1)

omit [Pick] in
lemma Scored.nonzero (hl : Scored l) :
    Ev (∀ k ∈ l.keys, l.freq k ≠ 0) := by
  refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ev_not.mpr fun e => ?_
  have hp := (hl.freq k hk).2
  have hn : Ev (w^(-2:ℝ) ≠ 0) := .of_forall (wppos _).ne'
  exfalso
  ugrow [hp,e,hn]

omit [Pick] in
lemma Scored.inv (hl : Scored l) (k : Hy Charge) (hk : Ev (k ∈ l.keys)) :
    Peak slab 2 (fun _ => (l.freq k)⁻¹) := by
  refine peak_const _ (Size.real.mpr ?_)
  have he : Ev ((w^(2:ℝ))⁻¹ = w^(-2:ℝ)) := .of_forall (Real.rpow_neg wpos.le 2).symm
  have hn : Ev (w^(-2:ℝ) ≠ 0) := .of_forall (wppos _).ne'
  ugrow [(hl.freq k hk).2,he,hn]

namespace Singing

lemma buzzed (h : Singing s p l X) (hl : Scored l) : Shrill s 0 (buzz l X) :=
  .hsum hl.card fun k hk => (h.note k hk).map linFst

lemma trilled (h : Singing s p l X) (hl : Scored l) : Shrill s 0 (trill l X) := by
  refine .hsum hl.card fun k hk => ?_
  toll [len_peak, hl.volume k hk, h.note k hk]

lemma hummed (h : Singing s p l X) (hl : Scored l) : Shrill s 2 (hum l X) := by
  refine .hsum hl.card fun k hk => ?_
  toll [hl.inv k hk, h.note k hk]

omit [FiniteDimensional ℝ E] in
lemma fine (h : Singing s p l X) : Ev (∀ k ∈ l.keys, Fine (X k)) :=
  ev_forall.mpr fun k => ev_imp.mpr fun hk => (h.note k hk).peak.fine

lemma buzz_slide (h : Singing s p l X) (hl : Scored l) (i : Fin 4) :
    Shrill s 1 (barLen • pd i (buzz l X) - fun x => p x i • trill l X x) := by
  refine (Shrill.hsum (F₀ := fun k x => barLen • (Stability.slide p (l.freq k) i (X k) x).1)
    hl.card (fun k hk => ?_)).congr ?_
  · toll [len_peak, h.slide k hk i]
  filter_upwards [h.fine] with _ hf
  funext x
  simp only [buzz, trill, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
  rw [pd_sum (fun k hk => ((hf k hk).map linFst).diff _),
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [(hf k hk).pdMap linFst i]
  simp only [Stability.slide, Pi.sub_apply, Prod.fst_sub, Prod.smul_fst]
  tollring

lemma hum_slide (h : Singing s p l X) (hl : Scored l) (i : Fin 4) :
    Shrill s 1 (pd i (hum l X) - fun x => p x i • buzz l X x) := by
  refine (Shrill.hsum (F₀ := fun k x => (l.freq k)⁻¹ •
      (Stability.slide p (l.freq k) i (X k) x).2) hl.card (fun k hk => ?_)).congr ?_
  · toll [hl.inv k hk, h.slide k hk i]
  filter_upwards [h.fine, hl.nonzero] with _ hf hn
  have lin (c : ℝ) : IsLinearMap ℝ (fun x : CX E => c • x.2) := by
    constructor <;> intro a b
    · exact smul_add ..
    · exact smul_comm ..
  funext x
  simp only [hum, buzz, Pi.sub_apply, Finset.sum_apply]
  rw [pd_sum (fun k hk => ((hf k hk).map (lin _)).diff _),
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [(hf k hk).pdMap (lin _) i]
  simp only [Stability.slide, Pi.sub_apply, Prod.snd_sub, Prod.smul_snd,
    smul_sub, inv_smul_smul₀ (hn k hk)]

end Singing

end
end

/-!
# Negative norms on the slab

The bank holds fields turned on partway through the slab (`Quiet`).
Core norm `folio k Λ`: the sum of weighted L² masses after k retarded
primitives (componentwise kernels `brick` of the Cartan homotopy).
Its key property: can remove one derivative by paying one rank of
negativity (`Bond.pd`). And conversely a rank k+1 field is a sum of
derivatives of rank k fields.

This concrete implementation obviates extension/duality questions.
The primitives are intrinsic to the slab, commute with derivatives on
turned-on fields, and measuring them directly is convenient in the
closure argument. See ADS, negative norms in `atube`.

Estimates expressed as the field classes

* `Bond C k A`: rank k negative norm bounded by A, for
  the currency C (exponential weight and constant budget);
* `Cash k v`: unweighted, power v up to subpower losses.

Linear calculus, negative differentiation, multiplication,
tactic support.
-/

@[expose] public section
noncomputable section

open Ultra Filter Topology
open scoped ContDiff FastInstances FastInstances.Normed Fleet

open Toll
variable [Setup]

structure Currency where
  rate : Hy ℝ
  nonneg : Ev (0 ≤ rate)
  budget : Budget

/-- The time scale of the weight. -/
def Currency.scale (C : Currency) : Hy ℝ := (1+C.rate)⁻¹

def localCash : Currency where
  rate := 0
  nonneg := .of_forall le_rfl
  budget := loss

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

def folio [UIdx] : ℕ → ℝ → Fld E → ℝ
  | 0 => mass
  | k+1 => fun Λ f => ∑ i : Fin 4, folio k Λ ((brick i).send f)

structure Bond (C : Currency) (k : ℕ) (A : Hy ℝ) (f : HF E) : Prop where
  quiet : Ev (Quiet f)
  est : folio k C.rate f ≲[C.budget] A

abbrev Cash (k : ℕ) (v : ℝ) : HF E → Prop := Bond localCash k (w^v)

variable {C : Currency} {A D : Hy ℝ} {v u : ℝ}
  {k : ℕ} {f g : HF E} {y : HF F}

section
omit [FiniteDimensional ℝ E]

lemma folio_nonneg [UIdx] {Λ : ℝ} {f : Fld E} : 0 ≤ folio k Λ f := by
  induction k generalizing f with
  | zero => exact mass_nonneg
  | succ k ih => exact Finset.sum_nonneg fun _ _ => ih

namespace Bond

lemma relax (hf : Bond C k A f) (h : A ≲[C.budget] D) :
    Bond C k D f := ⟨hf.quiet, hf.est.trans h⟩

lemma fine (hf : Bond C k A f) : Ev (Fine f) :=
  hf.quiet.mono (fun h => h.toFine)

lemma congr (hf : Bond C k A f) (e : Ev (f=g)) :
    Bond C k A g :=
  ⟨filter_all _ => ¡e ▸ ¡hf.quiet, .trans (.of_ev_eq (e.mono fun he => by rw [he])) hf.est⟩

lemma massBound (hf : Bond C 0 A f) :
    mass C.rate f ≲[C.budget] A := hf.est
end Bond

omit [Setup] in
lemma sumBound {ι : Type} {s : Finset ι} {B : Budget} {a : Hy (ι → ℝ)}
    (h : ∀ i ∈ s, a i ≲[B] A) :
    (∑ i ∈ s, a i) ≲[B] A := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Bond.step (hq : Ev (Quiet f)) (h : ∀ i, Bond C k A ((brick i).send f)) :
    Bond C (k+1) A f :=
  ⟨hq, sumBound fun i _ => (h i).est⟩

namespace Cash

lemma size (hf : Cash k v f) : Size v (folio k 0 f) :=
  Size.real.mpr hf.est

lemma mk (hq : Ev (Quiet f)) (h : Size v (folio k 0 f)) : Cash k v f :=
  ⟨hq, Size.real.mp h⟩

lemma sea (hf : Cash 0 v f) : Sea v f :=
  ⟨hf.fine, hf.size⟩

lemma of_sea (hf : Sea v f) (hq : Ev (Quiet f)) : Cash 0 v f :=
  mk hq hf.est

lemma mono (hf : Cash k v f) (h : u ≤ v) : Cash k u f :=
  hf.relax (wp_bound h)

end Cash
end

/-! ## Linear calculus -/

namespace Bond

lemma take (hf : Bond C (k+1) A f) (i : Fin 4) :
    Bond C k A ((brick i).send f) :=
  ⟨hf.quiet.mono (fun h => (brick i).quiet_send h), .trans
    (.of_le (.of_forall folio_nonneg)
      (.of_forall (Finset.single_le_sum (f := fun j => folio k C.rate ((brick j).send f))
        (fun _ _ => folio_nonneg) (Finset.mem_univ i))))
    hf.est⟩

lemma zero : Bond (E:=E) C k A 0 := by
  induction k with
  | zero =>
    exact ⟨.of_forall .zero,
      .trans (.of_ev_eq (.of_forall localMass.zero)) .zero⟩
  | succ k ih =>
    exact .step (.of_forall .zero) fun i =>
      ih.congr (.of_forall (brick i).send_zero.symm)

lemma add (hf : Bond C k A f) (hg : Bond C k A g) : Bond C k A (f+g) := by
  induction k generalizing f g with
  | zero =>
    refine ⟨filter_all _ => (¡hf.quiet).add ¡hg.quiet, .trans ?_ (hf.est.add hg.est)⟩
    exact .of_le (.of_forall folio_nonneg)
      (filter_all _ => localMass.add (¡hf.fine).cont (¡hg.fine).cont)
  | succ k ih =>
    exact .step (filter_all _ => (¡hf.quiet).add ¡hg.quiet) fun i =>
      (ih (hf.take i) (hg.take i)).congr
        (filter_all _ => ((brick i).send_add ¡hf.fine ¡hg.fine).symm)

lemma map {L : E → F} (h : IsLinearMap ℝ L) (hf : Bond C k A f) :
    Bond C k A (fun x => L (f x)) := by
  induction k generalizing f with
  | zero =>
    refine ⟨filter_all _ => (¡hf.quiet).map h, .trans
      (.of_le (.of_forall folio_nonneg)
        (filter_all _ => localMass.lin h.tubeCL (¡hf.fine).cont)) ?_⟩
    change ‖h.tubeCL‖ * mass C.rate f ≲[C.budget] A
    ugrow [hf.massBound]
  | succ k ih =>
    exact .step (filter_all _ => (¡hf.quiet).map h) fun i =>
      (ih (hf.take i)).congr
        (filter_all _ => (brick_lin i h.tubeCL ¡hf.fine).symm)

lemma eqOn [Ready] (hf : Bond C k A f) (hg : Ev (Quiet g)) (e : Ev (slab.EqOn f g)) :
    Bond C k A g := by
  induction k generalizing f g with
  | zero =>
    exact ⟨hg, .trans (.of_ev_eq (filter_all _ =>
      (localMass.congr (¡hf.fine).cont (¡hg).toFine.cont ¡e).symm)) hf.est⟩
  | succ k ih =>
    exact .step hg fun i =>
      ih (hf.take i) (hg.mono (fun h => (brick i).quiet_send h))
        (filter_all _ => (brick i).send_congr (¡span).start ¡e)

end Bond

def bank (C : Currency) (k : ℕ) (A : Hy ℝ) : Ply where
  fits := Bond C k A
  gather := ⟨Bond.zero, Bond.add, Bond.congr⟩
  map := Bond.map

namespace Bond

lemma fits (hf : Bond C k A f) : (bank C k A).fits f := hf

lemma neg (hf : Bond C k A f) : Bond C k A (-f) := hf.fits.neg

lemma sub (hf : Bond C k A f) (hg : Bond C k A g) :
    Bond C k A (f-g) := hf.fits.sub hg

lemma sum {ι : Type} {s : Finset ι} {a : Hy (ι → Fld E)}
    (ha : ∀ i ∈ s, Bond C k A (a i)) :
    Bond C k A (∑ i ∈ s, a i) :=
  Ply.fits.sum (P := bank C k A) ha

lemma pi {ι : Type} [Fintype ι] {a : Hy (ι → Fld E)}
    (ha : ∀ i, Bond C k A (a i)) :
    Bond C k A (fun x i => a i x) :=
  Ply.fits.pi (P := bank C k A) ha

end Bond

/-! ## Wavelets and derivatives -/

variable [SlabAPI] [Ready] (W : Wavelet E F)

namespace Bond

lemma send_pd (hf : Bond C k A f) (j : Fin 4) :
    Bond C k A (W.send (pd j f)) := by
  induction k generalizing f with
  | zero =>
    refine ⟨hf.quiet.mono (fun h => W.quiet_send (h.pd j)), ?_⟩
    refine .trans (C.budget.of_bound ?_) hf.est
    exact W.bound_send_pd span C.nonneg hf.quiet j
  | succ k ih =>
    exact .step (hf.quiet.mono (fun h => W.quiet_send (h.pd j))) fun i =>
      (ih (hf.take i)).congr (hf.quiet.mono fun h => by
        rw [← W.send_brick i (h.pd j), (brick i).send_pd h j])

lemma pd_send (hf : Bond C k A f) (j : Fin 4) :
    Bond C k A (pd j (W.send f)) :=
  (hf.send_pd W j).congr (hf.quiet.mono fun h => W.send_pd h j)

/-- Differentiation into the next weaker norm. -/
protected lemma pd (hf : Bond C k A f) (j : Fin 4) :
    Bond C (k+1) A (pd j f) :=
  .step (hf.quiet.mono (fun h => h.pd j)) fun i => hf.send_pd (brick i) j

lemma parts (hf : Bond C k A f) : Bond C (k+1) A (CEFE.parts f) :=
  .pi hf.pd

omit [SlabAPI] [Ready]
lemma send_scale (hf : Bond C k A f) :
    Bond C k (C.scale * A) (W.send f) := by
  induction k generalizing f with
  | zero =>
    refine ⟨hf.quiet.mono (fun h => W.quiet_send h), ?_⟩
    have hn : Ev (1 + C.rate ≠ 0) :=
      C.nonneg.mono fun h => (add_pos_of_pos_of_nonneg zero_lt_one h).ne'
    change mass C.rate (W.send f) ≲[C.budget] (1+C.rate)⁻¹ * A
    ugrow [hn, C.budget.of_bound (W.bound_send C.nonneg hf.quiet), hf.massBound]
  | succ k ih =>
    exact .step (hf.quiet.mono (fun h => W.quiet_send h)) fun i =>
      (ih (hf.take i)).congr (hf.quiet.mono (fun h => W.send_brick i h))

lemma up_scale (hf : Bond C k A f) :
    Bond C (k+1) (C.scale * A) f :=
  .step hf.quiet fun i => hf.send_scale (brick i)

lemma up (hf : Bond C k A f) : Bond C (k+1) A f := by
  have hs : C.scale ≲[C.budget] 1 := by
    refine .of_le ?_ ?_
    · exact C.nonneg.mono fun h => inv_nonneg.mpr (add_nonneg zero_le_one h)
    · exact C.nonneg.mono fun h => inv_le_one_of_one_le₀ (le_add_of_nonneg_right h)
  exact hf.up_scale.relax (by ugrow [hs])

end Bond

/-! Testing linear statements on derivatives. -/

section
omit [Ready] [SlabAPI]
variable [UIdx]

/-- Deterministic additive operation preserving turned-on fields,
intrinsic to the slab. -/
structure Wire (T : Fld E → Fld F) : Prop where
  quiet {f : Fld E} : Quiet f → Quiet (T f)
  add {f g : Fld E} : Quiet f → Quiet g → T (f+g) = T f + T g
  respects {f g : Fld E} : Quiet f → Quiet g → slab.EqOn f g → slab.EqOn (T f) (T g)

namespace Wire

variable {T U : Fld E → Fld F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
lemma thenDo {S : Fld F → Fld G} (h : Wire T) (g : Wire S) :
    Wire (fun f => S (T f)) :=
  ⟨fun hf => g.quiet (h.quiet hf),
   fun hf hj => (congrArg S (h.add hf hj)).trans (g.add (h.quiet hf) (h.quiet hj)),
   fun hf hj e => g.respects (h.quiet hf) (h.quiet hj) (h.respects hf hj e)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma sub (h : Wire T) (g : Wire U) :
    Wire (fun f => T f - U f) :=
  ⟨fun hf => (h.quiet hf).sub (g.quiet hf),
   fun hf hj => by rw [h.add hf hj, g.add hf hj]; exact add_sub_add_comm ..,
   fun hf hj e _ hx => congrArg₂ (· - ·) (h.respects hf hj e hx) (g.respects hf hj e hx)⟩

omit [FiniteDimensional ℝ G] in
lemma prod {L : E → F → G} (h : IsBilinearMap ℝ L) {a : Fld E} (ha : Fine a) :
    Wire (fun y x => L (a x) (y x)) :=
  ⟨fun hy => hy.bilin h.toContinuousBilinearMap ha,
   fun _ _ => funext fun x => by rw [Pi.add_apply, Pi.add_apply]; tollring [h],
   fun _ _ e _ hx => by rw [e hx]⟩

omit [FiniteDimensional ℝ E]
lemma diff (hs : Span) (i : Fin 4) : Wire (E := E) (pd i) :=
  ⟨fun hf => hf.pd i,
   fun hf hg => hf.toFine.pdsAdd hg.toFine [i],
   fun hf hg e => hs.start.eq_pd hf.toFine hg.toFine e i⟩

lemma send (hs : Span) : Wire W.send :=
  ⟨fun hf => W.quiet_send hf, fun hf hg => W.send_add hf.toFine hg.toFine,
    fun _ _ => W.send_congr hs.start⟩

omit [FiniteDimensional ℝ F] in
lemma sum {ι : Type} {s : Finset ι} {a : ι → Fld E}
    (h : Wire T) (ha : ∀ i ∈ s, Quiet (a i)) :
    T (∑ i ∈ s, a i) = ∑ i ∈ s, T (a i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have e := h.add Quiet.zero Quiet.zero
    rw [add_zero] at e
    rw [Finset.sum_empty, Finset.sum_empty]
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  | @insert i s hi ih =>
    have hj : ∀ j ∈ s, Quiet (a j) := fun j h => ha j (Finset.mem_insert_of_mem h)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      h.add (ha i (Finset.mem_insert_self ..)) (Quiet.sum hj), ih hj]

end Wire
end

omit [SlabAPI] in
lemma Bond.test_pd {T : Hy (Fld E → Fld F)} {j : ℕ}
    (hf : Bond C (k+1) A f) (hT : Ev (Wire T))
    (h : ∀ (i : Fin 4) (g : HF E), Bond C k A g → Bond C j D (T (pd i g))) :
    Bond C j D (T f) := by
  refine (Bond.sum (s := Finset.univ) (a := fun i => T (pd i ((brick i).send f)))
    (fun i _ => h i _ (hf.take i))).eqOn
    (filter_all _ => (¡hT).quiet ¡hf.quiet) ?_
  filter_upwards [hT, hf.quiet, span] with _ ht hq hs
  have hu (i : Fin 4) := ((brick i).quiet_send hq).pd i
  rw [← ht.sum (fun i _ => hu i)]
  exact ht.respects (Quiet.sum fun i _ => hu i) hq (fun _ hx => (Finset.sum_apply ..).trans (brick_div hs hq hx))

lemma Bond.send (hf : Bond C (k+1) A f) : Bond C k A (W.send f) :=
  hf.test_pd (span.mono (fun hs => Wire.send W hs))
    (fun i _ h => h.send_pd W i)

/-! ## Multiplication -/

variable {L : E → F → G}

lemma product_step (h : IsBilinearMap ℝ L) (hf : Ev (Fine f))
    (hy : Bond C (k+1) A y)
    (h₀ : ∀ z : HF F, Bond C k A z → Bond C k D (fun x => L (f x) (z x)))
    (h₁ : ∀ i, ∀ z : HF F, Bond C k A z →
      Bond C (k+1) D (fun x => L (pd i f x) (z x))) :
    Bond C (k+1) D (fun x => L (f x) (y x)) := by
  refine hy.test_pd (hf.mono (fun hh => Wire.prod h hh)) fun i z hz => ?_
  refine (((h₀ z hz).pd i).sub (h₁ i z hz)).congr ?_
  filter_upwards [hf, hz.fine] with _ hq hr
  rw [hq.pdBi hr h, add_sub_cancel_left]

lemma product (h : IsBilinearMap ℝ L)
    (hf : (mint C.budget k D).fits f) (hy : Bond C k A y) :
    Bond C k (D*A) (fun x => L (f x) (y x)) := by
  induction k generalizing f y with
  | zero =>
    let M := h.toContinuousBilinearMap
    obtain ⟨d,hd,hn,he⟩ := ceiling hf
    refine ⟨filter_all _ => (¡hy.quiet).bilin M ¡hf.fine, .trans
      (.of_le (.of_forall mass_nonneg)
        (filter_all _ => localMass.bilin M (¡hf.fine).cont (¡hy.fine).cont ¡hn
          ((¡he) [] le_rfl))) ?_⟩
    change ‖M‖ * d * mass _ y ≲[C.budget] _
    ugrow [hd, hy.massBound]

  | succ k ih =>
    exact product_step h hf.fine hy
      (fun _ hz => ih (mint_relax (.refl _) (Nat.le_succ _) hf) hz)
      (fun i _ hz => (ih (mint_pd i (Nat.lt_succ_self _) hf) hz).up)

lemma bank_firm :
    (firm k).MulTo (bank C k A) (bank C k A) := by
  refine fun h f g => (product h ⟨f.fine, fun l hl _ hx =>
    C.budget.of_bound (Budget.bound_base.mp (f.est l hl hx))⟩ g).relax ?_
  simp only [one_mul]
  exact .refl _

lemma cash_product (h : IsBilinearMap ℝ L)
    (hf : Evenly k v f) (hy : Cash k u y) :
    Cash k (v+u) (fun x => L (f x) (y x)) := by
  simp only [Cash, wp_add]
  exact product h hf hy

/-! ## Rules for `toll`

Quantitative: `Cash`.
Qualitative: `Bond` and `(firm j).fits`, via `tollq`.

We use a typeclass just to automate comparisons on small ranks. -/

omit [SlabAPI] [Ready] in
lemma Bond.lower {j : ℕ} (hf : Bond C k A f) (h : k ≤ j) :
    Bond C j A f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.up

class RankOK (k j : ℕ) : Prop where
  le : k ≤ j

variable {j : ℕ}

section
omit [Ready] [SlabAPI] [Setup]
instance (priority := low) [h : RankOK k j] : RankOK k (j+1) := ⟨Nat.le_succ_of_le h.le⟩
instance : RankOK k k := ⟨le_rfl⟩
instance : RankOK 0 k := ⟨Nat.zero_le _⟩
end

def vault (k : ℕ) : Basket Site :=
  Ply.scale (fun v => bank localCash k (w^v)) (fun _ _ h => fun hf => Cash.mono hf h)

omit [SlabAPI] [Ready] in
@[toll_rule]
lemma cashRule :
    SyntaxFor (Cash (E := E) k) (vault k) (fiber E) (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

omit [SlabAPI] [Ready] in
@[toll_rule]
lemma cashLower [h : RankOK k j] : Weaker (vault k) (vault j) :=
  fun hf => Bond.lower hf h.le

@[toll_rule]
lemma evenCash [h : RankOK k j] : Times (even j) (vault k) (vault k) :=
  fun hb hf => cash_product hb (Evenly.low hf h.le)

@[toll_rule]
lemma peakCash : Times (summit slab) (vault 0) (vault 0) :=
  fun hb hf => cash_product hb (even_zero hf)

@[toll_rule]
lemma coldCash [Pick] : Times frost (vault 0) (vault 0) (some 1) :=
  fun hb hf hg => Cash.mono (cash_product hb (even_zero (Cold.peak hf)) hg) (by simp only [bump]; rarith)

section
omit [SlabAPI] [Ready]

@[toll_rule]
lemma evenLower [h : RankOK k j] : Weaker (even j) (even k) :=
  fun hf => Evenly.low hf h.le

@[toll_rule 900]
lemma evenTimesLower [h : RankOK k j] : Times (even j) (even k) (even k) :=
  fun hb hf => Evenly.bi hb (Evenly.low hf h.le)

@[toll_rule 900]
lemma firmTimesLower [h : RankOK k j] :
    Times (firm j).basket (firm k).basket (firm k).basket :=
  Ply.MulTo.rule (fun hb hf => mint_times_firm hb (mint_relax (.refl _) h.le hf))

@[toll_rule]
lemma firmLower [h : RankOK k j] :
    Weaker (firm j).basket (firm k).basket :=
  Ply.To.rule (mint_relax (.refl _) h.le)
end

omit [SlabAPI] [Ready] in
@[toll_rule]
lemma bondRule :
    SyntaxFor (FreeRate (Bond (E := E) C k A))
      (bank C k A).basket (fiber E) (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

omit [SlabAPI] [Ready] in
@[toll_rule]
lemma bondLower [h : RankOK k j] :
    Weaker (bank C k A).basket (bank C j A).basket :=
  fun hf => Bond.lower hf h.le

@[toll_rule]
lemma firmBank [h : RankOK k j] :
    Times (firm j).basket (bank C k A).basket (bank C k A).basket :=
  Ply.MulTo.rule (fun hb hf => bank_firm hb (mint_relax (.refl _) h.le hf))

/-! Restate some lemmas so results can feed `toll` directly. -/

namespace Cash

section
omit [SlabAPI] [Ready]

lemma add (hf : Cash k v f) (hg : Cash k v g) : Cash k v (f+g) :=
  Bond.add hf hg

lemma neg (hf : Cash k v f) : Cash k v (-f) := Bond.neg hf

lemma sub (hf : Cash k v f) (hg : Cash k v g) : Cash k v (f-g) :=
  Bond.sub hf hg

lemma map {T : E → F} (h : IsLinearMap ℝ T) (hf : Cash k v f) :
    Cash k v (fun x => T (f x)) := Bond.map h hf

lemma take (hf : Cash (k+1) v f) (i : Fin 4) : Cash k v ((brick i).send f) :=
  Bond.take hf i

lemma sum {ι : Type} {s : Finset ι} {a : Hy (ι → Fld E)}
    (ha : ∀ i ∈ s, Cash k v (a i)) :
    Cash k v (∑ i ∈ s, a i) := Bond.sum ha

lemma pi {ι : Type} [Fintype ι] {a : Hy (ι → Fld E)}
    (ha : ∀ i, Cash k v (a i)) :
    Cash k v (fun x i => a i x) := Bond.pi ha

omit [FiniteDimensional ℝ E] in
lemma congr (hf : Cash k v f) (e : Ev (f=g)) : Cash k v g :=
  Bond.congr hf e
end

omit [SlabAPI] in
lemma eqOn (hf : Cash k v f) (hg : Ev (Quiet g)) (e : Ev (slab.EqOn f g)) :
    Cash k v g := Bond.eqOn hf hg e

lemma send_pd (hf : Cash k v f) (j : Fin 4) :
    Cash k v (W.send (pd j f)) := Bond.send_pd W hf j

lemma pd_send (hf : Cash k v f) (j : Fin 4) :
    Cash k v (pd j (W.send f)) := Bond.pd_send W hf j

protected lemma pd (hf : Cash k v f) (j : Fin 4) :
    Cash (k+1) v (pd j f) := Bond.pd hf j

lemma parts (hf : Cash k v f) : Cash (k+1) v (CEFE.parts f) :=
  Bond.parts hf

omit [SlabAPI] [Ready] in
lemma up (hf : Cash k v f) : Cash (k+1) v f := Bond.up hf

lemma send (hf : Cash (k+1) v f) : Cash k v (W.send f) := Bond.send W hf

end Cash

/-! ## Scaling and a slowly increasing exponential rate -/

omit [SlabAPI]
section
omit [Ready]

lemma folio_compare [UIdx] (hs : Span) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {f : Fld E} (hf : Quiet f) :
    folio k Λ f ≤ folio k 0 f ∧ folio k 0 f ≤ Real.exp Λ * folio k Λ f := by
  induction k generalizing f with
  | zero => exact ⟨localMass.anti hf.cont hΛ, localMass.exp hs hf.cont hΛ⟩
  | succ k ih =>
    simp only [folio, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ => (ih ((brick i).quiet_send hf)).1,
      Finset.sum_le_sum fun i _ => (ih ((brick i).quiet_send hf)).2⟩

lemma folio_smul [UIdx] {Λ : ℝ} (c : ℝ) {f : Fld E} (hf : Quiet f) :
    folio k Λ (c • f) = |c| * folio k Λ f := by
  induction k generalizing f with
  | zero => exact localMass.smul c
  | succ k ih =>
    simp only [folio, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(brick i).send_smul hf.toFine, ih ((brick i).quiet_send hf)]

/-- Standard choice of energy exponent, going to infinity so slowly
that even its exponential is a subpower loss. -/
def incline [UIdx] : ℝ := Real.log (Real.log w⁻¹)

lemma incline_huge : Huge 0 incline := inv_huge.log.log

lemma incline_big : 1 ≺ incline := by
  intro h
  obtain ⟨c,hc⟩ := bound_one_iff.mp h
  exact ev_const.mp (filter_all _ => (not_lt_of_ge ((le_abs_self _).trans ¡hc))
    ¡(incline_huge.const_lt c))

lemma incline_exp : Real.exp incline ≲[loss] 1 := by
  refine .trans (.of_ev_eq (inv_huge.log.pos.mono fun h => Real.exp_log h)) ?_
  exact inv_huge.log_subpow

lemma incline_loss : incline ≐[loss] 1 :=
  ⟨.trans (.of_le (incline_huge.pos.mono fun h => h.le)
    (.of_forall (by intro; rarith [Real.add_one_le_exp incline]))) incline_exp,
   loss.of_bound incline_big.bound⟩

def reserve : Currency where
  rate := incline
  nonneg := incline_huge.pos.mono fun h => h.le
  budget := Budget.base

lemma scale_small : reserve.scale ≺ 1 := by
  change (1+incline)⁻¹ ≺ 1
  ugrow [incline_big]

lemma scale_loss : reserve.scale ≐[loss] 1 := by
  refine ⟨loss.of_bound scale_small.bound, ?_⟩
  have hn : Ev (1+incline ≠ 0) := incline_huge.pos.mono fun h => (add_pos zero_lt_one h).ne'
  change 1 ≲[loss] (1+incline)⁻¹
  ugrow [hn, incline_loss.1]
end

lemma folio_loss (hf : Ev (Quiet f)) :
    folio k incline f ≐[loss] folio k 0 f := by
  have h := filter_all _ => folio_compare (k := k) ¡span (¡incline_huge.pos).le ¡hf
  refine ⟨.of_le (.of_forall folio_nonneg) (ev_and.mp h).1,
    .trans (.of_le (.of_forall folio_nonneg) (ev_and.mp h).2) ?_⟩
  ugrow [incline_exp]

omit [FiniteDimensional ℝ E] [Ready] in
lemma Bond.reserve_mk (hf : Ev (Quiet f)) (h : folio k incline f ≲ A) :
    Bond reserve k A f :=
  ⟨hf, Budget.bound_base.mpr h⟩

omit [FiniteDimensional ℝ E] [Ready] in
lemma Bond.reserve_bound (hf : Bond reserve k A f) :
    folio k incline f ≲ A := Budget.bound_base.mp hf.est

lemma Cash.deposit (hf : Cash k v f) (h : w^v ≺[loss] A) :
    Bond reserve k A f := by
  refine .reserve_mk hf.quiet ?_
  have h' : folio k incline f ≲[loss] w^v :=
    (folio_loss hf.quiet).1.trans hf.est
  have hs : folio k incline f ≺ A :=
    fun h₁ => h ((loss.of_bound h₁).trans h')
  exact hs.bound

/-- A power gain transfers even to weighted smallness (relative to a
threshold that isn't itself gaining). -/
lemma deposit_gain (hf : Gain (Cash k) v f) (h : w^v ≲[loss] A) :
    Bond reserve k (reserve.scale * A) f := by
  obtain ⟨b,hb,hg⟩ := hf
  have h' : w^v ≲[loss] reserve.scale * A := by ugrow [h, scale_loss.2]
  exact hg.deposit (fun h₁ => wp_strict hb (h'.trans h₁))

lemma Bond.release (hf : Bond reserve k A f) (h : A ≲[loss] w^v) :
    Cash k v f :=
  ⟨hf.quiet, (folio_loss hf.quiet).2.trans ((loss.of_bound hf.reserve_bound).trans h)⟩

omit [FiniteDimensional ℝ E] [Ready] in
lemma Bond.spend (hf : Bond reserve k (reserve.scale * A) f) :
    Bond reserve k A f :=
  hf.relax (Budget.bound_base.mpr (by ugrow [scale_small]))

omit [Ready] in
@[toll_rule]
lemma spendRule [h : RankOK k j] :
    Weaker (bank reserve k (reserve.scale * A)).basket (bank reserve j A).basket :=
  fun hf => Bond.lower (Bond.spend hf) h.le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability
