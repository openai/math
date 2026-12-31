module

public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Regular

/-!
# Parameter-dependent space integrals

The cube integral is an NI functional. This already gives regularity and
differentiation, on rather general parameter domains. We obtain Fubini,
translation invariance, and hence integration by parts (differentiate
translation invariance), without going back to representatives.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section
namespace SpatialIntegral

open Set Filter

variable [Scale] {d : ℕ}
variable {X Y : Type} {E F : ℕ → Type}
variable [Model X E] [Model Y F]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y F]
variable {S : Set X} {r : 𝓡} {f : X → AsymptoticVector d → Y}

theorem isNIFunctional_cubeIntegral (r : 𝓡) :
    IsNIFunctional (Y := Y) (ccube d r) (cubeIntegral r) where
  congr := cubeIntegral_congr
  add := cubeIntegral_add
  smul hf c := cubeIntegral_map hf (L := c • ContinuousLinearMap.id 𝓡 Y)
    ((NearlyInternalOn.const c).smul NearlyInternalOn.id)
  ni := NearlyInternalOn.cubeIntegral

/-! ## Regularity -/

section

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X E]
variable [FiniteDimensional 𝓡 X]

theorem regularOn_cubeIntegral (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S)
    (hf : ∀ t ∈ ccube d r, RegularOn (fun x ↦ f x t) S)
    (hn : ∀ vs, NearlyInternalOn
      (fun p : X × AsymptoticVector d ↦ cds S vs (fun x ↦ f x p.2) p.1) (S ×ˢ ccube d r)) :
    RegularOn (fun x ↦ cubeIntegral r (f x)) S ∧
      ∀ x ∈ S, ∀ vs, cds S vs (fun y ↦ cubeIntegral r (f y)) x =
        cubeIntegral r (fun t ↦ cds S vs (fun y ↦ f y t) x) :=
  (isNIFunctional_cubeIntegral r).regOn hs hu hf hn

omit [Model X E] [Model Y F] [ModelVectorSpace X E] [ModelVectorSpace Y F] [FiniteDimensional 𝓡 X] in
theorem UniformSupportOn.cds
    (hs : UniformSupportOn (fun p : X × AsymptoticVector d ↦ f p.1 p.2) S) (vs : List X) :
    UniformSupportOn (fun p : X × AsymptoticVector d ↦ cds S vs (fun x ↦ f x p.2) p.1) S := by
  obtain ⟨R, hR⟩ := hs
  exact ⟨R, fun x hx t ht ↦ (cds_congr (fun x hx ↦ hR x hx t ht) hx vs).trans (cds_zero vs)⟩

/-- Joint regularity not required here: we ask for regularity in the parameter
and for all its parameter derivatives to be nearly-internal in (parameters, integration variables).
We ask uniformly bounded spatial support. -/
theorem regularOn_spaceIntegral (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S)
    (hf : ∀ t, RegularOn (fun x ↦ f x t) S)
    (hn : ∀ vs, NearlyInternalOn
      (fun p : X × AsymptoticVector d ↦ cds S vs (fun x ↦ f x p.2) p.1) (S ×ˢ univ))
    (hb : UniformSupportOn (fun p : X × AsymptoticVector d ↦ f p.1 p.2) S) :
    RegularOn (fun x ↦ spaceIntegral (f x)) S ∧
      ∀ x ∈ S, ∀ vs, cds S vs (fun y ↦ spaceIntegral (f y)) x =
        spaceIntegral (fun t ↦ cds S vs (fun y ↦ f y t) x) := by
  have he := NearlyInternalOn.eventually_space_eq (f := f) (hn []) hb
  have hd (r : 𝓡) := regularOn_cubeIntegral hs hu (r := r)
    (fun t _ ↦ hf t) (fun v ↦ (hn v).mono (prod_mono_right (subset_univ _)))
  constructor
  · obtain ⟨r, hr⟩ := he.exists
    exact (hd r).1.congr hr
  intro x hx vs
  obtain ⟨r, h₁, h₂⟩ := (he.and (NearlyInternalOn.eventually_space_eq
    (f := fun y t ↦ cds S vs (fun x ↦ f x t) y) (hn vs) (hb.cds vs))).exists
  exact ((cds_congr h₁ hx vs).trans ((hd r).2 x hx vs)).trans (h₂ hx).symm

section Joint

variable (hf : RegularOn (fun p : X × AsymptoticVector d ↦ f p.1 p.2) (S ×ˢ univ))
  (hb : UniformSupportOn (fun p : X × AsymptoticVector d ↦ f p.1 p.2) S)
  (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S)
include hf hb hs hu

private theorem joint :
    RegularOn (fun x ↦ spaceIntegral (f x)) S ∧
      ∀ x ∈ S, ∀ vs, cds S vs (fun y ↦ spaceIntegral (f y)) x =
        spaceIntegral (fun t ↦ cds S vs (fun y ↦ f y t) x) :=
  regularOn_spaceIntegral hs hu (fun t ↦ hf.holdRight (mem_univ t))
    (fun vs ↦ (hf.sliceCds_left_with hu vs).ni) hb

theorem RegOn.spaceIntegral :
    RegularOn (fun x ↦ spaceIntegral (f x)) S :=
  (joint hf hb hs hu).1

theorem RegOn.cds_spaceIntegral {x : X} (hx : x ∈ S) (vs : List X) :
    AsymptoticField.cds S vs (fun y ↦ SpatialIntegral.spaceIntegral (f y)) x =
      SpatialIntegral.spaceIntegral (fun t ↦ AsymptoticField.cds S vs (fun y ↦ f y t) x) :=
  (joint hf hb hs hu).2 x hx vs

omit hs hu

theorem RegOn.spaceIntegral_open (hs : IsOpen S) :
    RegularOn (fun x ↦ SpatialIntegral.spaceIntegral (f x)) S :=
  RegOn.spaceIntegral hf hb (.of_isOpen hs) hs.uniqueDiffOn

theorem RegOn.cds_spaceIntegral_open (hs : IsOpen S)
    {x : X} (hx : x ∈ S) (vs : List X) :
    AsymptoticField.cds univ vs (fun y ↦ SpatialIntegral.spaceIntegral (f y)) x =
      SpatialIntegral.spaceIntegral (fun t ↦ AsymptoticField.cds univ vs (fun y ↦ f y t) x) := by
  simpa only [cds_of_mem_nhds (hs.mem_nhds hx)] using
    RegOn.cds_spaceIntegral hf hb (.of_isOpen hs) hs.uniqueDiffOn hx vs

end Joint

end

/-! ## Slicing and Fubini -/

section Slice

variable {f : AsymptoticVector (d+1) → Y}

omit [ModelVectorSpace Y F] [NormedSpace 𝓡 Y] in
private theorem Spaceable.tail_support (hf : Spaceable f) :
    UniformSupportOn (fun p : 𝓡 × AsymptoticVector d ↦ f (Fin.cons p.1 p.2)) univ := by
  obtain ⟨R, h⟩ := hf.supp
  refine ⟨R, fun x _ y hy ↦ h _ ?_⟩
  rw [norm_ccons]
  exact hy.trans_le (le_max_right ..)

omit [ModelVectorSpace Y F] [NormedSpace 𝓡 Y] in
theorem Spaceable.slice (hf : Spaceable f) (x : 𝓡) :
    Spaceable (fun y ↦ f (Fin.cons x y)) :=
  ⟨hf.ni.after (by fun_prop), hf.tail_support.slice (mem_univ x)⟩

theorem Spaceable.slice_integral (hf : Spaceable f) :
    NearlyInternal (fun x ↦ spaceIntegral (fun y ↦ f (Fin.cons x y))) ∧
      BoundedSupport (fun x ↦ spaceIntegral (fun y ↦ f (Fin.cons x y))) := by
  constructor
  · exact NearlyInternalOn.spaceIntegral (hf.ni.after (by fun_prop)) hf.tail_support
  · obtain ⟨R, h⟩ := hf.supp
    refine ⟨R, fun x hx ↦ ?_⟩
    have he (y : AsymptoticVector d) := h (Fin.cons x y) (by
      rw [norm_ccons]; exact hx.trans_le (le_max_left ..))
    simp [he]

theorem Spaceable.eventually_cons (hf : Spaceable f) :
    ∀ᶠ r in atTop, spaceIntegral f =
      intervalIntegral (-r) r (fun x ↦ spaceIntegral (fun y ↦ f (Fin.cons x y))) := by
  filter_upwards [hf.eventually_eq, hf.tail_support.eventually_eq
    (f := fun x y ↦ f (Fin.cons x y)) (fun x _ ↦ (hf.slice x).ni)] with r h₁ h₂
  exact h₁.trans (intervalIntegral_congr fun _ _ ↦ (h₂ _ trivial).symm)

end Slice

namespace IsNIFunctional

variable {Z : Type} {G : ℕ → Type} [Model Z G]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] {L : (X → Y) → Z}

theorem comm_cubeIntegral [ModelVectorSpace Z G] (h : IsNIFunctional S L)
    (hf : NearlyInternalOn (fun p ↦ f p.1 p.2) (S ×ˢ ccube d r)) :
    cubeIntegral r (fun y ↦ L (fun x ↦ f x y)) = L (fun x ↦ cubeIntegral r (f x)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hn := NearlyInternalOn.cube_split hf
    have hm := NearlyInternalOn.cubeIntegral hn (f := fun (q : X × 𝓡) y ↦ f q.1 (Fin.cons q.2 y))
    simp only [cubeIntegral]
    rw [← h.comm_intervalIntegral (f := fun t x ↦ cubeIntegral r (fun y ↦ f x (Fin.cons t y)))
      hm.swapPair]
    exact intervalIntegral_congr fun t ht ↦
      ih (f := fun x y ↦ f x (Fin.cons t y))
        (hn.comp ((NearlyInternalOn.id.fst.prod (.const t)).prod NearlyInternalOn.id.snd)
          (fun _ p ↦ ⟨⟨p.1, ht⟩, p.2⟩))

omit [ModelVectorSpace Y F] in
theorem spaceable (h : IsNIFunctional S L)
    (hf : NearlyInternalOn (fun p ↦ f p.1 p.2) (S ×ˢ univ))
    (hs : UniformSupportOn (fun p ↦ f p.1 p.2) S) :
    Spaceable (fun y ↦ L (fun x ↦ f x y)) := by
  obtain ⟨R, hR⟩ := hs
  refine ⟨h.ni hf.swapPair, R, fun y hy ↦ Eq.trans (h.congr ?_) h.zero⟩
  exact fun _ hx ↦ hR _ hx y hy

/-- Fubini: space integration commutes with every NI functional
(in particular interval and cube integrals). -/
theorem comm_spaceIntegral [ModelVectorSpace Z G] (h : IsNIFunctional S L)
    (hf : NearlyInternalOn (fun p ↦ f p.1 p.2) (S ×ˢ univ))
    (hs : UniformSupportOn (fun p ↦ f p.1 p.2) S) :
    spaceIntegral (fun y ↦ L (fun x ↦ f x y)) = L (fun x ↦ spaceIntegral (f x)) := by
  obtain ⟨r, h₁, h₂⟩ :=
    ((IsNIFunctional.spaceable h hf hs).eventually_eq.and
      (NearlyInternalOn.eventually_space_eq hf hs)).exists
  rw [h₁, IsNIFunctional.comm_cubeIntegral h (hf.mono (prod_mono_right (subset_univ _)))]
  exact h.congr h₂.symm

end IsNIFunctional

theorem cubeIntegral_intervalIntegral {f : AsymptoticVector d → 𝓡 → Y} {a b : 𝓡}
    (hf : NearlyInternalOn (fun p : AsymptoticVector d × 𝓡 ↦ f p.1 p.2) (ccube d r ×ˢ uIcc a b)) :
    cubeIntegral r (fun x ↦ intervalIntegral a b (f x)) =
      intervalIntegral a b (fun t ↦ cubeIntegral r (fun x ↦ f x t)) :=
  IsNIFunctional.comm_cubeIntegral (isNIFunctional_intervalIntegral a b)
    (f := fun t x ↦ f x t) hf.swapPair

theorem spaceIntegral_intervalIntegral {a b : 𝓡} {f : AsymptoticVector d → 𝓡 → Y}
    (hf : NearlyInternalOn (fun p : AsymptoticVector d × 𝓡 ↦ f p.1 p.2) (univ ×ˢ uIcc a b))
    (hb : UniformSupportOn (fun p : 𝓡 × AsymptoticVector d ↦ f p.2 p.1) (uIcc a b)) :
    spaceIntegral (fun x ↦ intervalIntegral a b (f x)) =
      intervalIntegral a b (fun t ↦ spaceIntegral (fun x ↦ f x t)) :=
  IsNIFunctional.comm_spaceIntegral (isNIFunctional_intervalIntegral a b)
    (f := fun t x ↦ f x t) hf.swapPair hb

section

variable {e : ℕ} {g : AsymptoticVector d → AsymptoticVector e → Y}
  (hg : NearlyInternal (fun p : AsymptoticVector d × AsymptoticVector e ↦ g p.1 p.2))
  (hs : UniformSupportOn (fun p : AsymptoticVector d × AsymptoticVector e ↦ g p.1 p.2) univ)
  (ht : UniformSupportOn (fun p : AsymptoticVector e × AsymptoticVector d ↦ g p.2 p.1) univ)

include hg hs ht

theorem spaceable_spaceIntegral : Spaceable (fun x ↦ spaceIntegral (g x)) := by
  obtain ⟨R, hR⟩ := ht
  refine ⟨NearlyInternalOn.spaceIntegral (hg.mono (subset_univ _)) hs, R, fun x hx ↦ ?_⟩
  have e : g x = fun _ ↦ 0 := funext fun y ↦ hR y trivial x hx
  dsimp only
  rw [e, spaceIntegral_zero]

theorem spaceIntegral_swap :
    spaceIntegral (fun x ↦ spaceIntegral (g x)) =
      spaceIntegral (fun y ↦ spaceIntegral (fun x ↦ g x y)) := by
  -- Freeze one truncation, then commute with that NI functional.
  obtain ⟨r, h₁, h₂⟩ := ((spaceable_spaceIntegral hg hs ht).eventually_eq.and
    (ht.eventually_eq (f := fun y x ↦ g x y) (fun y _ ↦
      hg.after (NearlyInternalOn.id.prod (.const y))))).exists
  rw [h₁, ← (IsNIFunctional.comm_spaceIntegral (isNIFunctional_cubeIntegral r))
    (hg.mono (subset_univ _)) _]
  · exact congrArg _ (funext fun y ↦ (h₂ y trivial).symm)
  · obtain ⟨R, hR⟩ := hs
    exact ⟨R, fun x _ ↦ hR x trivial⟩

end

/-! ## Translation invariance -/

private theorem intervalIntegral_translate {f : 𝓡 → Y}
    (hf : NearlyInternal f) (hb : BoundedSupport f) (v : 𝓡) :
    ∀ᶠ r in atTop, intervalIntegral (-r) r (fun t ↦ f (v + t)) = intervalIntegral (-r) r f := by
  obtain ⟨R, hR⟩ := hb
  obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop 0).and (eventually_lt_norm R)).exists
  have e {a b} := intervalIntegral_stable (a := a) (b := b) hf hs (fun x hx ↦ hR x (hs'.trans_le hx))
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (v + s),
    eventually_ge_atTop (s - v)] with r hr h₁ h₂
  rw [intervalIntegral_comp_add_left (hf.mono (subset_univ _))]
  have low : v + -r ≤ -s := by simpa [← sub_eq_add_neg] using neg_le_neg (le_sub_iff_add_le'.mpr h₁)
  exact (e low (sub_le_iff_le_add'.mp h₂)).trans (e (neg_le_neg hr) hr).symm

section Translation

variable {f : AsymptoticVector d → Y}

omit [ModelVectorSpace Y F] [NormedSpace 𝓡 Y] in
theorem Spaceable.translate (hf : Spaceable f) (v : AsymptoticVector d) :
    Spaceable (fun x ↦ f (v + x)) := by
  simp_rw [add_comm v]
  exact ⟨hf.ni.after (by fun_prop), (hf.supp.translateUniform _).slice
    (mem_ball_zero_iff.mpr (lt_add_one ‖v‖))⟩

/-- Translation invariance, by slicing and induction on dimension. -/
theorem spaceIntegral_translate (hf : Spaceable f) (v : AsymptoticVector d) :
    spaceIntegral (fun x ↦ f (v + x)) = spaceIntegral f := by
  induction d with
  | zero =>
    have he (x) : v + x = x := Subsingleton.elim ..
    simp [he]
  | succ d ih =>
    have hci := intervalIntegral_translate hf.slice_integral.1 hf.slice_integral.2 (v 0)
    obtain ⟨r, h₁, h₂, h₃⟩ :=
      (((hf.translate v).eventually_cons).and (hf.eventually_cons.and hci)).exists
    rw [h₁, h₂, ← h₃]
    apply intervalIntegral_congr
    intro t _
    refine Eq.trans ?_ (ih (hf.slice (v 0 + t)) (Fin.tail v))
    refine congrArg _ (funext fun y ↦ congrArg f ?_)
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]

end Translation

/-- Averaging a localized integral over all centers reproduces the integral. -/
theorem spaceIntegral_smul_both {f : AsymptoticVector d → Y}
    {χ : AsymptoticVector d → 𝓡} (hf : Spaceable f)
    (hc : Spaceable χ) :
    Spaceable (fun a ↦ spaceIntegral (fun y ↦ χ (-y + a) • f y)) ∧
    spaceIntegral (fun a ↦ spaceIntegral (fun y ↦ χ (-y + a) • f y)) =
      spaceIntegral χ • spaceIntegral f := by
  let g a y := χ (-y + a) • f y
  have hn : NearlyInternal (fun p : AsymptoticVector d × AsymptoticVector d ↦ g p.1 p.2) :=
    (hc.ni.after (NearlyInternalOn.id.snd.neg.add NearlyInternalOn.id.fst)).smul
      (hf.ni.after NearlyInternalOn.id.snd)
  obtain ⟨R, hR⟩ := hf.supp
  obtain ⟨S, hS⟩ := hc.supp.translateUniform (R + 1)
  have hs : UniformSupportOn (fun p ↦ g p.1 p.2) univ :=
    ⟨R, fun _ _ _ hy ↦ by dsimp only [g]; rw [hR _ hy, smul_zero]⟩
  have ht : UniformSupportOn (fun p ↦ g p.2 p.1) univ := by
    refine ⟨S, fun y _ a ha ↦ ?_⟩
    dsimp only [g]
    rcases lt_or_ge R ‖y‖ with hy | hy
    · rw [hR _ hy, smul_zero]
    have hm : -y ∈ Metric.ball 0 (R + 1) := mem_ball_zero_iff.mpr (by
      rw [norm_neg]; exact hy.trans_lt (lt_add_one _))
    dsimp only at hS
    rw [add_comm (-y), hS _ hm a ha, zero_smul]
  refine ⟨spaceable_spaceIntegral hn hs ht, (spaceIntegral_swap hn hs ht).trans ?_⟩
  rw [← spaceIntegral_smul hf]
  apply congrArg spaceIntegral
  funext y
  rw [← spaceIntegral_translate hc (-y)]
  exact spaceIntegral_clm (hc.translate _) (.toSpanSingleton 𝓡 (f y))

section

variable {f : AsymptoticVector d → Y}

/-! ## Integration by parts -/

theorem spaceIntegral_cds (hf : Regular f) (hb : BoundedSupport f)
    {vs : List (AsymptoticVector d)} (hv : vs ≠ []) :
    spaceIntegral (cds univ vs f) = 0 := by
  have hn : RegularOn (fun p : AsymptoticVector d × AsymptoticVector d ↦ f (p.1 + p.2))
    (Metric.ball 0 1 ×ˢ univ) :=
    hf.after (by fun_prop)
  have he := RegOn.cds_spaceIntegral_open hn (f := fun x y ↦ f (x + y))
    (by simpa only [add_comm] using hb.translateUniform 1)
    Metric.isOpen_ball (Metric.mem_ball_self one_pos) vs
  have h (t : AsymptoticVector d) : cds univ vs (fun y ↦ f (y + t)) 0 = cds univ vs f t := by
    simp_rw [add_comm _ t]
    rw [CDR.cds_after_const_add t (hf.cdr uniqueDiffOn_univ trivial), add_zero]
  simp_rw [spaceIntegral_translate ⟨hf.ni, hb⟩, cds_const _ hv, h] at he
  exact he.symm

theorem spaceIntegral_dirDerivWithin (hf : Regular f)
    (hb : BoundedSupport f) (v : AsymptoticVector d) :
    spaceIntegral (dirDerivWithin univ v f) = 0 :=
  spaceIntegral_cds (vs := [v]) hf hb (List.cons_ne_nil v [])

theorem spaceIntegral_smul_dirDerivWithin {g : AsymptoticVector d → 𝓡}
    (hg : Regular g) (hf : Regular f)
    (hb : BoundedSupport g ∨ BoundedSupport f) (v : AsymptoticVector d) :
    spaceIntegral (fun x ↦ g x • dirDerivWithin univ v f x) =
      -spaceIntegral (fun x ↦ dirDerivWithin univ v g x • f x) := by
  have hdg := (hg.cd uniqueDiffOn_univ v).ni
  have hdf := (hf.cd uniqueDiffOn_univ v).ni
  obtain ⟨h₀, h₁, h₂⟩ : Spaceable (fun x ↦ g x • f x) ∧
      Spaceable (fun x ↦ dirDerivWithin univ v g x • f x) ∧
      Spaceable (fun x ↦ g x • dirDerivWithin univ v f x) := by
    rcases hb with h | h
    · exact ⟨.smul_right ⟨hg.ni, h⟩ hf.ni, .smul_right ⟨hdg, h.cd _⟩ hf.ni,
        .smul_right ⟨hg.ni, h⟩ hdf⟩
    · exact ⟨.smul_left ⟨hf.ni, h⟩ hg.ni, .smul_left ⟨hf.ni, h⟩ hdg,
        .smul_left ⟨hdf, h.cd _⟩ hg.ni⟩
  rw [eq_neg_iff_add_eq_zero, add_comm, ← spaceIntegral_add h₁ h₂]
  refine Eq.trans (congrArg spaceIntegral (funext fun x ↦ ?_))
    (spaceIntegral_dirDerivWithin (hg.smul hf) h₀.supp v)
  exact ((hg.cdr uniqueDiffOn_univ trivial).dirDerivWithin_smul
    (hf.cdr uniqueDiffOn_univ trivial) v).symm

end

end SpatialIntegral

end

end OAI.Analysis.AsymptoticField
