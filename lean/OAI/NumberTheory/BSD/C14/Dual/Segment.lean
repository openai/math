module

public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
public import OAI.NumberTheory.BSD.C03.Place.Prefix
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Local duration segments (dual)

In dual orientation prefix length s corresponds to a subobject, the
`drange` of shortening, denoted `first`. A suffix cut lifts (including all
of the prefix) via `advance`, which uses the shift action of the place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC
open HeckeWeil.AR ShaFiniteness Stage Obj OrderDual Function
open scoped HeckeWeil.AR.DualLen

variable {A : AC} {s r t : ℝ} {B D : A.Bundle}

namespace BarePlace

variable (v : A.BarePlace)

/-! ### Prefix -/

/-- Prefix of a local interval of total duration t
(both durations truncated below at zero). -/
def «first» (t s : ℝ) (B : A.Bundle) : (v.RL t B).DCut :=
  toDual (v.wrapR t B (v.ideal s _))

theorem drange_shorterL (h : s ≤ t) (B : A.Bundle) :
    (v.shorterL h B.obj).drange = v.first t s B :=
  congrArg (fun U => toDual (v.wrapR t B U)) (v.ker_shorter h B.obj)

theorem first_mono (t : ℝ) (B : A.Bundle) : Monotone (fun s => v.first t s B) :=
  fun _ _ h => (v.wrapR t B).monotone (v.ideal_anti _ h)

@[simp] theorem first_self (t : ℝ) (B : A.Bundle) : v.first t t B = ⊤ := by
  rw [← v.drange_shorterL le_rfl, shorterL_refl]; rfl

theorem first_of_ge (h : t ≤ s) (B : A.Bundle) : v.first t s B = ⊤ :=
  top_unique ((v.first_self t B).ge.trans (v.first_mono _ _ h))

theorem shorterL_injective_dapply (h : s ≤ t) (X : A.C.Obj) :
    Injective (v.shorterL h X).dapply :=
  Hom.injective_dapply.mpr (v.shorterL_surjective h X)

@[simp] theorem len_dmap_shorterL (h : s ≤ t) {X : A.C.Obj} (U : ((v.redL s).obj X).DCut) :
    len ((v.shorterL h X).dmap U) = len U :=
  Hom.len_dmap_of_injective (v.shorterL_injective_dapply h X) U

@[simp] theorem len_first (t s : ℝ) (B : A.Bundle) :
    len (v.first t s B) = max (min s t) 0 * B.rank := by
  rcases le_total s t with h|h
  · rw [min_eq_left h, ← v.drange_shorterL h, ← Hom.dmap_top,
      len_dmap_shorterL, DCut.len_top]
    exact v.vol_RL ..
  · rw [min_eq_right h, v.first_of_ge h, DCut.len_top, vol_RL]

theorem first_nonpos (t : ℝ) (h : s ≤ 0) (B : A.Bundle) : v.first t s B = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [len_first, max_eq_right ((min_le_left _ _).trans h), zero_mul, DCut.len_bot]

@[simp] theorem first_zero (t : ℝ) (B : A.Bundle) : v.first t 0 B = ⊥ :=
  v.first_nonpos _ le_rfl _

variable {w : ℝ}

theorem dmap_first_le (f : v.RL t B ⟶ₒ v.RL w D) (s : ℝ) :
    f.dmap (v.first w s D) ≤ v.first t s B :=
  Hom.dmap_le_iff_le_dcomap.mpr
    ((v.wrapR w D).monotone (v.map_ideal_le s ((v.wrapRHom t B w D).symm f)))

theorem dcomap_first_of_surjective {f : v.RL t B ⟶ₒ v.RL w D}
    (hf : Surjective f) (s : ℝ) :
    f.dcomap (v.first t s B) = v.first w s D :=
  congrArg (fun U => toDual (v.wrapR w D U))
    (v.map_ideal s (f := (v.wrapRHom t B w D).symm f) hf)

theorem dmap_first_of_surjective {f : v.RL t B ⟶ₒ v.RL w D}
    (hf : Surjective f) (s : ℝ) :
    f.dmap (v.first w s D) = f.drange ⊓ v.first t s B := by
  rw [← v.dcomap_first_of_surjective hf, Hom.dmap_dcomap]

theorem dcomap_shorterL_first (h : w ≤ t) (s : ℝ) (B : A.Bundle) :
    (v.shorterL h B.obj).dcomap (v.first t s B) = v.first w s B :=
  v.dcomap_first_of_surjective (B := B) (D := B) (v.shorterL_surjective h _) s

theorem dmap_shorterL_dcomap (h : w ≤ t) (U : (v.RL t B).DCut) :
    (v.shorterL h B.obj).dmap ((v.shorterL h B.obj).dcomap U) = U ⊓ v.first t w B := by
  rw [Hom.dmap_dcomap, v.drange_shorterL h B, inf_comm]

theorem len_dcomap_shorterL (h : w ≤ t) (U : (v.RL t B).DCut) :
    len ((v.shorterL h B.obj).dcomap U) = len (U ⊓ v.first t w B) := by
  rw [← v.dmap_shorterL_dcomap h U, len_dmap_shorterL]

theorem dmap_shorterL_first (h : w ≤ t) (s : ℝ) (B : A.Bundle) :
    (v.shorterL h B.obj).dmap (v.first w s B) = v.first t (min s w) B := by
  rw [← v.dcomap_shorterL_first h, dmap_shorterL_dcomap]
  rcases le_total s w with k|k
  · rw [min_eq_left k, inf_eq_left.mpr (v.first_mono t B k)]
  · rw [min_eq_right k, inf_eq_right.mpr (v.first_mono t B k)]

/-! ### Suffix -/

section
variable (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r) (B : A.Bundle)

/-- Advance the cut by s units, including the whole prefix. -/
def advance (U : (v.RL r B).DCut) : (v.RL t B).DCut :=
  toDual (v.wrapR t B ((v.earlier hs hr e B.obj).map
    ((v.SH (-s)).cut ((v.wrapR r B).symm (ofDual U)))))

@[simp] theorem ofDual_advance (U : (v.RL r B).DCut) :
    ofDual (v.advance hs hr e B U) = v.wrapR t B ((v.earlier hs hr e B.obj).map
      ((v.SH (-s)).cut ((v.wrapR r B).symm (ofDual U)))) := rfl

theorem len_ofDual_advance (U : (v.RL r B).DCut) :
    len (ofDual (v.advance hs hr e B U)) = len (ofDual U) := by
  rw [ofDual_advance, len_wrapR, ord_len,
    A.dlen_map_of_injective (v.earlier_injective hs hr e B.free), dlen_SH]
  have h (V : (v.R r B).Cut) : len V = 0 :=
    le_antisymm ((Cut.len_le_vol _).trans_eq (v.vol_R ..)) (Cut.len_nonneg _)
  rw [h, mul_zero, add_zero, ← ord_len, ← len_wrapR,
    OrderIso.apply_symm_apply]

@[simp] theorem len_advance (U : (v.RL r B).DCut) :
    len (v.advance hs hr e B U) = s * B.rank + len U := by
  rw [DCut.len_def, len_ofDual_advance, DCut.len_def U]
  simp only [vol_RL, max_eq_left hr, max_eq_left (e.symm ▸ add_nonneg hs hr : 0 ≤ t)]
  rw [e, add_mul, add_sub_assoc]

@[simp] theorem advance_bot : v.advance hs hr e B ⊥ = v.first t s B := by
  simp [advance, «first», map_top]

@[simp] theorem advance_top : v.advance hs hr e B ⊤ = ⊤ := by
  simp [advance, map_bot]

theorem advance_inf (U V : (v.RL r B).DCut) :
    v.advance hs hr e B (U ⊓ V) = v.advance hs hr e B U ⊓ v.advance hs hr e B V := by
  simp [advance, AddFun.cut_sup, Hom.map_sup]

@[simp] theorem gap_advance (U V : (v.RL r B).DCut) :
    gap (v.advance hs hr e B U) (v.advance hs hr e B V) = gap U V := by
  rw [gap_eq, ← advance_inf, len_advance, len_advance, add_sub_add_left_eq_sub, gap_eq]

@[simp] theorem advance_le_advance {U V : (v.RL r B).DCut} :
    v.advance hs hr e B U ≤ v.advance hs hr e B V ↔ U ≤ V := by
  rw [← gap_eq_zero, gap_advance, gap_eq_zero]

theorem advance_mono : Monotone (v.advance hs hr e B) :=
  fun _ _ => (v.advance_le_advance ..).mpr

theorem first_le_advance (U : (v.RL r B).DCut) :
    v.first t s B ≤ v.advance hs hr e B U := by
  rw [← v.advance_bot hs hr e, advance_le_advance]; exact bot_le

theorem advance_sup (U V : (v.RL r B).DCut) :
    v.advance hs hr e B (U ⊔ V) = v.advance hs hr e B U ⊔ v.advance hs hr e B V := by
  symm
  refine eq_of_len_eq (sup_le ((v.advance_mono ..) le_sup_left)
    ((v.advance_mono ..) le_sup_right)) ?_
  have h := v.gap_advance hs hr e B U V
  rw [gap_eq_sup, gap_eq_sup, v.len_advance hs hr e B V] at h
  rw [v.len_advance hs hr e B (U ⊔ V)]
  linarith only [h]

end

/-! ### Advancing within one duration, via action by a place ideal -/

section
variable {X Y : A.C.Obj} (hs : 0 ≤ s) (hr : 0 ≤ r)

private def later (hs : 0 ≤ s) (U : X.Cut) : X.Cut :=
  (v.enter (neg_nonpos.mpr hs) X).map ((v.SH (-s)).cut U)

private theorem later_eq (U : X.Cut) : v.later hs U = U.incl.map (v.ideal s U.sub) := by
  rw [later, AddFun.cut, v.ideal_eq hs, ← Hom.range_comp, ← Hom.range_comp,
    enter_natural]

private theorem map_later (f : X ⟶ₒ Y) (U : X.Cut) :
    f.map (v.later hs U) = v.later hs (f.map U) := by
  rw [later, later, AddFun.cut_map, ← Hom.comp_map, ← Hom.comp_map, enter_natural]

private theorem later_le (U : X.Cut) : v.later hs U ≤ U := by
  rw [later_eq]
  exact (U.incl.map_mono le_top).trans_eq (by simp)

include hr in
private theorem later_ideal (e : t = s + r) (X : A.C.Obj) :
    v.later hs (v.ideal r X) = v.ideal t X := by
  rw [later_eq]
  exact v.ideal_ideal hr hs (e.trans (add_comm ..)) X

private theorem later_later (ht : 0 ≤ t) (e : t = s + r) (U : X.Cut) :
    v.later hs (v.later hr U) = v.later ht U := by
  rw [v.later_eq hr, ← map_later, v.later_ideal hs hr e, later_eq]

end

section
variable (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r)

private def waitCut (hs : 0 ≤ s) (U : (v.RL t B).DCut) : (v.RL t B).DCut :=
  toDual (v.wrapR t B (v.later hs ((v.wrapR t B).symm (ofDual U))))

private theorem dcomap_waitCut (f : v.RL t B ⟶ₒ v.RL w D) (U : (v.RL t B).DCut) :
    f.dcomap (v.waitCut hs U) = v.waitCut hs (f.dcomap U) :=
  congrArg (fun X => toDual (v.wrapR w D X))
    (v.map_later hs ((v.wrapRHom t B w D).symm f) ((v.wrapR t B).symm (ofDual U)))

private theorem waitCut_eq (h : r ≤ t) (U : (v.RL t B).DCut) :
    v.waitCut hs U = v.advance hs hr e B ((v.shorterL h B.obj).dcomap U) := by
  unfold waitCut advance later
  have cu : (v.wrapR r B).symm (ofDual ((v.shorterL h B.obj).dcomap U)) =
      (v.shorter h B.obj).map ((v.wrapR t B).symm (ofDual U)) := rfl
  rw [cu, AddFun.cut_map, ← Hom.comp_map, earlier_shorter]

theorem le_advance_shorterL (h : r ≤ t) (U : (v.RL t B).DCut) :
    U ≤ v.advance hs hr e B ((v.shorterL h B.obj).dcomap U) := by
  rw [← waitCut_eq]
  exact (v.wrapR t B).monotone (v.later_le hs ((v.wrapR t B).symm (ofDual U)))

theorem advance_first (hw : 0 ≤ w) (B : A.Bundle) :
    v.advance hs hr e B (v.first r w B) = v.first t (s + w) B := by
  have h : r ≤ t := by rw [e]; exact le_add_of_nonneg_left hs
  rw [← v.dcomap_shorterL_first h, ← waitCut_eq]
  exact congrArg (fun X => toDual (v.wrapR t B X))
    (v.later_ideal hs hw rfl (v.R t B))

@[simp] theorem shorterL_dcomap_dmap (h : r ≤ t) (X : A.C.Obj)
    (V : ((v.redL r).obj X).DCut) :
    (v.shorterL h X).dcomap ((v.shorterL h X).dmap V) = V :=
  Hom.dcomap_dmap_of_injective (v.shorterL_injective_dapply h X) _

theorem shorterL_surjective_dcomap (h : r ≤ t) (X : A.C.Obj) :
    Surjective (v.shorterL h X).dcomap :=
  fun V => ⟨_, v.shorterL_dcomap_dmap h X V⟩

theorem advance_advance {s' r' a : ℝ} (hs' : 0 ≤ s') (hr' : 0 ≤ r')
    (e' : r = s' + r') (ha : 0 ≤ a) (ea : t = a + r') (V : (v.RL r' B).DCut) :
    v.advance hs hr e B (v.advance hs' hr' e' B V) = v.advance ha hr' ea B V := by
  have h : r ≤ t := by rw [e]; exact le_add_of_nonneg_left hs
  have h' : r' ≤ r := by rw [e']; exact le_add_of_nonneg_left hs'
  obtain ⟨U, rfl⟩ := v.shorterL_surjective_dcomap (h'.trans h) B.obj V
  rw [← v.waitCut_eq ha, ← v.shorterL_comp h' h, Hom.comp_dcomap,
    ← v.waitCut_eq hs', ← v.dcomap_waitCut hs' (B := B) (D := B), ← v.waitCut_eq hs]
  have he : a = s + s' := by linarith only [e,e',ea]
  exact congrArg (fun X => toDual (v.wrapR t B X))
    (v.later_later hs hs' ha he ((v.wrapR t B).symm (ofDual U)))

/-! ### Naturality -/

variable {p : ℝ} (hp : 0 ≤ p) (e' : w = s + p)
variable {f : v.RL t B ⟶ₒ v.RL w D} {g : v.RL r B ⟶ₒ v.RL p D}

theorem dcomap_advance {h : r ≤ t} {k : p ≤ w}
    (hc : v.shorterL k D.obj ∘ₒ f = g ∘ₒ v.shorterL h B.obj)
    (U : (v.RL r B).DCut) :
    f.dcomap (v.advance hs hr e B U) = v.advance hs hp e' D (g.dcomap U) := by
  obtain ⟨V,rfl⟩ := v.shorterL_surjective_dcomap h B.obj U
  rw [← Hom.comp_dcomap, ← hc, Hom.comp_dcomap, ← waitCut_eq, ← waitCut_eq,
    v.dcomap_waitCut hs f]

theorem gap_dmap_advance {h : r ≤ t} {k : p ≤ w}
    (hc : v.shorterL k D.obj ∘ₒ f = g ∘ₒ v.shorterL h B.obj)
    (V : (v.RL p D).DCut) (U : (v.RL r B).DCut) :
    gap (f.dmap (v.advance hs hp e' D V)) (v.advance hs hr e B U) =
      gap (g.dmap V) U := by
  rw [Hom.gap_dmap, v.dcomap_advance hs hr e hp e' hc, gap_advance, Hom.gap_dmap]

theorem dmap_advance {h : r ≤ t} {k : p ≤ w}
    (hc : v.shorterL k D.obj ∘ₒ f = g ∘ₒ v.shorterL h B.obj)
    (V : (v.RL p D).DCut) :
    f.dmap (v.advance hs hp e' D V) ⊔ v.first t s B =
      v.advance hs hr e B (g.dmap V) := by
  have hle : f.dmap (v.advance hs hp e' D V) ≤ v.advance hs hr e B (g.dmap V) := by
    rw [← gap_eq_zero, v.gap_dmap_advance hs hr e hp e' hc, gap_self]
  refine eq_of_len_eq (sup_le hle (v.first_le_advance ..)) ?_
  rw [← v.advance_bot hs hr e]
  have hz := v.gap_dmap_advance hs hr e hp e' hc V ⊥
  rw [gap_eq_sup, gap_eq (g.dmap V), inf_bot_eq, len_advance, DCut.len_bot,
    add_zero, sub_zero] at hz
  rw [v.len_advance hs hr e B (g.dmap V), ← hz, add_sub_cancel]

end

variable (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r)

theorem dcomap_redL_advance (f : B.obj ⟶ₒ D.obj) (U : (v.RL r B).DCut) :
    ((v.redL t).map f).dcomap (v.advance hs hr e B U) =
      v.advance hs hr e D (((v.redL r).map f).dcomap U) := by
  have h : r ≤ t := by rw [e]; exact le_add_of_nonneg_left hs
  exact v.dcomap_advance hs hr e hr e (v.shorterL_natural h f) U

theorem dmap_redL_advance (f : B.obj ⟶ₒ D.obj) (V : (v.RL r D).DCut) :
    ((v.redL t).map f).dmap (v.advance hs hr e D V) ⊔ v.first t s B =
      v.advance hs hr e B (((v.redL r).map f).dmap V) := by
  have h : r ≤ t := by rw [e]; exact le_add_of_nonneg_left hs
  exact v.dmap_advance hs hr e hr e (v.shorterL_natural h f) V

section
variable {p : ℝ} (hp : 0 ≤ p) (e' : w = s + p) (h : w ≤ t) (k : p ≤ r)

theorem dcomap_shorterL_advance (U : (v.RL r B).DCut) :
    (v.shorterL h B.obj).dcomap (v.advance hs hr e B U) =
      v.advance hs hp e' B ((v.shorterL k B.obj).dcomap U) := by
  have a : r ≤ t := by rw [e]; exact le_add_of_nonneg_left hs
  have b : p ≤ w := by rw [e']; exact le_add_of_nonneg_left hs
  exact v.dcomap_advance hs hr e hp e' ((v.shorterL_comp b h _).trans
    (v.shorterL_comp k a _).symm) U

theorem dmap_shorterL_advance (V : (v.RL p B).DCut) :
    (v.shorterL h B.obj).dmap (v.advance hs hp e' B V) =
      v.advance hs hr e B ((v.shorterL k B.obj).dmap V) := by
  have a : r ≤ t := by rw [e]; exact le_add_of_nonneg_left hs
  have b : p ≤ w := by rw [e']; exact le_add_of_nonneg_left hs
  rw [← v.dmap_advance hs hr e hp e' (B := B) (D := B)
    ((v.shorterL_comp b h _).trans (v.shorterL_comp k a _).symm)]
  symm
  apply sup_eq_left.mpr
  have l : s ≤ w := by rw [e']; exact le_add_of_nonneg_right hp
  simpa [v.dmap_shorterL_first h, min_eq_left l] using
    (v.shorterL h B.obj).dmap_mono (v.first_le_advance hs hp e' B V)
end

/-! ### Application to specialization -/

/-- The lift of a specialization is the specialization plus prefix.
Only the length rule and compatibility with both shortenings are needed. -/
theorem advance_of_regular (X : (v.RL t B).DCut)
    {a : ℝ} (h : r ≤ t) (k : s ≤ t)
    (ht : len X = t * a) (hs' : len ((v.shorterL k B.obj).dcomap X) = s * a)
    (hr' : len ((v.shorterL h B.obj).dcomap X) = r * a) :
    v.advance hs hr e B ((v.shorterL h B.obj).dcomap X) = X ⊔ v.first t s B := by
  symm
  refine eq_of_len_eq (sup_le (v.le_advance_shorterL ..) (v.first_le_advance ..)) ?_
  rw [len_advance, hr']
  have m := ValLat.len_val X (v.first t s B)
  rw [← v.len_dcomap_shorterL k, hs', ht, len_first, min_eq_left k, max_eq_left hs] at m
  have : t * a = s * a + r * a := by rw [e, add_mul]
  linarith only [m,this]

theorem advance_dsp {X : B.DCut} (hx : B.DGood X) :
    v.advance hs hr e B (v.dsp r B X) = v.dsp t B X ⊔ v.first t s B := by
  have a : r ≤ t := by rw [e]; exact le_add_of_nonneg_left hs
  have b : s ≤ t := by rw [e]; exact le_add_of_nonneg_right hr
  rw [← v.dcomap_shorterL_dsp a]
  apply v.advance_of_regular hs hr e _ a b (a := len X)
  · rw [v.len_dsp t hx, max_eq_left (hr.trans a)]
  · rw [v.dcomap_shorterL_dsp b B, v.len_dsp s hx, max_eq_left hs]
  · rw [v.dcomap_shorterL_dsp a B, v.len_dsp r hx, max_eq_left hr]

end BarePlace

namespace Place
variable [A.Tensor] (v : A.Place)

theorem advance_dspec (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r) (B : A.Bundle)
    (X : B.DCut) :
    v.advance hs hr e B (v.dspec r B X) = v.dspec t B X ⊔ v.first t s B := by
  have a : r ≤ t := by rw [e]; exact le_add_of_nonneg_left hs
  have b : s ≤ t := by rw [e]; exact le_add_of_nonneg_right hr
  rw [← v.dcomap_shorterL_dspec a]
  apply v.advance_of_regular hs hr e _ a b (a := len X)
  · rw [len_dspec, max_eq_left (hr.trans a)]
  · rw [v.dcomap_shorterL_dspec b B, len_dspec, max_eq_left hs]
  · rw [v.dcomap_shorterL_dspec a B, len_dspec, max_eq_left hr]

end Place
end OAI.NumberTheory.BSD.AC
