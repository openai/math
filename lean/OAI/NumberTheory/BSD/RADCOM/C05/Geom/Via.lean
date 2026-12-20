module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.AtCut

/-!
# Rank maps lifted to flags

Convenience predicates bundling a function on typed flags with properties
of-and-through an inducing map on cuts. This helps in working directly with
the needed function, rather than having to transport lemmas across
identifications with `OAI.NumberTheory.ShaFiniteness.pushF`. The inducing map itself uses ambient cuts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete] {U : C.Cut} {V : D.Cut}

open scoped unitInterval

/-- A push on flags via `f`, contracting ranks with multiplier `c`. -/
structure Via (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop where
  nonneg : 0 ≤ c
  bot : f ⊥ = ⊥
  top : f U = V
  gap_f {A B} : A ≤ U → B ≤ U → OAI.NumberTheory.HeckeWeil.AR.gap (f A) (f B) ≤ c * OAI.NumberTheory.HeckeWeil.AR.gap A B
  eq (x) : F x = V.ofCuts fun t => f (x.atCut t)

/-- Push scaling length exactly. -/
structure ViaGrade (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop
    extends Via c f F where
  len_f {A} : A ≤ U → OAI.NumberTheory.HeckeWeil.AR.len (f A) = c * OAI.NumberTheory.HeckeWeil.AR.len A

/-- Push along a homothety of the cut lattices. -/
structure ViaEmbed (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop
    extends ViaGrade c f F where
  inf_f {A B} : A ≤ U → B ≤ U → f (A ⊓ B) = f A ⊓ f B

variable {c : ℝ} {f : C.Cut → D.Cut} {F : U.Flag → V.Flag}

namespace Via

variable (h : Via c f F)
include h

theorem mono_f {A B} (ab : A ≤ B) (b : B ≤ U) : f A ≤ f B := by
  have k := h.gap_f (ab.trans b) b
  rw [gap_eq_zero.mpr ab, mul_zero] at k
  exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))

theorem le {A} (a : A ≤ U) : f A ≤ V :=
  (h.mono_f a le_rfl).trans h.top.le

def cutMap (A : Set.Iic U) : Set.Iic V :=
  ⟨f A, h.le A.2⟩

theorem push : Push c h.cutMap where
  nonneg := h.nonneg
  bot := Subtype.ext h.bot
  top := Subtype.ext h.top
  gap_le A B := h.gap_f A.2 B.2

theorem function_eq : F = pushF h.cutMap :=
  funext fun x => (h.eq x).trans <| Cut.ofCuts_eq fun t => by
    rw [atCut_pushF h.push]; rfl

theorem cut (x : U.Flag) (t : ℝ) : (F x).atCut t = f (x.atCut t) := by
  rw [h.function_eq, atCut_pushF h.push]
  rfl

theorem map_mono : Monotone F := by
  rw [h.function_eq]
  apply h.push.pushF_mono

theorem map_zero : F 0 = 0 := by
  rw [h.function_eq]
  apply h.push.pushF_zero

theorem map_shift (x : U.Flag) (s : ℝ) : F (shift x s) = shift (F x) s := by
  rw [h.function_eq]
  apply h.push.pushF_shift

theorem map_anchor (s : ℝ) : F (anchor s) = anchor s := by
  rw [h.function_eq]
  apply h.push.pushF_anchor

theorem map_dil (s : ℝ) (x : U.Flag) : F (dil s x) = dil s (F x) := by
  rw [h.function_eq]
  apply h.push.pushF_dil

theorem map_clip (x : U.Flag) (a b : ℝ) : F (clip x a b) = clip (F x) a b := by
  rw [h.function_eq]
  apply h.push.pushF_clip

theorem gap_map_le (x y : U.Flag) : gap (F x) (F y) ≤ c * gap x y := by
  rw [h.function_eq]
  apply h.push.gap_pushF_le

theorem d1_map_le (x y : U.Flag) : d1 (F x) (F y) ≤ c * d1 x y := by
  rw [h.function_eq]
  apply h.push.d1_pushF_le

theorem call_map_le (x y : U.Flag) (s : ℝ) :
    call (F x) (F y) s ≤ c * call x y s := by
  rw [h.function_eq]
  apply h.push.call_pushF_le

theorem dist_map_sq_le (x y : U.Flag) : dist (F x) (F y) ^ 2 ≤ c * dist x y ^ 2 := by
  rw [h.function_eq]
  apply h.push.dist_pushF_sq_le

theorem size_map_sq_le (x : U.Flag) : size (F x) ^ 2 ≤ c * size x ^ 2 := by
  rw [h.function_eq]
  apply h.push.size_pushF_sq_le

theorem lipschitz_map : LipschitzWith (Real.sqrt c).toNNReal F := by
  rw [h.function_eq]
  apply h.push.lipschitz_pushF

theorem continuous_map : Continuous F := by
  rw [h.function_eq]
  apply h.push.continuous_pushF

theorem map_chord {x y : U.Flag}
    (e : dist (F x) (F y) ^ 2 = c * dist x y ^ 2) (t : I) :
    F (chord x y t) = chord (F x) (F y) t := by
  rw [h.function_eq] at e ⊢
  apply h.push.pushF_chord e

theorem map_cadd {x y : U.Flag}
    (e : dist (F x) (F y) ^ 2 = c * dist x y ^ 2) :
    F (cadd x y) = cadd (F x) (F y) := by
  rw [h.function_eq] at e ⊢
  apply h.push.pushF_cadd e

theorem simple {x : U.Flag} (hx : Simple x) : Simple (F x) := by
  rw [h.function_eq]; exact hx.pushF h.push

theorem inCap {x : U.Flag} {a b : ℝ} (hx : InCap a b x) : InCap a b (F x) :=
  ⟨(h.map_anchor _).symm.le.trans (h.map_mono hx.1),
    (h.map_mono hx.2).trans (h.map_anchor _).le⟩

theorem map_indic {A : Set.Iic U} {B : Set.Iic V} (he : f A = B) :
    F (indic A) = indic B := by
  rw [h.function_eq, h.push.pushF_indic]
  exact congrArg indic (Subtype.ext he)

end Via

namespace ViaGrade

variable (h : ViaGrade c f F)
include h

theorem grade : Grade c h.cutMap where
  nonneg := h.nonneg
  top := h.push.top
  mono := fun _ B e => h.mono_f e B.2
  len_eq A := h.len_f A.2

theorem marginal_map (x : U.Flag) :
    displ 0 (F x) = ENNReal.ofReal c • displ 0 x := by
  rw [h.function_eq]
  apply h.grade.marginal_pushF

theorem len_map (x : U.Flag) : len (F x) = c * len x := by
  rw [h.function_eq]
  apply h.grade.len_pushF

theorem size_map_sq (x : U.Flag) : size (F x) ^ 2 = c * size x ^ 2 := by
  rw [h.function_eq]
  apply h.grade.size_pushF_sq

theorem le_pair_map (x y : U.Flag) :
    c * pair x y ≤ pair (F x) (F y) := by
  rw [h.function_eq]
  apply h.grade.le_pair_pushF

theorem displ_map_of_dist {x y : U.Flag}
    (e : dist (F x) (F y) ^ 2 = c * dist x y ^ 2) :
    displ (F x) (F y) = ENNReal.ofReal c • displ x y := by
  rw [h.function_eq] at e ⊢
  apply h.grade.displ_pushF_of_dist e

end ViaGrade

namespace ViaEmbed

variable (h : ViaEmbed c f F)
include h

theorem embed : Embed c h.cutMap where
  toGrade := h.grade
  inf A B := Subtype.ext (h.inf_f A.2 B.2)

theorem gap_map (x y : U.Flag) :
    gap (F x) (F y) = c * gap x y := by
  rw [h.function_eq]
  apply h.embed.gap_pushF

theorem call_map (x y : U.Flag) (s : ℝ) :
    call (F x) (F y) s = c * call x y s := by
  rw [h.function_eq]
  apply h.embed.call_pushF

theorem displ_map (x y : U.Flag) :
    displ (F x) (F y) = ENNReal.ofReal c • displ x y := by
  rw [h.function_eq]
  apply h.embed.displ_pushF

theorem dist_map_sq (x y : U.Flag) :
    dist (F x) (F y) ^ 2 = c * dist x y ^ 2 := by
  rw [h.function_eq]
  apply h.embed.dist_pushF_sq

theorem pair_map (x y : U.Flag) :
    pair (F x) (F y) = c * pair x y := by
  rw [h.function_eq]
  apply h.embed.pair_pushF

theorem map_chord (x y : U.Flag) (t : I) :
    F (chord x y t) = chord (F x) (F y) t := by
  rw [h.function_eq]
  apply h.embed.pushF_chord

theorem map_cadd (x y : U.Flag) :
    F (cadd x y) = cadd (F x) (F y) := by
  rw [h.function_eq]
  apply h.embed.pushF_cadd

theorem map_inf (x y : U.Flag) :
    F (x ⊓ y) = F x ⊓ F y := by
  rw [h.function_eq]
  apply h.embed.pushF_inf

theorem map_sup (x y : U.Flag) :
    F (x ⊔ y) = F x ⊔ F y := by
  rw [h.function_eq]
  apply h.embed.pushF_sup

end ViaEmbed

theorem Via.dist_map_le (h : Via 1 f F) (x y : U.Flag) : dist (F x) (F y) ≤ dist x y :=
  le_of_sq_le_sq (by simpa only [one_mul] using h.dist_map_sq_le x y) dist_nonneg

theorem ViaEmbed.dist_map (h : ViaEmbed 1 f F) (x y : U.Flag) : dist (F x) (F y) = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((h.dist_map_sq x y).trans (one_mul _))

theorem ViaEmbed.isometry (h : ViaEmbed 1 f F) : Isometry F :=
  Isometry.of_dist_eq h.dist_map

variable {E : Sheet} [E.Length] [E.Complete] {W : E.Cut}
variable {d : ℝ} {g : D.Cut → E.Cut} {G : V.Flag → W.Flag}

theorem Via.comp (hg : Via d g G) (hf : Via c f F) :
    Via (d * c) (g ∘ f) (G ∘ F) where
  nonneg := mul_nonneg hg.nonneg hf.nonneg
  bot := (congrArg g hf.bot).trans hg.bot
  top := (congrArg g hf.top).trans hg.top
  gap_f a b := by
    rw [mul_assoc]
    exact (hg.gap_f (hf.le a) (hf.le b)).trans
      (mul_le_mul_of_nonneg_left (hf.gap_f a b) hg.nonneg)
  eq x := Eq.symm (Cut.ofCuts_eq fun t => by
    rw [Function.comp_apply, Function.comp_apply, hg.cut, hf.cut])

theorem ViaGrade.comp (hg : ViaGrade d g G) (hf : ViaGrade c f F) :
    ViaGrade (d * c) (g ∘ f) (G ∘ F) where
  toVia := hg.toVia.comp hf.toVia
  len_f a := by rw [Function.comp_apply, hg.len_f (hf.le a), hf.len_f a, mul_assoc]

theorem ViaEmbed.comp (hg : ViaEmbed d g G) (hf : ViaEmbed c f F) :
    ViaEmbed (d * c) (g ∘ f) (G ∘ F) where
  toViaGrade := hg.toViaGrade.comp hf.toViaGrade
  inf_f a b := (congrArg g (hf.inf_f a b)).trans (hg.inf_f (hf.le a) (hf.le b))

theorem viaEmbed_id (U : C.Cut) : ViaEmbed 1 id (id : U.Flag → U.Flag) where
  nonneg := zero_le_one
  bot := rfl
  top := rfl
  gap_f _ _ := by simp
  eq x := (Cut.ofCuts_atCut x).symm
  len_f _ := by simp
  inf_f _ _ := rfl

theorem Ob.Flag.via_rebase {X Y : C.Ob} (e : X = Y) :
    ViaEmbed 1 _root_.id (fun x : X.Flag => x.rebase Y) := by
  subst Y
  have h : (fun x : X.Flag => x.rebase X) = _root_.id :=
    funext fun x => Cut.ofCuts_atCut x
  rw [h]
  exact viaEmbed_id _

end OAI.NumberTheory.BSD.RADCOM.Sheet
