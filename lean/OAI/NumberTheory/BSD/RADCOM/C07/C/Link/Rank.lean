module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Link.Width
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Link.Ray

/-!
# Exact length on link rays, also for images

If module lengths agree with the product rule on split widths,
they agree along link rays too. In particular we get a zero-intercept
ray; for a pair of modules we also have image rank scaling along the ray
if known on split widths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.LinkRay

open Sheet Filter Topology Pen

variable {T : Tower} {C : Sheet} {ℓ : C.LocLen}
  {L : LinkRay} {F G F' G' : Pen T C} {u : HMat ℕ}

/-- Modules old and new with a product rule on split widths. -/
structure Pair (L : LinkRay) (F F' : Pen T C) (ℓ : C.LocLen) : Prop extends
    Window L F.supp F'.supp F.dom F'.dom where
  ex : F.Ex
  ex' : F'.Ex
  loc : F.IsLocal ℓ
  loc' : F'.IsLocal ℓ
  scale (u t) : u ∈ F.dom → 0 < t → ℓ.obj (F'.obj (u + L.test t)) = t * ℓ.obj (F.obj u)

variable [T.Laws] [Pen.Steps]

omit [Pen.Steps] in
private theorem axis_on {i} {S} (hi : i ∈ S) : (axis i).On S :=
  (axis_width hi).on

namespace Pair
variable (h : Pair L F F' ℓ)
include h

theorem len (hu : u ∈ F.dom) {t : ℚ} (ht : 0 < t) :
    ℓ.obj (F'.obj (L.point u t)) = t * ℓ.obj (F.obj u) := by
  let f (t : ℚ) := ℓ.obj (F'.obj (L.point u t))
  let b := f (1+1) - f 1
  apply affine_of_limit f _ (h.limit hu _ _
    (h.ex.tendsto_len_ray h.loc (axis_on h.hx) (.axis _) hu)
    (h.ex'.toSeparated.rank_mono h.loc') h.scale) (f 1 - b) b _ ht
  intro x hx
  have e : f x = f 1 + (x - ((1:ℚ) : ℝ)) * b :=
    h.ex'.len_ray h.loc' h.dir_on h.dir_step (h.mem hu zero_lt_one) (h.mem hu hx)
  rw [e, Rat.cast_one]
  ring

theorem len_one (hu : u ∈ F.dom) :
    ℓ.obj (F'.obj (L.base u + L.dir)) = ℓ.obj (F.obj u) := by
  simpa [point] using h.len hu zero_lt_one

theorem zeroRay (hu : u ∈ F.dom) : F'.ZeroRay ℓ (L.base u) L.dir where
  step := h.dir_step
  mem ht := h.mem hu ht
  rank ht := by rw [h.len_one hu]; exact h.len hu ht

theorem image_len [C.Ab] (g : Pair L G G' ℓ)
    (hD : F.dom ⊆ G.dom) (hD' : F'.dom ⊆ G'.dom) {a a' : HMat ℕ → C.Arr}
    (ha : F.HomOn G a F.dom) (ha' : F'.HomOn G' a' F'.dom)
    (scale : ∀ u t, u ∈ F.dom → 0 < t → ℓ.arr (a' (u + L.test t)) = t * ℓ.arr (a u))
    (hu : u ∈ F.dom) {t : ℚ} (ht : 0 < t) :
    ℓ.arr (a' (L.point u t)) = t * ℓ.arr (a u) := by
  apply affine_of_limit (fun t => ℓ.arr (a' (L.point u t))) _ (h.limit hu _ _
    (ha.tendsto_image_ray h.ex g.ex.toLex h.loc hD (axis_on h.hx) (.axis _) hu)
    (ha'.image_mono h.ex'.toSeparated g.ex'.toSeparated hD' h.loc') scale)
    0 (ℓ.arr (a' (L.base u + L.dir))) _ ht
  intro x hx
  rw [zero_add]
  exact ha'.image_ray h.ex' g.ex'.toLex h.loc' g.loc' hD'
    (h.zeroRay hu) (g.zeroRay (hD hu)) hx

end Pair
end OAI.NumberTheory.BSD.RADCOM.LinkRay
