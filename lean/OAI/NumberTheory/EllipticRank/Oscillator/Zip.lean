module
public import OAI.NumberTheory.RankCircuits.Glaze.Spiral
public import OAI.NumberTheory.EllipticRank.Rebase.Result
public import OAI.NumberTheory.RankCircuits.HX.Leak
public import OAI.NumberTheory.EllipticRank.Oscillator.Drift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable (z : Station)

abbrev FineCut := GoodCut z.toPlates z.grid

theorem mem_restrict {x o} {U} {a : (z.V x).El o} :
    a ∈ₕ z.restrict U x ↔ (z.v x).val a ∈ₕ U := by
  rw [Sheets.restrict, mem_hull]
  constructor
  · rintro ⟨p,m,h,rfl⟩
    rw [Scope.val_view_V]
    exact m
  · intro h
    exact ⟨_,h,Zone.val_mem .., Zone.view_val ..⟩

variable {z} (p : z.Scope) {U V : z.C.Zone z.w} {x y : ℝˢ}

theorem Scope.zip (u : z.FineCut U) (w : z.Width x) :
    (p.wind w).image ((z.restrict U p.w).prod (z.restrict U x)) =
      z.restrict U (p.w+x) := by
  refine Sub.eq_of_le_of_dim_ge (Hom.image_le_iff.mpr ?_) ?_
  · intro a h
    rw [Sub.mem_prod,z.mem_restrict,z.mem_restrict] at h
    rw [z.mem_restrict, p.wind_val]
    exact U.add_mem h.1 (u.strut _ (Zone.mem_image.mpr ⟨_,h.2,rfl⟩))
  · rw [Iso.dim_image, Sub.dim_prod,
      u.dim_restrict w,u.dim_restrict p.width,u.dim_restrict (by trop),
      Scale.res_add (by trop) (by trop), mul_add]

theorem zip_leak (u : z.FineCut U) (v : z.FineCut V) (w : z.Width x) :
    (z.restrict U (p.w+x)).leak (z.restrict V (p.w+x)) =
      (z.restrict U p.w).leak (z.restrict V p.w) + (z.restrict U x).leak (z.restrict V x) := by
  rw [← p.zip u w, ← p.zip v w, Iso.leak_image, Sub.leak_prod]

/-- Exact proportionality for restricted cuts. -/
theorem restrict_leak (u : z.FineCut U) (v : z.FineCut V) (lo : 0 ≤ x) (hi : x ≤ 1) :
    (z.restrict U x).leak (z.restrict V x) =
      (z.restrict U 1).leak (z.restrict V 1) * z.G.res x := by
  let f y := (z.restrict U y).leak (z.restrict V y)
  suffices f x * z.G.res 1 = f 1 * z.G.res x by simpa using this
  refine Legal.linearOn (by unfold f; legal) (by trop) (B := z.mass U) ?_ ?_ lo hi
  · intro y a b
    unfold f
    rw [abs_of_nonneg (Sub.leak_nonneg ..)]
    apply le_trans (Sub.leak_le_dim ..)
    rw [u.dim_restrict (by trop)]
    exact mul_le_of_le_one_right (Sub.dim_nonneg _) (by rtrop)
  · intro x y a b c
    have s (w : ℝˢ) (h : z.Width w) : f (1+w) = f 1 + f w :=
      zip_leak (z := z) ⟨1,by trop⟩ u v h
    rw [← add_right_inj (f 1), ← s _ (by trop), ← add_assoc, ← add_assoc,
      ← s _ (by trop)]
    exact zip_leak (z := z) ⟨1+x,by trop⟩ u v (by trop)

end OAI.NumberTheory.RankCircuits.Square.Station
