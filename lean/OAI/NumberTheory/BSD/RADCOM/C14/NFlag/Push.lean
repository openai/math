module

public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push

/-!
# Push API for flag maps induced by embeds

Use on iso action, or on left/right extension in tensor products.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped unitInterval

variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
  {X : C.Ob} {Y : D.Ob}

/-- Predicate expressing that an operation on normalized flags realizes an
embedding at a given source/target pair. -/
structure Push (c : ℝ) (f : NC X → NC Y) (φ : C.NFlag → D.NFlag) : Prop where
  embed : Embed c f
  host {x} : x.host = X → (φ x).host = Y
  valAt {x} : x.host = X → (φ x).valAt Y = pushF f (x.valAt X)

namespace Push
variable {c : ℝ} {f : NC X → NC Y} {φ : C.NFlag → D.NFlag}

/-- Constructor for operations defined on cuts. -/
theorem of_flag (e : Embed c f)
    (h : ∀ x, x.host = X → φ x = Y.flag
      (fun t => (f (OAI.NumberTheory.HeckeWeil.AR.cut (x.valAt X) t)).val)) :
    Push c f φ where
  embed := e
  host {x} hx := by rw [h x hx]; rfl
  valAt {x} hx := by
    let y : D.NFlag := ⟨Y, pushF f (x.valAt X)⟩
    have hcut : y.cut = fun t => (f (OAI.NumberTheory.HeckeWeil.AR.cut (x.valAt X) t)).val := by
      ext t : 1
      simp [y, NFlag.cut, e.toPush.cut_pushF]
    rw [h x hx, ← hcut, flag_cut (show y.host = _ from rfl)]
    exact valAt_mk ..

variable (p : Push c f φ) {x y : C.NFlag} {X' : C.Ob}
include p

local macro "to_push" : tactic => `(tactic|
  (have _hhost : ∀ x : C.NFlag, x.host = X → (φ x).host = Y := fun _ => p.host
   flag_at Y
   simp (disch := wt) only [p.valAt]
   try flag_at X))

theorem add (hx : x.host = X) (hy : y.host = X) :
    φ (x+y) = φ x + φ y := by
  to_push
  exact p.embed.pushF_cadd ..

theorem inf (hx : x.host = X) (hy : y.host = X) :
    φ (x ⊓ y) = φ x ⊓ φ y := by to_push; exact p.embed.pushF_inf ..

theorem sup (hx : x.host = X) (hy : y.host = X) :
    φ (x ⊔ y) = φ x ⊔ φ y := by to_push; exact p.embed.pushF_sup ..

theorem mix (hx : x.host = X) (hy : y.host = X) (t : I) :
    φ (x.mix y t) = (φ x).mix (φ y) t := by to_push; exact p.embed.pushF_chord ..

theorem smul (hx : x.host = X) (a : ℝ) :
    φ (a • x) = a • φ x := by to_push; exact p.embed.toPush.pushF_dil ..

theorem shift (hx : x.host = X) (a : ℝ) :
    φ (x.shift a) = (φ x).shift a := by to_push; exact p.embed.toPush.pushF_shift ..

theorem clip (hx : x.host = X) (a b : ℝ) :
    φ (x.clip a b) = (φ x).clip a b := by to_push; exact p.embed.toPush.pushF_clip ..

theorem anchor (h : X' = X) (a : ℝ) :
    φ (X'.anchor a) = Y.anchor a := by to_push; exact p.embed.toPush.pushF_anchor ..

theorem indic (h : X' = X) (U : C.Cut) :
    φ (X'.indic U) = Y.indic (f (X.nc U)).val := by
  to_push
  rw [nc_val, p.embed.toPush.pushF_indic]

theorem mono (hx : x.host = X) (h : x ≤ y) : φ x ≤ φ y := by
  have hy := (host_eq h).symm.trans hx
  flag_at X at h
  to_push
  exact p.embed.toPush.pushF_mono h

theorem cut (hx : x.host = X) (t : ℝ) :
    (φ x).cut t = (f (X.nc (x.cut t))).val := by
  to_push
  rw [nc_val, p.embed.toPush.cut_pushF]

theorem simple (hx : x.host = X) (hs : x.Simple) : (φ x).Simple := by
  rw [simple_iff_finite] at hs ⊢
  exact (hs.image (fun U => (f (X.nc U)).val)).subset (by
    rintro _ ⟨t,rfl⟩; exact ⟨x.cut t,⟨_,rfl⟩,(p.cut hx t).symm⟩)

theorem inCap {a b : ℝ} (hx : x.host = X) (hs : x.InCap a b) :
    (φ x).InCap a b := by
  rw [inCap_iff hx] at hs
  rw [inCap_iff (p.host hx), ← p.anchor rfl a, ← p.anchor rfl b]
  exact ⟨p.mono rfl hs.1, p.mono hx hs.2⟩

theorem mean_mul (hx : x.host = X) :
    (φ x).mean = c * x.mean := by to_push; exact p.embed.len_pushF ..

theorem law_mul (hx : x.host = X) :
    (φ x).law = ENNReal.ofReal c • x.law := by to_push; exact p.embed.marginal_pushF ..

theorem displ_mul (hx : x.host = X) (hy : y.host = X) :
    (φ x).displ (φ y) = ENNReal.ofReal c • x.displ y := by
  to_push
  exact p.embed.displ_pushF ..

theorem pair_mul (hx : x.host = X) (hy : y.host = X) :
    (φ x).pair (φ y) = c * x.pair y := by to_push; exact p.embed.pair_pushF ..

theorem gap_mul (hx : x.host = X) (hy : y.host = X) :
    (φ x).gap (φ y) = c * x.gap y := by to_push; exact p.embed.gap_pushF ..

theorem call_mul (hx : x.host = X) (hy : y.host = X) (t : ℝ) :
    (φ x).call (φ y) t = c * x.call y t := by to_push; exact p.embed.call_pushF ..

theorem d₁_mul (hx : x.host = X) (hy : y.host = X) :
    (φ x).d₁ (φ y) = c * x.d₁ y := by
  rw [d₁_eq ((p.host hx).trans (p.host hy).symm), d₁_eq (hx.trans hy.symm),
    p.gap_mul hx hy, p.gap_mul hy hx, mul_add]

theorem d₂_mul (hx : x.host = X) (hy : y.host = X) :
    (φ x).d₂ (φ y) = Real.sqrt c * x.d₂ y := by
  apply (sq_eq_sq₀ (d₂_nonneg ..) (mul_nonneg (Real.sqrt_nonneg c) (d₂_nonneg ..))).mp
  rw [mul_pow, Real.sq_sqrt p.embed.nonneg]
  to_push
  exact p.embed.dist_pushF_sq ..

theorem joinF (h : X' = X) {ι : Type*} {s : Finset ι} {g : ι → C.NFlag}
    (hs : s.Nonempty) (hg : ∀ i ∈ s, (g i).host = X) :
    φ (X'.joinF s g) = Y.joinF s (fun i => φ (g i)) := by
  subst X'
  have hk : ∀ i ∈ s, (φ (g i)).host = Y := fun i hi => p.host (hg i hi)
  rw [eq_at Y (p.host rfl) rfl, p.valAt rfl, valAt_joinF hs hg,
    Finset.apply_sup'_eq_sup'_comp hs _ p.embed.pushF_sup, valAt_joinF hs hk]
  exact Finset.sup'_congr hs rfl fun i hi => (p.valAt (hg i hi)).symm

omit p
variable (q : Push 1 f φ)
include q

theorem mean (hx : x.host = X) : (φ x).mean = x.mean := by
  rw [q.mean_mul hx, one_mul]

theorem law (hx : x.host = X) : (φ x).law = x.law := by
  rw [q.law_mul hx, ENNReal.ofReal_one, one_smul]

theorem displ (hx : x.host = X) (hy : y.host = X) :
    (φ x).displ (φ y) = x.displ y := by
  rw [q.displ_mul hx hy, ENNReal.ofReal_one, one_smul]

theorem pair (hx : x.host = X) (hy : y.host = X) :
    (φ x).pair (φ y) = x.pair y := by rw [q.pair_mul hx hy, one_mul]

theorem gap (hx : x.host = X) (hy : y.host = X) :
    (φ x).gap (φ y) = x.gap y := by rw [q.gap_mul hx hy, one_mul]

theorem d₁ (hx : x.host = X) (hy : y.host = X) :
    (φ x).d₁ (φ y) = x.d₁ y := by rw [q.d₁_mul hx hy, one_mul]

theorem d₂ (hx : x.host = X) (hy : y.host = X) :
    (φ x).d₂ (φ y) = x.d₂ y := by rw [q.d₂_mul hx hy, Real.sqrt_one, one_mul]

theorem call (hx : x.host = X) (hy : y.host = X) (t : ℝ) :
    (φ x).call (φ y) t = x.call y t := by rw [q.call_mul hx hy, one_mul]

theorem inj (hx : x.host = X) (hy : y.host = X) (h : φ x = φ y) :
    x = y := by
  have hd : x.d₂ y = 0 := by rw [← q.d₂ hx hy, h, d₂_self]
  flag_at X at hd ⊢
  exact dist_eq_zero.mp hd

end Push
end OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag
