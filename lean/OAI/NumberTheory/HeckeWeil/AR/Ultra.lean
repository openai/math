module

public import OAI.NumberTheory.HeckeWeil.AR.Subspace
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitGeometry

/-!
# Ultraproducts and pointed ultralimits

Use `UL U o` for a family of origins; `Ultra U X` for zero basepoint.
Our additions follow the `UL.Lim` API in
`OAI.NumberTheory.Transcendence.Schanuel.CAT`.

This module adds the AR structures to these metric ultralimits,
as applicable. WBT (and axial structure) transfers to `UL U o`
even with moving origin, using length differences; assume bounded rates
(along the ultrafilter) and `Free U` (countable incompleteness). For
cone structure use `Ultra U X`. The operations act pointwise on
representatives by uniform Lipschitz bounds etc.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology

-- Open this namespace to use UL notation and API.
open OAI.NumberTheory.Transcendence.Schanuel.CAT

abbrev Ultra {ι : Type*} (U : Ultrafilter ι) (X : ι → Type*)
    [∀ i, MetricSpace (X i)] [∀ i, Zero (X i)] :=
  UL U (0 : ∀ i, X i)

/-- Bounded scalar rates, so that translations survive a limit. -/
class RateBound {ι : Type*} (U : Ultrafilter ι) (X : ι → Type*) [∀ i, Shift (X i)] : Prop where
  lim : ∃ r, Tendsto (fun i => rate (X i)) U (𝓝 r)

instance {ι : Type*} (U : Ultrafilter ι) (X : Type*) [Shift X] :
    RateBound U (fun _ => X) :=
  ⟨⟨_, tendsto_const_nhds⟩⟩

end OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT.UL

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {X Y Z : ι → Type*}
  {x y : ∀ i, X i}
  {o : ∀ i, X i} {p : ∀ i, Y i} {q : ∀ i, Z i}

section
variable [∀ i, MetricSpace (X i)]

instance : Zero (UL U o) := ⟨base U o⟩

lemma lim_zero : Lim o (0 : UL U o) := lim_base

lemma Lim.eq {a b : UL U o} (hx : Lim x a) (hy : Lim y b)
    (h : ∀ i, x i = y i) : a = b :=
  (hx.congr (.of_forall h)).unique hy

lemma Lim.dist_zero {a : UL U o} (hx : Lim x a) :
    Tendsto (fun i => Dist.dist (x i) (o i)) U (𝓝 (size a)) := hx.dist lim_zero

/-- The ultralimit point (zero if not bounded relative to basepoint along U). -/
def point (U : Ultrafilter ι) (o : ∀ i, X i) (x : ∀ i, X i) : UL U o := by
  classical
  exact if h : Near U x o then h.pt else 0

lemma Near.lim_point (hx : Near U x o) :
    Lim x (point U o x) := by
  unfold point
  rw [dite_eq_left hx]
  exact hx.lim_pt

lemma Lim.point_eq {a : UL U o} (hx : Lim x a) :
    point U o x = a :=
  hx.bounded.lim_point.unique hx

lemma Near.of_le_lim {a : UL U o} (hx : Lim x a)
    {f : ι → ℝ} {r} (hf : Tendsto f U (𝓝 r))
    (hle : ∀ᶠ i in (U : Filter ι), Dist.dist (y i) (x i) ≤ f i) : Near U y o :=
  (Near.of_le_tendsto hf hle).trans hx.bounded

lemma Lim.dist_tendsto_zero {a : UL U o} (hx : Lim x a) (hy : Lim y a) :
    Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0) :=
  (hx.eq_iff hy).mp rfl

lemma Lim.congr_le {a : UL U o} (hx : Lim x a) {f : ι → ℝ}
    (hf : Tendsto f U (𝓝 0)) (hle : ∀ᶠ i in (U : Filter ι), Dist.dist (x i) (y i) ≤ f i) :
    Lim y a :=
  hx.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) hle hf)

lemma Near.congr_le (hx : Near U x o) {f : ι → ℝ} {r}
    (hf : Tendsto f U (𝓝 r)) (hle : ∀ᶠ i in (U : Filter ι), Dist.dist (x i) (y i) ≤ f i) :
    Near U y o :=
  (Near.of_le_tendsto hf hle).symm.trans hx

section
variable [∀ i, Zero (X i)]

lemma Lim.size {a : Ultra U X} (hx : Lim x a) :
    Tendsto (fun i => size (x i)) U (𝓝 (size a)) := hx.dist_zero

lemma Lim.pair {a b : Ultra U X} (hx : Lim x a) (hy : Lim y b) :
    Tendsto (fun i => pair (x i) (y i)) U (𝓝 (pair a b)) :=
  (((hx.size.pow 2).add (hy.size.pow 2)).sub ((hx.dist hy).pow 2)).div_const _

end

variable [∀ i, MetricSpace (Y i)] [∀ i, MetricSpace (Z i)]

/-- Induced map (use under boundedness and Lipschitz hypotheses, see `Lim.map`). -/
def map (p : ∀ i, Y i) (f : ∀ i, X i → Y i) (a : UL U o) : UL U p :=
  point U p (fun i => f i (a.rep i))

/-- Induced binary map (similarly). -/
def map₂ (q : ∀ i, Z i) (f : ∀ i, X i → Y i → Z i) (a : UL U o) (b : UL U p) : UL U q :=
  point U q (fun i => f i (a.rep i) (b.rep i))

lemma Lim.map {a : UL U o} (hx : Lim x a)
    (f : ∀ i, X i → Y i)
    (h₀ : Near U (fun i => f i (o i)) p)
    {L : ℝ} (h : ∀ᶠ i in (U : Filter ι), ∀ x y, Dist.dist (f i x) (f i y) ≤ L * Dist.dist x y) :
    Lim (fun i => f i (x i)) (UL.map p f a) := by
  have hb : Near U (fun i => f i (a.rep i)) p :=
    h₀.congr_le ((lim_zero.dist a.lim_rep).const_mul L) (h.mono fun _ hi => hi ..)
  apply hb.lim_point.congr_le (mul_zero L ▸ (a.lim_rep.dist_tendsto_zero hx).const_mul L)
  exact h.mono fun _ hi => hi ..

lemma Lim.map_one {a : UL U o} (hx : Lim x a)
    (f : ∀ i, X i → Y i)
    (h₀ : Near U (fun i => f i (o i)) p)
    (h : ∀ᶠ i in (U : Filter ι), ∀ x y, Dist.dist (f i x) (f i y) ≤ Dist.dist x y) :
    Lim (fun i => f i (x i)) (UL.map p f a) :=
  hx.map f h₀ (L := 1) (by simpa only [one_mul] using h)

lemma Lim.map₂ {a : UL U o} {b : UL U p} {z : ∀ i, Y i}
    (hx : Lim x a) (hz : Lim z b)
    (f : ∀ i, X i → Y i → Z i)
    (h₀ : Near U (fun i => f i (o i) (p i)) q)
    (h : ∀ᶠ i in (U : Filter ι), ∀ x y z w,
      Dist.dist (f i x y) (f i z w) ≤ Dist.dist x z + Dist.dist y w) :
    Lim (fun i => f i (x i) (z i)) (map₂ q f a b) := by
  have hb : Near U (fun i => f i (a.rep i) (b.rep i)) q :=
    h₀.congr_le ((lim_zero.dist a.lim_rep).add (lim_zero.dist b.lim_rep))
      (h.mono fun _ hi => hi ..)
  apply hb.lim_point.congr_le (zero_add (0 : ℝ) ▸ (a.lim_rep.dist_tendsto_zero hx).add
    (b.lim_rep.dist_tendsto_zero hz))
  exact h.mono fun _ hi => hi ..

end

instance [∀ i, Cat (X i)] [Free U] : Cat (UL U o) where
  comparison := inferInstance
  complete := inferInstance

lemma unique_real {f g : ι → ℝ} {a b}
    (hf : Tendsto f U (𝓝 a)) (hg : Tendsto g U (𝓝 b))
    (h : ∀ i, f i = g i) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (.of_forall h)

section
variable [∀ i, Cone (X i)] {a : Ultra U X}

instance : Dil (Ultra U X) where
  dil t := map _ (fun _ => dil t)

lemma Lim.dilConst (hx : Lim x a) (t : ℝ) :
    Lim (fun i => dil t (x i)) (dil t a) :=
  hx.map _ (by simpa using! Near.refl (0 : ∀ i, X i) (U := U))
    (.of_forall fun _ _ _ => (dist_dil_all ..).le)

lemma Lim.dil (hx : Lim x a) {s : ι → ℝ} {t}
    (hs : Tendsto s U (𝓝 t)) :
    Lim (fun i => dil (s i) (x i)) (dil t a) := by
  apply (hx.dilConst t).congr_dist
  simp_rw [dist_dil_self_all]
  simpa using ((hs.max (tendsto_const_nhds (x := 0))).const_sub (max t 0)).abs.mul hx.size

instance [Free U] : Cone (Ultra U X) where
  dil_nonpos ht a := (a.lim_rep.dilConst _).eq lim_zero fun _ => dil_nonpos ht _
  dil_one a := (a.lim_rep.dilConst _).eq a.lim_rep fun _ => dil_one _
  dil_mul ht hs a := (a.lim_rep.dilConst _).eq ((a.lim_rep.dilConst _).dilConst _)
    fun _ => dil_mul ht hs _

  dist_dil ht a b := unique_real ((a.lim_rep.dilConst _).dist (b.lim_rep.dilConst _))
    ((a.lim_rep.dist b.lim_rep).const_mul _) fun _ => dist_dil ht ..
  dist_dil_self ht hs a := unique_real ((a.lim_rep.dilConst _).dist (a.lim_rep.dilConst _))
    (a.lim_rep.size.const_mul _) fun _ => dist_dil_self ht hs ..

lemma Lim.cadd [Free U] {b : Ultra U X} (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => cadd (x i) (y i)) (cadd a b) :=
  (hx.chord hy (tendsto_const_nhds (x := halfTime))).dilConst _

end

section
variable [∀ i, Axial (X i)] [RateBound U X] {a : UL U o}

instance : Shift (UL U o) where
  shift x t := map _ (fun _ x => shift x t) x
  rate := limUnder (U : Filter ι) (fun i => rate (X i))

lemma tendsto_rate :
    Tendsto (fun i => rate (X i)) U (𝓝 (rate (UL U o))) :=
  tendsto_nhds_limUnder RateBound.lim

lemma Lim.shiftConst (hx : Lim x a) (t : ℝ) :
    Lim (fun i => shift (x i) t) (shift a t) :=
  hx.map_one _ (Near.of_le_tendsto ((tendsto_rate (o := o)).sqrt.mul_const |t|)
    (.of_forall fun _ => (dist_to_shift ..).le)) (.of_forall fun _ _ _ => (dist_shift ..).le)

lemma Lim.shift (hx : Lim x a) {s : ι → ℝ} {t}
    (hs : Tendsto s U (𝓝 t)) :
    Lim (fun i => shift (x i) (s i)) (shift a t) := by
  apply (hx.shiftConst t).congr_dist
  simp_rw [dist_shift_self]
  simpa using (tendsto_rate (o := o)).sqrt.mul (hs.const_sub t).abs

instance : Len (UL U o) where
  len a := (dist (shift a 1) 0 ^ 2 - dist a 0 ^ 2 - rate (UL U o)) / 2

lemma Lim.len_sub (hx : Lim x a) :
    Tendsto (fun i => len (x i) - len (o i)) U (𝓝 (len a)) := by
  refine (((((hx.shiftConst 1).dist lim_zero).pow 2).sub
    ((hx.dist lim_zero).pow 2)).sub tendsto_rate).div_const 2 |>.congr (fun i => ?_)
  rw [dist_sq_shift]
  ring

lemma Lim.len_diff {b : UL U o} (hx : Lim x a) (hy : Lim y b) :
    Tendsto (fun i => len (x i) - len (y i)) U (𝓝 (len a - len b)) := by
  simpa only [sub_sub_sub_cancel_right] using hx.len_sub.sub hy.len_sub

lemma Lim.len {a : Ultra U X} (hx : Lim x a) :
    Tendsto (fun i => len (x i)) U (𝓝 (len a)) := by
  simpa only [Pi.zero_apply, len_zero, sub_zero] using hx.len_sub

instance : Axis (UL U o) where
  rate_nonneg := ge_of_tendsto' tendsto_rate fun _ => rate_nonneg
  shift_zero a := (a.lim_rep.shiftConst _).eq a.lim_rep fun _ => shift_zero _
  shift_shift a _ _ := ((a.lim_rep.shiftConst _).shiftConst _).eq
    (a.lim_rep.shiftConst _) fun _ => shift_shift ..
  len_zero := unique_real lim_zero.len_sub tendsto_const_nhds fun _ => sub_self _
  len_shift a s := unique_real (a.lim_rep.shiftConst s).len_sub
    (a.lim_rep.len_sub.add (tendsto_rate.mul_const _)) fun _ => by rw [len_shift]; ring

instance [Free U] : Axial (UL U o) where
  dist_sq_shift a b _ := unique_real (((a.lim_rep.shiftConst _).dist b.lim_rep).pow 2)
    ((((a.lim_rep.dist b.lim_rep).pow 2).add
      ((a.lim_rep.len_diff b.lim_rep).const_mul _)).add (tendsto_rate.mul_const _))
    fun _ => dist_sq_shift ..

lemma lim_anchor {s : ι → ℝ} {t} (hs : Tendsto s U (𝓝 t)) :
    Lim (fun i => anchor (s i)) (anchor t : Ultra U X) :=
  lim_zero.shift hs

lemma rate_eq {r : ℝ} (hr : ∀ i, rate (X i) = r) :
    rate (UL U o) = r :=
  unique_real tendsto_rate tendsto_const_nhds hr

end

instance [∀ i, AxialCone (X i)] [Free U] [RateBound U X] :
    AxialCone (Ultra U X) where

section
variable [∀ i, WBT (X i)] {a b : UL U o}

instance : Max (UL U o) := ⟨map₂ _ (fun _ x y => x ⊔ y)⟩

lemma Lim.sup (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => x i ⊔ y i) (a ⊔ b) :=
  hx.map₂ hy _ (by simpa using Near.refl (U := U) o)
    (.of_forall fun _ _ _ _ _ => dist_sup_le ..)

instance : Min (UL U o) := ⟨map₂ _ (fun _ x y => x ⊓ y)⟩

lemma Lim.inf (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => x i ⊓ y i) (a ⊓ b) :=
  hx.map₂ hy _ (by simpa using Near.refl (U := U) o)
    (.of_forall fun _ _ _ _ _ => dist_inf_le ..)

instance : Lattice (UL U o) := Lattice.mk'
  (fun a b => (a.lim_rep.sup b.lim_rep).eq (b.lim_rep.sup a.lim_rep)
    fun _ => sup_comm ..)
  (fun a b c => ((a.lim_rep.sup b.lim_rep).sup c.lim_rep).eq
    (a.lim_rep.sup (b.lim_rep.sup c.lim_rep)) fun _ => sup_assoc ..)
  (fun a b => (a.lim_rep.inf b.lim_rep).eq (b.lim_rep.inf a.lim_rep)
    fun _ => inf_comm ..)
  (fun a b c => ((a.lim_rep.inf b.lim_rep).inf c.lim_rep).eq
    (a.lim_rep.inf (b.lim_rep.inf c.lim_rep)) fun _ => inf_assoc ..)
  (fun a b => (a.lim_rep.sup (a.lim_rep.inf b.lim_rep)).eq a.lim_rep fun _ => by simp)
  (fun a b => (a.lim_rep.inf (a.lim_rep.sup b.lim_rep)).eq a.lim_rep fun _ => by simp)

lemma Lim.le (hx : Lim x a) (hy : Lim y b)
    (h : ∀ᶠ i in (U : Filter ι), x i ≤ y i) : a ≤ b :=
  inf_eq_left.mp (((hx.inf hy).congr (h.mono fun _ hi => inf_eq_left.mpr hi)).unique hx)

lemma Lim.le' (hx : Lim x a) (hy : Lim y b) (h : ∀ i, x i ≤ y i) : a ≤ b :=
  hx.le hy (.of_forall h)

lemma exists_lim_le (h : a ≤ b) :
    ∃ x y, Lim x a ∧ Lim y b ∧ ∀ i, x i ≤ y i :=
  ⟨_, _, inf_eq_left.mpr h ▸ a.lim_rep.inf b.lim_rep, b.lim_rep, fun _ => inf_le_right⟩

variable [RateBound U X]

instance : ShiftLat (UL U o) where
  len_mono _ _ h := by
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_lim_le h
    exact le_of_tendsto_of_tendsto' hx.len_sub hy.len_sub fun i =>
      sub_le_sub (len_mono (hxy i)) le_rfl
  len_val a b := by
    apply unique_real ((a.lim_rep.inf b.lim_rep).len_sub.add
      (a.lim_rep.sup b.lim_rep).len_sub) (a.lim_rep.len_sub.add b.lim_rep.len_sub)
    intro i
    linarith [len_val (a.rep i) (b.rep i)]
  shift_mono t _ _ h := by
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_lim_le h
    exact (hx.shiftConst t).le' (hy.shiftConst t) fun i => shift_mono _ (hxy i)
  monotone_shift a _ _ h := (a.lim_rep.shiftConst _).le' (a.lim_rep.shiftConst _)
    fun _ => monotone_shift _ h

instance [Free U] : WBT (UL U o) where
  dist_sq_sort a b c d := le_of_tendsto_of_tendsto'
    ((((a.lim_rep.inf b.lim_rep).dist (c.lim_rep.inf d.lim_rep)).pow 2).add
      (((a.lim_rep.sup b.lim_rep).dist (c.lim_rep.sup d.lim_rep)).pow 2))
    (((a.lim_rep.dist c.lim_rep).pow 2).add ((b.lim_rep.dist d.lim_rep).pow 2))
    fun _ => dist_sq_sort ..

lemma Lim.gap (hx : Lim x a) (hy : Lim y b) :
    Tendsto (fun i => gap (x i) (y i)) U (𝓝 (gap a b)) :=
  hx.len_diff (hx.inf hy)

lemma Lim.d1 (hx : Lim x a) (hy : Lim y b) :
    Tendsto (fun i => d1 (x i) (y i)) U (𝓝 (d1 a b)) :=
  (hx.gap hy).add (hy.gap hx)

lemma Lim.call (hx : Lim x a) (hy : Lim y b)
    {s : ι → ℝ} {t} (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => call (x i) (y i) (s i)) U (𝓝 (call a b t)) :=
  hy.gap (hx.shift hs)

lemma Lim.clip {a : Ultra U X} (hx : Lim x a)
    {s r : ι → ℝ} {t u} (hs : Tendsto s U (𝓝 t)) (hr : Tendsto r U (𝓝 u)) :
    Lim (fun i => clip (x i) (s i) (r i)) (clip a t u) :=
  (hx.inf (lim_anchor hr)).sup (lim_anchor hs)

end

instance [∀ i, WBTCone (X i)] [RateBound U X] [Free U] :
    WBTCone (Ultra U X) where
  dil_mono t _ _ h := by
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_lim_le h
    exact (hx.dilConst t).le' (hy.dilConst t) fun i => dil_mono _ (hxy i)

end OAI.NumberTheory.Transcendence.Schanuel.CAT.UL
