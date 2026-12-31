module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PlayAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

-- internal

/-!
# Complexification in the Aug API

Both `Play.Same` and `Play.Reg` respect mapping components; in
particular can transpose between complex runs and pairs of real
runs. Complexify the linearized equation and snapshot identities
of `BasicReal`; includes time-shifting and agreement of snapshots
with their real/imaginary counterparts **on the domain**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
public section
noncomputable section

open Set
open Source (Config)

variable {c : Config}

-- Reduce to pointwise scalar identities in products of function spaces.

local macro "equal_leaves" : tactic =>
  `(tactic| repeat' first | apply Prod.ext | apply funext | intro)

private lemma part_re (x y : ℝ) : ((x : ℂ) + Complex.I * y).re = x := by simp
private lemma part_im (x y : ℝ) : ((x : ℂ) + Complex.I * y).im = y := by simp
private lemma parts (z : ℂ) : z.re + Complex.I * z.im = z := by
  rw [mul_comm, Complex.re_add_im]

namespace Run

theorem re_smul (z : ℂ) (x : Run c ℂ) :
    re (z • x) = z.re • x.re - z.im • x.im := by
  equal_leaves <;> exact Complex.mul_re ..

theorem im_smul (z : ℂ) (x : Run c ℂ) :
    im (z • x) = z.re • x.im + z.im • x.re := by
  equal_leaves <;> exact Complex.mul_im ..

/-- Combine real and imaginary parts. -/
@[expose] def join (x y : Run c ℝ) : Run c ℂ :=
  x.ofReal + Complex.I • y.ofReal

theorem parts_join (x y : Run c ℝ) :
    (join x y).re = x ∧ (join x y).im = y := by
  constructor
  · equal_leaves <;> exact part_re ..
  · equal_leaves <;> exact part_im ..

theorem join_parts (x : Run c ℂ) : join x.re x.im = x := by
  equal_leaves <;> exact parts _

end Run

namespace Feed

theorem re_smul (z : ℂ) (x : Feed ℂ) :
    re (z • x) = z.re • x.re - z.im • x.im := by
  equal_leaves <;> exact Complex.mul_re ..

theorem im_smul (z : ℂ) (x : Feed ℂ) :
    im (z • x) = z.re • x.im + z.im • x.re := by
  equal_leaves <;> exact Complex.mul_im ..

/-- Combine real and imaginary parts. -/
@[expose] def join (x y : Feed ℝ) : Feed ℂ :=
  x.ofReal + Complex.I • y.ofReal

theorem parts_join (x y : Feed ℝ) :
    (join x y).re = x ∧ (join x y).im = y := by
  constructor
  · equal_leaves <;> exact part_re ..
  · equal_leaves <;> exact part_im ..

theorem join_parts (x : Feed ℂ) : join x.re x.im = x := by
  equal_leaves <;> exact parts _

end Feed

namespace Snap

theorem re_smul (z : ℂ) (x : Snap c ℂ) :
    re (z • x) = z.re • x.re - z.im • x.im := by
  equal_leaves <;> exact Complex.mul_re ..

theorem im_smul (z : ℂ) (x : Snap c ℂ) :
    im (z • x) = z.re • x.im + z.im • x.re := by
  equal_leaves <;> exact Complex.mul_im ..

end Snap

namespace Play

variable {p : Play c} {I : Set ℝ} {k : ℕ}

namespace Same

theorem ofReal {x y : Run c ℝ} (h : p.Same I x y) : p.Same I x.ofReal y.ofReal := h.map _

variable {x y : Run c ℂ}

theorem re (h : p.Same I x y) : p.Same I x.re y.re := h.map _
theorem im (h : p.Same I x y) : p.Same I x.im y.im := h.map _

theorem iff : p.Same I x y ↔ p.Same I x.re y.re ∧ p.Same I x.im y.im := by
  refine ⟨fun h => ⟨h.re, h.im⟩, fun h => ?_⟩
  rw [← Run.join_parts x, ← Run.join_parts y]
  exact h.1.ofReal.add (h.2.ofReal.smul _)

end Same

namespace Reg

theorem ofReal {x : Run c ℝ} (h : p.Reg I k x) : p.Reg I k x.ofReal :=
  h.map Complex.ofRealCLM

variable {x : Run c ℂ}

theorem re (h : p.Reg I k x) : p.Reg I k x.re := h.map Complex.reCLM
theorem im (h : p.Reg I k x) : p.Reg I k x.im := h.map Complex.imCLM

theorem iff : p.Reg I k x ↔ p.Reg I k x.re ∧ p.Reg I k x.im := by
  refine ⟨fun h => ⟨h.re, h.im⟩, fun h => ?_⟩
  rw [← Run.join_parts x]
  exact h.1.ofReal.add (h.2.ofReal.smul _)

end Reg

end Play

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {k l : ℕ}

theorem Feed.Reg.shift {u : Feed ℝ} (h : u.Reg k) (t : ℝ) : (u.shift t).Reg k := /-impl-/
  let ⟨_, hf⟩ := h.force
  ⟨h.profile, _, hf.translate _⟩

theorem Feed.Bound.shift {B} {r} {u : Feed E} (h : u.Bound c B k r) (t : ℝ) :
    (u.shift t).Bound c B k r := /-impl-/
  ⟨h.speed, h.support, h.profile, h.force.translate _⟩

namespace Play

variable {p : Play c}

namespace Admits

variable {u v : Feed ℝ} (h : p.Admits k u)

theorem zero : p.Admits k 0 := /-impl-/ ⟨.zero, .inl rfl⟩

include h

theorem shift (t : ℝ) : p.Admits k (u.shift t) := /-impl-/ ⟨h.toReg.shift _, h.turn⟩

theorem lower (hl : l ≤ k) : p.Admits l u := /-impl-/
  ⟨h.toReg.lower (Nat.add_le_add_right hl _), h.turn⟩

theorem add (h' : p.Admits k v) : p.Admits k (u+v) := /-impl-/ by
  refine ⟨h.toReg.add h'.toReg, or_iff_not_imp_right.mpr fun ht => ?_⟩
  show u.speed + v.speed = 0
  rw [h.turn.resolve_right ht, h'.turn.resolve_right ht, add_zero]

theorem smul (a : ℝ) : p.Admits k (a • u) := /-impl-/
  ⟨h.toReg.smul a, h.turn.imp_left fun he => show a • u.speed = 0 by rw [he, smul_zero]⟩

theorem neg : p.Admits k (-u) := /-impl-/ by simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h' : p.Admits k v) : p.Admits k (u-v) := /-impl-/ by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem ofReal : p.AdmitsC k u.ofReal := /-impl-/ ⟨h, .zero⟩

end Admits

namespace AdmitsC

variable {u v : Feed ℂ} (h : p.AdmitsC k u)

theorem zero : p.AdmitsC k 0 := ⟨.zero, .zero⟩

include h

theorem shift (t : ℝ) : p.AdmitsC k (u.shift t) := ⟨h.1.shift t, h.2.shift t⟩

theorem lower (hl : l ≤ k) : p.AdmitsC l u := ⟨h.1.lower hl, h.2.lower hl⟩

theorem add (h' : p.AdmitsC k v) : p.AdmitsC k (u+v) := ⟨h.1.add h'.1, h.2.add h'.2⟩

theorem neg : p.AdmitsC k (-u) := ⟨h.1.neg, h.2.neg⟩

theorem sub (h' : p.AdmitsC k v) : p.AdmitsC k (u-v) := ⟨h.1.sub h'.1, h.2.sub h'.2⟩

theorem smul (z : ℂ) : p.AdmitsC k (z • u) := by
  rw [Play.AdmitsC, Feed.re_smul, Feed.im_smul]
  exact ⟨(h.1.smul _).sub (h.2.smul _), (h.2.smul _).add (h.1.smul _)⟩

end AdmitsC

variable {free : Bool} {I J : Set ℝ} [c.Ready]

namespace LinWithC

variable {u v : Feed ℂ} {x y : Run c ℂ}

omit [c.Ready] in
theorem mono (h : p.LinWithC free I u x) (hs : J ⊆ I) :
    p.LinWithC free J u x :=
  ⟨h.1.mono hs, h.2.mono hs⟩

omit [c.Ready] in
theorem reg (h : p.LinWithC free I u x) : p.Reg I c.W x :=
  Reg.iff.mpr ⟨h.1.reg, h.2.reg⟩

omit [c.Ready] in
theorem change_feed (h : p.LinWithC free I u x)
    (hs : u.speed = v.speed) (hf : EqOn u.force v.force (p.lab I)) :
    p.LinWithC free I v x :=
  ⟨h.1.change_feed (congrArg (Complex.re ∘ ·) hs)
      (fun _ ht => congrArg (Complex.re ∘ ·) (hf ht)),
    h.2.change_feed (congrArg (Complex.im ∘ ·) hs)
      (fun _ ht => congrArg (Complex.im ∘ ·) (hf ht))⟩

theorem shift (h : p.LinWithC free I u x) (hp : p.Host)
    (m : ℤ) (ht : ∀ t ∈ J, t + m*p.L ∈ I) :
    p.LinWithC free J (u.shift (m*p.L)) (x.shift (m*p.L)) :=
  ⟨h.1.shift hp m ht, h.2.shift hp m ht⟩

theorem congr {a b : ℝ} (h : p.LinWithC free (Icc a b) u x)
    (hp : p.Host) (hr : p.CanRead free (Icc a b)) (hab : a < b)
    (hs : p.Same (Icc a b) x y) (hy : p.Reg (Icc a b) c.W y) :
    p.LinWithC free (Icc a b) u y :=
  ⟨h.1.congr hp hr hab hs.re hy.re, h.2.congr hp hr hab hs.im hy.im⟩

theorem zero (hp : p.Host) (free : Bool) (I : Set ℝ) :
    p.LinWithC free I 0 0 :=
  ⟨.zero hp free I, .zero hp free I⟩

variable (hx : p.LinWithC free I u x)
include hx

theorem add (hy : p.LinWithC free I v y) (hp : p.Host) (hr : p.CanRead free I) :
    p.LinWithC free I (u+v) (x+y) :=
  ⟨hx.1.add hy.1 hp hr, hx.2.add hy.2 hp hr⟩

theorem sub (hy : p.LinWithC free I v y) (hp : p.Host) (hr : p.CanRead free I) :
    p.LinWithC free I (u-v) (x-y) :=
  ⟨hx.1.sub hy.1 hp hr, hx.2.sub hy.2 hp hr⟩

theorem smul (hp : p.Host) (hr : p.CanRead free I) (z : ℂ) :
    p.LinWithC free I (z • u) (z • x) := by
  rw [Play.LinWithC, Feed.re_smul, Feed.im_smul, Run.re_smul, Run.im_smul]
  exact ⟨(hx.1.smul hp hr _).sub (hx.2.smul hp hr _) hp hr,
    (hx.2.smul hp hr _).add (hx.1.smul hp hr _) hp hr⟩

end LinWithC

namespace Host

-- begin internal

omit [c.Ready] in
private theorem cOn_complex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {k : ℕ∞} {f : E → ER.Ten ℂ}
    (hr : COn k (fun x => Complex.re ∘ f x) V)
    (hi : COn k (fun x => Complex.im ∘ f x) V) : COn k f V :=
  fun x hx => CAt.pi_iff.mpr fun i =>
    CAt.clm ((CAt.pi_iff.mp (hr x hx) i).prodMk (CAt.pi_iff.mp (hi x hx) i))
      Complex.equivRealProdCLM.symm.toContinuousLinearMap

-- end internal

variable (hp : p.Host)
include hp

theorem linGC_reg {x} {k : ℕ} (hk : k + 1 ≤ mid c)
    {I} (hx : p.Reg I k x) : COn k (p.linGC x) (p.slab I) := /-impl-/
  cOn_complex (hp.linG_reg hk hx.re) (hp.linG_reg hk hx.im)

theorem linTailC_reg {u : Feed ℂ} {x} (hu : Source.Valid u.re.profile)
    (hv : Source.Valid u.im.profile) (hx : p.Reg I c.W x) :
    COn c.W (p.linTailC u x) (p.slab I) := /-impl-/
  cOn_complex (hp.linTail_reg hu hx.re) (hp.linTail_reg hv hx.im)

section
variable {u : Feed ℂ} {x : Run c ℂ}
    (hu : Source.Valid u.re.profile) (hv : Source.Valid u.im.profile)
    (hx : p.Reg I c.W x) {t} (ht : t ∈ I)
include hu hv hx ht

theorem linSnap_re : Snap.Agree (p.slice t) (p.linSnapC u x t).re (p.linSnap u.re x.re t) := /-impl-/
  ⟨rfl, fun _ hy => Prod.ext rfl (pd_clm _ (Desk.piMap Complex.reCLM)
    ((hp.linTailC_reg hu hv hx _ ⟨hy, ht⟩).diff (le_trans (by decide) c.two_W))).symm⟩

theorem linSnap_im : Snap.Agree (p.slice t) (p.linSnapC u x t).im (p.linSnap u.im x.im t) := /-impl-/
  ⟨rfl, fun _ hy => Prod.ext rfl (pd_clm _ (Desk.piMap Complex.imCLM)
    ((hp.linTailC_reg hu hv hx _ ⟨hy, ht⟩).diff (le_trans (by decide) c.two_W))).symm⟩

end

theorem lin_ofReal {u : Feed ℝ} {x : Run c ℝ} (h : p.LinWith free I u x) :
    p.LinWithC free I u.ofReal x.ofReal := /-impl-/
  ⟨h, .zero hp free I⟩

theorem linSnap_ofReal {u : Feed ℝ} {x : Run c ℝ}
    (hu : Source.Valid u.profile)
    (hx : p.Reg I c.W x) {t} (ht : t ∈ I) :
    Snap.Agree (p.slice t) (p.linSnapC u.ofReal x.ofReal t) (p.linSnap u x t).ofReal := /-impl-/
  Snap.agree_complex.mpr
    ⟨hp.linSnap_re (u := u.ofReal) hu .zero hx.ofReal ht,
      (hp.linSnap_im (u := u.ofReal) hu .zero hx.ofReal ht).trans (hp.linSnap_zero _)⟩

theorem linTailC_shift (m : ℤ) (u : Feed ℂ) (x : Run c ℂ) :
    p.linTailC (u.shift (m*p.L)) (x.shift (m*p.L)) =
      ER.shift (m*p.L) (p.linTailC u x) := /-impl-/ by
  funext z i
  obtain ⟨t, y, rfl⟩ : ∃ t y, X.cons t y = z := ⟨_, _, X.cons_tail z⟩
  rw [ER.shift, ← X.cons_add, add_zero]
  exact Complex.ext
    (congrArg (fun a => (a.pair y).1 i) (hp.linSnap_shift m u.re x.re t))
    (congrArg (fun a => (a.pair y).1 i) (hp.linSnap_shift m u.im x.im t))

theorem linSnapC_shift (m : ℤ) (u : Feed ℂ) (x : Run c ℂ) (t : ℝ) :
    p.linSnapC (u.shift (m*p.L)) (x.shift (m*p.L)) t = p.linSnapC u x (t + m*p.L) := /-impl-/ by
  unfold Play.linSnapC
  rw [hp.linTailC_shift]
  unfold Snap.fromPair ER.shift
  refine Prod.ext rfl (funext fun y => ?_)
  dsimp only [pd]
  rw [fderiv_comp_add_right, ← X.cons_add, add_zero]

variable {u v : Feed ℂ} {x y : Run c ℂ}

theorem agree_linSnapC {σ : Snap c ℂ} {t}
    (hu : Source.Valid u.re.profile ∧ Source.Valid u.im.profile)
    (hx : p.Reg I c.W x) (ht : t ∈ I) :
    Snap.Agree (p.slice t) (p.linSnapC u x t) σ ↔
      Snap.Agree (p.slice t) (p.linSnap u.re x.re t) σ.re ∧
      Snap.Agree (p.slice t) (p.linSnap u.im x.im t) σ.im := /-impl-/ by
  have R := hp.linSnap_re hu.1 hu.2 hx ht
  have I := hp.linSnap_im hu.1 hu.2 hx ht
  rw [Snap.agree_complex]
  exact ⟨fun h => ⟨R.symm.trans h.1, I.symm.trans h.2⟩, fun h => ⟨R.trans h.1, I.trans h.2⟩⟩

theorem linSnapC_congr {a b : ℝ} (hab : a < b)
    (hu : Source.Valid u.re.profile ∧ Source.Valid u.im.profile)
    (hs : u.speed = v.speed) (hv : u.profile = v.profile)
    (hx : p.Reg (Icc a b) c.W x) (hy : p.Reg (Icc a b) c.W y)
    (he : p.Same (Icc a b) x y) {t} (ht : t ∈ Icc a b) :
    Snap.Agree (p.slice t) (p.linSnapC u x t) (p.linSnapC v y t) := /-impl-/ by
  have r : u.re.profile = v.re.profile := congrArg (fun f x => Complex.re ∘ f x) hv
  have i : u.im.profile = v.im.profile := congrArg (fun f x => Complex.im ∘ f x) hv
  apply (hp.agree_linSnapC hu hx ht).mpr
  exact ⟨(hp.linSnap_congr (v := v.re) hab hu.1
      (congrArg (Complex.re ∘ ·) hs) r hx.re hy.re he.re ht).trans
      (hp.linSnap_re (r ▸ hu.1) (i ▸ hu.2) hy ht).symm,
    (hp.linSnap_congr (v := v.im) hab hu.2
      (congrArg (Complex.im ∘ ·) hs) i hx.im hy.im he.im ht).trans
      (hp.linSnap_im (r ▸ hu.1) (i ▸ hu.2) hy ht).symm⟩

theorem linSnapC_zero (t : ℝ) :
    Snap.Agree (p.slice t) (p.linSnapC 0 0 t) 0 := /-impl-/
  (hp.agree_linSnapC (u := 0) ⟨.zero, .zero⟩ .zero (mem_univ t)).mpr
    ⟨hp.linSnap_zero t, hp.linSnap_zero t⟩

variable (hu : Source.Valid u.re.profile ∧ Source.Valid u.im.profile)
  (hx : p.Reg I c.W x) {t} (ht : t ∈ I)
include hu hx ht

theorem linSnapC_add (hv : Source.Valid v.re.profile ∧ Source.Valid v.im.profile)
    (hy : p.Reg I c.W y) :
    Snap.Agree (p.slice t) (p.linSnapC (u+v) (x+y) t)
      (p.linSnapC u x t + p.linSnapC v y t) := /-impl-/ by
  apply (hp.agree_linSnapC (u := u+v) ⟨hu.1.add hv.1, hu.2.add hv.2⟩ (hx.add hy) ht).mpr
  exact ⟨(hp.linSnap_add hu.1 hx.re ht hv.1 hy.re).trans
      ((hp.linSnap_re hu.1 hu.2 hx ht).add (hp.linSnap_re hv.1 hv.2 hy ht)).symm,
    (hp.linSnap_add hu.2 hx.im ht hv.2 hy.im).trans
      ((hp.linSnap_im hu.1 hu.2 hx ht).add (hp.linSnap_im hv.1 hv.2 hy ht)).symm⟩

theorem linSnapC_smul (z : ℂ) :
    Snap.Agree (p.slice t) (p.linSnapC (z • u) (z • x) t) (z • p.linSnapC u x t) := /-impl-/ by
  have hr (a : ℝ) : Source.Valid (a • u.re).profile := hu.1.smul a
  have hi (a : ℝ) : Source.Valid (a • u.im).profile := hu.2.smul a
  have r (a : ℝ) := (hp.linSnap_smul hu.1 hx.re ht a).trans
    ((hp.linSnap_re hu.1 hu.2 hx ht).symm.smul _)
  have i (a : ℝ) := (hp.linSnap_smul hu.2 hx.im ht a).trans
    ((hp.linSnap_im hu.1 hu.2 hx ht).symm.smul _)
  rw [hp.agree_linSnapC _ (hx.smul z) ht]
  · rw [Feed.re_smul, Feed.im_smul, Run.re_smul, Run.im_smul, Snap.re_smul, Snap.im_smul]
    exact ⟨(hp.linSnap_sub (hr _) (hx.re.smul _) ht (hi _) (hx.im.smul _)).trans ((r _).sub (i _)),
      (hp.linSnap_add (hi _) (hx.im.smul _) ht (hr _) (hx.re.smul _)).trans ((i _).add (r _))⟩
  · rw [Feed.re_smul, Feed.im_smul]
    exact ⟨(hr _).sub (hi _), (hi _).add (hr _)⟩

end Host
end Play

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
