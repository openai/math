module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Fiber
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedBasic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Decompose
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Mixed module, fibre calculus and finite difference API
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

variable {V : Type*} [AddCommGroup V] (f g : V → ℝ)

theorem diff_add (b x y : V) :
    diff f b (x+y) = diff f b x + diff f (b+x) y := by
  simp only [diff, ← add_assoc]
  abel

theorem diff_neg (b x : V) :
    diff f b (-x) = -diff f (b + -x) x := by simp [diff]

@[simp] theorem diff_zero (b : V) : diff f b 0 = 0 := by simp [diff]

theorem add_diff (b x : V) :
    diff (fun a => f a + g a) b x = diff f b x + diff g b x := by
  exact add_sub_add_comm ..

theorem sub_diff (b x : V) :
    diff (fun a => f a - g a) b x = diff f b x - diff g b x := by
  exact sub_sub_sub_comm ..

theorem add_d2 (b x y : V) :
    d2 (fun a => f a + g a) b x y = d2 f b x y + d2 g b x y := by
  rw [d2, add_diff, add_diff]
  exact add_sub_add_comm ..

theorem sub_d2 (b x y : V) :
    d2 (fun a => f a - g a) b x y = d2 f b x y - d2 g b x y := by
  rw [d2, sub_diff, sub_diff]
  exact sub_sub_sub_comm ..

theorem sub_q (b x y : V) :
    q (fun a => f a - g a) b x y = q f b x y - q g b x y := by
  rw [q, sub_d2, mul_sub]; rfl


@[simp] theorem q_zero_left (b x : V) : q f b 0 x = 0 := by simp [q]
@[simp] theorem q_zero_right (b x : V) : q f b x 0 = 0 := by simp [q]

theorem d2_eq_q (b x y : V) : d2 f b x y = -2 * q f b x y := by rw [q]; ring

variable [Module ℚ V] {D : Set V} {L : Submodule ℚ V} {f g} {b x y z : V}

namespace FibreConst

theorem diff_add (hx : FibreConst D L (fun b => diff f b x))
    (hy : FibreConst D L (fun b => diff f b y)) (hm : x ∈ L) :
    FibreConst D L (fun b => diff f b (x+y)) := by
  intro b z hb hz
  beta_reduce
  simp only [FibreConst] at hx hy
  rw [Conservation.diff_add, Conservation.diff_add, hx hb hz,
    hy hb hm, add_assoc, hy hb (L.add_mem hz hm)]

theorem diff_neg (hx : FibreConst D L (fun b => diff f b x)) (hm : x ∈ L) :
    FibreConst D L (fun b => diff f b (-x)) := by
  intro b z hb hz
  beta_reduce
  simp only [FibreConst] at hx
  rw [Conservation.diff_neg, Conservation.diff_neg, add_assoc,
    hx hb (L.add_mem hz (L.neg_mem hm)), hx hb (L.neg_mem hm)]

end FibreConst



namespace Quadratic

theorem sub (hf : Quadratic D L f) (hg : Quadratic D L g)
    (h : ∀ ⦃b x⦄, b ∈ D → x ∈ L → q g b x x ≤ q f b x x) :
    Quadratic D L (fun a => f a - g a) :=
  ⟨hf.stable, fun _ _ _ _ hb hx hy hz => by
    rw [sub_q, sub_q, hf.const hb hx hy hz, hg.const hb hx hy hz],
    fun _ _ hb hx => by simpa only [sub_q, sub_nonneg] using h hb hx⟩

theorem add_self (hf : Quadratic D L f) (hb : b ∈ D) (hx : x ∈ L) (hy : y ∈ L) :
    q f b (x+y) (x+y) = q f b x x + q f b y y + 2 * q f b x y := by
  rw [hf.add_left hb hx hy (L.add_mem hx hy), hf.add_right hb hx hx hy,
    hf.add_right hb hy hx hy, q_comm _ _ y x]
  ring

theorem smul_self (hf : Quadratic D L f) (hb : b ∈ D) (hx : x ∈ L) (r : ℚ) :
    q f b (r • x) (r • x) = (r:ℝ)^2 * q f b x x := by
  rw [hf.smul_left hb hx (L.smul_mem _ hx), hf.smul_right hb hx hx]
  ring

end Quadratic
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation


open Finset (subset_union_left subset_union_right)

variable {m u s : Finset ℕ} {t b x y : HMat ℕ} {c : Color} {p v : QRow ℕ}
variable {T : Tower} {W : Coh} {F : Pen T W.C} {L H X : HMat ℕ → W.G.Cut}

theorem Flat.lex (h : Flat F X) : Lex F X :=
  ⟨h.reg,h.flat.toLexCut⟩

theorem Lex.le (h : Lex F X) (hb : b ∈ F.dom) : X b ≤ F.gen.full b := h.lex.le hb

theorem Pair.trans (h : Pair F L X) (k : Pair F X H) : Pair F L H :=
  ⟨h.lo,k.hi,fun hb => (h.le hb).trans (k.le hb)⟩

theorem deg_full (F : Pen T W.C) (b : HMat ℕ) :
    F.cutDeg F.gen.full b = W.d (F.obj b) :=
  W.deg_full _

theorem deg_bot (h : F.Bun) (hb : b ∈ F.dom) : F.cutDeg ⊥ b = 0 :=
  (h hb).deg_bot

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation


open Finset (subset_union_left subset_union_right)

variable {m u s : Finset ℕ} {t b x y : HMat ℕ} {c : Color} {p v : QRow ℕ}
variable {T : Tower} {W : Coh} {F : Pen T W.C} {L H X : HMat ℕ → W.G.Cut}

namespace Row

theorem zero (s : Finset ℕ) (c : Color) : Row s c 0 := ⟨.zero,QMat.cols_zero _⟩

theorem mono (h : Row m c p) (hm : m ⊆ s) : Row s c p :=
  ⟨h.ray,h.cols.mono hm⟩

theorem add (h : Row m c p) (k : Row m c v) : Row m c (p+v) :=
  ⟨h.ray.add k.ray, h.cols.add k.cols⟩

theorem add_union (h : Row m c p) (k : Row u c v) : Row (m ∪ u) c (p+v) :=
  (h.mono subset_union_left).add (k.mono subset_union_right)

theorem neg (h : Row m c p) : Row m c (-p) :=
  ⟨h.ray.neg,by simpa using h.cols.smul (-1)⟩

theorem sub (h : Row m c p) (k : Row m c v) : Row m c (p-v) :=
  sub_eq_add_neg p v ▸ h.add k.neg

theorem smul (h : Row m c p) (r : ℚ) : Row m c (r • p) :=
  ⟨h.ray.rat_smul r,by rw [← Rat.cast_smul_eq_qsmul ℝ]; exact h.cols.smul _⟩

theorem sq (h : Row m c p) : Step m p.sq := ⟨h.ray.step,h.cols.sq⟩


theorem cols_eq (h : Row m c p) : p.colsOn m = p := by simp [h.cols]

theorem cols_zero (h : Row u c v) (hd : Disjoint m u) : v.colsOn m = 0 := by
  ext i j : 1
  rw [QMat.colsOn_apply, QMat.zero_apply]
  split
  · rename_i hj
    exact h.cols.eq_zero (Finset.disjoint_left.mp hd hj) i
  · rfl

theorem cols_split (h : Row m c p) (k : Row u c v) (hd : Disjoint m u) :
    (p+v).colsOn m = p := by rw [QMat.colsOn_add, h.cols_eq, k.cols_zero hd, add_zero]

theorem mask (h : Row m c p) (n : Finset ℕ) : Row n c (p.colsOn n) :=
  ⟨h.ray.colsOn _,by simp⟩

theorem split (h : Row (m ∪ u) c p) (hd : Disjoint m u) :
    ∃ x y, Row m c x ∧ Row u c y ∧ p = x+y := by
  refine ⟨_,_,h.mask _,h.mask _,?_⟩
  ext i j : 1
  simp only [QMat.add_apply, QMat.colsOn_apply, Finset.mem_coe]
  by_cases hm : j ∈ m
  · simp [hm,Finset.disjoint_left.mp hd hm]
  · rw [ite_eq_right hm, zero_add]
    split
    · rfl
    · exact h.cols.eq_zero (by simp [*]) i

end Row


theorem Row.unit {i : ℕ} (hi : i ∈ m) (hc : color i = c := by rfl) :
    Row m c (QMat.unitRow i) := by
  subst c
  exact ⟨.unitRow i,QMat.cols_unitRow hi⟩

namespace Step

theorem width (h : Step s x) : x.Width s := h.step.width h.on

theorem nonneg (h : Step s x) : 0 ≤ x := h.step.nonneg

theorem mono (h : Step m x) (hm : m ⊆ s) : Step s x :=
  ⟨h.step,h.on.mono hm⟩

theorem left (h : Step m x) : Step (m ∪ u) x := h.mono subset_union_left

theorem right (h : Step u x) : Step (m ∪ u) x := h.mono subset_union_right

theorem smul (h : Step m x) {r : ℚ} (hr : 0 ≤ r) : Step m (r • x) :=
  ⟨h.step.rat_smul hr,h.on.rat_smul r⟩

theorem mask (h : Step s x) (m : Finset ℕ) : Step m (x.onSet m) :=
  ⟨h.step.onSet _,HMat.on_onSet_coe ..⟩

theorem exists_sq (h : Step s x) :
    ∃ c p, ∃ r : ℚ, Row s c p ∧ 0 < r ∧ x = r • p.sq := by
  obtain ⟨c,p,r,hp,hh,hr,rfl⟩ := h.step.exists_ray h.on
  exact ⟨_,_,_,⟨hp,hh⟩,hr,rfl⟩


theorem split (h : Step (m ∪ u) x) (hd : Disjoint m u) :
    ∃ c p v, ∃ r : ℚ, Row m c p ∧ Row u c v ∧ 0 < r ∧ x = r • (p+v).sq := by
  obtain ⟨c,w,r,hw,hr,rfl⟩ := h.exists_sq
  obtain ⟨p,v,hp,hv,rfl⟩ := hw.split hd
  exact ⟨_,_,_,_,hp,hv,hr,rfl⟩

end Step

/-- To show a property of widths, suffice squares (signed scaling)
and addition. -/
theorem width_induction (hx : x.Width s) (P : HMat ℕ → Prop)
    (sq : ∀ ⦃c p⦄, Row s c p → ∀ r : ℚ, P (r • p.sq))
    (add : ∀ ⦃a b : HMat ℕ⦄, a.Width s → b.Width s → P a → P b → P (a+b)) :
    P x := by
  obtain ⟨w,r,hw,hc,-,rfl⟩ := hx.allowed.exists_rat_sum_sq hx.on
  let R (a : HMat ℕ) := a.Width s ∧ P a
  suffices R (∑ i ∈ s, r i • (w i).sq) from this.2
  refine Finset.sum_induction _ R (fun _ _ ha hb =>
    ⟨ha.1.add hb.1,add ha.1 hb.1 ha.2 hb.2⟩) ⟨.zero,?_⟩ fun i _ => ?_
  · simpa using sq (Row.zero s .E) 0
  · have h : Row s (color i) (w i) := ⟨hw i,hc i⟩
    exact ⟨h.sq.width.rat_smul _,sq h _⟩


theorem mem_shifts : x ∈ shifts m u ↔ x.Width (m ∪ u) ∧ x.onSet m = 0 := Iff.rfl

theorem free_shift (hd : Disjoint m u) (hx : x.Width u) : x ∈ shifts m u :=
  ⟨hx.mono subset_union_right,hx.on.onSet_eq_zero hd.symm⟩

theorem Row.cross (hp : Row m c p) (hv : Row u c v) (hd : Disjoint m u) :
    p.cross v ∈ shifts m u :=
  ⟨(((hp.add_union hv).sq.width).sub hp.sq.left.width).sub hv.sq.right.width,
    by rw [HMat.onSet_cross, hv.cols_zero hd, QMat.cross_zero]⟩

theorem sub_shift (hx : x.Width (m ∪ u)) : x - x.onSet m ∈ shifts m u :=
  ⟨hx.sub (hx.onSet _),by simp⟩

/-- Basic translations in the fibre. -/
def gens (m u : Finset ℕ) : Set (HMat ℕ) :=
  {x | x.Width u ∨ ∃ c p v, Row m c p ∧ Row u c v ∧ x = p.cross v}

theorem generates (hd : Disjoint m u) : Generates (shifts m u) (gens m u) := by
  intro P _ base add x hx
  suffices P (x - x.onSet m) by rwa [hx.2, sub_zero] at this
  refine width_induction hx.1 (fun x => P (x - x.onSet m)) ?_ ?_
  · intro c w hw r
    obtain ⟨p,v,hp,hv,rfl⟩ := hw.split hd
    rw [HMat.onSet_rat_smul, HMat.onSet_sq, hp.cols_split hv hd, QMat.sq_add,
      add_assoc, smul_add, add_sub_cancel_left, smul_add, ← QMat.rat_smul_cross]

    have hv' := hv.sq.width.rat_smul r
    have hu := free_shift hd hv'
    have hc := (hp.smul r).cross hv hd
    exact add _ _ hu hc (base _ hu (.inl hv'))
      (base _ hc (.inr ⟨_,_,_,hp.smul r,hv,rfl⟩))
  · intro a b ha hb h k
    rw [HMat.onSet_add, add_sub_add_comm]
    exact add _ _ (sub_shift ha) (sub_shift hb) h k

namespace Mixed
variable [W.Linear KB] (h : Mixed F m u t)
include h

theorem onWidth (hb : b ∈ F.dom) : b.Width (m ∪ u) := (h.mixed hb).1

theorem add (hb : b ∈ F.dom) (hx : x.Width (m ∪ u)) (hn : 0 ≤ x) : b+x ∈ F.dom :=
  h.mem (mixedDom.add (h.mixed hb) hx hn)

theorem step (hb : b ∈ F.dom) (hx : Step (m ∪ u) x) : b+x ∈ F.dom :=
  h.add hb hx.width hx.nonneg

theorem stable : Stable F.dom (shifts m u) :=
  fun _ _ hb hx => h.mem (mixedDom.twist (h.mixed hb) hx.1 hx.2)

theorem shift (hx : x.Width u) : x ∈ shifts m u := free_shift h.disjoint hx

theorem cross (hp : Row m c p) (hv : Row u c v) : p.cross v ∈ shifts m u :=
  hp.cross hv h.disjoint

theorem twist (hb : b ∈ F.dom) (hx : x.Width u) : b+x ∈ F.dom :=
  h.stable hb (h.shift hx)

theorem mask (hb : b ∈ F.dom) : b.onSet m ∈ F.dom :=
  h.mem (mixedDom.onSet_markers (h.mixed hb) u)

end Mixed
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Finset (subset_union_left subset_union_right)

variable {m u s : Finset ℕ} {t b x y : HMat ℕ} {c : Color} {p v : QRow ℕ}
variable {T : Tower} {W : Coh} {F : Pen T W.C} {L H X : HMat ℕ → W.G.Cut}

/-- Increments along free widths don't depend on free and cross blocks. -/
structure Free (D : Set (HMat ℕ)) (m u : Finset ℕ) (f : HMat ℕ → ℝ) : Prop where
  disjoint : Disjoint m u
  inc ⦃b x y : HMat ℕ⦄ : b ∈ D → x ∈ shifts m u → y.Width u →
    diff f (b+x) y = diff f b y

variable {D : Set (HMat ℕ)} {f g : HMat ℕ → ℝ}

namespace Free
variable (h : Free D m u f)
include h

theorem add_shift (hb : b ∈ D) (hx : x ∈ shifts m u) (hy : y.Width u) :
    diff f b (x+y) = diff f b x + diff f b y := by
  rw [diff_add, h.inc hb hx hy]

theorem add (hb : b ∈ D) (hx : x.Width u) (hy : y.Width u) :
    diff f b (x+y) = diff f b x + diff f b y :=
  h.add_shift hb (free_shift h.disjoint hx) hy

theorem smul (hb : b ∈ D) (hx : x.Width u) (r : ℚ) :
    diff f b (r • x) = r * diff f b x :=
  rat_of_add (L := HMat.Width.submodule u) (fun _ _ => h.add hb) hx r

theorem neg (hb : b ∈ D) (hx : x.Width u) : diff f b (-x) = -diff f b x := by
  simpa using h.smul hb hx (-1)


theorem subtract (hb : b ∈ D) (hx : x.Width u) (hy : y.Width u) :
    diff f b (x-y) = diff f b x - diff f b y := by
  rw [sub_eq_add_neg, h.add hb hx hy.neg, h.neg hb hy, ← sub_eq_add_neg]

theorem zero_d2 (hb : b ∈ D) (hx : x ∈ shifts m u) (hy : y.Width u) :
    d2 f b x y = 0 := sub_eq_zero.mpr (h.inc hb hx hy)

theorem zero_q (hb : b ∈ D) (hx : x ∈ shifts m u) (hy : y.Width u) :
    q f b x y = 0 := by rw [q,h.zero_d2 hb hx hy,mul_zero]

theorem const (hy : y.Width u) :
    FibreConst D (shifts m u) (fun b => diff f b y) :=
  fun _ _ hb hx => h.inc hb hx hy

theorem sub (k : Free D m u g) : Free D m u (fun a => f a - g a) :=
  ⟨h.disjoint,fun _ _ _ hb hx hy => by
    rw [sub_diff, sub_diff, h.inc hb hx hy, k.inc hb hx hy]⟩

end Free

theorem free_of_step (hd : Disjoint m u)
    (h : ∀ ⦃x⦄, Step u x → FibreConst D (shifts m u) (fun b => diff f b x)) :
    Free D m u f := by
  have k ⦃x : HMat ℕ⦄ (hx : x.Width u) :
      FibreConst D (shifts m u) (fun b => diff f b x) := by
    refine width_induction hx (fun x => FibreConst D (shifts m u) (fun b => diff f b x))
      ?_ (fun _ _ ha _ h k => h.diff_add k (free_shift hd ha))

    intro c p hp r
    rcases le_total 0 r with hr|hr
    · exact h (hp.sq.smul hr)
    · rw [show r • p.sq = -(-r • p.sq) by simp]
      exact (h (hp.sq.smul (neg_nonneg.mpr hr))).diff_neg
        (free_shift hd (hp.sq.width.rat_smul _))
  exact ⟨hd,fun _ _ _ hb hx hy => k hy hb hx⟩

theorem Mixed.free [W.Linear KB] (h : Mixed F m u t) (pow : Powered F m u) (hx : Lex F X) :
    Free F.dom m u (F.cutDeg X) :=
  free_of_step h.disjoint (pow hx)

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
