module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Iris
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.CapDrop
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Cells

/-!
# Remaining low-arity inequalities: three-vertex drop and double probe
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Weaver Sheet Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}
variable {ι J K : Type} [Finite ι] [Finite J] [Finite K]
variable {f : J ↪ ι} {g : K ↪ ι} {E : Edges ι (Profile G)} {q : ι → Profile G}

lemma Weaver.Cloth.shades_single (c : L.Cloth Unit) (P) :
    c.shades (fun _ => P) = c.needle true () P :=
  batch_single _ ()

lemma Weaver.Cloth.pair_cross [L.Ready] [L.Shaded] (c : L.Cloth (Unit ⊕ Unit))
    (E : Edges (Unit ⊕ Unit) (Profile G)) {F N}
    (r : (E (.inl ()) (.inr ())).Rect F N) :
    let l := c.pull (embedLeft Unit Unit)
    let d := c.pull (embedRight Unit Unit)
    c.sec E ≤ l.baseOb.cross d.baseOb (l.shades (fun _ => F)) (d.shades (fun _ => N)) := by
  intro l d
  have : IsEmpty {i : Unit ⊕ Unit // i ≠ .inl () ∧ i ≠ .inr ()} :=
    ⟨by rintro ⟨(_|_),hl,hr⟩; exact hl rfl; exact hr rfl⟩
  refine (c.sec_le_edge E (Sum.inl_ne_inr (a := ()) (b := ()))).trans ?_
  rw [edge, full_empty, mul_one, shades_single, shades_single]
  unfold baseOb
  rw [l.obj_single (), d.obj_single ()]
  exact c.diag_rect true (.inl ()) (.inr ()) r

section

variable [W.Scaled] [R.Law] [R.HasTapes] [S.Basic] [C08.StarTheory.{0}]
  [TensorPressureTheory]

lemma Weaver.Link.threeRaw (h : L.Link R S) : S.ThreeRaw := by
  have := h.ready
  have := h.shaded
  intro P Q Q' hP hQ hQ' u v t ht F N _ _ rect
  let E : Edges (Unit ⊕ Unit) (Profile G) := Edges.aug 0 (fun _ => P)
  let q : Unit ⊕ Unit → Profile G := vaug (fun _ => Q) Q'
  let b : L.Cloth (Unit ⊕ Unit) := ⟨palette _, vaug (fun _ => u) v⟩
  let f := embedLeft Unit Unit
  let g := embedRight Unit Unit
  let l := b.pull f
  let d := b.pull g
  have div : Divides f g := dividesSum ..
  have el : E.Lsc := Edges.Lsc.aug (by simp) (fun _ => hP)
  have hq (i) : S.regular (q i) := by cases i; exact hQ; exact hQ'
  have ql (i) : (q i).Lsc := Sky.Basic.regular_lsc (hq i)
  have rl := l.reg_field h (E.submatrix f) (q := q ∘ f) (fun _ => hq _)
  have rd := d.reg_field h (E.submatrix g) (q := q ∘ g) (fun _ => hq _)
  have key := Coh.three_drop rl rd.toHost (l.clear_shades (fun _ => F))
    (d.clear_shades (fun _ => N)) (b.field_le_split div E q)
    ((b.field_le_sec ..).trans (b.pair_cross E rect)) ht.le
  let p : Unit ⊕ Unit → Profile G := vaug (fun _ => F) 0
  have e : b.shades p = l.shades (fun _ => F) * (W.η.ob d.obj).full := by
    rw [b.shades_split div]
    change l.shades _ * d.shades 0 = _
    rw [d.shades_zero]; rfl
  have w : (fun i => b.width i - (p i).mass) = vaug (fun _ => u-F.mass) v := by
    funext i; cases i <;> simp [b,p]
  have ll : (E.submatrix f).Lsc := fun _ _ => el _ _
  have dl : (E.submatrix g).Lsc := fun _ _ => el _ _
  have lq (i) : ((q ∘ f) i).Lsc := ql _
  have dq (i) : ((q ∘ g) i).Lsc := ql _
  rw [show l.obj * d.obj = b.obj from (b.obj_split div).symm,
    ← e, b.cap_field h el ql, b.cap_field_shades h el ql, w,
    l.cap_field h ll lq, l.cap_field_shades h ll lq,
    d.cap_field_shades h dl dq] at key
  exact key

end

namespace TwoSlots
variable {A B : W.C.Ob} {t : ℝ}

def over (W : Coh) (A : W.C.Ob) (t : ℝ) (x : W.G.Cut) :=
  W.cap A x t - t * len x

lemma over_nonpos (a : W.Neutral A) (ht : 0 ≤ t) (x : W.G.Cut) :
    over W A t x ≤ 0 :=
  sub_nonpos.mpr (a.cap_le_mul x ht)

lemma over_clear {x : W.G.Cut} (h : W.Clear A x) (ht : 0 ≤ t) :
    over W A t x = 0 := sub_eq_zero.mpr (h.cap_exact ht)

lemma over_sort (a : W.Neutral A) (t : ℝ) (x y : W.G.Cut) :
    over W A t x + over W A t y ≤ over W A t (x ⊓ y) + over W A t (x ⊔ y) := by
  unfold over
  rw [sub_add_sub_comm, ← mul_add, sub_add_sub_comm, ← mul_add, len_val]
  exact sub_le_sub_right (a.bundle.cap_sort x y (le_refl t)) _

lemma over_inf (a : W.Neutral A) (ht : 0 ≤ t) (x y : W.G.Cut) :
    over W A t x + over W A t y ≤ over W A t (x ⊓ y) :=
  (over_sort a t x y).trans (add_le_of_nonpos_right (over_nonpos a ht _))

variable [TensorPressureTheory]

lemma over_mul {x y : W.G.Cut} (h : W.Clear A x) (hy : W.Host B y) (t : ℝ) :
    over W (A*B) t (x*y) = len x * over W B t y := by
  rw [over, h.cap_mul hy, over, Cut.len_mul h.le hy.le]
  ring

lemma over_cross {x y : W.G.Cut} (h : W.Clear A x) (hy : W.Host B y) (b : W.Neutral B)
    (ht : 0 ≤ t) :
    (W.r A - len x) * over W B t y ≤
      over W (A*B) t ((W.η.ob A).cross (W.η.ob B) x y) := by
  have a := h.neutral
  have e := over_sort (a.mul b) t (x * (W.η.ob B).full) ((W.η.ob A).full * y)
  rw [over_clear (h.mul b.clear_full) ht, over_mul a.clear_full hy,
    Cut.mul_inf_mul_cut h.le le_rfl le_rfl hy.le, inf_eq_left.mpr h.le,
    inf_eq_right.mpr hy.le, over_mul h hy, zero_add] at e
  rw [sub_mul]
  exact sub_le_iff_le_add'.mpr e

lemma over_grid (a : W.Neutral A) (b : W.Neutral B) (ht : 0 ≤ t)
    {H z y : W.G.Cut} (ch : W.Clear (A*B) H)
    (ly : y ≤ (W.η.ob B).full)
    (zh : z ≤ H) (ze : H ⊓ (W.η.ob A).full * y ≤ z)
    (c : Cells G) (X : Profile G → W.G.Cut) (cx : ∀ P, W.Clear A (X P))
    (x0 : X 0 = (W.η.ob A).full) (xs : ∀ P Q, X (P ⊔ Q) = X P ⊓ X Q)
    (cost : ∀ P, W.r A - len (X P) ≤ P.mass)
    (end_ : X c.total = ⊥)
    (Y : ℕ → W.G.Cut) (yl : ∀ i, Y i ≤ y)
    (rect : ∀ i, z ≤ (W.η.ob A).cross (W.η.ob B) (X (c.cell i)) (Y i))
    (e : ℝ) (same : ∀ i, over W B t (Y i) = e) :
    c.total.mass * e ≤ over W (A*B) t z := by
  have step (s : Finset ℕ) : ∃ D, z ≤ D ∧ D ≤ H ∧
      D ≤ (W.η.ob A).cross (W.η.ob B) (X (s.sup c.cell)) y ∧
      (∑ i ∈ s, (c.cell i).mass) * e ≤ over W (A*B) t D := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨H, zh, le_rfl, ?_, by rw [over_clear ch ht, Finset.sum_empty, zero_mul]⟩
      rw [Finset.sup_empty, show X ⊥ = _ from x0, Ob.cross_full_left _ ly, ← W.η.ob_mulT]
      exact ch.le
    | @insert i s hi ih =>
      obtain ⟨D, zd, dh, dr, low⟩ := ih
      refine ⟨_ ⊓ D, le_inf (rect i) zd, inf_le_right.trans dh, ?_, ?_⟩
      · rw [Finset.sup_insert, xs, Ob.cross_inf_left (cx _).le (cx _).le ly]
        exact inf_le_inf (Ob.cross_mono _ _ le_rfl (yl i)) dr
      · rw [Finset.sum_insert hi, add_mul]
        refine (add_le_add ?_ low).trans (over_inf (a.mul b) ht _ _)
        rw [← same i]
        exact (mul_le_mul_of_nonpos_right (cost _) (over_nonpos b ht _)).trans
          (over_cross (cx _) ⟨b.bundle,(yl i).trans ly⟩ b ht)
  obtain ⟨D,zd,dh,dr,low⟩ := step c.s
  rw [show X (c.s.sup c.cell) = _ from end_, Ob.cross_bot_left] at dr
  rw [zd.antisymm ((le_inf dh dr).trans ze)]
  rwa [Cells.total, ← c.sum_eq]

end TwoSlots

variable [W.Scaled] [R.Law] [R.HasTapes] [S.Basic] [C08.StarTheory.{0}]
  [TensorPressureTheory]

open TwoSlots

lemma Weaver.Link.doubleRaw (h : L.Link R S) : S.DoubleRaw := by
  have := h.ready
  have := h.shaded
  intro ι _ E p q Q hE hp hq hQ w s t hs ht
  have ql (i) := Sky.Basic.regular_lsc (hq i)
  obtain ⟨c, cost, rect⟩ := Cells.exists_rect p Q hp hQ.below hs
  let F := E.aug fun i => (p i).rev
  let r := vaug q 0
  let b : L.Cloth (ι ⊕ Unit) := ⟨palette _, vaug w s⟩
  let d := b.pull (bud ι)
  let j := rootSlot ι
  let H := b.sec F
  let z := b.fieldCut F r
  let y := d.fieldCut E q
  have hF : F.Lsc := hE.aug (fun i => (hp i).rev)
  have rl : ∀ i, (r i).Lsc := by rintro (i|_); exact ql _; simp [r]
  have zh : z ≤ H := b.field_le_sec ..
  have ze : H ⊓ (b.fiber j).full * y ≤ z := by
    change _ ≤ H ⊓ b.kernels (vaug q 0)
    rw [b.kernels_peel (removesRoot ι), vaug_root, (b.basic j).ker_zero, comp_bud_vaug]
    exact inf_le_inf le_rfl (mul_le_mul' le_rfl (d.field_le_kernels E q))
  have zy : z ≤ (b.fiber j).full * y := by
    refine (b.field_le_peel (removesRoot ι) F r).trans ?_
    rw [show r (rootSlot ι) = 0 by rfl, (b.basic _).ker_zero]
    exact le_rfl
  let X := b.needle true j
  let Y (i) := y ⊓ d.shades (fun k => (Q k).rt (c.z i))
  have cross (i) : z ≤ (b.fiber j).cross d.baseOb (X (c.cell i)) (Y i) := by
    have rr (k) : (F j (bud ι k)).Rect (c.cell i) ((Q k).rt (c.z i)) := by
      simpa only [j,F,Edges.aug_root, Profile.rev_rev] using rect k i
    exact b.sec_rect_aux (E := F) (removesRoot ι) true rr zh (d.field_le E q) zy
  let e := S.surplus E q (w - fun i => (Q i).mass) t
  have same (i) : over W d.obj t (Y i) = e := by
    unfold over Y y
    rw [d.cap_field_shades h hE ql, d.len_field_shades h hE]
    simp only [Profile.mass_rt]
    rfl
  have rk : W.r (b.slot j).obj = s := by
    rw [(b.basic j).rank, b.slot_width, b.slot_ρ, one_mul]; exact max_eq_left hs
  have lx (P) : len (X P) = max (s - P.mass) 0 := by
    have e' : len (X P) = 1 * max (max s 0 - P.mass) 0 := (b.basic_needle true j).len_ker P
    rwa [max_eq_left hs, one_mul] at e'
  change s * e ≤ S.surplus F r b.width t
  rw [Sky.surplus, ← b.cap_field h hF rl, ← b.len_field h hF,
    b.obj_peel (removesRoot ι)]
  have clear : W.Clear ((b.slot j).obj * d.obj) H := by
    rw [show (b.slot j).obj * d.obj = b.obj from (b.obj_peel (removesRoot ι)).symm]
    exact b.clear_sec _
  refine (le_of_eq (congrArg (· * e) cost.symm)).trans (over_grid
    (b.basic j).neutral d.neutral ht clear (d.field_le E q)
    zh ze c X (b.clear_shade j)
    (b.needle_zero true j) (b.needle_sup true j) ?_ ?_ Y (fun _ => inf_le_left)
    cross e same)
  · intro P
    rw [lx, rk, sub_le_comm]
    exact le_max_left ..
  · exact (eq_of_len_eq bot_le (by rw [lx, cost]; simp)).symm

end OAI.NumberTheory.BSD.RADCOM.C09
