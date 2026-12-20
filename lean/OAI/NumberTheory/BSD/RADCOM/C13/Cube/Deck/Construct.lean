module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Deck
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Helpers
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Assoc
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedProduct
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Mix.Joint
import OAI.NumberTheory.BSD.RADCOM.Mix.PacketLength
import OAI.NumberTheory.BSD.RADCOM.Mix.Register
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD

/-!
# Constructing the unrestricted cube and then restricting it

Use triple products for simultaneous strict splittings; the products
have full mixed domains. We can then shrink domains to the tails in the
panel claims. Numbers (rank, conserved degree, put-zero) at centers:
use vertical balance and compute rank and neutrality on horizontal rays.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.DeckBuild

open Sheet Pen Finset Mix Translation Conservation

variable {T : Tower} {D : Coh}

section General
variable {C : Sheet} [C.Linear KB] {F G H : Pen T C}
    {m u n v : Finset ℕ} {t s : HMat ℕ}

lemma board (f : F.IsMixed m u t) : Board F.supp F.dom := by
  rw [f.supp, f.dom]
  exact (mixedDom.domain ..).board (mixedDom.nonempty ..)

lemma shrink_sub (f : F.IsMixed m u t) (le : t ≤ s) : mixedDom m u s ⊆ F.dom := by
  rw [f.dom]
  exact mixedDom.antitone _ _ le

lemma shrink (f : F.IsMixed m u t) (le : t ≤ s) (w : s.Width m) :
    (F.over (mixedDom m u s)).IsMixed m u s where
  toEx := f.ex.over (shrink_sub f le) (by rw [f.supp]; exact mixedDom.domain ..)
  toLinear := f.linear.over (shrink_sub f le)
  disjoint := f.disjoint
  tail := w
  supp := f.supp
  dom := rfl

variable [C.Tensor]

lemma mixed_prod (f : F.IsMixed m u t) (g : G.IsMixed n v s)
    (p : H.Product F G) (e : H.Ex) (l : H.Linear) :
    H.IsMixed (m ∪ n) (u ∪ v) (t+s) := by
  have hd := p.disjoint
  rw [f.supp, g.supp] at hd
  refine ⟨e,l,?_,?_,?_,?_⟩
  · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨f.disjoint, hd.mono subset_union_left subset_union_right⟩,
      hd.symm.mono subset_union_left subset_union_right, g.disjoint⟩
  · exact (f.tail.mono subset_union_left).add (g.tail.mono subset_union_right)
  · rw [p.supp, f.supp, g.supp]; ac_rfl
  · rw [p.dom, f.supp, g.supp, f.dom, g.dom]
    exact mixedDom.product hd f.disjoint g.disjoint (f.tail.mono subset_union_left)
      (g.tail.mono subset_union_left)

/-- Restricting the marker tail on both sides of a joint, with second factor
pure auxiliary. -/
lemma shrink_prod (f : F.IsMixed m u t) (g : G.IsMixed ∅ v 0)
    (j : H.Joint F G) (le : t ≤ s) (w : s.Width m) :
    (H.over (mixedDom m (u ∪ v) s)).Product (F.over (mixedDom m u s)) G := by
  have hd := j.disjoint
  rw [f.supp, g.supp] at hd
  exact {
    supp := j.supp, disjoint := j.disjoint
    mem := fun hx hy => by
      simpa only [union_empty, add_zero] using! mixedDom.add_union hd
        (w.mono subset_union_left).on (g.tail.mono subset_union_left).on hx (g.mixed hy)
    obj := fun hx hy => j.obj (shrink_sub f le hx) hy
    map := fun hx hx' => j.map (shrink_sub f le hx) (shrink_sub f le hx')
    dom := by
      change mixedDom m (u ∪ v) s = hull (F.supp ∪ G.supp) (boxDom (mixedDom m u s) G.dom)
      rw [f.supp, g.supp, g.dom, mixedDom.product hd f.disjoint g.disjoint
        (w.mono subset_union_left) .zero, union_empty, add_zero]
  }
end General

variable [D.Coords]
section
variable {F G H : Pen T D.C} {m u n v : Finset ℕ} {t s : HMat ℕ}

lemma shrinkC (f : Mixed F m u t) (le : t ≤ s) (w : s.Width m) :
    Mixed (F.over (mixedDom m u s)) m u s :=
  ⟨shrink f.toIsMixed le w, f.bun.over (shrink_sub f.toIsMixed le)⟩

lemma readyC (f : Mixed F m u t) (g : Mixed G n v s)
    (d : Disjoint (m ∪ u) (n ∪ v)) : F.Ready G :=
  .of_flat (by rw [f.supp, g.supp]; exact d) f.lex g.lex f.linear g.linear
    (fun _ hu => (f.bun hu).flat) (fun _ hu => (g.bun hu).flat)

lemma mixed_prodC [T.Laws] [Pen.Laws] (f : Mixed F m u t) (g : Mixed G n v s)
    (p : H.Product F G) (e : H.Ex) (l : H.Linear) :
    Mixed H (m ∪ n) (u ∪ v) (t+s) :=
  ⟨mixed_prod f.toIsMixed g.toIsMixed p e l,
    p.all e.toLex f.toDomain g.toDomain (bundle_kClosed _) fun _ hu _ hv =>
      (f.bun hu).mul (g.bun hv)⟩
end

variable {n d : ℕ}

abbrev core (p : Fin d → Post n) (ta tw : ℚ) (A : Pen T D.C) :=
  A.over (mixedDom (marks p).markers {va} ((marks p).tail ta tw))

lemma sep (p : Fin d → Post n) :
    Disjoint (Y d ∪ {va}) (zs p ∪ (marks p).refs) := by
  rw [marks_refs, disjoint_union_left]
  exact ⟨Y_disjoint p, disjoint_singleton_left.mpr (va_notMem_frames p)⟩

lemma sep_z (p : Fin d → Post n) : Disjoint (Y d ∪ {va}) (zs p ∪ ∅) := by
  rw [union_empty]; exact (sep p).mono_right subset_union_left

/-- Full zero-cutoff domains, with both splittings of F strict. -/
structure Full (M : Mix T D n) (p : Fin d → Post n) (V A F : Pen T D.C) : Prop where
  spread : Spread p
  vert : Mixed V (Y d) {va} 0
  left : Mixed A (marks p).markers {va} 0
  right : Mixed F (marks p).markers (marks p).free 0
  mid : A.Product V (M.pen (zFrame p))
  fst : F.Product A (refs M p)
  snd : F.Product V (M.pen (frames p))

lemma full [T.Laws] [Pen.Laws] (M : Mix T D n) [M.Laws] [M.Linear]
    {p : Fin d → Post n} {V : Pen T D.C}
    (hp : Spread p) (v : Mixed V (Y d) {va} 0) :
    ∃ A F, Full M p V A F := by
  let A := V.prod (M.pen (zFrame p))
  have z := zFrame_mixed M p
  have r := readyC v z (sep_z p)
  have a : Mixed A (marks p).markers {va} 0 := by
    rw [marks_markers]
    simpa only [union_empty, add_zero] using
      mixed_prodC v z r.product (r.ex v.ex z.ex) r.linear
  have refs := refs_mixed M p
  have rr := readyC a refs (by
    rw [empty_union, disjoint_union_left, disjoint_singleton_left]
    exact ⟨(marks_valid hp).markers_disjoint_refs,(marks_valid hp).vl_notMem_refs⟩)
  have frames := frames_mixed M p
  obtain ⟨F, fst, snd, ex, linear⟩ := r.product.triple (M.product_split (frames_valid p)) rr
    (readyC v frames (sep p)) a.ex z.toDomain refs.ex
  refine ⟨A,F,hp,v,a,?_,r.product,fst,snd⟩
  simpa only [union_empty, add_zero] using! mixed_prodC a refs fst ex linear

lemma y_mem {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) :
    yWidth a ∈ mixedDom (Y d) {va} 0 :=
  mixedDom.mono_free (empty_subset _) (by
    rw [mixedDom.empty_right_zero]; exact (yWidth_dp ha).toPD)

lemma z_mem (M : Mix T D n) [M.Laws] {p : Fin d → Post n} (hp : Spread p)
    {w : Fin d → ℚ} (hw : ∀ i, 0 < w i) :
    zWidth p w ∈ (M.pen (zFrame p)).dom :=
  (M.mem_dom (apart_frames p).left).mpr (zWidth_ok hp hw)

namespace Full
variable {M : Mix T D n} {p : Fin d → Post n}
    {V A F : Pen T D.C} (h : Full M p V A F)
    {ta tw : ℚ} (ta0 : 0 < ta) (tw0 : 0 < tw)

include h ta0 tw0

lemma left_tail :
    Mixed (core p ta tw A) (marks p).markers {va} ((marks p).tail ta tw) :=
  have t := tail_dp h.spread ta0 tw0
  shrinkC h.left (t.pd.nonneg t.width.on) t.width

lemma right_tail :
    Mixed (restricted p ta tw F) (marks p).markers (marks p).free ((marks p).tail ta tw) :=
  have t := tail_dp h.spread ta0 tw0
  shrinkC h.right (t.pd.nonneg t.width.on) t.width

variable [M.Laws] [M.Linear]

lemma joint_tail : (restricted p ta tw F).Joint (core p ta tw A) (refs M p) :=
  have t := tail_dp h.spread ta0 tw0
  (shrink_prod h.left.toIsMixed (refs_mixed M p).toIsMixed h.fst.toJoint
    (t.pd.nonneg t.width.on) t.width).toJoint

lemma slice_tail [T.Laws] {a w : Fin d → ℚ}
    (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i) :
    ((core p ta tw A).slice {va} ((marks p).diag a w)).EqOn
      ((V.slice {va} (yWidth a)).tensR (zObj M p w)) (Pen.all {va}) := by
  have v {x} (hx : x ∈ Pen.all {va}) : x + yWidth a ∈ V.dom := by
    rw [add_comm]; exact h.vert.mem (mixedDom.add_free (y_mem fun i => ta0.trans (ha i))
      h.vert.disjoint hx)
  have z := z_mem M h.spread (fun i => tw0.trans (hw i))
  rw [diag]
  constructor
  · intro x hx
    change A.obj (x + (yWidth a + _)) = _
    rw [← add_assoc]
    exact h.mid.obj (v hx) z
  · intro x y s hx hy hs
    change A.map (x + (yWidth a + _)) (y + (yWidth a + _)) s = _
    rw [← add_assoc, ← add_assoc]
    exact h.mid.map_left (zFrame_mixed M p).act (v hx) (v hy) z (by simpa using hs)
end Full

/-! ## Numerical verification of Deck and Panel -/

abbrev horiz (p : Fin d → Post n) (w t : Fin d → ℚ) :=
  ∑ i, w i • (p i).ray (t i)

lemma horizontal (M : Mix T D n) [M.Laws] [M.Energy]
    {p : Fin d → Post n} (hp : Spread p) {w : Fin d → ℚ} (hw : ∀ i, 0 < w i) (t) :
    horiz p w t ∈ (M.pen (frames p)).dom ∧
    D.Neutral (M.obj (frames p) (horiz p w t)) ∧
    D.r (M.obj (frames p) (horiz p w t)) = ∏ i, (w i : ℝ) := by
  have ok := fun i => (p i).ok_ray (t i) (hw i)
  refine ⟨(M.mem_dom (frames_valid p)).mpr
    (Mix.Frame.OK.sum (fun i _ => (ok i).ok) (fun _ _ _ _ e => hp e)),?_⟩
  rw [frames, horiz, M.obj_sum (fun i _ => (ok i).ok) (fun _ _ _ _ e => hp e)]
  constructor
  · exact ten_induction D.Neutral (fun _ _ => Coh.Neutral.mul) D.neutral_one
      (fun i _ => (M.register_ray _ _ (hw i)).neutral)
  · rw [map_ten' _ D.r_one D.r_mul, ten_eq_prod]
    exact prod_congr rfl (fun i _ => M.rank_post (ok i))

lemma vert_mem {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) (t) :
    yCenter a t ∈ mixedDom (Y d) {va} 0 :=
  (centerWidth_mem_zero y_injective (disjoint_singleton_right.mpr (va_notMem_Y d))
    (fun _ => mem_singleton_self _) (by simp)).mpr ha

lemma card {p : Fin d → Post n} (hp : Spread p) : (marks p).markers.card = d+d := by
  have valid := marks_valid hp
  rw [Marks.markers, card_union_of_disjoint valid.yz, Marks.Ys, Marks.Zs,
    card_image_of_injective _ valid.y, card_image_of_injective _ valid.z]
  simp

namespace Full

variable {M : Mix T D n} [M.Laws] [M.Energy] {B : Box} {p : Fin d → Post n}
    {V A F : Pen T D.C} (h : Full M p V A F) (bal : Balance d B V)
include h bal

lemma numbers {a w : Fin d → ℚ} (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 < w i) (t) :
    D.r (F.obj ((marks p).center a w t)) =
      B.mass * (∏ i, (a i : ℝ)) * ∏ i, (w i : ℝ) ∧
    D.d (F.obj ((marks p).center a w t)) =
      D.d (V.obj (yWidth a)) * ∏ i, (w i : ℝ) ∧
    (D.slope (F.obj ((marks p).center a w t))).put 0 = 0 := by
  obtain ⟨z,n,r⟩ := horizontal M h.spread hw t
  have v := h.vert.mem (vert_mem ha t)
  have v0 := h.vert.mem (y_mem ha)
  have obj : F.obj ((marks p).center a w t) =
      V.obj (yCenter a t) * M.obj (frames p) (horiz p w t) := h.snd.obj v z
  obtain ⟨f,onf,i⟩ := bal.iso ha t
  rw [obj]
  refine ⟨?_,?_,?_⟩
  · rw [D.r_mul, r, ← D.r_iso onf i, bal.rank ha]
  · rw [D.d_mul (h.vert.bun v), n.eq, mul_zero, zero_add, r, ← D.d_iso onf i]
  · rw [D.slope_mul (h.vert.bun v) n.bundle, ← D.slope_iso (h.vert.bun v0) onf i]
    simpa using (((SLaw.lower_iff ..).mpr (bal.put ha)).mul n.lower).put

lemma deck : Deck M B V p F where
  input :=
    ⟨h.right.ex,h.right.supp,h.right.dom,h.right.bun,B.mass,fun q hq => by
      rw [← (marks_valid h.spread).tail_same, Marks.tail, ← Marks.center_zero,
        (h.numbers bal (fun _ => hq) (fun _ => hq) 0).1]
      simp [card h.spread, pow_add, mul_assoc]⟩
  linear := h.right.linear
  product := h.snd
  rank ha hw t := (h.numbers bal ha hw t).1

lemma panel [T.Laws] [M.Linear] (hd : 0 < d) {ta tw : ℚ} (ta0 : 0 < ta) (tw0 : 0 < tw) :
    Panel M V p ta tw (core p ta tw A) (restricted p ta tw F) where
  ambient := {
    pos := hd
    marks := marks_valid h.spread
    ta_nonneg := ta0.le
    tw_nonneg := tw0.le
    both := h.right_tail ta0 tw0
    put ha hw t := (h.numbers bal (fun i => ta0.trans (ha i)) (fun i => tw0.trans (hw i)) t).2.2
    conserved := fun ha hw t => by
      rw [← Marks.center_zero]
      have hh := h.numbers bal (fun i => ta0.trans (ha i)) (fun i => tw0.trans (hw i))
      exact (hh t).2.1.trans (hh 0).2.1.symm
  }
  core := h.left_tail ta0 tw0
  joint := h.joint_tail ta0 tw0
  slice := h.slice_tail ta0 tw0

end Full

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.DeckBuild
