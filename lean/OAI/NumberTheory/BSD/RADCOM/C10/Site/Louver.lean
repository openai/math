module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Individual
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Tie
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Twin
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomAPI
import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Weighs
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Passive louvers

When a two-part individual system interacts across the split
only by passive edges, these are imposed (simultaneously at all
split evaluations) by intersection with an external grille.
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Ob Arr C09
open scoped Classical

private theorem widen {C : Sheet} [C.Tensor] [C.Rectangle] [C.FlatRects]
    [C.Length] [C.ProductLength]
    {X Y U V : C.Ob} {g : C.Cut} (hg : X.Grille Y g) (ha : Y.Apart U) :
    (X*U).Grille (Y*V) (g * (U*V).full) := by
  have h := hg.twin (.tensor X U) (.tensor Y V)
  have he : interchange X Y U V = (X*Y*(U*V)).id := by
    rw [interchange, ha.swap, ← Ob.id_mul, ← Ob.id_mul]
    simp only [mul_assoc]
  have hgb := hg.bound
  rwa [Fat.pad, Fat.twin_W, Fat.twin_f, Fat.tensor_W, Fat.tensor_W,
    Fat.tensor_f, Fat.tensor_f, ← Ob.id_mul, id_comp, he, map_id,
    inf_eq_left.mpr (by wt)] at h
  wt

namespace C10
variable (s : Kit) {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [Fintype M] [Fintype N]
  {P : Pins I} {Q : Pins J} {R : Pins K}

noncomputable section
namespace Individuals
open Term Finset

variable {A : Individuals I L} {B : Individuals J M} {C : Individuals K N}
  {f : I ↪ K} {g : J ↪ K} {u : L ↪ N} {v : M ↪ N}

/-- The tray with certain factors left out. -/
private def part (C : Individuals K N) (l : Finset N) : s.N.Ob :=
  l.ten (fun k => s.full (C.ind k) (C.ink k))

/-- The cut imposed by a crossing edge in the tray. -/
private def shutter (C : Individuals K N) (i j : N) (p : Packet) : s.N.Cut :=
  s.passive (C.ink i) (C.ink j) (C.ind i).b (C.ind j).b p *
    (C.part s (univ.filter fun k => k ≠ i ∧ k ≠ j)).full

variable [s.Law]

private theorem slice (h : A.Sub C f u) (i : L) :
    A.tray s = s.full (C.ind (u i)) (C.ink (u i)) *
      C.part s ((univ.erase i).map u) := by
  have e : A.tray s = C.part s (univ.map u) := by
    refine (ten_map_embedding u univ (s.commuteTrayFull C.atom) ?_).symm
    intro k _
    change s.full (C.ind (u k)) (C.ink (u k)) = _
    rw [h.ind, h.ink, Kit.full_map]
    rfl
  rw [e, show univ.map u = insert (u i) ((univ.erase i).map u) by
    rw [← map_insert, insert_erase (mem_univ _)], part, ten_insert (by simp)]
  · rfl
  · exact fun _ _ _ _ hij => s.commuteTrayFull C.atom hij

private theorem grille_shutter (h : A.Covers B C f g u v)
    {i : L} {j : M} (hi : (C.ind (u i)).Passive) (hj : (C.ind (v j)).Passive) (p : Packet) :
    (A.tray s).Grille (B.tray s) (C.shutter s (u i) (v j) p) := by
  let l := (univ.erase i).map u
  let r := (univ.erase j).map v
  have not_l (y) : v y ∉ l := by
    intro he
    obtain ⟨x,_,eq⟩ := mem_map.mp he
    exact h.split.disj _ _ eq
  have not_r (x) : u x ∉ r := by
    intro he
    obtain ⟨y,_,eq⟩ := mem_map.mp he
    exact h.split.disj _ _ eq.symm
  have hf : (univ.filter fun k => k ≠ u i ∧ k ≠ v j) = l ∪ r := by
    ext k
    rw [mem_filter, and_iff_right (mem_univ _), mem_union]
    rcases h.split.cover k with ⟨x,rfl⟩|⟨y,rfl⟩
    · rw [or_iff_left (not_r _), and_iff_left (h.split.disj _ _)]
      simp [l]
    · rw [or_iff_right (not_l _), and_iff_right (h.split.disj _ _).symm]
      simp [r]
  have hd : Disjoint l r := disjoint_left.mpr (by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_map.mp hx
    exact not_r k)
  have he : C.part s (l ∪ r) = C.part s l * C.part s r :=
    ten_union hd (fun _ _ _ _ hij => s.commuteTrayFull C.atom hij)
  rw [shutter, hf, he, slice s h.left i, slice s h.right j]
  apply widen
  · rw [← s.passiveWindow_eq hi, ← s.passiveWindow_eq hj]
    exact s.passive_grille ..
  · unfold part
    kit_apart
    exact C.ink.injective.ne (by rintro rfl; exact not_l j ‹_›)

variable {e : PinEmb P R} {t : PinEmb Q R}
  {a : Ctx P} {b : Ctx Q} {c : Ctx R}

private def move (h : A.Sub C e.anc u)
    (j : Desk.Emb a.toDesk c.toDesk)
    (w : a.incl.trans j.toPinEmb = e.trans c.incl) :
    AtomEmb j.anc (A.adjoin a.toDesk a.incl.anc) (C.adjoin c.toDesk c.incl.anc) where
  spr := j.pin
  ind := u
  cols := j.compat
  verts i := by
    have hf : a.incl.anc.trans j.anc = e.anc.trans c.incl.anc := congrArg PinEmb.anc w
    change (C.ind (u i)).map c.incl.anc = ((A.ind i).map a.incl.anc).map j.anc
    rw [h.ind, ← Ind.map_trans, ← Ind.map_trans, hf]
  edges := h.bg

private theorem separated (h : A.Covers B C e.anc t.anc u v)
    (j : Ctx.Sum e t a b c)
    (hz : ∀ i k, C.bg (u i) (v k) = 0) :
    (C.term s R).eval c = (box e t (A.term s P) (B.term s Q)).eval c := by
  have g : AtomSplit (move h.left j.left j.left_comm) (move h.right j.right j.right_comm) :=
    ⟨⟨j.pin,h.split⟩,j.anc,hz⟩
  have m := s.atom_split c.shade g
    ⟨fun k => congrArg (· k) j.left.trans_pinTint, h.left.ink⟩
    ⟨fun k => congrArg (· k) j.right.trans_pinTint, h.right.ink⟩
  rw [j.left.trans_shade, j.right.trans_shade] at m
  have ha : (A.tray s).Apart (b.board s) := by
    rw [tray, Desk.board_eq]
    kit_apart
  have he : interchange (a.board s) (A.tray s) (b.board s) (B.tray s) =
      (a.board s * A.tray s * (b.board s * B.tray s)).id := by
    rw [interchange, ha.swap, ← Ob.id_mul, ← Ob.id_mul]
    simp only [mul_assoc]
  have ua := (A.term s P).eval_le_full a
  have ub := (B.term s Q).eval_le_full b
  rw [eval_box _ _ j, he, Ob.map_id, inf_eq_left.mpr (by wt)]
  rw [eval_term, eval_term, eval_term]
  exact m

private def cutEdge (E : Edges N Packet) (i j : N) : Edges N Packet where
  toFun k l := if (k=i ∧ l=j) ∨ (l=i ∧ k=j) then 0 else E k l
  diag k := by simp
  flip k l := by
    simp only [or_comm]
    split
    · rw [star_zero]
    · exact E.flip k l

@[instance_reducible] private def cut (C : Individuals K N) (i j : N) :=
  { C with bg := cutEdge C.bg i j }

omit [Fintype N] [Fintype K] in
private theorem cut_bg (i j k l : N) :
    (cut C i j).bg k l = if (k=i ∧ l=j) ∨ (l=i ∧ k=j) then 0 else C.bg k l := rfl

omit [Fintype N] [Fintype K] in
private theorem cut_add {i j : N} (h : i ≠ j) :
    (cut C i j).bg + Edges.single i j (C.bg i j) = C.bg := by
  ext k l : 1
  rw [Edges.add_apply, cut_bg]
  split
  · rename_i he
    rw [zero_add]
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [Edges.single_self h]
    · rw [Edges.single_self_symm h, Edges.flip]
  · rw [Edges.single_apply]; split_ifs <;> grind

private theorem cut_step {i j : N} (h : i ≠ j)
    (hi : (C.ind i).Passive) (hj : (C.ind j).Passive) :
    (C.term s R).eval c = ((cut C i j).term s R).eval c ⊓
      (c.board s).full * C.shutter s i j (C.bg i j) := by
  let D := (cut C i j).adjoin c.toDesk c.incl.anc
  have ed : C.adjoin c.toDesk c.incl.anc = D.plusBg (.single i j (C.bg i j)) := by
    change _ = { D with bg := (cut C i j).bg + Edges.single i j (C.bg i j) }
    rw [cut_add h]; rfl
  have hp (k : N) (hk : (C.ind k).Passive) : (D.ind k).Passive := by
    refine ⟨?_,hk.length⟩
    change Function.extend _ (C.ind k).ask _ = _
    rw [hk.ask, Function.extend_zero]
  have hz : D.bg i j = 0 := by
    change (cut C i j).bg _ _ = _
    simp [cut_bg]
  rw [eval_term, eval_term, ed, s.atom_passive _ D h (hp _ hi) (hp _ hj) hz]
  have ht (l : Finset N) : s.trayOn D l = C.part s l :=
    ten_congr rfl (fun k _ => s.full_map _ _ _)
  rw [Desk.board_eq, full_mul, mul_assoc, Kit.passivePanel, ht]
  rfl

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N] in
private theorem cut_cover (h : A.Covers B C f g u v) (i : L) (j : M) :
    A.Covers B (cut C (u i) (v j)) f g u v := by
  refine ⟨⟨h.left.ind,h.left.ink,?_⟩,⟨h.right.ind,h.right.ink,?_⟩,h.split⟩
  · intro k l
    simp [cut_bg, h.split.disj, h.left.bg]
  · intro k l
    simp [cut_bg, h.split.symm.disj, h.right.bg]

private theorem iterative (l : Finset (L × M))
    (h : A.Covers B C e.anc t.anc u v)
    (hm : ∀ i j, C.bg (u i) (v j) ≠ 0 → (i,j) ∈ l)
    (hp : ∀ i j, (i,j) ∈ l → (C.ind (u i)).Passive ∧ (C.ind (v j)).Passive) :
    ∃ w, (A.tray s).Grille (B.tray s) w ∧
      ∀ {a b c}, Ctx.Sum e t a b c →
        (C.term s R).eval c =
          (box e t (A.term s P) (B.term s Q)).eval c ⊓ (c.board s).full * w := by
  induction l using Finset.induction_on generalizing C with
  | empty =>
    refine ⟨_,Grille.all .., ?_⟩
    have hz (i j) : C.bg (u i) (v j) = 0 := by simpa using hm i j
    intro a b c d
    rw [separated s h d hz, ← full_mul, inf_eq_left.mpr (Term.eval_le_full ..)]
  | @insert p l _ ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨hi,hj⟩ := hp i j (mem_insert_self ..)
    have hm' : ∀ x y, (cut C (u i) (v j)).bg (u x) (v y) ≠ 0 → (x,y) ∈ l := by
      intro x y he
      rw [cut_bg] at he
      split at he
      · exact (he rfl).elim
      · rename_i hxy
        apply (mem_insert.mp (hm x y he)).resolve_left
        rintro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact hxy (.inl ⟨rfl,rfl⟩)
    obtain ⟨w,g,hw⟩ := ih (cut_cover h i j) hm' (fun x y h => hp x y (mem_insert_of_mem h))
    have g' := grille_shutter s h hi hj (C.bg (u i) (v j))
    refine ⟨_,g.meet g',?_⟩
    intro a b c d
    rw [cut_step s (h.split.disj i j) hi hj, hw d, inf_assoc,
      Cut.mul_inf_cut le_rfl g.bound g'.bound]

public theorem Covers.louver (p : PinSum e t)
    (h : A.Covers B C e.anc t.anc u v)
    (hp : ∀ i j, C.bg (u i) (v j) ≠ 0 → (C.ind (u i)).Passive ∧ (C.ind (v j)).Passive) :
    ∃ w, (A.tray s).Grille (B.tray s) w ∧
      ∀ {X Y}, P.Legal X → Q.Legal Y →
        rdist (p.anc.block X Y) ((C.term s R).cast (h.mul s).symm)
          (box e t (A.term s P) (B.term s Q) ⊓ extCut s _ _ w) = 0 := by
  let l := univ.filter fun q : L × M => C.bg (u q.1) (v q.2) ≠ 0
  obtain ⟨w,g,hw⟩ := iterative (e := e) (t := t) s l h
    (fun _ _ a => mem_filter.mpr ⟨mem_univ _,a⟩)
    (fun i j a => hp i j (mem_filter.mp a).2)
  refine ⟨w,g,?_⟩
  intro X Y hx hy
  obtain ⟨a,b,c,wa,wb,⟨d⟩⟩ := p.exists_sum (hx.exists_ctx s) (hy.exists_ctx s)
  rw [← (d.weighs p wa wb).eval_eq (p.legal hx hy), eval_cast, eval_inf, hw d, eval_extCut,
    inf_eq_left.mpr g.bound, ← PureRects.exchange (c.core_le s) g.bound, ← inf_assoc,
    inf_eq_left.mpr (Term.eval_le ..)]

end Individuals
end
end C10
end OAI.NumberTheory.BSD.RADCOM
