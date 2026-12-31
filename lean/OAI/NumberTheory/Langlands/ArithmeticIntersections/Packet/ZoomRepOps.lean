module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomRepRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMap

/-!
# Cut operations in magnification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter

variable [Zoom] {S : Space} {k : ℕ}
variable {x y : Cut (zoom S k)} {i j : Ivl (zoom S k)}
variable {X Y : ZIdx → Cut S} {I J : ZIdx → Ivl S}

namespace Cut.ZRep

lemma bot : (⊥ : Cut (zoom S k)).ZRep (fun _ => ⊥) := by
  simpa only [Cut.map_bot] using std k (⊥ : Cut S)

lemma diag (hx : x.ZRep X) : x.diag.ZRep (fun n => (X n).diag) :=
  op₁ Cut.diag Cut.map_diag hx

lemma dom (hx : x.ZRep X) : x.dom.ZRep (fun n => (X n).dom) :=
  op₁ Cut.dom Cut.map_dom hx

lemma ker (hx : x.ZRep X) : x.ker.ZRep (fun n => (X n).ker) :=
  op₁ Cut.ker Cut.map_ker hx

lemma ran (hx : x.ZRep X) : x.ran.ZRep (fun n => (X n).ran) :=
  op₁ Cut.ran Cut.map_ran hx

lemma mulVal (hx : x.ZRep X) : x.mulVal.ZRep (fun n => (X n).mulVal) :=
  op₁ Cut.mulVal Cut.map_mulVal hx

lemma rev (hx : x.ZRep X) : x.rev.ZRep (fun n => (X n).rev) :=
  op₁ Cut.rev Cut.map_rev hx

lemma neg (hx : x.ZRep X) : (-x).ZRep (fun n => -(X n)) :=
  op₁ (- ·) Cut.map_neg hx

lemma sup (hx : x.ZRep X) (hy : y.ZRep Y) :
    (x ⊔ y).ZRep (fun n => X n ⊔ Y n) :=
  op₂ (· ⊔ ·) Cut.map_sup hx hy

lemma prod (hx : x.ZRep X) (hy : y.ZRep Y) :
    (x.prod y).ZRep (fun n => (X n).prod (Y n)) :=
  op₂ Cut.prod Cut.map_prod hx hy

lemma seq (hx : x.ZRep X) (hy : y.ZRep Y) :
    (x.seq y).ZRep (fun n => (X n).seq (Y n)) :=
  op₂ Cut.seq Cut.map_seq hx hy

lemma image (hx : x.ZRep X) (hy : y.ZRep Y) :
    (x.image y).ZRep (fun n => (X n).image (Y n)) :=
  op₂ Cut.image Cut.map_image hx hy

lemma tensor (hx : x.ZRep X) (hy : y.ZRep Y) :
    (x.tensor y).ZRep (fun n => (X n).tensor (Y n)) :=
  op₂ Cut.tensor Cut.map_tensor hx hy

lemma add (hx : x.ZRep X) (hy : y.ZRep Y) :
    (x + y).ZRep (fun n => X n + Y n) :=
  op₂ (· + ·) Cut.map_add hx hy

lemma sub (hx : x.ZRep X) (hy : y.ZRep Y) :
    (x - y).ZRep (fun n => X n - Y n) :=
  op₂ (· - ·) Cut.map_sub hx hy

lemma ivl (hx : x.ZRep X) : x.ivl.ZRep (fun n => (X n).ivl) :=
  ⟨bot,hx⟩

end Cut.ZRep

namespace Ivl.ZRep

variable {v : Ivl (zoom S k)} {V : ZIdx → Ivl S}

lemma clamp (hi : i.ZRep I) (hx : x.ZRep X) :
    (Ivl.clamp i x).ZRep (fun n => Ivl.clamp (I n) (X n)) :=
  (hx.inf hi.hi).sup hi.lo

lemma sub (hi : i.ZRep I) (hx : x.ZRep X) :
    (Ivl.sub i x).ZRep (fun n => Ivl.sub (I n) (X n)) :=
  ⟨hi.lo,hi.clamp hx⟩

lemma quot (hi : i.ZRep I) (hx : x.ZRep X) :
    (Ivl.quot i x).ZRep (fun n => Ivl.quot (I n) (X n)) :=
  ⟨hi.clamp hx, hi.hi⟩

lemma prod (hi : i.ZRep I) (hj : j.ZRep J) :
    (Ivl.prod i j).ZRep (fun n => Ivl.prod (I n) (J n)) :=
  ⟨hi.lo.prod hj.lo,hi.hi.prod hj.hi⟩

lemma tensor (hi : i.ZRep I) (hj : j.ZRep J) :
    (Ivl.tensor i j).ZRep (fun n => Ivl.tensor (I n) (J n)) :=
  ⟨(hi.lo.tensor hj.hi).sup (hi.hi.tensor hj.lo),hi.hi.tensor hj.hi⟩

lemma ident (hi : i.ZRep I) :
    (Ivl.ident i).ZRep (fun n => Ivl.ident (I n)) := by
  simp only [Ivl.ident_eq]
  exact hi.hi.diag.sup (hi.lo.prod hi.lo)

lemma zero (hi : i.ZRep I) (hj : j.ZRep J) :
    (Ivl.zero i j).ZRep (fun n => Ivl.zero (I n) (J n)) :=
  hi.hi.prod hj.lo

lemma rect (hi : i.ZRep I) (hj : j.ZRep J) (hx : x.ZRep X) (hy : y.ZRep Y) :
    (Ivl.rect i j x y).ZRep (fun n => Ivl.rect (I n) (J n) (X n) (Y n)) :=
  (hx.tensor hy).sup (hi.tensor hj).lo

lemma corect (hi : i.ZRep I) (hj : j.ZRep J) (hx : x.ZRep X) (hy : y.ZRep Y) :
    (Ivl.corect i j x y).ZRep (fun n => Ivl.corect (I n) (J n) (X n) (Y n)) :=
  (hx.tensor hj.hi).sup (hi.hi.tensor hy)

lemma wk (hi : i.ZRep I) (hj : j.ZRep J) (hx : x.ZRep X) (hv : v.ZRep V) :
    (Ivl.wk i j x v).ZRep (fun n => Ivl.wk (I n) (J n) (X n) (V n)) :=
  (hx.tensor hv.hi).sup ((hi.tensor hv).lo.prod (hj.tensor hv).lo)

end Ivl.ZRep

namespace Cut.ZRep

lemma rel (hx : x.ZRep X) (hi : i.ZRep I) (hj : j.ZRep J)
    (h : ∀ᶠ n in thinU.f, (X n).Rel (I n) (J n)) :
    x.Rel i j :=
  (hi.prod hj).has hx h

lemma hom (hx : x.ZRep X) (hi : i.ZRep I) (hj : j.ZRep J)
    (h : ∀ᶠ n in thinU.f, (X n).Hom (I n) (J n)) :
    x.Hom i j where
  rel := hx.rel hi hj (h.mono fun _ => Hom.rel)
  dom := hx.dom.eq hi.hi (h.mono fun _ => Hom.dom)
  mulVal := hx.mulVal.eq hj.lo (h.mono fun _ => Hom.mulVal)

lemma iso (hx : x.ZRep X) (hi : i.ZRep I) (hj : j.ZRep J)
    (h : ∀ᶠ n in thinU.f, (X n).Iso (I n) (J n)) :
    x.Iso i j where
  hom := hx.hom hi hj (h.mono fun _ => Iso.hom)
  rev_hom := hx.rev.hom hj hi (h.mono fun _ => Iso.rev_hom)

lemma axis (t : Finset Key) :
    (Cut.axis t : Cut (zoom S k)).ZRep (fun _ => Cut.axis t) := by
  rw [← Cut.map_axis (zStd k)]
  exact std ..

lemma inside (hx : x.ZRep X) {s : Set Key}
    (h : ∀ᶠ n in thinU.f, (X n).In s) :
    x.In s := by
  classical
  obtain ⟨c,hc⟩ := hx.bdd
  let t := c.keys.filter (· ∈ s)
  suffices hx : x.In t by exact hx.mono (fun _ ha => (Finset.mem_filter.mp ha).2)
  refine le_axis.mp (hx.le (axis t) ?_)
  filter_upwards [hc,h] with n hn hs
  refine le_axis.mpr (in_iff.mpr fun _ ha => Finset.mem_filter.mpr ⟨?_,in_iff.mp hs ha⟩)
  exact in_iff.mp (c.in_keys.of_le hn) ha

lemma bare (hx : x.ZRep X) (h : ∀ᶠ n in thinU.f, (X n).Bare) :
    x.Bare := hx.inside h

end Cut.ZRep

lemma Ivl.ZRep.bare (hi : i.ZRep I) (h : ∀ᶠ n in thinU.f, (I n).Bare) :
    i.Bare := hi.hi.bare h

lemma Ivl.Has.exists_zRep (h : i.Has x) (hi : i.ZRep I) :
    ∃ X, x.ZRep X ∧ ∀ n, (I n).Has (X n) := by
  obtain ⟨_,hx⟩ := x.exists_zRep
  exact ⟨_,h.clamp_eq ▸ hi.clamp hx,fun _ => has_clamp ..⟩

lemma Cut.Rel.exists_zRep (h : x.Rel i j) (hi : i.ZRep I) (hj : j.ZRep J) :
    ∃ X, x.ZRep X ∧ ∀ n, (X n).Rel (I n) (J n) :=
  Ivl.Has.exists_zRep h (hi.prod hj)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
