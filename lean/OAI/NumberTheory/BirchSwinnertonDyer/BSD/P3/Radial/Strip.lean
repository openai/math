module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Theory
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Interpolation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Raw

/-!
# Isomorphisms of blocks descend from a grading

-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal
open scoped Classical

variable {V : Type*} [AddCommGroup V]

/-- In the case of additive maps with p and q projections:
m from the p-piece to the q-piece with output projected there
is an isomorphism. -/
structure Rect (p : V → V) (m : V → V) (q : V → V) : Prop where
  inj (x) : p x = x → q (m x) = 0 → x = 0
  onto (y) : q y = y → ∃ x, p x = x ∧ q (m x) = y

variable {C : Type u} [Category.{v} C] [Abelian C] {L X : C}
variable {ι : Type}

namespace Cuts

variable (S : Cuts ι L)

/-- The block from s to t is an isomorphism (as tested on FM elements). -/
abbrev FullBlock (s : Zone ι) (m) (t : Zone ι) :=
  Rect (ap (S.P s)) (ap m) (ap (S.P t))

variable [LengthInf C] {s t : Zone ι} {m : L ⟶ L}

lemma fullBlock_iff (hr : S.Regular) (hs : s.Bdd) (ht : t.Bdd) :
    S.FullBlock s m t ↔
      erk (S.P s) ≤ erk (S.P s ≫ m ≫ S.P t) ∧
      erk (S.P t) ≤ erk (S.P s ≫ m ≫ S.P t) := by
  let f := S.P s ≫ m ≫ S.P t
  have val u : ap f u = ap (S.P t) (ap m (ap (S.P s) u)) := by simp [f]
  have mem s u : u ∈ S.piece s ↔ ap (S.P s) u = u := S.mem_piece.trans S.zone

  have incl : imageSubobject f ≤ S.piece t := by
    rw [FM.le_iff]; intro u h
    obtain ⟨v, rfl⟩ := (FM.mem_imageSubobject ..).mp h
    rw [mem, val, S.ap_proj]
  let N := S.piece s ⊓ kernelSubobject (m ≫ S.P t)
  have rank : esize N + erk f = erk (S.P s) := esize_inf_add_erk_comp ..
  have left : erk (S.P s) ≤ erk f ↔ N = ⊥ := by
    rw [← esize_eq_zero, ← ENNReal.add_left_inj
      ((erk_comp_le_left ..).trans_lt (hr.lt_top _ hs)).ne (b := esize N), rank, zero_add]
    exact ⟨fun h => h.antisymm (erk_comp_le_left ..), fun h => h.le⟩
  have right : erk (S.P t) ≤ erk f ↔ S.piece t ≤ imageSubobject f := by
    have fin := (hr.lt_top _ ht).ne
    rw [← S.esize_piece] at fin ⊢
    rw [← esize_imageSubobject]
    exact ⟨fun h => (eq_of_le_of_esize_le incl h
      (ne_top_of_le_ne_top fin (esize_mono incl))).ge, fun h => esize_mono h⟩
  rw [left, right, ← le_bot_iff, FM.le_iff, FM.le_iff]
  simp only [N, FM.mem_inf, mem, FM.mem_kernelSubobject, ap_comp, FM.mem_bot,
    FM.mem_imageSubobject, val]
  refine ⟨fun h => ⟨fun {_} k => h.inj _ k.1 k.2, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨x, a, b⟩ := h.onto u hu
    exact ⟨x, by rwa [a]⟩
  · rintro ⟨h, k⟩
    refine ⟨fun x a b => h ⟨a, b⟩, fun y a => ?_⟩
    obtain ⟨_, b⟩ := k a
    exact ⟨_, S.ap_proj .., b⟩

universe v' u'
variable {D : Type u'} [Category.{v'} D] [Abelian D] [LengthInf D]
variable [Fintype ι]

lemma fullBlock_descend (hr : S.Regular) (hs : s.Bdd) (ht : t.Bdd) (hm : S.Raises m total)
    {A : Lens C D} (h : (S.grade A).FullBlock s (S.diag A m) t) :
    S.FullBlock s m t := by
  rw [(S.grade A).fullBlock_iff (S.regular_grade A hr) hs ht, erk_grade, erk_grade,
    ← S.diag_P, ← S.diag_P,
    ← S.diag_comp A hm (S.raises_cut t),
    ← S.diag_comp A (S.raises_cut s) (hm.crop t)] at h
  have le := S.erk_diag A ((S.raises_cut s).comp_pin (hm.crop t))
  exact (S.fullBlock_iff hr hs ht).mpr ⟨h.1.trans le, h.2.trans le⟩

end Cuts

namespace Bed.Display

variable [LengthInf C] {R : Bed ι V} {S : Cuts ι L} {D : R.Display S}
  {s t : Zone ι} {m : L ⟶ L} {g : Op V}

lemma fullBlock (hg : D.Draws m g) (hs : s.Bdd) (ht : t.Bdd)
    (h : Rect (R.P s) g (R.P t)) : S.FullBlock s m t where
  inj u a b := by
    obtain ⟨x, k, e⟩ := D.preimage hs u
    rw [a] at e
    subst u
    rw [hg, D.cut] at b
    rw [h.inj x k (D.inj (by rw [b, map_zero])), map_zero]
  onto u a := by
    obtain ⟨x, k, e⟩ := D.preimage ht u
    rw [a] at e
    obtain ⟨y, b, w⟩ := h.onto _ k
    exact ⟨_, D.fix b, by rw [hg, D.cut, w, e]⟩

end Bed.Display
end BSD.P3.Radial


namespace BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal
open scoped Classical

variable {ι : Type} {e : Edge ι} {s : Zone ι} {I J K : Band}

/-- Restrict leaf of e to I. -/
def Edge.lane (e : Edge ι) (s : Zone ι) (I : Band) := s ⊓ I.cut (ax e.i)

/-- Restrict leaf to I ∪ J. -/
def Edge.two (e : Edge ι) (s : Zone ι) (I J : Band) :=
  s ⊓ (I.cut (ax e.i) ⊔ J.cut (ax e.i))

lemma Edge.mem_two {x} : x ∈ e.two s I J ↔ x ∈ s ∧ (x e.i ∈ I ∨ x e.i ∈ J) := by simp [two]

lemma Edge.Side.both (h : e.Side s) (I J) : (e.two s I J).Bdd := by
  rw [Edge.two, inf_sup_left]
  exact (h.bdd _).sup (h.bdd _)

namespace Bed
variable {V : Type*} [AddCommGroup V] {R : Bed ι V}

lemma Two.rect (h : R.Two e K I J) (a : e.Flat s) :
    Rect (R.P (e.two s I J)) (R.W e K) (R.P (e.lane s K)) where
  inj x i k := by
    obtain ⟨xi, bands⟩ := on_inf.mp i
    have eq : R.On (e.lane s K) (R.W e K x) := (xi.wr a K).inf (R.out ..)
    rw [eq.eq] at k
    have same : R.Same e K.width x 0 := same_one.mpr (by rw [k, map_zero])
    exact (h 0).unique ⟨bands, same⟩ ⟨.zero, .refl _⟩
  onto y i := by
    obtain ⟨ys, band⟩ := on_inf.mp i
    obtain ⟨x, ⟨bands, same⟩, _⟩ := h y
    refine ⟨_, (R.cut s x).inf (bands.cut _), ?_⟩
    rw [R.level_flat a, same.rewrite le_rfl band, ys.eq, i]

end Bed

namespace Steps

variable {C : Type u} [Category.{v} C] [Abelian C] {L X : C}
variable [Fintype ι]

/-- The block from two leaf intervals to one is an isomorphism on any strip. -/
def Strips (R : Steps ι L) :=
  ∀ (e : Edge ι) (s : Zone ι), e.Side s →
    ∀ (K I J : Band), I.hi ≤ J.lo → I.width + J.width = K.width →
    R.FullBlock (e.two s I J) (R.W e K) (e.lane s K)

variable [LengthInf C] (R : Steps ι L)
universe v' u'
variable {D : Type u'} [Category.{v'} D] [Abelian D] [LengthInf D]

/-- Strip isomorphisms from graded interpolation. -/
lemma strips_of_grade (A : Lens C D) (hr : R.Regular)
    (h : (R.bed A hr).Interpolates) : R.Strips := by
  intro e s a K I J dis w
  apply R.fullBlock_descend (A := A) hr (a.both I J) (a.bdd _) (R.raises_total e K)
  exact Bed.Display.fullBlock (R.screen_wr hr A e K) (a.both I J) (a.bdd _)
    ((h e K I J dis w).rect a.flat)

/-- Two-interval isomorphisms on strips. -/
theorem strips (h : 7 ≤ Fintype.card ι) (hr : R.Regular) (hs : R.CanScale) :
    R.Strips := by
  let U := Ultra.stdInf (fun _ : Finset ℝ => C) (Ultrafilter.of atTop)
  let G (X : C) : U.Raw := ⟨fun _ => X⟩
  let A : Lens C U.Raw :=
    { obj := G
      glass {X Y} := U.rawArrowAdd (G X) (G Y)
      id {X} := U.rawArrow_id (G X)
      comp {X Y Z} m n := (U.rawArrow_comp_rawArrow (G X) (G Y) (G Z) m n).symm
      filter := U.u
      finer := Ultrafilter.of_le atTop
      tends {X Y} := U.tendsto_erk (G X) (G Y) }
  exact R.strips_of_grade A hr
    (Bed.interpolates h (R.screen A hr).priced (canAmplify A hr hs))

end Steps

end BSD.P3.Radial

end OAI.NumberTheory.BirchSwinnertonDyer
