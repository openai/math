module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.WindInterval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Direction

/-!
# Varying one window in a shrinking cube
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

variable [LinearOrder ι] {J K : Finset ι} {i : ι}

omit [Group G] in
section

lemma Aster.insert_shrink (A : Aster ι G) (w) (s : Finset ι) (i : ι) :
    A.shrink w (insert i s) = (A.shrink w s).setWind i (w i) := by
  refine Aster.ext rfl rfl ?_
  funext j
  obtain rfl|n := eq_or_ne j i
  · simp [shrink_wind]
  · rw [setWind_wind_of_ne _ n]
    simp [shrink_wind,n]

lemma Aster.trim_shrink (A : Aster ι G) {w} (h : w ≤ A.wind) (s) :
    Trim A (A.shrink w s) := by
  refine ⟨rfl,rfl,?_⟩
  intro j _
  rw [A.shrink_wind]
  split
  · exact h j
  · exact le_rfl

lemma Aster.shrink_at (A : Aster ι G) (w) (i u v) (s) (n : i ∉ s) :
    (A.setWind i u).shrink (Function.update w i v) s =
      (A.shrink w s).setWind i u := by
  refine Aster.ext rfl rfl ?_
  funext j
  obtain rfl|k := eq_or_ne j i
  · simp [shrink_wind,n]
  · rw [setWind_wind_of_ne _ k,shrink_wind,shrink_wind,setWind_wind_of_ne _ k]
    simp [k]


lemma Aster.shrink_insert_at (A : Aster ι G) (w) (i u v) (s) (n : i ∉ s) :
    (A.setWind i u).shrink (Function.update w i v) (insert i s) =
      (A.shrink w s).setWind i v := by
  rw [insert_shrink,shrink_at ..,Function.update_self,setWind_setWind]
  exact n

/-- A shrinking cube orthogonal to a fresh shrinking direction. -/
structure Cuff (b : Base ι G) (p : Aster ι G → Prop) (i : ι) (J : Finset ι) where
  e : Shrinking p J
  hp : Habitat b p
  n : i ∉ J
  leaf : e.base.Leaf i

end

namespace Cuff

variable (d : Cuff b p i J)

abbrev Knob := Shade b.palette (d.e.base.wind i)

omit [Group G] in
section

def high : d.Knob :=
  ⟨_,(d.hp.valid _ d.e.good_base).2 i,le_rfl⟩

def low : d.Knob :=
  ⟨_,b.palette.const 0, fun _ => Window.zero_le _⟩

omit [LinearOrder ι] in
include d in
lemma absent (s : Subsets J) : i ∉ s.val :=
  mt (@s.property i) d.n

lemma wind (s : Subsets J) : (d.e.base.shrink d.e.w s.val).wind i = d.e.base.wind i := by
  rw [Aster.shrink_wind, _root_.ite_eq_right (d.absent s)]

def star (u : d.Knob) (s : Subsets J) : Subtype p :=
  ⟨_,d.hp.down (d.e.good _ s.property) d.leaf u.2.1
    (u.2.2.trans (d.wind s).ge)⟩

lemma single {u v : d.Knob} (h : v ≤ u) (s : Subsets J) :
    Single (d.star u s).val (d.star v s).val i := by
  let A := d.e.base.shrink d.e.w s.val
  change Single (A.setWind _ _) (A.setWind _ _) _
  rw [← A.setWind_setWind i u.val v.val]
  exact Single.setWind (A:=A.setWind i u.val) d.leaf (by rw [Aster.setWind_wind_self]; exact h)

lemma star_high (s : Subsets J) :
    (d.star d.high s).val = d.e.base.shrink d.e.w s.val := by
  change ((d.e.base.shrink d.e.w s.val).setWind i (d.e.base.wind i) : Aster ι G) = _
  rw [← d.wind s,Aster.setWind_self]

def bracket {u v : d.Knob} (h : v ≤ u) : Shrinking p (insert i J) where
  base := d.e.base.setWind i u.val
  w := Function.update d.e.w i v.val
  leaf j hj := (Finset.mem_insert.mp hj).elim (fun e => e.symm ▸ d.leaf) (d.e.leaf j)
  le j := by
    obtain rfl|n := eq_or_ne j i
    · simpa using h
    · rw [Function.update_of_ne n,Aster.setWind_wind_of_ne _ n]
      exact d.e.le j
  good s k := by
    have l : s.erase i ⊆ J := by
      intro j hj
      obtain ⟨n,a⟩ := Finset.mem_erase.mp hj
      exact (Finset.mem_insert.mp (k a)).resolve_left n
    by_cases hi : i ∈ s
    · rw [← Finset.insert_erase hi,Aster.shrink_insert_at _ _ _ _ _ _ (Finset.notMem_erase _ _)]
      exact (d.star v ⟨_,l⟩).property
    · rw [Finset.erase_eq_of_notMem hi] at l
      rw [Aster.shrink_at _ _ _ _ _ _ hi]
      exact (d.star u ⟨_,l⟩).property

abbrev slice : CubeFr.Slice (insert i J) J i := .of_insert d.n

end

lemma bracket_bottom {u v : d.Knob} (h : v ≤ u) (s) :
    (d.bracket h).stars.obj (d.slice.bottom s) = d.star u s :=
  Subtype.ext (d.e.base.shrink_at _ _ _ _ _ (d.absent s))

lemma bracket_top {u v : d.Knob} (h : v ≤ u) (s) :
    (d.bracket h).stars.obj (d.slice.top s) = d.star v s :=
  Subtype.ext (d.e.base.shrink_insert_at _ _ _ _ _ (d.absent s))

def row (u : d.Knob) : Subsets J ⥤ Subtype p where
  obj := d.star u
  map f := homOfLE (by
    rw [← d.bracket_bottom le_rfl, ← d.bracket_bottom le_rfl]
    exact leOfHom ((d.bracket (le_refl u)).stars.map
      (homOfLE (d.slice.bottom.monotone f.le))))

def turn {u v : d.Knob} (h : v ≤ u) : d.row u ⟶ d.row v where
  app s := homOfLE (d.single h s).restrict

lemma row_high : d.row d.high = d.e.stars :=
  CategoryTheory.Functor.ext (fun s => Subtype.ext (d.star_high s)) (fun _ _ _ => rfl)

lemma empty_low (s) : ((d.row d.low).obj s).val.mask = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  change x ∈ (Aster.setWind _ i (fun _ => 0)).mask at hx
  have e := Aster.wind_pos_of_mem hx (i:=i) d.leaf
  simp at e

omit [Group G] in
section

omit [LinearOrder ι] in
private lemma shrink_ext {e f : Shrinking p J} (h : e.base = f.base) (k : e.w = f.w) : e = f := by
  cases e; cases f; congr

lemma active (hp : Habitat b p) (n : i ∉ J) (e : Shrinking p (insert i J)) :
    ∃ (d : Cuff b p i J) (v : d.Knob) (h : v ≤ d.high),
      d.e.base = e.base ∧ e = d.bracket h := by
  have j := Finset.subset_insert i J
  have k := Finset.mem_insert_self i J
  let d : Cuff b p i J :=
    ⟨⟨e.base,e.w,fun _ t => e.leaf _ (j t),e.le,fun _ t => e.good _ (t.trans j)⟩,
      hp,n,e.leaf _ k⟩
  have g : b.palette.good (e.w i) := by
    simpa [Aster.shrink_wind] using (hp.valid _ (e.good _ le_rfl)).2 i
  refine ⟨d,⟨_,g,e.le i⟩,e.le i,rfl,shrink_ext (e.base.setWind_self i).symm ?_⟩
  change _ = Function.update e.w i (e.w i)
  simp

end

omit [Group G] in
lemma slack {s : Finset ι} {ℓ : ℝ} (k : Slack ℓ (insert i s) d.e.base)
    {u v : d.Knob} (h : v ≤ u) (j : ShortWind ℓ u.val) :
    Slack ℓ s (d.bracket h).base :=
  (k.trim (show Trim _ (d.bracket h).base from .setWind u.property.2)).reduce
    (fun _ => by change ShortWind _ ((d.e.base.setWind i _).wind i); simpa)

lemma bracket_lo {u v : d.Knob} (h : v ≤ u) :
    d.slice.direction.lo (d.bracket h).stars = d.row u :=
  CategoryTheory.Functor.ext (d.bracket_bottom h) (fun _ _ _ => rfl)

lemma bracket_hi {u v : d.Knob} (h : v ≤ u) :
    d.slice.direction.hi (d.bracket h).stars = d.row v :=
  CategoryTheory.Functor.ext (d.bracket_top h) (fun _ _ _ => rfl)

lemma like {u v a b : d.Knob} (c : WindCut u.val v.val a.val b.val) (s) :
    CutLike ((d.row u).obj s).val ((d.row v).obj s).val
      ((d.row a).obj s).val ((d.row b).obj s).val :=
  c.cutLike (A:=d.e.base.shrink d.e.w s.val) d.leaf

end Cuff

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
