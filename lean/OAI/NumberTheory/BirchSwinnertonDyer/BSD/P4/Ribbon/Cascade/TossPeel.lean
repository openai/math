module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade.TossCosts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.SpectatorRemoval

/-!
# Return and spectators

The return operator acts by identity on spectators.
Consequently, to obtain cheap cokernel splittings, it suffices to
work with just three axes. Thus all of that geometric calculation
can be made directly in a single window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade
open _root_.CategoryTheory CategoryTheory Studio Log

variable {C : Context}

section
variable {X Y Z X' Y' Z' : Ribbon} {D : C.R.Rect}
variable {i j : ℝ} {a b : Height}

namespace Drop
variable (d : Drop C X Y j)
include d

lemma lower_more (x : More C X D X') : More C (lower X j) D (lower X' j) where
  src := d.valid
  plain := x.plain
  disjoint := d.axes.symm ▸ x.disjoint
  star := x.star
  coeff := x.coeff
  scale := x.scale
  base k := by
    by_cases e : k = j
    · subst k
      simp only [lower,base_reset,dip,↓reduceIte,x.base,x.scale]
      rw [sub_right_comm,sub_self,sub_right_comm (X.width _),sub_self]
      abel
    · rw [lower_away _ _ e,lower_away _ _ e,x.base]

lemma moves (x : More C X D X') (y : More C Y D Y') :
    x.Moves y (𝟙 _) (toss C X Y j) (toss C X' Y' j) := by
  have e : bill X' j = bill X j := by simp [bill,Branch.direct,x.star]
  unfold toss
  rw [e]
  let l := d.lower_more x
  exact (d.reset.moves x l).comp_same (d.fits.moves l y)
    (d.reset.over x.src l.src)


lemma round_moves (x : More C X D X') (y : More C Y D Y') :
    y.Moves y (𝟙 _) (roundTrip C X Y j) (roundTrip C X' Y' j) :=
  (d.add.restrict.moves_same y x).comp_same (d.moves x y)
    (d.add.restrict.over y.src x.src)

lemma crop {s : Set ℝ} (hs : (X.star.face : Set ℝ) ⊆ s) :
    Drop C (X.crop C s) (Y.crop C s) j where
  leaf := d.leaf
  gem := ⟨d.gem.valid.crop _,fun k hk =>
    ((d.gem.valid.more hs).width_leaf hk).symm.trans (d.gem.crit k hk)⟩
  eq := by rw [d.eq]; rfl

end Drop

namespace PairShot
variable (r : PairShot C X Y Z i j a b)
variable {s : Set ℝ} (hs : (X.star.face : Set ℝ) ⊆ s)

include r hs in
lemma crop :
    PairShot C (X.crop C s) (Y.crop C s) (Z.crop C s) i j a b where
  toDrop := r.toDrop.crop hs
  high := (r.gem.valid.more hs).high_iff.mp r.high
  pay := r.pay
  first := r.first.crop (fun _ h => hs (r.add.restrict.star.1 h))
  only := r.only

variable (x : More C X D X') (y : More C Y D Y') (z : More C Z D Z')
variable (r' : PairShot C X' Y' Z' i j a b)
variable {v : E C Y b ⟶ E C Y a}

local notation "m" => Y.peelE C D Y'
local notation "n" => Z.peelE C D Z'

include x y z


lemma promote (h : r.Reclaim v) (o : v.over (C.inBlock (X.axes C))) :
    r'.Reclaim ((m b).map (m a) v (𝟙 _)) := by
  obtain ⟨kill,w,hw⟩ := h
  have eu : (m a).map (m b) r.run (𝟙 _) = r'.run :=
    (r.round_moves x y).onE r.start r.stop r.roundAllows
  have t := r.first.add
  have f := t.restrict.moves_same z y
  have ha := t.high r.start
  have ea : (n a).map (m a) r.entry (𝟙 _) = r'.entry :=
    f.onE ha r.start (t.fits.refl _)
  have eb : (n b).map (m b) r.exit (𝟙 _) = r'.exit :=
    f.onE (t.high r.stop) r.stop (t.fits.refl _)
  have oa : r.entry.over (C.inBlock (Y.axes C)) :=
    ((t.restrict.over z.src y.src).mono
      (C.inBlock_mono (Set.union_subset t.axes .rfl))).onE ha r.start (t.fits.refl _)
  have ob : (E C Y b).over (C.inBlock (X.axes C)) :=
    fun _ _ => C.inBlock_mono r.add.axes (y.src.over_E r.stop _ _)
  have oz : (E C Z a).over (C.inBlock (Y.axes C)) :=
    fun _ _ => C.inBlock_mono t.axes (z.src.over_E ha _ _)
  refine ⟨?_,(m a).map (n a) w (𝟙 _),?_⟩
  · rw [← eb,(y.tightE r.stop).map_right (y.tightE r.start) x.cross ob y.over_specs _ _ o,
      kill,Knot.map_zero₁]
  rw [← ea,← eu,(z.tightE ha).map_right (y.tightE r.start) y.cross oz y.over_specs _ _ oa,
    (y.tightE r.stop).map_right (y.tightE r.start) x.cross ob y.over_specs _ _ o]
  rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add.mp hw,Knot.map_add₁,(y.tightE r.start).map_id]


end PairShot

namespace AddOn
variable (p : AddOn C X Y)
include p

lemma crop_more {s : Set ℝ} (h : More C (Y.crop C s) D Y) :
    More C (X.crop C s) D X where
  src := p.src.valid.crop s
  plain := h.plain
  star := rfl
  coeff := rfl
  scale := rfl
  disjoint := by
    obtain ⟨_,rfl⟩ := p.shape
    exact h.disjoint.mono_left ((Y.crop C s).live_keep ..)
  base := by
    obtain ⟨_,rfl⟩ := p.shape
    exact h.base

end AddOn
end

variable {I : Type} {u : I → ℝ}
variable {X Y Z : I → Ribbon} {i j : I → ℝ} {a b : I → Height}

/-- Cheap cokernel splittings with exact support at these endpoints. -/
def Recovered (u : I → ℝ)
    (r : ∀ k, PairShot C (X k) (Y k) (Z k) (i k) (j k) (a k) (b k)) : Prop :=
  ∃ v, Cheap C u (Stage C X) v ∧ ∀ k, (r k).Reclaim (v k)

/-- The core theorem, with no spectators. -/
def Lite (C : Context) : Prop :=
  ∀ ⦃I : Type⦄ ⦃u : I → ℝ⦄ ⦃X Y Z : I → Ribbon⦄ ⦃i j : I → ℝ⦄ ⦃a b⦄,
    Ctrl C u X → (∀ k, (X k).axes C ⊆ (X k).star.face) →
    Thin u a → Thin u b →
    ∀ r : ∀ k, PairShot C (X k) (Y k) (Z k) (i k) (j k) (a k) (b k),
    Recovered u r


variable (r : ∀ k, PairShot C (X k) (Y k) (Z k) (i k) (j k) (a k) (b k))

include r in
lemma pair_sparse : Sparse X := by
  refine ⟨2,fun k => ?_⟩
  rw [Set.encard_coe_eq_coe_finsetCard,(r k).leaves]; simp [(r k).diff]

lemma recover (lite : Lite C) (x : Ctrl C u X) (ma : Thin u a) (mb : Thin u b) :
    Recovered u r := by
  let s k := ((X k).star.face : Set ℝ)
  let r' k := (r k).crop (s := s k) .rfl
  obtain ⟨v,hv,e⟩ := lite (x.crop s)
    (fun k => ((X k).axes_crop C .rfl).subset.trans Set.inter_subset_right)
    ma mb r'
  have ky := addon_sparse (pair_sparse r) (fun k => (r k).add)
  let y := (Kit.ofCtrl x).smaller (fun k => (r k).add)
  let p k := (x.valid k).more (s := s k) .rfl
  let q k := (r k).add.crop_more (p k)
  have t {c} := tieE (a := c) (s := Stage C (fun k => (Y k).crop C (s k))) q
    (Sparse.ready (show Sparse Y from ky) (y.toCtrl.crop s))
    (y.ready ky)
  let ta := (t ma.smallPole (fun k => (r' k).start)).widen y.axes
  let tb := (t mb.smallPole (fun k => (r' k).stop)).widen y.axes
  exact ⟨_,tb.map ta (hv.widen (fun k => (p k).left)),
    fun k => (r' k).promote (p k) (q k) ((r k).first.add.crop_more (q k))
      (r k) (e k) (hv.over k)⟩


namespace PairShot
variable {X Y Z : Ribbon} {i j : ℝ} {a b : Height}
variable (t : PairShot C X Y Z i j a b)

/-- Pointwise choice, so that the recovery arrows can be used even in
variable-length procedures. -/
def reverse :=
  select C X (Wide.height Place.sizeR a) t.Reclaim

lemma reclaim (lite : Lite C) : t.Reclaim t.reverse := by
  obtain ⟨v,hv,e⟩ := recover (fun _ : Unit => t) lite
    (.const (fun _ => 0) t.gem.valid) (show Bound.ExpLin .. from .const ..)
    (show Bound.ExpLin .. from .const ..)
  exact (spec ⟨v (),hv.over (),e ()⟩ _).2

end PairShot

lemma Kit.reverse (lite : Lite C)
    {s} (x : Kit C u s X) (ma : Safe u a) :
    Cheap C u s (fun k => (r k).reverse) := by
  refine (spec_cheap (P := fun k => (r k).Reclaim) x.toCtrl ma.moderate ?_).widen x.axes
  intro l v hx ma
  refine recover (fun n => (r (l n))) lite hx ma ?_
  have h := (show Thin v (a ∘ l) from ma).add
    ((Kit.ofCtrl hx).coinCtrl (fun n => (r (l n)).leaf))
  exact (funext fun n => (r (l n)).pay) ▸ h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade
