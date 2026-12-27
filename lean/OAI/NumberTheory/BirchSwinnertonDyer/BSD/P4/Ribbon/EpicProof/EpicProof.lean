module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.StepTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Resolution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal

/-!
# Proof of `Ribbon.Shrink.Epic`

* Single-spoke via the shrink resolution.
* Trivial case (except dummy data) via inverse link.
* Telescope: split off one spoke, doing it first or last depending
  on the two cash amounts so as not to enlarge threshold.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.EpicProof

open _root_.CategoryTheory CategoryTheory

variable {C : Context} {X Y Z : Ribbon} {i : ℝ}

private abbrev Good (s : Set ℝ) {X Y : Ribbon} (f : X.wide C ⟶ Y.wide C) :=
  ∃ e : Wide.Epic f,
    e.ceil = max (X.wide C).ceil (Y.wide C).ceil ∧
    Wide.Epic.Tame C.tame Place.sizeR (0 : Unit → ℝ) (fun _ => e) ∧
    (∀ a ha, ((e.split (a := a) ha).section_).over (C.inBlock s))

private abbrev OK (C) (X Y : Ribbon) :=
  Good (X.axes C) (res C X Y)

private lemma axesEq (h : X.Shrink Y) : X.axes C = Y.axes C :=
  h.live _

private lemma restrict (h : X.Shrink Y) : X.Restrict Y :=
  ⟨h.le,h.root,h.coeff,h.base.le⟩

variable (hx : X.Valid C) (hy : Y.Valid C) (hz : Z.Valid C)
include hx hy


include hz in
private lemma comp (h : X.Shrink Y) (k : Y.Shrink Z)
    (p : OK C X Y) (q : OK C Y Z)
    (cost : Y.ceil C ≤ max (X.ceil C) (Z.ceil C)) :
    OK C X Z := by
  rw [OK,← ((restrict h).link hx hy).comp ((restrict k).link hy hz)]
  rw [OK,← axesEq h] at q
  obtain ⟨e,c,t,s⟩ := p
  obtain ⟨e',c',t',s'⟩ := q
  refine ⟨e.comp e',?_,t.comp t',fun a ha => ?_⟩
  · change max e.ceil e'.ceil = _
    rw [c,c']
    exact le_antisymm (max_le (max_le (le_max_left ..) cost)
      (max_le cost (le_max_right ..)))
      (max_le_max (le_max_left ..) (le_max_right ..))
  · exact (s' _ ((le_max_right ..).trans ha)).comp (s _ ((le_max_left ..).trans ha))

private lemma iso (h : X.Shrink Y) (k : Y.Shrink X) : OK C X Y := by
  have f := (restrict h).fits hx hy
  have g := (restrict k).fits hy hx
  have e := ((restrict k).link hy hx).cancel ((restrict h).link hx hy)
  have o := (restrict k).over hy hx
  rw [← axesEq h,Set.union_self] at o
  have t := restrict_tame (Ctrl.const (0 : Unit → ℝ) hy)
    (Ctrl.const _ hx) (fun _ => restrict k)
  refine ⟨⟨f,_,le_max_left ..,le_max_right .., fun {a} ha =>
    ⟨(res C Y X).onE ((le_max_right ..).trans ha) ((le_max_left ..).trans ha) (g.refl a),?_⟩⟩,
    rfl,?_,fun _ ha => o.onE ((le_max_right ..).trans ha) ((le_max_left ..).trans ha) (g.refl _)⟩
  · rw [Wide.Hom.onE_onE,Wide.Hom.congr_onE e, Wide.Hom.onE_id_self]
  · intro K w r p
    exact ⟨.const .., fun ma ha => (t r p).onE ma ma
      (fun i => (le_max_right ..).trans (ha i)) (fun i => (le_max_left ..).trans (ha i)) (fun _ => g.refl _)⟩

private lemma one (h : X.Shrink Y) (hi : i ∈ X.leaves)
    (e : ∀ j ∈ X.leaves, j ≠ i → X.star.spoke j = Y.star.spoke j) :
    OK C X Y := by
  have t : X.Trim Y {i} :=
    ⟨h.root,h.coeff,h.base,h.scale, fun j => by
      rw [← h.leaves,Set.mem_singleton_iff]
      exact (or_iff_left_of_imp (fun eq => eq.symm ▸ hi)).symm,
      h.spoke,fun j hj n => (e j hj n).symm⟩
  have cut : Cutover C (0 : Unit → ℝ) (fun _ => X.axes C) (fun _ => X) (fun _ => Y) (fun _ => i) :=
    .of_trim (Log.BoundedCard.ofFinite hx.finite)
      ⟨.const _ hx,fun _ => le_rfl⟩ ⟨.const _ hy,fun _ => (axesEq h).ge⟩
      (fun _ => t) (fun _ => hi)
  obtain ⟨k⟩ := cut.line
  refine ⟨(k.bond.ses ()).epic,?_,k.bond.tame.epic,fun _ ha => (k.bond.over () ha).s⟩
  change (k.bond.ses ()).ceil = _
  rw [k.bond.ceil,k.ceil]
  change max (max (X.ceil C) (Y.ceil C) + (segDart X Y i).surcharge) _ = _
  rw [Dart.surcharge_eq_zero _ h.leaves.ge,add_zero,wide_ceil,wide_ceil,max_self]


private lemma blend (h : X.Shrink Y) (p : ℝ → Prop) :
    ∃ Z : Ribbon, Z.Valid C ∧ X.Shrink Z ∧ Z.Shrink Y ∧
      (∀ j, p j → Z.star.spoke j = X.star.spoke j) ∧
      (∀ j, ¬p j → Z.star.spoke j = Y.star.spoke j) := by
  classical
  let Z : Ribbon := { X with star.wind := fun j => if p j then X.star.wind j else Y.star.wind j }
  have e j : Z.star.spoke j = if p j then X.star.spoke j else Y.star.spoke j := rfl
  have l : X.Shrink Z := ⟨rfl,rfl,rfl,rfl,rfl,fun j hj => by
    rw [e]; split; exact le_rfl; exact h.spoke _ hj⟩
  refine ⟨Z,l.good hx ?_,l,
    ⟨h.face,h.root,h.base,h.coeff,h.scale,fun j hj => ?_⟩,
    fun j m => (e j).trans (ite_eq_left m),fun j n => (e j).trans (ite_eq_right n)⟩
  · intro j hj
    rw [e]; split
    · exact hx.arithmetic _ hj
    · exact hy.arithmetic _ ((h.leaf _).mp hj)
  · rw [e]; split; exact h.spoke _ hj; exact le_rfl


omit hx hy in
private lemma cash_bound (w : X.star.root = Y.star.root) (c : X.coeff = Y.coeff)
    (s : X.scale = Y.scale) (b : X.width = Y.width) (l : X.leaves = Y.leaves)
    (h : ∀ j ∈ X.leaves, (X.star.spoke j).cash Y.scale (Y.width j)
      ≤ (Y.star.spoke j).cash Y.scale (Y.width j)) :
    X.ceil C ≤ Y.ceil C := by
  unfold ceil buffer margin
  rw [w,c,s,b,← l]
  gcongr with j hj
  exact h j hj

private lemma telescope (h : X.Shrink Y)
    (s : Finset ℝ) (hs : s ⊆ X.leaves)
    (eq : ∀ j ∈ X.leaves, j ∉ s → X.star.spoke j = Y.star.spoke j) :
    OK C X Y := by
  induction s using Finset.induction_on generalizing X Y with
  | empty =>
    exact iso hx hy h ⟨h.face.symm,h.root.symm,h.base.symm,h.coeff.symm,h.scale.symm,
      fun j hj => (eq _ (h.leaves ▸ hj) (by simp)).le⟩
  | @insert i s _ ih =>
    have ⟨hi,sub⟩ := Finset.insert_subset_iff.mp hs
    have agree j hj (n : j ≠ i) (f : j ∉ s) := eq j hj (by simp [n,f])
    rcases le_total ((X.star.spoke i).cash Y.scale (Y.width i))
        ((Y.star.spoke i).cash Y.scale (Y.width i)) with le|le
    · obtain ⟨Z,hz,l,r,on,off⟩ := blend hx hy h (· = i)
      refine comp hx hz hy l r
        (ih hx hz l sub ?_) (one hz hy r (l.leaves ▸ hi) (fun _ _ => off _)) ?_
      · intro j hj f
        by_cases n : j = i
        · exact (on j n).symm
        · rw [off j n,agree j hj n f]
      · refine le_max_of_le_right (cash_bound r.root r.coeff r.scale r.width r.leaves fun j _ => ?_)
        by_cases n : j = i
        · rw [on j n,n]
          exact le
        · rw [off j n]
    · obtain ⟨Z,hz,l,r,on,off⟩ := blend hx hy h (· ≠ i)
      refine comp hx hz hy l r
        (one hx hz l hi (fun j _ n => (on j n).symm))
        (ih hz hy r (l.leaves ▸ sub) ?_) ?_
      · intro j hj f
        by_cases n : j ≠ i
        · rw [on j n,agree j (l.leaves ▸ hj) n f]
        · exact off j n
      · refine le_max_of_le_left (cash_bound l.root.symm l.coeff.symm l.scale.symm
          l.width.symm l.leaves.symm fun j _ => ?_)
        by_cases n : j = i
        · rw [off j (not_not.mpr n),h.scale,h.width,n]
          exact le
        · rw [on j n]

lemma solution (h : X.Shrink Y) :
    ∃ e : Wide.Epic (res C X Y),
      e.ceil = max (X.wide C).ceil (Y.wide C).ceil ∧
      Wide.Epic.Tame C.tame Place.sizeR (0 : Unit → ℝ) (fun _ => e) ∧
      (∀ a ha, ((e.split (a := a) ha).section_).over (C.inBlock (X.axes C))) :=
  telescope hx hy h _ le_rfl (fun _ m n => (n m).elim)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.EpicProof
