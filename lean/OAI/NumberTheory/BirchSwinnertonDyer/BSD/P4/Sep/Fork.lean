module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.DAG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP

/-!
# Binary assembly of inverses

An arrow restricts on a binary graph to a retract of the sum of its
restrictions to the two children. If invertible on tips then invertible.
Joint VP test at polynomial depth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Sep

section
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  {X Y : C} {X' Y' : Bool → C}

structure Fork (f : X ⟶ Y) (g : ∀ e, X' e ⟶ Y' e) where
  p : ∀ e, X ⟶ X' e
  q : ∀ e, Y ⟶ Y' e
  i : ∀ e, X' e ⟶ X
  j : ∀ e, Y' e ⟶ Y
  pq e : f ≫ q e = p e ≫ g e
  ij e : i e ≫ f = g e ≫ j e
  pi : ∑ e, (p e ≫ i e) = 𝟙 _
  qj : ∑ e, (q e ≫ j e) = 𝟙 _

namespace Fork
attribute [reassoc] pq ij

variable {f : X ⟶ Y} {g : ∀ e, X' e ⟶ Y' e}
variable (h : Fork f g)

@[instance_reducible]
def map (F : C ⥤ D) [F.Additive] (h : Fork f g) :
    Fork (F.map f) (fun e => F.map (g e)) where
  p e := F.map (h.p e)
  q e := F.map (h.q e)
  i e := F.map (h.i e)
  j e := F.map (h.j e)
  pq e := by rw [← F.map_comp, ← F.map_comp, h.pq]

  ij e := by rw [← F.map_comp, ← F.map_comp, h.ij]
  pi := by simp only [← F.map_comp, ← F.map_sum, h.pi, F.map_id]
  qj := by simp only [← F.map_comp, ← F.map_sum, h.qj, F.map_id]

variable {v : ∀ e, Y' e ⟶ X' e}

lemma left (l : ∀ e, g e ≫ v e = 𝟙 _) :
    f ≫ ∑ e, (h.q e ≫ v e ≫ h.i e) = 𝟙 _ := by
  simp only [Preadditive.comp_sum, h.pq_assoc, ← Category.assoc (g _) (v _), l,
    Category.id_comp, h.pi]

lemma right (r : ∀ e, v e ≫ g e = 𝟙 _) :
    (∑ e, (h.q e ≫ v e ≫ h.i e)) ≫ f = 𝟙 _ := by
  simp only [Preadditive.sum_comp, Category.assoc (h.q _), Category.assoc (v _) (h.i _),
    h.ij, ← Category.assoc (v _) (g _), r, Category.id_comp, h.qj]

end Fork
end

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {R : Type*} [Ring R] {I : Type}

structure Tree (b : Budget I) (S : I → Subring R) where
  parent : I → Prop
  child : Bool → Subtype parent → I
  rel (e i) : |b.v (child e i)| ≤ |b.v i|
  scale (e i) : b.T (child e i) = b.T i
  sub (e i) : S (child e i) ≤ S i
  depth : I → ℕ
  lower (e i) : depth (child e i) < depth i
  poly : Poly b.v (fun i => depth i)

namespace Tree

variable {b : Budget I} {L : Plot R} {S : I → Subring R} (d : Tree b S)

abbrev Tip := {i // ¬d.parent i}
abbrev Forks := Subtype d.parent

lemma le (e) : (b.comp (d.child e)).Le (b.comp Subtype.val) :=
  .of_same_scale ((Poly.refl _).of_le (d.rel e)) (funext (d.scale e))

abbrev tips := VP.reindex (L := L) (b := b) (S := S) (fun i : d.Tip => i.1)
abbrev forks := VP.reindex (L := L) (b := b) (S := S) (fun i : d.Forks => i.1)
abbrev below (e) := VP.pull (L := L) (d.child e) (d.le e) (d.sub e)

@[elab_as_elim]
lemma induction {p : I → Prop} (tip : ∀ i : d.Tip, p i)
    (step : ∀ i : d.Forks, (∀ e, p (d.child e i)) → p i) (i) : p i := by
  induction i using WellFounded.induction (measure d.depth).wf with
  | h i ih =>
    by_cases h : d.parent i
    · exact step ⟨i,h⟩ (fun e => ih _ (d.lower e ⟨i,h⟩))
    · exact tip ⟨i,h⟩

open scoped Classical

abbrev Branch (i : I) := Subtype (fun _ : Bool => d.parent i)

def dag : DAG b where
  E i := .of (d.Branch i)
  src v := d.child v.2.1 ⟨_,v.2.2⟩
  depth := d.depth
  fits := by
    refine (ScaledModerate.const _ _ (Fintype.card Bool)).of_le' fun i => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (Fintype.card_subtype_le _)
  poly := d.poly
  rel _ := d.rel _ _
  scale _ := d.scale _ _
  lower _ := d.lower _ _

lemma good {m n : I → Shape}
    (x : CMat R m n)
    (w : CMat R (fun i : d.Forks => m i) (fun i => n i))
    (u : ∀ e, CMat R (fun i : d.Forks => m i) (fun i => m (d.child e i)))
    (v : ∀ e, CMat R (fun i => n (d.child e i)) (fun i => n i))
    (ht : L.Good (b.comp Subtype.val) (m := fun i : d.Tip => m i) (n := fun i => n i) (fun i => x i))
    (hw : L.Good (b.comp Subtype.val) w)
    (hu : ∀ e, L.Good (b.comp Subtype.val) (u e))
    (hv : ∀ e, L.Good (b.comp Subtype.val) (v e))
    (hx : ∀ i : d.Forks, x i = w i + ∑ e, u e i * x (d.child e i) * v e i) :
    L.Good b x := by
  let U : CMat R (fun k => m (d.dag.dst k)) (fun k => m (d.dag.src k)) :=
    fun k => u k.2.1 ⟨_,k.2.2⟩
  let V : CMat R (fun k => n (d.dag.src k)) (fun k => n (d.dag.dst k)) :=
    fun k => v k.2.1 ⟨_,k.2.2⟩
  let r (e : Bool) (i : d.Forks) : d.dag.Edge := ⟨i,e,i.2⟩
  have cover k : (∃ i, r false i = k) ∨ (∃ i, r true i = k) := by
    rcases k with ⟨i,_|_,h⟩
    · exact .inl ⟨⟨i,h⟩,rfl⟩
    · exact .inr ⟨⟨i,h⟩,rfl⟩
  have hU : L.Good (b.comp d.dag.dst) U := Plot.Good.cover₂ _ _ cover (hu _) (hu _)
  have hV : L.Good (b.comp d.dag.dst) V := Plot.Good.cover₂ _ _ cover (hv _) (hv _)
  let c : CMat R m n := fun i => if hi : d.parent i then w ⟨i,hi⟩ else x i
  refine d.dag.good (c := c) ?_ hU hV ?_
  · refine Plot.Good.cover₂ (fun i : d.Tip => i.1) (fun i : d.Forks => i.1) (fun i => ?_)
      (ht.congr (fun i => by simp [c, i.2]))
      (hw.congr fun i => by simp [c, i.2])
    by_cases h : d.parent i
    · exact .inr ⟨⟨i,h⟩,rfl⟩
    · exact .inl ⟨⟨i,h⟩,rfl⟩
  intro i
  dsimp only [c]
  split
  · rename_i h
    let e : Bool ≃ d.dag.E i := ⟨fun p => ⟨p,h⟩, fun p => p.1, fun _ => rfl, fun _ => rfl⟩
    rw [← Equiv.sum_comp e]
    exact hx ⟨i,h⟩
  · rename_i h
    have : IsEmpty (d.dag.E i) := ⟨fun v => h v.2⟩
    simp

private lemma enc {X Y : Raw R} (p : Presentation X) (q : Presentation Y) (t : Bool → (X ⟶ Y)) :
    p.encode q (∑ e, t e) = ∑ e, p.encode q (t e) := by
  rw [Fintype.sum_bool, Fintype.sum_bool, Presentation.encode_add]

/-- Affine two-branch assembly. -/
lemma solve {X Y : VP L b S}
    (t : d.tips.obj X ⟶ d.tips.obj Y) (w : d.forks.obj X ⟶ d.forks.obj Y)
    (a : ∀ e, d.forks.obj X ⟶ (d.below e).obj X)
    (z : ∀ e, (d.below e).obj Y ⟶ d.forks.obj Y) :
    ∃ f : X ⟶ Y, d.tips.map f = t ∧
      d.forks.map f = w + ∑ e, (a e ≫ (d.below e).map f ≫ z e) := by
  let H i := X.raw i ⟶ Y.raw i
  let joint (i : d.Forks) (h : ∀ e, H (d.child e i)) : H i :=
    w.raw i + ∑ e, ((a e).raw i ≫ h e ≫ (z e).raw i)
  let F i (x : ∀ j, d.depth j < d.depth i → H j) : H i :=
    if k : d.parent i then joint ⟨i,k⟩ (fun e => x _ (d.lower e ⟨i,k⟩))
    else t.raw ⟨i,k⟩
  let x i := (measure d.depth).wf.fix F i
  have recu i : x i = F i (fun j _ => x j) := (measure d.depth).wf.fix_eq F i
  have xt (i : d.Tip) : t.raw i = x i :=
    ((recu i).trans (_root_.dite_eq_right i.2)).symm
  have hx (i : d.Forks) : x i =
      w.raw i + ∑ e, ((a e).raw i ≫ x (d.child e i) ≫ (z e).raw i) :=
    (recu i).trans (_root_.dite_eq_left i.2)
  simp only [Fintype.sum_bool]
  refine ⟨⟨x, ?_, ?_⟩, VP.Hom.ext (fun i => (xt i).symm), VP.Hom.ext (fun i => ?_)⟩
  · intro i
    induction i using d.induction with
    | tip i => rw [← xt]; exact t.over i
    | step i ih =>
      have hs e := ((a e).over i).comp ((Proj.Hom.overMono (d.sub e i) (ih e)).comp ((z e).over i))
      rw [hx, Fintype.sum_bool]
      exact (w.over i).add ((hs _).add (hs _))
  · intro p q hp hq
    refine d.good _ _ _ _ ?_
      (w.good (X.license_pull hp _ .rfl) (Y.license_pull hq _ .rfl))
      (fun e => (z e).good (Y.license_pull hq _ (d.le e)) (Y.license_pull hq _ .rfl))
      (fun e => (a e).good (X.license_pull hp _ .rfl) (X.license_pull hp _ (d.le e))) ?_
    · refine (t.good (X.license_pull hp _ .rfl) (Y.license_pull hq _ .rfl)).congr fun i => ?_
      exact congrArg ((p i).encode (q i)) (xt i)
    intro i
    simp only [present]
    rw [hx i, Presentation.encode_add, enc]
    simp only [← Presentation.encode_comp]
  · have := hx i
    rw [Fintype.sum_bool] at this
    exact this

lemma iso {X Y : VP L b S} (f : X ⟶ Y) (ht : IsIso (d.tips.map f))
    (h : Fork (d.forks.map f) (fun e => (d.below e).map f)) : IsIso f := by
  obtain ⟨⟨t,l,r⟩⟩ := ht
  obtain ⟨g,tips,joint⟩ := d.solve t 0 h.q h.i
  rw [zero_add, Fintype.sum_bool] at joint
  rw [← tips] at l r
  have both (i) : (f.raw i ≫ g.raw i = 𝟙 _) ∧ (g.raw i ≫ f.raw i = 𝟙 _) := by
    induction i using d.induction with
    | tip i => exact ⟨congrArg (·.raw i) l, congrArg (·.raw i) r⟩
    | step i ih =>
      let k : Fork (f.raw i) (fun e => f.raw (d.child e i)) := h.map (VP.eval i)
      have e : g.raw i = ∑ e, (k.q e ≫ g.raw (d.child e i) ≫ k.i e) := by
        rw [Fintype.sum_bool]
        exact congrArg (·.raw i) joint
      rw [e]
      exact ⟨k.left (fun e => (ih e).1), k.right (fun e => (ih e).2)⟩
  exact ⟨g,VP.Hom.ext (fun i => (both i).1),VP.Hom.ext (fun i => (both i).2)⟩

end Tree
end BSD.P4.Sep

end OAI.NumberTheory.BirchSwinnertonDyer
