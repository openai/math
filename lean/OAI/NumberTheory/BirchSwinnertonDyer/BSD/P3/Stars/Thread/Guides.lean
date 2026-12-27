module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thick

/-!
# A local guide for direct restrictions out of strings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace Thread

lemma piece_face (t : Thread p) (i) : (t.piece i).val.face = t.face := t.weave.piece_face i
lemma piece_root (t : Thread p) (i) : (t.piece i).val.root = t.root := t.weave.piece_root i
lemma overlap_face (t : Thread p) (i) : (t.overlap i).val.face = t.face := t.weave.overlap_face i
lemma overlap_root (t : Thread p) (i) : (t.overlap i).val.root = t.root := t.weave.overlap_root i

lemma root_mem (t : Thread p) : t.root ∈ t.face := by
  rw [← t.piece_face 0, ← t.piece_root 0]
  exact (t.piece 0).val.root_mem

/-- A guide at scale d: each piece on the right locally fits a piece on the
left. "Locally" here only observes the time difference of the two roots. -/
structure Guides (d : ℝ) (t u : Thread p) : Prop where
  face : t.face ⊆ u.face
  covers (i) (S : Set (Box ι G)) (h : S ⊆ (u.piece i).val.mask)
    (f : ∀ x ∈ S, ∀ y ∈ S,
      |(x.t t.root - x.t u.root) - (y.t t.root - y.t u.root)| < d) :
    ∃ k, S ⊆ (t.piece k).val.mask

namespace Guides

variable {d} {t u : Thread p} (g : Guides d t u)

include g

lemma le (pos : 0 < d) : t ≤ u := by
  refine le_of_pieces fun i => ?_
  have l := (u.piece_face i).ge
  exact ⟨g.face.trans l, d, pos, fun S h f => g.covers i S h fun x hx y hy =>
    f x hx y hy _ (l (g.face t.root_mem)) _ (l u.root_mem)⟩

lemma mono {c} (h : c ≤ d) : Guides c t u :=
  ⟨g.face,fun i S l f => g.covers i S l fun x hx y hy => (f x hx y hy).trans_le h⟩

lemma direct (e : t.root = u.root) (pos : 0 < d) (i) :
    ∃ k, t.piece k ≤ u.piece i :=
  let ⟨k,h⟩ := g.covers i _ le_rfl (fun _ _ _ _ => by simpa [e])
  ⟨k, (t.piece_face k).le.trans (g.face.trans (u.piece_face i).ge), h⟩

/-- Either direct, or direct after trimming just one leaf to short span. -/
lemma trigger (pos : 0 < d) (i) :
    (∃ k, t.piece k ≤ u.piece i) ∨
    ∃ j, (u.piece i).val.Leaf j ∧ ∀ B : Aster ι G, Trim (u.piece i).val B →
      ShortWind d (B.wind j) → ∃ k, (t.piece k).val ≤ B := by
  rcases eq_or_ne t.root u.root with e|n
  · exact .inl (g.direct e pos i)
  have l := g.face.trans (u.piece_face i).ge
  have m : (u.piece i).val.Leaf t.root :=
    ⟨l t.root_mem, fun e => n (e.trans (u.piece_root i))⟩
  right
  refine ⟨_,m, ?_⟩
  rintro B b ⟨a,c,r,z⟩
  have mb := (b.leaf _).mp m
  obtain ⟨k,h⟩ := g.covers i B.mask b.le.2 (fun x hx y hy => by
    rw [← u.piece_root i, b.root]
    obtain ⟨x₁,x₂⟩ := z _ _ (Aster.wind_pos_of_mem hx mb)
    obtain ⟨y₁,y₂⟩ := z _ _ (Aster.wind_pos_of_mem hy mb)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩)
  exact ⟨k, ((t.piece_face k).le.trans l).trans b.face.le,h⟩

omit g in
lemma of_direct (h : ∀ i, ∃ k, t.piece k ≤ u.piece i) : Guides d t u where
  face := face_mono (le_direct h)
  covers i _ l _ :=
    let ⟨k,m⟩ := h i
    ⟨k,l.trans m.2⟩

end Guides
end Thread

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
