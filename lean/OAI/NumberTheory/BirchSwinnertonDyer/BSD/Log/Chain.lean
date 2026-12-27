module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.DAG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain

/-!
# Chains of VP maps

In particular we may compose a jointly tame family of steps to
depth polynomial in the relative parameters. Chain composition
is characterized by the raw recurrence, with no particular
choice of presentations.

We also give a more general recurrence rule and a shift recurrence
construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.Log

variable {R : Type*} [Ring R] {L : Plot R}
variable {I J K : Type} {b : Budget I} {S : I → Subring R}

namespace SingleStep

variable {start : K → I} {prev post : J → I}
  (h : SingleStep b start prev post) (hs : ∀ j, S (prev j) ≤ S (post j))
  {X Y : VP L b S}

open VP

/-- Constructs a morphism by its raw recurrence from jointly tame
families at the initial and step indices. -/
def arrow
    (f : (reindex start).obj X ⟶ (reindex start).obj Y)
    (c : (reindex post).obj X ⟶ (reindex post).obj Y)
    (a : (reindex post).obj X ⟶ (pull prev h.le hs).obj X)
    (d : (pull prev h.le hs).obj Y ⟶ (reindex post).obj Y)
    (g : ∀ i, X.raw i ⟶ Y.raw i)
    (hf : ∀ k, g (start k) = f.raw k)
    (hr : ∀ j, g (post j) = c.raw j + (a.raw j ≫ g (prev j) ≫ d.raw j)) :
    X ⟶ Y where
  raw := g
  over := by
    intro i
    induction i using h.induction with
    | init k =>
      rw [hf]
      exact f.over k
    | step j ih =>
      rw [hr]
      exact (c.over j).add ((a.over j).comp ((Proj.Hom.overMono (hs j) ih).comp (d.over j)))
  good := by
    intro p q hp hq
    have h0 := f.good (X.license_pull hp start .rfl) (Y.license_pull hq start .rfl)
    have h1 := c.good (X.license_pull hp post .rfl) (Y.license_pull hq post .rfl)
    have h2 := a.good (X.license_pull hp post .rfl) (X.license_pull hp prev h.le)
    have h3 := d.good (Y.license_pull hq prev h.le) (Y.license_pull hq post .rfl)
    refine h.good (h0.congr ?_) h1 h3 h2 ?_
    · intro k
      simp only [present]
      rw [hf]
    intro j
    simp only [present]
    rw [hr, Presentation.encode_add,
      (p (post j)).encode_comp (p (prev j)), (p (prev j)).encode_comp (q (prev j))]

end SingleStep

namespace Rail
variable {n : I → ℕ}

abbrev Node (n : I → ℕ) := Σ i, Fin (n i + 1)
abbrev Edge (n : I → ℕ) := Σ i, Fin (n i)

abbrev head (n : I → ℕ) (i : I) : Node n := ⟨i,fstV⟩
abbrev tail (n : I → ℕ) (i : I) : Node n := ⟨i,lastV⟩
abbrev prev (t : Edge n) : Node n := ⟨t.1,src t.2⟩
abbrev post (t : Edge n) : Node n := ⟨t.1,tgt t.2⟩

abbrev Vertex (L : Plot R) (b : Budget I) (S : I → Subring R) (n : I → ℕ) :=
  VP L (b.comp Sigma.fst) (fun t : Node n => S t.1)

variable (b S) (X : Vertex L b S n)

abbrev first : VP L b S := (VP.reindex (head n)).obj X
abbrev last : VP L b S := (VP.reindex (tail n)).obj X

abbrev Steps := (VP.reindex prev).obj X ⟶ (VP.reindex post).obj X

section
variable {C : Type*} [Category* C] {m : ℕ}
  (Y : Fin (m+1) → C) (f : ∀ i, Y (src i) ⟶ Y (tgt i))

abbrev startNode (j : Fin (m+1)) (k : Fin (j.val+1)) : Fin (m+1) :=
  ⟨k,(Nat.lt_succ_iff.mp k.isLt).trans_lt j.isLt⟩
abbrev startEdge (j : Fin (m+1)) (k : Fin j.val) : Fin m :=
  ⟨k,k.isLt.trans_le (Nat.lt_succ_iff.mp j.isLt)⟩


/-- Prefix chain of the first j edges. -/
def upTo (j : Fin (m+1)) : Y fstV ⟶ Y j :=
  chain (X := fun k => Y (startNode j k)) (fun k => f (startEdge j k))

lemma upTo_fst : upTo Y f fstV = 𝟙 _ :=
  chain_nil (X := fun k => Y (startNode fstV k)) (fun k => f (startEdge fstV k))

lemma upTo_tgt (k : Fin m) :
    upTo Y f (tgt k) = upTo Y f (src k) ≫ f k :=
  chain_snoc (X := fun l => Y (startNode (tgt k) l))
    (fun l => f (startEdge (tgt k) l))

lemma upTo_last : upTo Y f lastV = chain f := rfl
end

variable (hn : Poly b.v (fun i => n i)) (f : Steps b S X)

include hn in
/-- All prefixes as one morphism. -/
def traverse :
    (VP.reindex Sigma.fst).obj (first b S X) ⟶ X :=
  ((SingleStep.chain hn : SingleStep _ (head n) prev post)).arrow (fun _ => le_rfl)
    (𝟙 (first b S X)) 0 (𝟙 _) f
    (fun t => upTo (fun k => X.raw ⟨t.1,k⟩) (fun j => f.raw ⟨t.1,j⟩) t.2)
    (fun i => upTo_fst _ _) (by
      rintro ⟨i,j⟩
      simpa only [VP.Hom.raw_zero, zero_add, VP.Hom.raw_id, Category.id_comp] using!
        upTo_tgt (fun k => X.raw ⟨i,k⟩) (fun l => f.raw ⟨i,l⟩) j)


/-- Composite of a chain of polynomial length, from first to last. -/
def composite : first b S X ⟶ last b S X :=
  (VP.reindex (tail n)).map (traverse b S X hn f)

lemma raw_traverse (t : Node n) :
    (traverse b S X hn f).raw t =
      upTo (fun k => X.raw ⟨t.1,k⟩) (fun j => f.raw ⟨t.1,j⟩) t.2 := rfl

lemma raw_composite (i : I) :
    (composite b S X hn f).raw i =
      chain (X := fun k => X.raw ⟨i,k⟩) (fun j => f.raw ⟨i,j⟩) := rfl

lemma traverse_head :
    (VP.reindex (head n)).map (traverse b S X hn f) = 𝟙 (first b S X) :=
  VP.Hom.ext fun i => by
    simp only [VP.Hom.raw_id, VP.reindex, VP.pull_raw_map, raw_traverse]
    exact upTo_fst (fun k => X.raw ⟨i,k⟩) _

lemma traverse_post :
    (VP.reindex post).map (traverse b S X hn f) =
      (VP.reindex prev).map (traverse b S X hn f) ≫ f :=
  VP.Hom.ext fun t => by
    simp only [VP.Hom.raw_comp, VP.reindex, VP.pull_raw_map, raw_traverse]
    exact upTo_tgt (fun k => X.raw ⟨t.1,k⟩) _ t.2

end Rail

namespace Budget

/-- One step forward in precision. -/
abbrev tick (t : I × ℕ) : I × ℕ := (t.1,t.2+1)

lemma tick_le (b : Budget I) : (b.bump.comp tick).Le b.bump := by
  refine bump_le b.le_bump ((b.bump_bound.poly.add (Poly.const _ 1)).congr ?_)
  simp

end Budget

namespace VP

/-- Shift along the precision parameter. -/
abbrev tick (b : Budget I) :
    VP L b.bump (fun t => S t.1) ⥤ VP L b.bump (fun t => S t.1) :=
  reparam Budget.tick b.tick_le

@[simp] lemma tick_map_raw {X Y : VP L b.bump (fun t => S t.1)}
    (f : X ⟶ Y) (t) :
    ((tick b).map f).raw t = f.raw (Budget.tick t) := rfl

/-- Solve an affine recurrence by shift, with zero initial value. -/
lemma tick_affine {X Y : VP L b.bump (fun t => S t.1)}
    (c : (tick b).obj X ⟶ (tick b).obj Y)
    (a : (tick b).obj X ⟶ X) (d : Y ⟶ (tick b).obj Y) :
    ∃ g : X ⟶ Y, (tick b).map g = c + (a ≫ g ≫ d) ∧ ∀ i, g.raw (i,0) = 0 := by
  let M : VP L b.bump (fun t => S t.1) ⥤ VP L (b.bump.comp Budget.tick) (fun t => S t.1) :=
    relax (SingleStep.bump b).le
  let s (i) (j : ℕ) : X.raw (i,j) ⟶ Y.raw (i,j) :=
    Nat.rec 0 (fun k f => c.raw (i,k) + (a.raw (i,k) ≫ f ≫ d.raw (i,k))) j
  let g : X ⟶ Y :=
    (SingleStep.bump b).arrow (fun _ => le_rfl)
      0 (M.map c) (M.map a) (M.map d)
      (fun t => s t.1 t.2) (fun _ => rfl) (fun _ => rfl)
  refine ⟨g, Hom.ext fun t => ?_, fun i => rfl⟩
  simp only [tick_map_raw, Hom.raw_add, Hom.raw_comp]
  rfl

end VP

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
