module

public import OAI.NumberTheory.Langlands.ETFun
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Frames on germ functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ETFun

open scoped Ac

open Filter

variable {I : Type*} {l : Filter I} {A B C : Ac} [Tensor A] [Tensor B] [Tensor C]

variable {G : ETFun l B C} {X Y Z W : B} {X' Y' Z' W' : I → C}

/-- A way to give coordinates to a functor value, up to eventual isomorphism. -/
structure Frame (G : ETFun l B C) (X : B) (X' : I → C) where
  e (i) : Mor (X' i) (G X i)
  iso : ∀ᶠ i in l, (e i).IsIso

def idFrame (G : ETFun l B C) (X : B) : G.Frame X (G X) :=
  ⟨fun _ => aid _, Eventually.of_forall fun _ => Mor.IsIso.aid _⟩

def unitFrame (G : ETFun l B C) : G.Frame (tUnit B) (fun _ => tUnit C) :=
  ⟨G.unit, G.iso_unit⟩

namespace Frame

variable (x : G.Frame X X') (y : G.Frame Y Y') (z : G.Frame Z Z') (w : G.Frame W W')

def mul : G.Frame (X ⊗ₒ Y) (fun i => X' i ⊗ₒ Y' i) :=
  ⟨fun i => x.e i ⊗ₐ y.e i ≫ₐ G.mul X Y i, by
    filter_upwards [x.iso,y.iso,G.iso_mul X Y] with i a b c
    exact (a.iso.tensor b.iso).hom_isIso.seq c⟩

/-- A morphism interpreted at the chosen frames. -/
def Link (f : Mor X Y) (f' : ∀ i, Mor (X' i) (Y' i)) : Prop :=
  ∀ᶠ i in l, f' i ≫ₐ y.e i = x.e i ≫ₐ G.map f i

theorem exists_arrow (f : Mor X Y) : ∃ f', x.Link y f f' := by
  classical
  refine ⟨fun i => if h : (y.e i).IsIso then x.e i ≫ₐ G.map f i ≫ₐ h.iso.inv else 0, ?_⟩
  filter_upwards [y.iso] with i h
  rw [dite_eq_left h, Mor.seq_assoc, Mor.seq_assoc, show _ ≫ₐ y.e i = _ from h.iso.inv_hom, Mor.seq_aid]

def lift (f : Mor X Y) := (x.exists_arrow y f).choose

theorem link (f : Mor X Y) : x.Link y f (x.lift y f) :=
  (x.exists_arrow y f).choose_spec

theorem ident : x.Link x (aid X) (fun _ => aid _) := by
  filter_upwards [G.map_aid X] with i h
  rw [h,Mor.seq_aid,Mor.aid_seq]

theorem zero : x.Link y 0 (fun _ => 0) := by
  filter_upwards [G.map_add (0 : Mor X Y) 0] with i h
  have : G.map (0 : Mor X Y) i = 0 := by
    apply add_left_cancel (a := G.map (0 : Mor X Y) i)
    rw [← h, zero_add, add_zero]
  rw [this,Mor.zero_seq,Mor.seq_zero]

section

variable {x y z w} {f : Mor X Y} {f' : ∀ i, Mor (X' i) (Y' i)}

theorem Link.equal {g g'} (hf : x.Link y f f') (hg : x.Link y g g') (e : f = g) :
    ∀ᶠ i in l, f' i = g' i := by
  subst g
  filter_upwards [y.iso,hf,hg] with i h a b
  exact h.cancel_right.mp (a.trans b.symm)

theorem Link.seq {g g'} (hf : x.Link y f f') (hg : y.Link z g g') :
    x.Link z (f ≫ₐ g) (fun i => f' i ≫ₐ g' i) := by
  filter_upwards [hf,hg,G.map_seq f g] with i a b c
  rw [Mor.seq_assoc,b,← Mor.seq_assoc,a,Mor.seq_assoc,c]

theorem Link.add {g g'} (hf : x.Link y f f') (hg : x.Link y g g') :
    x.Link y (f + g) (fun i => f' i + g' i) := by
  filter_upwards [hf,hg,G.map_add f g] with i a b c
  rw [Mor.add_seq,a,b,c,Mor.seq_add]

theorem Link.isIso (hf : x.Link y f f') (h : f.IsIso) :
    ∀ᶠ i in l, (f' i).IsIso := by
  obtain ⟨g,h1,h2⟩ := h
  obtain ⟨g',hg⟩ := y.exists_arrow x g
  filter_upwards [(hf.seq hg).equal x.ident h1,(hg.seq hf).equal y.ident h2] with i a b
  exact ⟨g' i,a,b⟩

theorem Link.tensor {g g'} (hf : x.Link y f f') (hg : z.Link w g g') :
    (x.mul z).Link (y.mul w) (f ⊗ₐ g) (fun i => f' i ⊗ₐ g' i) := by
  filter_upwards [hf,hg,G.mul_nat f g] with i a b c
  dsimp only [mul]
  rw [← Mor.seq_assoc, tMap_seq_tMap, a, b, tMap_seq, Mor.seq_assoc, c, Mor.seq_assoc]

end

private lemma expand1 {a b c d t : C} (f : Mor a b) (g : Mor b c) (w : Mor d t) :
    (f ≫ₐ g) ⊗ₐ w = f ⊗ₐ w ≫ₐ g ▷ₐ t := by rw [tMap_seq_tMap, Mor.seq_aid]

private lemma expand2 {a b c d t : C} (f : Mor a b) (g : Mor b c) (w : Mor d t) :
    w ⊗ₐ (f ≫ₐ g) = w ⊗ₐ f ≫ₐ t ◁ₐ g := by rw [tMap_seq_tMap, Mor.seq_aid]

theorem assoc :
    ((x.mul y).mul z).Link (x.mul (y.mul z)) (tAssoc ..).hom (fun _ => (tAssoc ..).hom) := by
  filter_upwards [G.assoc X Y Z] with i h
  dsimp only [mul]
  rw [expand1, expand2]
  simp only [Mor.seq_assoc]
  rw [h, raₐ% tAssoc_nat]

theorem braid :
    (x.mul y).Link (y.mul x) (tBraid ..).hom (fun _ => (tBraid ..).hom) := by
  filter_upwards [G.braid X Y] with i h
  dsimp only [mul]
  rw [Mor.seq_assoc, h, raₐ% tBraid_nat]

theorem lunit :
    (G.unitFrame.mul x).Link x (tLUnit X).hom (fun _ => (tLUnit _).hom) := by
  filter_upwards [G.lunit X] with i h
  dsimp only [mul, unitFrame]
  rw [← wl_seq_wr, Mor.seq_assoc, Mor.seq_assoc, h, tLUnit_nat]

theorem runit :
    (x.mul G.unitFrame).Link x (tRUnit X).hom (fun _ => (tRUnit _).hom) := by
  filter_upwards [G.runit X] with i h
  dsimp only [mul, unitFrame]
  rw [← wr_seq_wl, Mor.seq_assoc, Mor.seq_assoc, h, tRUnit_nat]

end Frame
end OAI.NumberTheory.Langlands.ETFun
