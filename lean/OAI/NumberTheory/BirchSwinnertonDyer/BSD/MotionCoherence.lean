module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bimod.Helpers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.EdgeKit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relabel

/-! Coherence of edge actions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD
open Log

/-! ## Relabeling on edge bimodules -/

variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)] {C : Control R}

namespace Log.Proj

variable {X Y : Log.Proj C}

/-- Raw format relabeling. -/
abbrev Relabel.permute (r : Relabel X Y) : X.format ⟶ Y.format :=
  ⟨_, r.good_perm⟩

abbrev Rep.frm (f : Rep X Y) : X.format ⟶ Y.format :=
  ⟨_, f.good⟩

end Log.Proj

namespace Bimod

open Log.Proj
variable (B : Bimod (FMat C)) (h : B.Precise)
variable {X Y X' Y' Z : Log.Proj C}

theorem pre_arrow_val (f : Rep X Y) (a : (B.projs h).Hom Y Z) :
    ((B.projs h).pre f.arrow a).val = B.pre f.frm a.val :=
  h.pre f.rel_mat_arrow _

theorem post_arrow_val (a : (B.projs h).Hom X Y) (f : Rep Y Z) :
    ((B.projs h).post a f.arrow).val = B.post a.val f.frm :=
  h.post f.rel_mat_arrow _

theorem square_arrow_iff (a : (B.projs h).Hom X Y) (b : (B.projs h).Hom X' Y')
    (f : Rep X X') (g : Rep Y Y') :
    (B.projs h).Square a b f.arrow g.arrow ↔ B.Square a.val b.val f.frm g.frm := by
  rw [Square, ← Subtype.val_inj, pre_arrow_val, post_arrow_val]
  rfl

theorem pre_relabel_val (r : Relabel X Y) (a : (B.projs h).Hom Y Z) :
    ((B.projs h).pre r.hom a).val = B.pre r.permute a.val := by
  have eq : r.rep.frm = r.permute ≫ Y.frameE := FMat.Hom.ext r.mat_eq₁
  rw [Relabel.hom, pre_arrow_val, eq, comp_pre, a.property.1]

theorem post_relabel_val (a : (B.projs h).Hom X Y) (r : Relabel Y Z) :
    ((B.projs h).post a r.hom).val = B.post a.val r.permute := by
  have eq : r.rep.frm = Y.frameE ≫ r.permute := FMat.Hom.ext r.mat_eq₂
  rw [Relabel.hom, post_arrow_val, eq, ← post_post, a.property.2]

theorem square_relabel_iff (a : (B.projs h).Hom X Y) (b : (B.projs h).Hom X' Y')
    (r : Relabel X X') (s : Relabel Y Y') :
    (B.projs h).Square a b r.hom s.hom ↔ B.Square a.val b.val r.permute s.permute := by
  rw [Square, ← Subtype.val_inj, pre_relabel_val, post_relabel_val]
  rfl

end Bimod

end BSD

namespace BSD.P6.Motion

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {I J D : Type}

/-- Free static object. -/
abbrev Base.free (A : Base W I) (D : Type) {s} (hs : A.Static s) : A.Cat D :=
  Log.Proj.free _ _ (A.staticObj D hs).size

abbrev Base.one (A : Base W I) (D : Type) := Log.Proj.one (A.arch D).ctrl

namespace EdgeKit

variable (G : EdgeKit W D)

/-- Mask action on a free static object. -/
abbrev std (A : Base W I) {s} (hs : A.Static s) :
    (G.edge A).Hom (A.free D hs) (A.free D hs) :=
  ⟨G.mask A hs, (G.raw A).id_pre _, (G.raw A).post_id _⟩

abbrev unit (A : Base W I) : (G.edge A).Hom (A.one D) (A.one D) :=
  G.std A (ScaledMSize.const 1)

variable {A B E : Base W I} {A' : Base W J} {s z : I → Log.Shape}

@[simp]
theorem pull_std {f : J → I} (r : A.Change f A') (hs : A.Static s) :
    (G.pull r).edge (G.std A hs) = G.std A' (r.static hs) :=
  Subtype.ext (G.pullMask r hs)

@[simp]
theorem tensor_std_val (t : A.External B E) (hs : A.Static s) (hz : B.Static z) :
    ((G.tensor t).edge (G.std A hs) (G.std B hz)).val = G.mask E (t.static hs hz) :=
  G.tensorMask t hs hz

theorem generate_edge {X Y} (a : (G.edge A).Hom X Y) :
    ∃ s, ∃ hs : A.Static s, ∃ f g,
      (G.edge A).post ((G.edge A).pre f (G.std A hs)) g = a := by
  obtain ⟨s, hs, f, g, h⟩ := G.generate A a.val
  let F := Log.Proj.Rep.project X (A.free D hs) _ f.good
  let H := Log.Proj.Rep.project (A.free D hs) Y _ g.good
  have eq₁ : F.frm = X.frameE ≫ f := FMat.Hom.ext (by
    change 1 * _ * _ = _
    rw [MF.one_mul]
    rfl)
  have eq₂ : H.frm = g ≫ Y.frameE := FMat.Hom.ext (by
    change _ * _ * 1 = _
    rw [MF.mul_one]
    rfl)
  refine ⟨s, hs, F.arrow, H.arrow, Subtype.ext ?_⟩
  rw [Bimod.post_arrow_val, Bimod.pre_arrow_val, eq₁, eq₂]
  rw [Bimod.comp_pre, ← Bimod.post_post, Bimod.pre_post _ _ _ g, h, a.property.1, a.property.2]

theorem insert_equivar (hs : A.Static s) (hz : A.Static z)
    (f : ∀ i, s i → z i) :
    (G.raw A).Equivar
      (⟨_, (A.arch D).ctrl.good_insert
        (A.staticObj D hs).size (A.staticObj D hz).size (fun p => f p.1)⟩ :
        A.staticObj D hs ⟶ A.staticObj D hz)
      (G.mask A hs) (G.mask A hz) := by
  apply G.scalar
  intro i x y
  refine ⟨if f i y = x then 1 else 0, fun _ => ?_⟩
  change (if f i y = x then 1 else 0) = _
  split <;> simp

theorem std_equivar (hs : A.Static s) (hz : A.Static z)
    (f : Log.Proj.Rep (A.free D hs) (A.free D hz))
    (hf : ∀ i (x : z i) (y : s i), ∃ c : ℝ, ∀ d, f.mat (i,d) x y = algebraMap ℝ (End W) c) :
    (G.edge A).Equivar f.arrow (G.std A hs) (G.std A hz) :=
  ((G.raw A).square_arrow_iff ..).mpr (G.scalar A hs hz _ hf)

/-- Symmetry constraint for the tensor product of edge arrows. -/
theorem braid (t : A.External B E)
    {X X' Y Y'} (a : (G.edge A).Hom X X') (b : (G.edge B).Hom Y Y') :
    (G.edge E).Square ((G.tensor t).edge a b) ((G.tensor t.swap).edge b a)
      ((t.kron D).braid (t.swap.kron D) X Y).hom
      ((t.kron D).braid (t.swap.kron D) X' Y').hom := by
  obtain ⟨s, hs, p, q, rfl⟩ := G.generate_edge a
  obtain ⟨z, hz, f, g, rfl⟩ := G.generate_edge b
  rw [(G.tensor t).post, (G.tensor t).pre, (G.tensor t.swap).post, (G.tensor t.swap).pre]
  refine (G.edge E).square_sandwich (Kronecker.braid_natural ..) (Kronecker.braid_natural ..) ?_
  apply ((G.raw E).square_relabel_iff ..).mpr
  rw [tensor_std_val, tensor_std_val]
  exact G.insert_equivar (t.static hs hz) (t.swap.static hz hs) (fun _ => Prod.swap)

theorem pull_val {f : J → I} (r : A.Change f A') {X Y} (a : (G.edge A).Hom X Y) :
    ((G.pull r).edge a).val = (G.pullRaw r).edge a.val := rfl

theorem tensor_val (t : A.External B E)
    {X X' Y Y'} (a : (G.edge A).Hom X X') (b : (G.edge B).Hom Y Y') :
    ((G.tensor t).edge a b).val = (G.tensorRaw t).edge a.val b.val := rfl

theorem std_val (hs : A.Static s) : (G.std A hs).val = G.mask A hs := rfl

theorem assoc {L R T : Base W I}
    (p : A.External B L) (q : L.External E T) (s : B.External E R) (t : A.External R T)
    {X X' Y Y' Z Z'} (a : (G.edge A).Hom X X')
    (b : (G.edge B).Hom Y Y') (c : (G.edge E).Hom Z Z') :
    (G.edge T).Square
      ((G.tensor q).edge ((G.tensor p).edge a b) c)
      ((G.tensor t).edge a ((G.tensor s).edge b c))
      ((p.kron D).assoc (q.kron D) (s.kron D) (t.kron D) X Y Z).hom
      ((p.kron D).assoc (q.kron D) (s.kron D) (t.kron D) X' Y' Z').hom := by
  obtain ⟨_, hx, _, _, rfl⟩ := G.generate_edge a
  obtain ⟨_, hy, _, _, rfl⟩ := G.generate_edge b
  obtain ⟨_, hz, _, _, rfl⟩ := G.generate_edge c
  simp only [Bimod.Map₂.pre, Bimod.Map₂.post]
  refine (G.edge T).square_sandwich (Kronecker.assoc_natural ..) (Kronecker.assoc_natural ..) ?_
  apply ((G.raw T).square_relabel_iff ..).mpr
  simp only [tensor_val, tensorMask]
  exact G.insert_equivar (q.static (p.static hx hy) hz) (t.static hx (s.static hy hz))
    (fun _ => Equiv.prodAssoc _ _ _)

theorem runit (t : A.External B E) {X X'} (a : (G.edge A).Hom X X') :
    (G.edge E).Square ((G.tensor t).edge a (G.unit B)) ((G.pull t.left).edge a)
      ((t.kron D).runit (t.left.reindex D) X).hom
      ((t.kron D).runit (t.left.reindex D) X').hom := by
  obtain ⟨s, hs, _, _, rfl⟩ := G.generate_edge a
  have hb : B.Static 1 := ScaledMSize.const 1
  rw [← (G.edge B).id_pre (G.unit B)]
  rw [← (G.edge B).post_id ((G.edge B).pre _ _)]
  simp only [Bimod.Map₂.pre, Bimod.Map₂.post, Bimod.Map.pre, Bimod.Map.post, pull_std]
  refine (G.edge E).square_sandwich (Kronecker.runit_natural ..) (Kronecker.runit_natural ..) ?_
  apply ((G.raw E).square_relabel_iff ..).mpr
  rw [tensor_val]
  simp only [tensorMask]
  exact G.insert_equivar (t.static hs hb) (t.left.static hs) (fun _ => Prod.fst)

theorem lunit (t : A.External B E) {Y Y'} (b : (G.edge B).Hom Y Y') :
    (G.edge E).Square ((G.tensor t).edge (G.unit A) b) ((G.pull t.right).edge b)
      ((t.kron D).lunit (t.right.reindex D) Y).hom
      ((t.kron D).lunit (t.right.reindex D) Y').hom := by
  have h := (G.braid t (G.unit A) b).comp (G.runit t.swap b)
  erw [Log.Proj.Relabel.hom_comp, Log.Proj.Relabel.hom_comp] at h
  exact h

theorem support_injective {S} (h : A.S ≤ S) {X Y} :
    Function.Injective ((G.pull (A.changeSupport h)).edge (X := X) (Y := Y)) :=
  fun _ _ he => Subtype.ext <| G.supportReflects A h (congrArg Subtype.val he)

end EdgeKit
end BSD.P6.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
