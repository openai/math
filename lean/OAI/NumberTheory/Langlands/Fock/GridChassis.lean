module

public import OAI.NumberTheory.Langlands.Fock.GridTransfer
public import OAI.NumberTheory.Langlands.Fock.Chassis
public import OAI.NumberTheory.Langlands.DG.Modal

/-! Enhanced input for the chassis. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open DG DG.Modal
open scoped Ac
set_option backward.isDefEq.lazyProjDelta false

section

variable {A B C D E F C' E' F' : DGCat.{0}}
    [Stable A] [Stable B] [Stable C] [Stable D] [Stable E] [Stable F]
    [Stable C'] [Stable E'] [Stable F']
    {p : Bia A B D} {q : Bia D C F} {r : Bia B C E} {s : Bia A E F}
    {m : Bia D C' F'} {n : Bia B C' E'} {w : Bia A E' F'}
    {a : Cell3 A B C F}
    {π : Enh C' C} {ρ : Enh E' E} {η : Enh F' F}

set_option backward.isDefEq.respectTransparency.types false in
theorem ac_connect (g : AssCell p q r s a)
    (ℓ : Projection π η m q) (b : Projection π ρ n r) (c : Projection ρ η w s)
    (h : ∀ x y z, (ℓ.problemAt b c x y z (p.obj x y)
      (a.point x y (π.ob z))).Connects η)
    (X : BaseAc A) (Y : BaseAc B) (Z : BaseAc C') :
    ∃ e : IsoA (m.biaf (p.biaf X Y) Z) (w.biaf X (n.biaf Y Z)),
      η.af.map e.hom ≫ₐ (c.ac X _).hom ≫ₐ s.biaf.map (aid X) (b.ac Y Z).hom =
      (ℓ.ac _ _).hom ≫ₐ (g.ac X Y (π.af Z)).hom := by
  obtain ⟨v,k,o⟩ := h (baseObj X) (baseObj Y) (baseObj Z)
  refine ⟨baseIso _ _ k, baseMor_inj ?_⟩
  rw [baseMor_seq, baseMor_af, baseMor_iso, baseMor_seq, baseMor_seq,
    baseMor_biaf, baseMor_aid, Projection.baseMor_ac, Projection.baseMor_ac,
    Projection.baseMor_ac, AssCell.baseMor_ac]
  exact o

end

variable (C : Grade → DGCat.{0}) (D : Grade → ℕ → DGCat.{0})

structure FrameDG where
  prod : GrBin C
  see : ∀ {u i}, .inr i ∈ u → Enh (D u i) (C u)
  act : ∀ {u v w}, PCut u v w → ∀ {i}, .inr i ∈ v → Bia (C u) (D v i) (D w i)

variable {C D}

namespace FrameDG

variable (F : FrameDG C D)

abbrev Cells :=
  ∀ {u v w} (p : PCut u v w) {i} (h : .inr i ∈ v),
    Projection (F.see h) (F.see (p.right h)) (F.act p h) (F.prod p)

@[instance_reducible]
def beam {u : Grade} {i} (h : .inr i ∈ u) : Beam where
  up := D u i
  dn := C u
  proj := F.see h

@[instance_reducible]
def role (π : F.Cells) {u v w} (p : PCut u v w) {i} (h : .inr i ∈ v) :
    Role (C u) (F.beam h) (F.beam (p.right h)) where
  up := F.act p h
  dn := F.prod p
  see := π p h

variable (t : Ornaments F.prod) (π : F.Cells)

@[instance_reducible]
def stage {u v w uv vw uvw} (p : PCut u v uv) (q : PCut uv w uvw)
    (r : PCut v w vw) (s : PCut u vw uvw) {i} (h : .inr i ∈ w) :
    Stage (C u) (C v) (F.beam h) (C uv) (F.beam (r.right h)) (F.beam (q.right h)) where
  p := F.prod p
  q := F.role π q h
  r := F.role π r h
  s := F.role π s (r.right h)
  assoc := t.associator p q r s

def Solved : Prop :=
  ∀ {u v w uv vw uvw} (p : PCut u v uv) (q : PCut uv w uvw)
    (r : PCut v w vw) (s : PCut u vw uvw) {i} (h : .inr i ∈ w) (x y z),
      (F.stage t π p q r s h).Solved x y z

variable [∀ u, Stable (C u)] [∀ u i, Stable (D u i)]

@[instance_reducible]
def chassis : Chassis (fun u => BaseAc (C u)) (fun u i => BaseAc (D u i)) where
  prod := grMul F.prod
  see h := (F.see h).af
  act p := fun h => (F.act p h).biaf

@[instance_reducible]
def trim : F.chassis.Trim where
  sym := t.sym
  over p := fun h => (π p h).ac

theorem good (co : t.sym.Coherent) (k : F.Solved t π) : F.chassis.Good := by
  refine ⟨F.trim t π, co, fun p => fun h => (π p h).natural, ?_⟩
  intro u v w uv vw uvw p q r s i h X Y Z
  exact ac_connect (t.ass p q r s) (π q h) (π r h) (π s (r.right h)) (k p q r s h) X Y Z

end FrameDG
end OAI.NumberTheory.Langlands.Fock
