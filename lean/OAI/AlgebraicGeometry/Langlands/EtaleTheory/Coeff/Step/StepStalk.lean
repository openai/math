module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Step.Transition
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoeffStalk

/-! # Maps of stalks along transitions -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Step

open CategoryTheory NumberTheory.Langlands.AG.Space Site

variable {X Y Z V P : Spc} {A : Coeff X} {B : Coeff Y} {C : Coeff Z}

variable (t : A.Step B) (s : B.Step C) (S : Site)
  {x : P ⟶ X} {y : P ⟶ Y} {z : P ⟶ Z}

def unit (A : Coeff X) : A.Step A := pull A (𝟙 X)

lemma unit_cross (u : V ⟶ X) :
    (unit A).cross (𝟙 V) (u := u) (v := u) rfl = (A.val u).id := by
  ext i a
  exact A.res_id i a

lemma unit_run : (unit A).run = A.Ob.id := unit_cross _

lemma run_next : s.run.comp t.run = (t.next s).run :=
  t.cross_cross s (u := 𝟙 _) (v := 𝟙 _) (w := 𝟙 _) _ rfl _ rfl

lemma inj {f : Y ⟶ X} {t t' : (A.pull f).Hom B}
    (h : (⟨f,t⟩ : A.Step B) = ⟨f,t'⟩) : t = t' := by cases h; rfl

/-- Transition on stalks of naïve cohomology. -/
def germMap (e : y ≫ t.f = x) (n : ℕ) :
    (A.H n).stalk S x →+ (B.H n).stalk S y :=
  ((t.τ.H n).stalk S y).comp ((A.H n).base S t.f e)

variable {S}

lemma germMap_germ (e : y ≫ t.f = x) (n : ℕ)
    (M : S.Nhd x) (N : S.Nhd y) (g : N.U ⟶ M.U)
    (hg : g ≫ M.u = N.u ≫ t.f) (h : N.t ≫ g = M.t) (a) :
    t.germMap S e n ((A.H n).germ M a) = (B.H n).germ N ((t.cross g hg).H n a) := by
  rw [germMap, AddMonoidHom.comp_apply, Psh.base_germ _ _ e M N g hg h,
    cross, Cx.Hom.comp_H, H_res]
  exact (t.τ.H n).stalk_germ N _

lemma unit_germMap (n : ℕ) (a : (A.H n).stalk S x) :
    (unit A).germMap S (x := x) (y := x) rfl n a = a := by
  obtain ⟨M, b, rfl⟩ := (A.H n).exists_germ a
  erw [germMap_germ (unit A) _ _ M M (𝟙 _) rfl rfl, unit_cross, Cx.Hom.id_H]
  rfl

lemma germMap_congr {t' : A.Step B} (h : t = t')
    (e : y ≫ t.f = x) (n : ℕ) :
    t.germMap S e n = t'.germMap S (h ▸ e) n := by subst t'; rfl

lemma germMap_germMap (e : y ≫ t.f = x) (d : z ≫ s.f = y)
    (n : ℕ) (a : (A.H n).stalk S x) :
    s.germMap S d n (t.germMap S e n a) =
      (t.next s).germMap S (by change z ≫ s.f ≫ _ = _; rw [← Category.assoc, d, e]) n a := by
  obtain ⟨M, b, rfl⟩ := (A.H n).exists_germ a
  let N := M.pull t.f y e
  let L := N.pull s.f z d
  let g : N.U ⟶ M.U := pb.snd ..
  let h : L.U ⟶ N.U := pb.snd ..
  have hg : g ≫ M.u = N.u ≫ t.f := (pb.condition ..).symm
  have hh : h ≫ N.u = L.u ≫ s.f := (pb.condition ..).symm
  rw [t.germMap_germ e _ _ _ _ hg rfl, s.germMap_germ d _ _ _ _ hh rfl,
    (t.next s).germMap_germ _ _ M L (h ≫ g)
      (by rw [Category.assoc, hg, ← Category.assoc, hh]; rfl) rfl,
    ← t.cross_cross s _ hg _ hh, Cx.Hom.comp_H]
  rfl

variable {D : Coeff X}

/-- Morphism over a fixed space as a step. -/
@[instance_reducible]
def ofHom (f : A.Hom D) : A.Step D := ⟨𝟙 _, f⟩

lemma ofHom_cross (f : A.Hom D) (u : V ⟶ X) :
    (ofHom f).cross (𝟙 V) (u := u) (v := u) rfl = f.app u := by
  ext i a
  exact congrArg ((f.app u).f i) (A.res_id i a)

lemma ofHom_run (f : A.Hom D) : (ofHom f).run = f.atX := ofHom_cross _ _

lemma ofHom_germMap (f : A.Hom D) (n) :
    (ofHom f).germMap S (x := x) (y := x) rfl n = (f.H n).stalk S x := by
  ext a
  obtain ⟨M, b, rfl⟩ := (A.H n).exists_germ a
  rw [(ofHom f).germMap_germ _ _ M M (𝟙 _) rfl rfl, ofHom_cross, Psh.Hom.stalk_germ]
  rfl

lemma cross_change {t' : A.Step B} (h : t = t')
    {W : Spc} {u : V ⟶ X} {v : W ⟶ Y}
    (g : W ⟶ V) (e : g ≫ u = v ≫ t.f) :
    t.cross g e = t'.cross g (h ▸ e) := by subst t'; rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Step
