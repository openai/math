module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Entrywise

/-!
# Compatible bases for a change of coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Log

variable {R R' : Type*} [Ring R] [Ring R']
variable {φ : R →+* R'}
variable {I : Type} {L : Plot R} {L' : Plot R'} {b : Budget I}

theorem PlotHom.good_of_entrywise (F : PlotHom L L') {m n m' n' : I → Shape}
    {a : CMat R m n} {a' : CMat R' m' n'} (hg : L.Good b a)
    (h : ∀ i, Entrywise F.f (a i) (a' i)) :
    L'.Good b a' := by
  cases funext fun i => (h i).row
  cases funext fun i => (h i).col
  exact (F.map_good hg).congr fun i => (h i).eq

namespace Presentation
variable {X Y : Raw R} {X' Y' : Raw R'}

structure Sent (φ : R →+* R') (p : Presentation X) (p' : Presentation X') : Prop where
  i : Raw.Sent φ p.i p'.i
  p : Raw.Sent φ p.p p'.p

namespace Sent
variable {p : Presentation X} {p' : Presentation X'} {q : Presentation Y} {q' : Presentation Y'}

theorem raw (h : Sent φ p p') : Raw.Sent φ (𝟙 X) (𝟙 X') := by
  rw [← p.ip, ← p'.ip]
  exact h.i.comp h.p

theorem graph (φ : R →+* R') (p : Presentation X) : Sent φ p (p.baseChange φ) :=
  ⟨Entrywise.graph φ p.i.matrix, Entrywise.graph φ p.p.matrix⟩

theorem taut (h : Raw.Sent φ (𝟙 X) (𝟙 X')) : Sent φ (taut X) (taut X') :=
  ⟨h.matrix,h.matrix⟩

theorem encode (hp : Sent φ p p') (hq : Sent φ q q')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : Raw.Sent φ f f') :
    Entrywise φ (p.encode q f) (p'.encode q' f') :=
  (hp.p.comp (h.comp hq.i)).matrix

end Sent
end Presentation


namespace VP
variable {S : I → Subring R} {S' : I → Subring R'}

variable {X Y Z : VP L b S} {X' Y' Z' : VP L' b S'}

def Sent (φ : R →+* R') (f : X ⟶ Y) (f' : X' ⟶ Y') : Prop :=
  ∀ i, Raw.Sent φ (f.raw i) (f'.raw i)

namespace Sent

variable {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

theorem unique (hf : Sent φ f f') (hg : Sent φ g g') (e : f = g) : f' = g' := by
  cases e
  exact Hom.ext fun i => (hf i).unique (hg i) rfl

theorem comp {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hf : Sent φ f f') (hg : Sent φ g g') :
    Sent φ (f ≫ g) (f' ≫ g') :=
  fun i => (hf i).comp (hg i)

theorem graph (F : PlotHom L L') (hs : ∀ i x, x ∈ S i → F.f x ∈ S' i) (f : X ⟶ Y) :
    Sent F.f f ((F.vp hs).map f) :=
  fun i => Raw.Sent.graph _ (f.raw i)

end Sent

/-- There are licensed presentations corresponding on projectors and
both arrows along a coefficient map. -/
def Based (F : PlotHom L L') (X : VP L b S) (X' : VP L' b S') : Prop :=
  ∃ p, X.Licensed p ∧ ∃ p', X'.Licensed p' ∧ ∀ i, Presentation.Sent F.f (p i) (p' i)

namespace Based
variable {F : PlotHom L L'}

theorem sent (hx : Based F X X') : Sent F.f (𝟙 X) (𝟙 X') :=
  let ⟨_,_,_,_,h⟩ := hx
  fun i => (h i).raw

theorem raw (hx : Based F X X') (i : I) : Raw.Sent F.f (𝟙 (X.raw i)) (𝟙 (X'.raw i)) :=
  hx.sent i

theorem graph (F : PlotHom L L') (hs : ∀ i x, x ∈ S i → F.f x ∈ S' i) (X : VP L b S) :
    Based F X ((F.vp hs).obj X) :=
  let ⟨_,p⟩ := X.has
  ⟨_,p,_,F.licensed hs p, fun _ => Presentation.Sent.graph ..⟩

theorem concrete (hx : X.IsConcrete) (hx' : X'.IsConcrete)
    (h : ∀ i, Raw.Sent F.f (𝟙 (X.raw i)) (𝟙 (X'.raw i))) :
    Based F X X' :=
  ⟨_,hx,_,hx',fun i => Presentation.Sent.taut (h i)⟩

theorem free (F : PlotHom L L') (S : I → Subring R) (S' : I → Subring R')
    (m : I → Shape) (h : b.Fits m) :
    Based F (free L S m h) (free L' S' m h) :=
  concrete (free_isConcrete ..) (free_isConcrete ..) (fun i => Entrywise.one F.f (m i))

theorem good (hx : Based F X X') (hy : Based F Y Y')
    {f : ∀ i, X.raw i ⟶ Y.raw i} {f' : ∀ i, X'.raw i ⟶ Y'.raw i}
    (h : Good X Y f) (hf : ∀ i, Raw.Sent F.f (f i) (f' i)) :
    Good X' Y' f' :=
  let ⟨_,p,_,p',x⟩ := hx
  let ⟨_,q,_,q',y⟩ := hy
  Good.test p' q' (F.good_of_entrywise (h p q) (fun i => (x i).encode (y i) (hf i)))

variable (hx : Based F X X') (hy : Based F Y Y')
variable (hs : ∀ i x, x ∈ S i → F.f x ∈ S' i)
include hx hy hs

/-- Strict coefficientwise transport. -/
@[instance_reducible]
def castMap (f : X ⟶ Y) : X' ⟶ Y' where
  raw i := Raw.Sent.castMap (hx.raw i) (hy.raw i) (f.raw i)
  over i := (Raw.Sent.ofCastMap ..).over (hs i) (f.over i)
  good := hx.good hy f.good (fun _ => Raw.Sent.ofCastMap ..)

theorem ofCastMap (f : X ⟶ Y) : Sent F.f f (castMap hx hy hs f) :=
  fun i => Raw.Sent.ofCastMap (hx.raw i) (hy.raw i) (f.raw i)

theorem iso {f : X ⟶ Y} [IsIso f] {f' : X' ⟶ Y'} (hf : Sent F.f f f') : IsIso f' :=
  ⟨castMap hy hx hs (inv f),
    (hf.comp (ofCastMap _ _ _ _)).unique hx.sent (IsIso.hom_inv_id f),
    ((ofCastMap _ _ _ _).comp hf).unique hy.sent (IsIso.inv_hom_id f)⟩

instance (f : X ⟶ Y) [IsIso f] : IsIso (castMap hx hy hs f) :=
  hx.iso hy hs (ofCastMap _ _ _ _)

omit hy

/-- Identification with the base change. -/
@[instance_reducible]
def comparison : X' ≅ (F.vp hs).obj X where
  hom := hx.castMap (graph F hs X) hs (𝟙 X)
  inv := (graph F hs X).castMap hx hs (𝟙 X)
  hom_inv_id := ((ofCastMap _ _ _ _).comp (ofCastMap _ _ _ _)).unique hx.sent (Category.id_comp _)
  inv_hom_id :=
    ((ofCastMap _ _ _ _).comp (ofCastMap _ _ _ _)).unique (graph F hs X).sent (Category.id_comp _)

theorem comparison_sent : Sent F.f (𝟙 X) (hx.comparison hs).hom :=
  ofCastMap hx (graph F hs X) hs _

include hy in
@[reassoc]
theorem naturality {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : Sent F.f f f') :
    f' ≫ (hy.comparison hs).hom = (hx.comparison hs).hom ≫ (F.vp hs).map f :=
  (hf.comp (hy.comparison_sent hs)).unique
    ((hx.comparison_sent hs).comp (Sent.graph F hs f)) (by simp)

end Based
end VP
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
