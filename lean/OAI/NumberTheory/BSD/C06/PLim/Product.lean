module

public import OAI.NumberTheory.BSD.C06.PLim.XP
public import OAI.NumberTheory.BSD.C06.PLim.Cogen
public import OAI.NumberTheory.BSD.C06.XP.Density
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.Cat.NaryBasic

/-!
# Links for external products

Given linked inputs and XP witnesses, construct an output module link,
compatible with the XP structure (and unique as such).

Existence uses density for the split bundles on the product. For an
arbitrary arity (including zero) we can use an extra hypothesis of
linearity on the outputs for compatible scalars.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

open BSD BSD.AG BSD.LexMod

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal] {T : LexChart}

section nary

variable {κ : Type} [Finite κ] {S : κ → LexChart} {p : ∀ j, AG.Hom T.X (S j).X}
variable {F : ∀ j i, LexMod (S j) (C i)} {f : ∀ j, LexMod (S j) D}
variable {G : ∀ i, LexMod T (C i)} {g : LexMod T D}

variable (X : ∀ i, XP p (fun j => F j i) (G i))

include X in
theorem LAdm.xp [P.Exact] (h : SplitCogen p)
    (a : ∀ j, P.LAdm (F j)) : P.LAdm G :=
  .of_cogen (h.cogen S T) fun U =>
    P.adm_iso (P.adm_tensor (fun j => a j (U j))) fun i => ((X i).iso U).symm

namespace LLink

section
variable [LexCogenAPI] {X} {x : XP p f g}
variable {l : ∀ j, P.LLink (F j) (f j)} {m : P.LLink G g}

theorem relXP.link_unique (h : SplitCogen p) {m' : P.LLink G g}
    (r : relXP l m X x) (r' : relXP l m' X x) : m = m' :=
  eq_of_rel_id <| .of_cogen (h.cogen S T) fun U =>
    (r' U).hom.of_comp_injective (x.iso U).injective (r U).hom

variable {F' : ∀ j i, LexMod (S j) (C i)} {f' : ∀ j, LexMod (S j) D}
variable {G' : ∀ i, LexMod T (C i)} {g' : LexMod T D}
variable {l' : ∀ j, P.LLink (F' j) (f' j)} {m' : P.LLink G' g'}

theorem relXP.isMap_iff (h : SplitCogen p)
    {X' x'} (r : relXP l m X x) (r' : relXP l' m' X' x')
    {A : ∀ j i, (F j i).Hom (F' j i)} {a : ∀ j, (f j).Hom (f' j)}
    (ha : ∀ j, (l j).relHom (l' j) (A j) (a j)) {B b}
    (e : ∀ i, (X i).IsMap (X' i) (fun j => A j i) (B i)) :
    x.IsMap x' a b ↔ m.relHom m' B b := by
  refine ⟨fun k => .of_cogen (h.cogen S T) fun U => ?_, fun v => r.isMap r' ha v e⟩
  apply (r' U).hom.of_comp_injective (x'.iso U).injective
  rw [k U]
  exact ((Link.rel_tensor fun j => ha j (U j)).comp (r U).hom).congr fun i => (e i U).symm

end

variable [LexCogenAPI] [P.Exact]

private theorem xp_aux (l : ∀ j, P.LLink (F j) (f j))
    (x : XP p f g) (cog : SplitCogen p)
    (d : ∀ g', P.LLink G g' → DenseFor p g' g) :
    ∃ m, relXP l m X x := by
  obtain ⟨g', ⟨m'⟩⟩ := P.has_llink (LAdm.xp X cog (fun j => (l j).adm))
  let z := mapXP l m' X
  refine ⟨_, (relMapXP l m' X).relink x (z.compare x (d g' m')) ?_⟩
  intro U
  exact (z.isMap_compare x (d g' m') U).trans (by simp [z])

variable {X}

theorem xp_exists (l : ∀ j, P.LLink (F j) (f j))
    (d : SplitDense p) (X : ∀ i, XP p (fun j => F j i) (G i)) (x : XP p f g) :
    ∃ m, relXP l m X x :=
  xp_aux X l x d.toSplitCogen fun _ _ => d.denseFor

noncomputable def xp (l : ∀ j, P.LLink (F j) (f j))
    (d : SplitDense p) (X : ∀ i, XP p (fun j => F j i) (G i)) (x : XP p f g) :
    P.LLink G g :=
  (xp_exists l d X x).choose

theorem rel_xp (l : ∀ j, P.LLink (F j) (f j))
    (d : SplitDense p) (X : ∀ i, XP p (fun j => F j i) (G i)) (x : XP p f g) :
    relXP l (xp l d X x) X x :=
  (xp_exists l d X x).choose_spec

variable {K : Type} [CommRing K] [Over K T.X] [∀ j, Over K (S j).X]
variable {σ : ∀ i, (C i).Scalars K} {τ : D.Scalars K}
variable (l : ∀ j, P.LLink (F j) (f j))
variable (w : ProductOK K p) (h : P.Linear σ τ)
variable (Y : ∀ i, XP p (fun j => F j i) (G i)) (y : XP p f g)
variable (a : ∀ i, (G i).IsLinear (σ i)) (b : g.IsLinear τ)

include w h a b in
theorem xpLinear_exists : ∃ m, relXP l m Y y :=
  xp_aux Y l y w.cogen fun _ m =>
    w.denseFor (m.isLinear h a) b

def xpLinear : P.LLink G g := (xpLinear_exists l w h Y y a b).choose

theorem rel_xpLinear : relXP l (xpLinear l w h Y y a b) Y y :=
  (xpLinear_exists l w h Y y a b).choose_spec

end LLink
end nary

section binary

variable {S₁ S₂ : LexChart} {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
variable {F : ∀ i, LexMod S₁ (C i)} {f : LexMod S₁ D}
variable {G : ∀ i, LexMod S₂ (C i)} {g : LexMod S₂ D}
variable {H : ∀ i, LexMod T (C i)} {h : LexMod T D}

theorem LAdm.xp₂ [P.Exact] (cog : SplitCogen₂ p q)
    (a : P.LAdm F) (b : P.LAdm G)
    (X : ∀ i, XP₂ p q (F i) (G i) (H i)) : P.LAdm H :=
  .of_cogen (cog.cogen S₁ S₂ T) fun UV =>
    P.adm_iso (P.adm_tens (a UV.1) (b UV.2)) fun i => ((X i).iso UV.1 UV.2).symm

namespace LLink

variable (l : P.LLink F f) (m : P.LLink G g)

section
variable [LexCogenAPI] {l m} {n : P.LLink H h}

theorem relXP₂.link_unique (cog : SplitCogen₂ p q) {n' : P.LLink H h}
    {X : ∀ i, XP₂ p q (F i) (G i) (H i)} {x : XP₂ p q f g h}
    (r : l.relXP₂ m n X x) (r' : l.relXP₂ m n' X x) : n = n' :=
  eq_of_rel_id <| .of_cogen (cog.cogen S₁ S₂ T) fun UV =>
    (r' UV.1 UV.2).hom.of_comp_injective (x.iso UV.1 UV.2).injective (r UV.1 UV.2).hom

variable {F' : ∀ i, LexMod S₁ (C i)} {f' : LexMod S₁ D}
variable {G' : ∀ i, LexMod S₂ (C i)} {g' : LexMod S₂ D}
variable {H' : ∀ i, LexMod T (C i)} {h' : LexMod T D}
variable {l' : P.LLink F' f'} {m' : P.LLink G' g'} {n' : P.LLink H' h'}

theorem relXP₂.isMap_iff (cog : SplitCogen₂ p q)
    {X : ∀ i, XP₂ p q (F i) (G i) (H i)} {x : XP₂ p q f g h}
    {X' : ∀ i, XP₂ p q (F' i) (G' i) (H' i)} {x' : XP₂ p q f' g' h'}
    (r : l.relXP₂ m n X x) (r' : l'.relXP₂ m' n' X' x')
    {A a} (ha : l.relHom l' A a) {B b} (hb : m.relHom m' B b) {C c}
    (e : ∀ i, (X i).IsMap (X' i) (A i) (B i) (C i)) :
    x.IsMap x' a b c ↔ n.relHom n' C c := by
  refine ⟨fun k => .of_cogen (cog.cogen S₁ S₂ T) ?_, fun v => r.isMap r' ha hb v e⟩
  rintro ⟨U,V⟩
  apply (r' U V).hom.of_comp_injective (x'.iso U V).injective
  rw [k U V]
  exact (((ha U).tens (hb V)).comp (r U V).hom).congr fun i => (e i U V).symm

end

variable [LexCogenAPI] [P.Exact] (d : SplitDense₂ p q)
variable (X : ∀ i, XP₂ p q (F i) (G i) (H i)) (x : XP₂ p q f g h)

include d in
theorem xp₂_exists : ∃ n, l.relXP₂ m n X x := by
  obtain ⟨h',⟨n'⟩⟩ := P.has_llink (LAdm.xp₂ d.toSplitCogen₂ l.adm m.adm X)
  let z := l.mapXP₂ m n' X
  refine ⟨_, (relMapXP₂ l m n' X).relink x (z.compare x d) ?_⟩
  intro U V
  exact (z.isMap_compare x d U V).trans (by simp [z])

def xp₂ : P.LLink H h := (l.xp₂_exists m d X x).choose

theorem rel_xp₂ : l.relXP₂ m (l.xp₂ m d X x) X x :=
  (l.xp₂_exists m d X x).choose_spec

end LLink
end binary
end OAI.NumberTheory.ShaFiniteness.Stage.Transport
