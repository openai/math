module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Film

/-!
# Calculus of Viewer squares

A square relates a change on sensor objects (a skip) with a change on
coefficient rings. It makes the `peer` operation natural. We include
composition and cancellation for building these squares from coherence
at a common base.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Viewer

open _root_.CategoryTheory CategoryTheory P2 Skip

universe h
variable {P Q N M R S : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} N]
   [Category.{h} M] [Category.{h} R] [Category.{h} S]
   [Preadditive P] [Preadditive Q] [Preadditive N] [Preadditive M]
   [Preadditive R] [Preadditive S]
variable {F : P ⥤ Q} {G : N ⥤ M} {H : R ⥤ S} [F.Additive] [G.Additive] [H.Additive]
variable {X : Obj P} {x : Q} {Y : Obj N} {y : M} {Z : Obj R} {z : S}
variable (r : Viewer F X x) (s : Viewer G Y y) (t : Viewer H Z z)
variable (u : Skip X Y) (v : Skip Y Z)
variable (A : Q ⥤ M) (B : M ⥤ S) [A.Additive] [B.Additive]

def Bridge (a : A.obj x ⟶ y) : Prop :=
  u ≫ₛ s.ray = r.ray ≫ₛ repSkip A a

def sendAcross (u : Skip X Y) (hu : u.Tight)
    (e : u.base ⋙ Obj.change G = Obj.change F ⋙ Obj.change A) : Viewer G Y (A.obj x) :=
  (r.extend u hu A G e).choose

lemma bridge_sendAcross (u : Skip X Y) (hu : u.Tight)
    (e : u.base ⋙ Obj.change G = Obj.change F ⋙ Obj.change A) :
    r.Bridge (r.sendAcross A u hu e) u A (𝟙 _) :=
  (r.extend u hu A G e).choose_spec

lemma bridge_here {X' : Obj P} {x' : Q} (r' : Viewer F X' x') (f : X ⟶ X') :
    r.Bridge r' (here f) (𝟭 Q) (r.peer r' f) :=
  (peer_eq ..).mp rfl

lemma bridge_id :
    r.Bridge r (here (𝟙 _)) (𝟭 Q) (𝟙 _) := by
  have := r.bridge_here r (𝟙 _)
  rwa [peer_id] at this

namespace Bridge

variable {r s t u v A B}
variable {a : A.obj x ⟶ y} {b : B.obj y ⟶ z}

lemma base (h : r.Bridge s u A a) :
    u.base ⋙ Obj.change G = Obj.change F ⋙ Obj.change A :=
  congrArg Skip.base h

lemma seq (h : r.Bridge s u A a) (g : s.Bridge t v B b) :
    r.Bridge t (u ≫ₛ v) (A ⋙ B) (B.map a ≫ b) := by
  rw [Bridge, Skip.assoc, g, reassoc h, repSkip_seq]

lemma seq_id {s : Viewer G Y (A.obj x)} (h : r.Bridge s u A (𝟙 _))
    {b : B.obj (A.obj x) ⟶ z} (g : s.Bridge t v B b) :
    r.Bridge t (u ≫ₛ v) (A ⋙ B) b := by
  have := h.seq g
  erw [B.map_id, Category.id_comp] at this
  exact this

lemma changeBase {A' : Q ⥤ M} [A'.Additive] {a' : A'.obj x ⟶ y}
    (h : r.Bridge s u A a) (e : A' = A) (w : (eqToHom e).app x ≫ a = a') :
    r.Bridge s u A' a' := by
  subst A' a'
  simpa

lemma cancel (h : r.Bridge s u A a) (hu : u.Tight)
    (e : v.base ⋙ Obj.change H = Obj.change G ⋙ Obj.change B)
    (g : r.Bridge t (u ≫ₛ v) (A ⋙ B) (B.map a ≫ b)) :
    s.Bridge t v B b := by
  apply hu.cancel e
  rw [← Skip.assoc, g, reassoc h, repSkip_seq]

lemma cancel_id {s : Viewer G Y (A.obj x)} {b : B.obj (A.obj x) ⟶ z}
    (h : r.Bridge s u A (𝟙 _)) (hu : u.Tight)
    (e : v.base ⋙ Obj.change H = Obj.change G ⋙ Obj.change B)
    (g : r.Bridge t (u ≫ₛ v) (A ⋙ B) b) :
    s.Bridge t v B b := by
  apply h.cancel hu e
  erw [B.map_id, Category.id_comp]
  exact g

lemma unique (h : r.Bridge s u A a) {a'} (g : r.Bridge s u A a') :
    a = a' := by
  rw [← repSkip_inj A]
  exact r.tight.cancel rfl (Eq.trans (Eq.symm h) g)

lemma unique_target (h : r.Bridge s u A a) (hu : u.Tight)
    {s' : Viewer G Y y} (g : r.Bridge s' u A a) : s = s' :=
  (RepBy.ray_inj G).mp (hu.cancel rfl (Eq.trans h (Eq.symm g)))


variable {X' : Obj P} {x' : Q} {Y' : Obj N} {y' : M}
variable {r' : Viewer F X' x'} {s' : Viewer G Y' y'} {u' : Skip X' Y'}
variable {a' : A.obj x' ⟶ y'} {f : X ⟶ X'} {g : Y ⟶ Y'}

lemma square (h : r.Bridge s u A a) (h' : r'.Bridge s' u' A a')
    (sq : here f ≫ₛ u' = u ≫ₛ here g) :
    A.map (r.peer r' f) ≫ a' = a ≫ s.peer s' g := by
  rw [← repSkip_square]
  refine r.tight.cancel rfl ?_
  rw [← repSkip_id, ← repSkip_id]
  rw [← reassoc (r.bridge_here r' f), ← reassoc h, ← h',
    ← s.bridge_here s' g, reassoc sq]

lemma square_id {s : Viewer G Y (A.obj x)} {s' : Viewer G Y' (A.obj x')}
    (h : r.Bridge s u A (𝟙 _)) (h' : r'.Bridge s' u' A (𝟙 _))
    (sq : here f ≫ₛ u' = u ≫ₛ here g) :
    s.peer s' g = A.map (r.peer r' f) := by
  simpa using (h.square h' sq).symm

end Bridge

lemma Bridge.lower
    {r : Viewer F X x} {s : Viewer G Y (A.obj x)}
    {D : Q ⥤ S} [D.Additive] {t : Viewer H Z (D.obj x)}
    {u : Skip X Y} {v : Skip Y Z}
    (h : r.Bridge s u A (𝟙 _)) (hu : u.Tight)
    (e : v.base ⋙ Obj.change H = Obj.change G ⋙ Obj.change B)
    (g : r.Bridge t (u ≫ₛ v) D (𝟙 _))
    (w : A ⋙ B = D) :
    s.Bridge t v B ((eqToHom w).app x) :=
  h.cancel_id hu e (g.changeBase w (Category.comp_id _))

lemma Bridge.lower_local
    {r : Viewer F X x} {s : Viewer G Y (A.obj x)}
    {D : Q ⥤ M} [D.Additive] {t : Viewer G Y (D.obj x)}
    {u : Skip X Y}
    (h : r.Bridge s u A (𝟙 _)) (hu : u.Tight)
    (g : r.Bridge t u D (𝟙 _))
    (w : A = D) :
    s.Bridge t (here (𝟙 _)) (𝟭 M) ((eqToHom w).app x) :=
  h.cancel_id hu rfl (by rw [Skip.seq_id]; exact g.changeBase w (Category.comp_id _))

end BSD.P4.Viewer

namespace BSD.Log.Raw

open _root_.CategoryTheory CategoryTheory

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]
variable {φ : R →+* S} {ψ : S →+* T} {ρ : R →+* T}

lemma cseq (h : ψ.comp φ = ρ) : baseChange φ ⋙ baseChange ψ = baseChange ρ :=
  congrArg baseChange h

variable (h : ψ.comp φ = ρ) {X Y : Raw R}

/-- Comparison isomorphism after successive changes of coefficients. -/
abbrev changeTriangle :
    baseChange φ ⋙ baseChange ψ ≅ baseChange ρ := eqToIso (cseq h)

lemma matrix_cseq_iff
    (f : (baseChange ψ).obj ((baseChange φ).obj X) ⟶
      (baseChange ψ).obj ((baseChange φ).obj Y))
    (g : (baseChange ρ).obj X ⟶ (baseChange ρ).obj Y) :
    f.matrix = g.matrix ↔
      f ≫ (eqToHom (cseq h)).app Y =
      (eqToHom (cseq h)).app X ≫ g := by
  subst ρ
  change f.matrix = g.matrix ↔ f ≫ 𝟙 _ = 𝟙 _ ≫ g
  erw [Category.comp_id, Category.id_comp]
  exact ⟨Proj.Hom.ext_matrix,fun h => by cases h; rfl⟩

lemma matrix_cseq_map_iff
    (f : (baseChange φ).obj X ⟶ (baseChange φ).obj Y)
    (g : (baseChange ρ).obj X ⟶ (baseChange ρ).obj Y) :
    g.matrix = f.matrix.map ψ ↔
      (baseChange ψ).map f ≫ (eqToHom (cseq h)).app Y =
      (eqToHom (cseq h)).app X ≫ g :=
  eq_comm.trans (matrix_cseq_iff h ((baseChange ψ).map f) g)

end BSD.Log.Raw

namespace BSD.P2.Txn

open _root_.CategoryTheory CategoryTheory Skip SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
variable {σ : TMap T U} {τ : TMap U V}
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}

/-- Uncasted skip. -/
abbrev stamp (A : Txn F σ X Y) (x) : Skip ((Γ X).obj x) ((Γ Y).obj (σ x)) :=
  Skip.mk F (A.app x).hom

lemma tight_stamp (A : Txn F σ X Y) (x) : (A.stamp x).Tight :=
  inferInstanceAs (IsIso (A.app x).hom)

lemma Same.stamp_seq {A : Txn F σ X Y} {B : Txn G τ Y Z} {L : Txn H (σ.trans τ) X Z}
    (h : (A.trans B).Same L) (x) :
    A.stamp x ≫ₛ B.stamp (σ x) = L.stamp x := by cases h; rfl

end BSD.P2.Txn

end OAI.NumberTheory.BirchSwinnertonDyer
