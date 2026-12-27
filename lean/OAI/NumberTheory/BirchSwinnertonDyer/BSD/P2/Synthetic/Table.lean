module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Labels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistRestrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]
    [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

/-- Mixed rectangle system. -/
structure Mixed [Fintype I] (u : I → Label W) where
  R : ChDiagram (Divisor I) (Ind C)
  stat : Stat R (∏ i, (u i).factor)
  rect : mix u ⋙ Ind.yoneda ≅ rectangle I ⋙ H0 R

def Mixed.ofSystem [Fintype I] [Length.Complete C] (h : Ready W f) (S : System W f I) :
    Mixed (fun _ : I => h.top) where
  R := S.R
  stat := by simpa [Ready.top] using S.stat
  rect := S.rect

/-- Coefficient inclusion lifted with SES quotient a frame. -/
structure HasQuotient {R S : ChDiagram (Divisor I) (Ind C)} (a : R ⟶ S) where
  Q : ChDiagram (Divisor I) (Ind C)
  b : S ⟶ Q
  zero : a ≫ b = 0
  exact : (ShortComplex.mk _ _ zero).ShortExact
  frame : IsFrame 0 0 FrameRule Q

/-- Compatible family as the labels vary on a single axis set. -/
structure Menu (W : Wire C) (I : Type) [Fintype I] where
  sys (u : I → Label W) : Mixed u
  map {u v : I → Label W} (h : u ≤ v) : (sys u).R ⟶ (sys v).R
  id (u) : map (le_refl u) = 𝟙 _
  comp {u v w} (h : u ≤ v) (g : v ≤ w) : map h ≫ map g = map (h.trans g)
  compat {u v} (h : u ≤ v) (p : I → Pole) :
    ((sys u).rect.app p).hom ≫ HomologicalComplex.homologyMap
        ((map h).app (.rectangle p)) 0 =
      Ind.yoneda.map (mixTo h p) ≫ ((sys v).rect.app p).hom
  quotient {u v} (h : u ≤ v) : Nonempty (HasQuotient (map h))

abbrev WideD (I : Type) := WideTwist Pole Seam (0 : I → ℝ)
abbrev ref (I : Type) : I → Pole := fun _ => Pole.H
def first (I : Type) : WideD I :=
  ⟨.rectangle (ref I), (Twist.wide_rectangle _).mpr
    (fun _ => by change 0 ≤ Pole.H.width; simp)⟩

/-- Wide sections representing H⁰, including identification at the reference
rectangle with the tensor coefficient. -/
structure Serving [Fintype I] {u : I → Label W} (S : Mixed u) where
  V : WideD I ⥤ C
  iso : V ⋙ Ind.yoneda ≅ H0wide 0 S.R
  unit : (mix u).obj (ref I) ≅ V.obj (first I)
  compat : Ind.yoneda.mapIso unit ≪≫ iso.app (first I) = S.rect.app (ref I)

variable (e : (I ⊕ J) ≃ K)
abbrev lhs : I ↪ K := Function.Embedding.inl.trans e.toEmbedding
abbrev rhs : J ↪ K := Function.Embedding.inr.trans e.toEmbedding

structure ApartOn (D : WideD K) : Prop where
  zero (i : I) (j : J) : D.val.seam (lhs e i) (rhs e j) = 0
  left : (D.val.restrict (lhs e)).Wide
  right : (D.val.restrict (rhs e)).Wide

lemma ApartOn.base : ApartOn e (first K) :=
  ⟨fun _ _ => rfl, (first I).2, (first J).2⟩

variable {e} in
abbrev ApartOn.leftMap {D E} (h : ApartOn e D) (g : ApartOn e E) (i : D ⟶ E) :
    (⟨_, h.left⟩ : WideD I) ⟶ ⟨_, g.left⟩ :=
  homOfLE (by exact Twist.restrict_mono _ i.le)

variable {e} in
abbrev ApartOn.rightMap {D E} (h : ApartOn e D) (g : ApartOn e E) (i : D ⟶ E) :
    (⟨_, h.right⟩ : WideD J) ⟶ ⟨_, g.right⟩ :=
  homOfLE (by exact Twist.restrict_mono _ i.le)

/-- Binary exterior product of wide sections, normalized at the reference rectangle. -/
structure External [Fintype I] [Fintype J] [Fintype K] [SymmetricCategory C]
    {u : K → Label W} {S : Mixed u} {L : Mixed (u ∘ lhs e)} {R : Mixed (u ∘ rhs e)}
    (s : Serving S) (l : Serving L) (r : Serving R) where
  iso (D) (h : ApartOn e D) : s.V.obj D ≅ l.V.obj ⟨_, h.left⟩ ⊗ r.V.obj ⟨_, h.right⟩
  natural {D E} (h : ApartOn e D) (g : ApartOn e E) (i : D ⟶ E) :
    s.V.map i ≫ (iso E g).hom = (iso D h).hom ≫
      (l.V.map (h.leftMap g i) ⊗ₘ r.V.map (h.rightMap g i))
  unit : s.unit ≪≫ iso _ (.base e) =
    tensorPi.byTwo e (fun k => (u k).wire.obj Pole.H) ≪≫ (l.unit ⊗ᵢ r.unit)

/-- Compatible mixed systems and exterior products, on finite windows of axes. -/
structure Table [SymmetricCategory C] (W : Wire C) (A : Type) where
  menu {I : Type} [Fintype I] (k : I ↪ A) : Menu W I
  serve {I : Type} [Fintype I] (k : I ↪ A) (u) : Serving ((menu k).sys u)
  split {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (e : (I ⊕ J) ≃ K) (k : K ↪ A) (u) :
    External e (serve k u) (serve ((lhs e).trans k) (u ∘ lhs e))
      (serve ((rhs e).trans k) (u ∘ rhs e))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
