module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DMat.Biprod

/-!
# Cone decompositions of diagrams

`ConeView f K` exhibits `K` as a mapping cone of `f : D ⟶ᵈ E`.
It has a specified underlying graded biproduct decomposition into D (shifted)
and E. We provide general manipulation (e.g. maps out of K), avoiding
dependence on any concrete presentation of K. This is useful also for comparing
other constructions to standard cones.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

namespace Dia

variable {D E K L : Dia C} {k l m n : ℤ}
variable {D' E' K' D'' E'' K'' : Dia C}
  {f : D ⟶ᵈ E} {f' : D' ⟶ᵈ E'} {f'' : D'' ⟶ᵈ E''}

structure ConeView {D E : Dia C} (f : D ⟶ᵈ E) (K : Dia C)
    extends DMat.Biprod D.X E.X K.X where
  inl_deg : inl.Deg D.deg K.deg (-1)
  inr_deg : inr.Deg E.deg K.deg 0
  fst_deg : fst.Deg K.deg D.deg 1
  snd_deg : snd.Deg K.deg E.deg 0
  inl_δ : inl ≫ₘ K.δ = -(D.δ ≫ₘ inl) + f.mat ≫ₘ inr
  inr_δ : inr ≫ₘ K.δ = E.δ ≫ₘ inr

namespace ConeView

open DMat

/-- Checking square-zero on a candidate cone. -/
lemma square_zero {I : Type} {X : I → C} (f : D ⟶ᵈ E)
    (b : Biprod D.X E.X X) {d : DMat X X}
    (l : b.inl ≫ₘ d = -(D.δ ≫ₘ b.inl) + f.mat ≫ₘ b.inr)
    (r : b.inr ≫ₘ d = E.δ ≫ₘ b.inr) : d ≫ₘ d = 0 := by
  apply b.ext
  · rw [after l]
    simp [l, r, after D.δδ, after f.closed₀]
  · rw [after r]
    simp [r, after E.δδ]

variable (b : ConeView f K)

lemma δ_fst : K.δ ≫ₘ b.fst = -(b.fst ≫ₘ D.δ) := by
  apply b.toBiprod.ext
  · rw [after b.inl_δ]; simp
  · rw [after b.inr_δ]; simp

lemma δ_snd : K.δ ≫ₘ b.snd = b.fst ≫ₘ f.mat + b.snd ≫ₘ E.δ := by
  apply b.toBiprod.ext
  · rw [after b.inl_δ]; simp
  · rw [after b.inr_δ]; simp

/-- The inclusion of E into the cone. -/
@[instance_reducible] def ι : E ⟶ᵈ K :=
  .mk₀ b.inr b.inr_deg b.inr_δ.symm

/-- The projection of the cone onto D, degree one. -/
@[instance_reducible] def π : K.Hom D 1 where
  mat := b.fst
  deg := b.fst_deg
  closed := by simp [b.δ_fst]

@[simp] lemma mat_ι : b.ι.mat = b.inr := rfl
@[simp] lemma mat_π : b.π.mat = b.fst := rfl

@[simp] lemma ι_π : b.π.pre b.ι = 0 := Hom.ext b.inr_fst

lemma hom_ext {x y : K.Hom L k}
    (h : b.inl ≫ₘ x.mat = b.inl ≫ₘ y.mat) (g : b.inr ≫ₘ x.mat = b.inr ≫ₘ y.mat) :
    x = y :=
  Hom.ext (b.toBiprod.ext h g)

/-- Map out of the cone from two rows satisfying the chain condition. -/
def desc (x : DMat D.X L.X) (y : E.Hom L k) (deg : x.Deg D.deg L.deg (k-1))
    (closed : -(D.δ ≫ₘ x) + f.mat ≫ₘ y.mat = sg k • x ≫ₘ L.δ) :
    K.Hom L k where
  mat := b.toBiprod.descend x y.mat
  deg := b.toBiprod.deg_descend b.fst_deg b.snd_deg deg (by simpa using y.deg)
  closed := by
    apply b.toBiprod.ext
    · rw [after b.inl_δ]
      simpa [after (b.toBiprod.inl_descend x y.mat)] using closed
    · rw [after b.inr_δ]
      simpa [after (b.toBiprod.inr_descend x y.mat)] using y.closed

@[simp] lemma inl_desc (x : DMat D.X L.X) (y : E.Hom L k) (deg closed) :
    b.inl ≫ₘ (b.desc x y deg closed).mat = x :=
  b.toBiprod.inl_descend ..

@[simp] lemma inr_desc (x : DMat D.X L.X) (y : E.Hom L k) (deg closed) :
    b.inr ≫ₘ (b.desc x y deg closed).mat = y.mat :=
  b.toBiprod.inr_descend ..

/-- Map into a cone from components satisfying the chain condition. -/
def into (x : L.Hom D (k+1)) (y : DMat L.X E.X) (deg : y.Deg L.deg E.deg k)
    (closed : L.δ ≫ₘ y = sg k • (x.mat ≫ₘ f.mat + y ≫ₘ E.δ)) :
    L.Hom K k where
  mat := b.toBiprod.lift x.mat y
  deg := b.toBiprod.deg_lift b.inl_deg b.inr_deg (by simpa using x.deg) (by simpa)
  closed := by
    apply b.toBiprod.ext'
    · simpa [b.δ_fst, after (b.toBiprod.lift_fst x.mat y)] using x.closed
    · simpa [b.δ_snd, after (b.toBiprod.lift_fst x.mat y),
        after (b.toBiprod.lift_snd x.mat y)] using closed

@[simp] lemma into_fst (x : L.Hom D (k+1)) (y : DMat L.X E.X) (deg closed) :
    (b.into x y deg closed).mat ≫ₘ b.fst = x.mat :=
  b.toBiprod.lift_fst ..

@[simp] lemma into_snd (x : L.Hom D (k+1)) (y : DMat L.X E.X) (deg closed) :
    (b.into x y deg closed).mat ≫ₘ b.snd = y :=
  b.toBiprod.lift_snd ..

section Square

variable (c : ConeView f' K')
  (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f')

/-- Map cones by a commuting square. -/
def square (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f') :
    K ⟶ᵈ K' :=
  b.desc (x.mat ≫ₘ c.inl) (y ≫ᵈ c.ι) (x.deg.seq c.inl_deg) (by
    have h : f.mat ≫ₘ y.mat = x.mat ≫ₘ f'.mat := congrArg Hom.mat sq
    simp [c.inl_δ, after x.closed₀, after h])

lemma mat_square :
    (b.square c x y sq).mat = b.toBiprod.block c.toBiprod x.mat y.mat := rfl

@[simp] lemma inl_square : b.inl ≫ₘ (b.square c x y sq).mat = x.mat ≫ₘ c.inl :=
  b.toBiprod.inl_block ..

@[simp] lemma square_fst : (b.square c x y sq).mat ≫ₘ c.fst = b.fst ≫ₘ x.mat :=
  b.toBiprod.block_fst ..

@[simp] lemma inr_square : b.inr ≫ₘ (b.square c x y sq).mat = y.mat ≫ₘ c.inr :=
  b.toBiprod.inr_block ..

@[simp] lemma square_snd : (b.square c x y sq).mat ≫ₘ c.snd = b.snd ≫ₘ y.mat :=
  b.toBiprod.block_snd ..

lemma ι_square : b.ι ≫ᵈ b.square c x y sq = y ≫ᵈ c.ι :=
  Hom.ext (b.inr_square ..)

lemma square_π : c.π.pre (b.square c x y sq) = b.π ≫ᵈ x :=
  Hom.ext (b.square_fst ..)

lemma square_id (h) : b.square b D.id E.id h = K.id := by
  apply b.hom_ext <;> simp

lemma square_square (d : ConeView f'' K'') (x' : D' ⟶ᵈ D'') (y' : E' ⟶ᵈ E'')
    (sq' : f' ≫ᵈ y' = x' ≫ᵈ f'') :
    b.square c x y sq ≫ᵈ c.square d x' y' sq' =
      b.square d (x ≫ᵈ x') (y ≫ᵈ y') (by rw [← Hom.post_assoc, sq]; simp [sq']) := by
  apply b.hom_ext
  · simp [after (b.inl_square c x y sq)]
  · simp [after (b.inr_square c x y sq)]

end Square

lemma inv_square (x : D.Iso D') (y : E.Iso E') (sq : f ≫ᵈ y.hom = x.hom ≫ᵈ f') :
    f' ≫ᵈ y.inv = x.inv ≫ᵈ f := by
  rw [← x.inv_hom_assoc (f' ≫ᵈ y.inv), ← Hom.post_assoc x.hom, ← sq]; simp

def squareIso (c : ConeView f' K') (x : D.Iso D') (y : E.Iso E')
    (sq : f ≫ᵈ y.hom = x.hom ≫ᵈ f') : K.Iso K' where
  hom := b.square c x.hom y.hom sq
  inv := c.square b x.inv y.inv (inv_square x y sq)
  hom_inv := by rw [square_square]; simp [square_id]
  inv_hom := by rw [square_square]; simp [square_id]

/-- Any two cones of the same map are canonically isomorphic. -/
def iso (c : ConeView f L) : K.Iso L :=
  b.squareIso c (.refl D) (.refl E) (by simp)

lemma hom_iso (c : ConeView f L) :
    (b.iso c).hom = b.square c D.id E.id (by simp) := rfl

@[simp] lemma inv_iso (c : ConeView f L) : (b.iso c).inv = (c.iso b).hom := rfl

@[simp] lemma inl_iso (c : ConeView f L) : b.inl ≫ₘ (b.iso c).hom.mat = c.inl := by
  simp [hom_iso]

@[simp] lemma iso_fst (c : ConeView f L) : (b.iso c).hom.mat ≫ₘ c.fst = b.fst := by
  simp [hom_iso]

@[simp] lemma inr_iso (c : ConeView f L) : b.inr ≫ₘ (b.iso c).hom.mat = c.inr := by
  simp [hom_iso]

@[simp] lemma iso_snd (c : ConeView f L) : (b.iso c).hom.mat ≫ₘ c.snd = b.snd := by
  simp [hom_iso]

@[simp] lemma ι_iso (c : ConeView f L) : b.ι ≫ᵈ (b.iso c).hom = c.ι :=
  Hom.ext (b.inr_iso c)

@[simp] lemma iso_π (c : ConeView f L) : c.π.pre (b.iso c).hom = b.π :=
  Hom.ext (b.iso_fst c)

section Map

variable (F : C ⥤ C')

/-- Cone decompositions are preserved by all functors. -/
@[instance_reducible] def map : ConeView (f.map F) (K.map F) where
  toBiprod := b.toBiprod.map F
  inl_deg := b.inl_deg.map F
  inr_deg := b.inr_deg.map F
  fst_deg := b.fst_deg.map F
  snd_deg := b.snd_deg.map F
  inl_δ := by
    simpa only [DMat.map_seq, DMat.map_add, DMat.map_neg] using! congrArg (fun m => DMat.map m F) b.inl_δ
  inr_δ := by
    simpa only [DMat.map_seq] using! congrArg (fun m => DMat.map m F) b.inr_δ

lemma map_ι : b.ι.map F = (b.map F).ι := rfl
lemma map_π : b.π.map F = (b.map F).π := rfl

lemma map_square (c : ConeView f' K')
    (x : D ⟶ᵈ D') (y : E ⟶ᵈ E') (sq : f ≫ᵈ y = x ≫ᵈ f') :
    (b.square c x y sq).map F =
      (b.map F).square (c.map F) (x.map F) (y.map F)
        (by rw [← Hom.map_post, ← Hom.map_post, sq]) := by
  apply (b.map F).hom_ext
  · rw [inl_square]
    simpa only [DMat.map_seq] using!
      congrArg (fun m => DMat.map m F) (b.inl_square c x y sq)
  · rw [inr_square]
    simpa only [DMat.map_seq] using!
      congrArg (fun m => DMat.map m F) (b.inr_square c x y sq)

end Map
end ConeView
end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
