module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.AW.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Seat

/-!
# Interpreting generic bar syntax
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.AW
open CategoryTheory ProdCat

open scoped Common.Analytic

/-- Interpretation on topological spaces. -/
@[instance_reducible] def top (X : TopCat.{0}) (a b z : X) : Ctx ⥤ TopCat.{0} where
  obj A := TopCat.of (A.obj X)
  map f := TopCat.ofHom ⟨f.fn a b z,
    f.continuous continuous_const continuous_const continuous_const continuous_id⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma preserves_top (X : TopCat.{0}) (a b z : X) : Preserves (top X a b z) :=
  fun A B => inferInstanceAs (IsIso (𝟙 ((top X a b z).obj (A ×ᶜ B))))

variable {R : Type} [CommRing R]

open Common AlgebraicGeometry

namespace Kind

variable (X : QP R)

def Rep (A : Kind) : Prop :=
  Nonempty (SchemeModel (fun e => A.obj (X.space.pt e)) (fun i h => A.map (X.space.map i h)))

@[instance_reducible] def sch (A : Kind) (p : A.Rep X) : Sch R :=
  ⟨fun e => A.obj (X.space.pt e), fun i h => A.map (X.space.map i h), p⟩

structure Good (A : Kind) : Prop where
  rep : A.Rep X
  smooth : Smooth (A.sch X rep).scheme.hom
  qc : QuasiCompact (A.sch X rep).scheme.hom
  qp : QProj (A.sch X rep)

variable {X}

@[instance_reducible] def qp {A : Kind} (h : A.Good X) : QP R :=
  ⟨A.sch X h.rep, h.smooth, h.qc, h.qp⟩

lemma good {A : Kind} (h : A.Poly) : A.Good X := by
  induction h with
  | unit =>
    let Y := QP.trivial R
    exact ⟨Y.space.representable, Y.smooth, Y.qc, Y.qp⟩
  | arg =>
    exact ⟨X.space.representable, X.smooth, X.qc, X.qp⟩
  | prod _ _ ih ij =>
    let Y := qp ih ×ᶜ qp ij
    exact ⟨Y.space.representable, Y.smooth, Y.qc, Y.qp⟩

lemma continuous {Y : TopCat.{0}} {e : R →+* ℂ} (f : Y ⟶ X.pt e)
    {A : Kind} (p : A.Poly) :
    @Continuous (A.obj Y) ((qp (good (X := X) p)).pt e) _ _ (A.map f) := by
  induction p with
  | unit => exact continuous_const
  | arg => exact f.hom.continuous
  | @prod A B a b ih ij =>
    let F := QP.ptFunctor e
    let U := qp (good (X := X) a)
    let V := qp (good (X := X) b)
    have := QP.preserves_ptFunctor e U V
    let g := cmp F U V
    have hg := (TopCat.isIso_iff_isHomeomorph g).mp this
    refine hg.isInducing.continuous_iff.mpr ?_
    exact ih.prodMap ij

end Kind

/-- Interpretation on smooth quasi-projective schemes. -/
@[instance_reducible] def alg (X : QP R) (a b z : X.Seat) : Ctx ⥤ QP R where
  obj A := Kind.qp (Kind.good A.poly)
  map f := ⟨⟨fun e => f.fn (a.hom.app e ()) (b.hom.app e ()) (z.hom.app e ()),
    fun i h x => by
      symm
      refine (f.nat (X.space.map i h) _ _ _ x).trans ?_
      rw [← a.hom.naturality, ← b.hom.naturality, ← z.hom.naturality]
      rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma preserves_alg (X : QP R) (a b z : X.Seat) : Preserves (alg X a b z) :=
  fun A B => inferInstanceAs (IsIso (𝟙 ((alg X a b z).obj (A ×ᶜ B))))

/-- A pointed continuous map into the complex points gives a comparison.
At Space this is `f` on the nose. -/
@[instance_reducible] def through
    {Y : TopCat.{0}} {ya yb yz : Y} {X : QP R} {a b z : X.Seat} {e : R →+* ℂ}
    (f : Y ⟶ X.pt e) (ha : f ya = a.tip e) (hb : f yb = b.tip e)
    (hz : f yz = z.tip e) :
    top Y ya yb yz ⟶ Reader.seq (alg X a b z) (QP.ptFunctor e) where
  app A := TopCat.ofHom ⟨A.map f, Kind.continuous f A.poly⟩
  naturality A B u := by
    refine TopCat.ext fun x => (u.nat f _ _ _ x).trans ?_
    rw [ha,hb,hz]
    rfl

/-! ### Bar operations -/

open Dia Action

/-- Concatenation. -/
lemma concat (d : ℕ) :
    ∃ f : (AB.W d).tensor (BZ.W d) ⟶ᵈ AZ.W d,
      f ≫ᵈ AZ.u d = (AB.u d).tensor (BZ.u d) ≫ᵈ merge := by
  obtain ⟨f,h⟩ := exists_action (AZ.W d) d (fun i => (deg_span d i).1) (fun i => (deg_span d i).2)
  exact ⟨f, h (AZ.u d)⟩

def put (D : Dia Ctx) : D ⟶ᵈ dot.tensor D :=
  D.nat (F := 𝟭 Ctx) ⟨fun _ => fork default (𝟙 _), fun _ _ _ => rfl⟩ ≫ᵈ (ofTensor One D).inv

lemma put_merge (D : Dia Ctx) (u : D ⟶ᵈ dot) :
    put D ≫ᵈ dot.id.tensor u ≫ᵈ merge = u := rfl

/-- Action on a marked point. -/
lemma on_mark (E : Dia Ctx) (d : ℕ)
    (lo : ∀ i, -(d:ℤ) ≤ E.deg i) (hi : ∀ i, E.deg i ≤ 0)
    (u : E ⟶ᵈ dot) (e : dot ⟶ᵈ S E)
    (he : e ≫ᵈ u.map reset = dot.id) :
    ∃ f : BZ.W d ⟶ᵈ E, f ≫ᵈ u = BZ.u d := by
  obtain ⟨g,h⟩ := exists_action E d lo hi
  refine ⟨put _ ≫ᵈ e.tensor (BZ.W d).id ≫ᵈ g, ?_⟩
  rw [Hom.post_assoc, Hom.post_assoc, h, ← Hom.post_assoc (e.tensor _),
    Hom.tensor_post, he, Hom.id_post]
  exact put_merge ..

/-- Reversal. -/
lemma reversal (d : ℕ) :
    ∃ f : BZ.W d ⟶ᵈ ZB.W d,
      f ≫ᵈ ZB.u d = BZ.u d := by
  let T := ZB.map _ preserves_reset
  exact on_mark (ZB.W d) d (fun i => (deg_span d i).1) (fun i => (deg_span d i).2)
    (ZB.u d) (T.ev rfl d) (T.ev_u d rfl)

/-- Diagonal into a product. -/
lemma twice (d k : ℕ) :
    ∃ f : BZ.W (d+k) ⟶ᵈ (BZ.W d).tensor (BZ.W k),
      f ≫ᵈ (BZ.u d).tensor (BZ.u k) ≫ᵈ merge = BZ.u (d+k) := by
  let T := BZ.map _ preserves_reset
  refine on_mark _ _ ?_ ?_ _ (put dot ≫ᵈ (T.ev rfl d).tensor (T.ev rfl k)) ?_
  · intro i
    rw [deg_tensor, Nat.cast_add, neg_add]
    exact add_le_add (deg_span d i.1).1 (deg_span k i.2).1
  · exact fun i => add_nonpos (deg_span d i.1).2 (deg_span k i.2).2
  rw [Hom.post_assoc, Hom.map_post]
  have h : ((BZ.u d).tensor (BZ.u k)).map reset = (T.u d).tensor (T.u k) := rfl
  rw [h, ← Hom.post_assoc ((T.ev ..).tensor _), Hom.tensor_post, T.ev_u, T.ev_u]
  exact put_merge dot dot.id

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.AW
