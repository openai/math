module

public import OAI.NumberTheory.Langlands.AG.QC.Line.FramePow
public import OAI.NumberTheory.Langlands.AG.DSpace.LocallyNonempty
import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame

/-!
# Framings on auxiliary spaces

We package a choice of frame of a line given an auxiliary witness. The
change-of-frame unit between two such choices will be used for descent.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line

variable {k : Type} [CommRing k] {X : Space k}
  {A B : CommAlgCat.{0} k} {x : X A} {y : X B}
  {L M : Line X}

/-- Frames as a space over `X`. -/
@[instance_reducible]
def frames (L : Line X) : DSpace X where
  obj x := L.Frame x
  map φ h e := e.map φ h
  map_id _ e := e.map_id
  map_map _ _ _ _ e := e.map_map ..

@[simp] lemma frames_obj (L : Line X) (x : X A) :
    L.frames.obj x = L.Frame x := rfl

@[simp] lemma frames_map (φ : A ⟶ B) (h : X.map φ x = y) (e : L.Frame x) :
    L.frames.map φ h e = e.map φ h := rfl

lemma locallyNonempty_frames (L : Line X) : L.frames.LocallyNonempty := by
  intro A x p
  obtain ⟨m, d, hd⟩ := L.exists_pair_notMem x p.asIdeal p.isPrime.ne_top
  exact ⟨d m, hd, fun _ φ h => ⟨(L.isFrame_map_of_pair m d φ rfl h).frame⟩⟩

namespace Frame

lemma ratio_eq_of_scale {e e' : L.Frame x} {a : Aˣ} (h : e.scale a = e') :
    e.ratio e' = a :=
  h ▸ e.ratio_scale a

@[simp] lemma ratio_self (e : L.Frame x) : e.ratio e = 1 :=
  ratio_eq_of_scale e.scale_one

@[simp] lemma ratio_mul (e e' : L.Frame x) (d d' : M.Frame x) :
    (e.mul d).ratio (e'.mul d') = e.ratio e' * d.ratio d' := by
  apply ratio_eq_of_scale
  rw [← mul_scale, scale_ratio, scale_ratio]

@[simp] lemma ratio_dual (e e' : L.Frame x) :
    e.dual.ratio e'.dual = (e.ratio e')⁻¹ := by
  apply ratio_eq_of_scale
  rw [← dual_scale, scale_ratio]

@[simp] lemma ratio_pow (e e' : L.Frame x) (n : ℤ) :
    (e.pow n).ratio (e'.pow n) = e.ratio e' ^ n := by
  apply ratio_eq_of_scale
  rw [← pow_scale, scale_ratio]

lemma transport_map (e : L.Frame x) (f : L.sheaf ≅ M.sheaf)
    (φ : A ⟶ B) (h : X.map φ x = y) :
    (e.transport f).map φ h = (e.map φ h).transport f := by
  apply ext
  simp

@[simp] lemma ratio_transport (e e' : L.Frame x) (f : L.sheaf ≅ M.sheaf) :
    (e.transport f).ratio (e'.transport f) = e.ratio e' := by
  apply Units.ext
  change (e.transport f).coeff (e'.transport f).vec = e.coeff e'.vec
  simp

end Frame

/-- A frame assigned naturally given an auxiliary witness. -/
structure Framing (D : DSpace X) (L : Line X) where
  /-- The assigned frame. -/
  atPt {A : _} {x : X A} : D.obj x → L.Frame x
  naturality {A B : _} {x : X A} {y : X B}
      (φ : A ⟶ B) (h : X.map φ x = y) (d : D.obj x) :
    (atPt d).map φ h = atPt (D.map φ h d)

/-- Tautological frame. -/
@[simps]
def framing (L : Line X) : Framing L.frames L where
  atPt d := d
  naturality _ _ _ := rfl

namespace Framing

variable {D E : DSpace X}

/-- Constant unit framing. -/
@[simps]
def one (D : DSpace X) : Framing D (Line.one X) where
  atPt _ := Frame.one _
  naturality _ _ _ := Frame.one_map ..

/-- Multiply framings. -/
@[simps]
def mul (F : Framing D L) (G : Framing D M) : Framing D (L.mul M) where
  atPt d := (F.atPt d).mul (G.atPt d)
  naturality _ _ _ := by rw [Frame.mul_map, F.naturality, G.naturality]

/-- Dual framing. -/
@[simps]
def dual (F : Framing D L) : Framing D L.dual where
  atPt d := (F.atPt d).dual
  naturality _ _ _ := by rw [Frame.dual_map, F.naturality]

/-- Power framing. -/
@[simps]
def pow (F : Framing D L) (n : ℤ) : Framing D (L.pow n) where
  atPt d := (F.atPt d).pow n
  naturality _ _ _ := by rw [Frame.pow_map, F.naturality]

/-- Transport framing by an isomorphism. -/
@[simps]
def transport (F : Framing D L) (f : L.sheaf ≅ M.sheaf) : Framing D M where
  atPt d := (F.atPt d).transport f
  naturality _ _ _ := by rw [Frame.transport_map, F.naturality]

/-- Framing from left component. -/
@[simps]
def fst (F : Framing D L) (E : DSpace X) : Framing (D.pair E) L where
  atPt d := F.atPt d.1
  naturality _ _ _ := F.naturality ..

/-- Framing from right component. -/
@[simps]
def snd (G : Framing E L) (D : DSpace X) : Framing (D.pair E) L where
  atPt d := G.atPt d.2
  naturality _ _ _ := G.naturality ..

/-- Framing from component. -/
@[simps]
def proj {ι : Type} (D : ι → DSpace X) (i : ι) (F : Framing (D i) L) :
    Framing (DSpace.pi D) L where
  atPt d := F.atPt (d i)
  naturality _ _ _ := F.naturality ..

end Framing

end QC.Line
end OAI.NumberTheory.Langlands.AG
