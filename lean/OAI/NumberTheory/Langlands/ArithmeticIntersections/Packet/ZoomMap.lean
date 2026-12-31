module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomRepRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Factor

/-!
# Transport and symmetry at magnification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter

variable [Zoom] {S T : Space} {k l : ℕ} {a : Mat}

section
variable (k : ℕ) (F : S.NomEmb T)

lemma exists_zMap :
    ∃ f : (zoom S k).NomEmb (zoom T k), ∀ ⦃a⦄ (p : (zSeq S).pred a),
      f (zCls k p) = zCls k (fun i => F (p i)) := by
  let G : (zSeq S).Hom (zoom T k) :=
    (zCls k).comp (RawPP.Hom.pi fun i => F.toHom.comp (RawPP.proj _ i))
  have h {a} (p : (zSeq S).pred a) :
      (zoom T k).len (G p) = (zoom S k).len (zCls k p) := by
    change (zoom T k).len (zCls k (fun i => F (p i))) = _
    simp only [len_zCls,F.len_app]
  obtain ⟨f,hf⟩ := exists_factor (zCls k) G id (fun _ => zCls_surj) h
  change ∀ ⦃a⦄ (p : (zSeq S).pred a), f (zCls k p) = zCls k (fun i => F (p i)) at hf
  refine ⟨⟨f,?_,?_⟩,hf⟩
  · intro a p
    obtain ⟨p,rfl⟩ := zCls_surj p
    rw [hf]
    exact h p
  · intro g a p
    obtain ⟨p,rfl⟩ := zCls_surj p
    rw [smul_zCls,hf,hf,smul_zCls]
    simp only [F.app_smul]

def zMap : (zoom S k).NomEmb (zoom T k) := (exists_zMap k F).choose

@[simp] lemma zMap_zCls (p : (zSeq S).pred a) :
    zMap k F (zCls k p) = zCls k (fun i => F (p i)) :=
  (exists_zMap k F).choose_spec p

@[simp] lemma zMap_zStd (p : S.pred a) :
    zMap k F (zStd k p) = zStd k (F p) :=
  zMap_zCls _ _ _

end

variable {x : Cut (zoom S k)} {X : ZIdx → Cut S}
variable {i : Ivl (zoom S k)} {I : ZIdx → Ivl S}

section
variable (F : S.NomEmb T)

lemma Cut.ZRep.map (hx : x.ZRep X) :
    (x.map (zMap k F).toHom).ZRep (fun n => (X n).map F.toHom) := by
  obtain ⟨a,e,p,rfl,h⟩ := hx.exists_place
  rw [map_place,zMap_zCls]
  refine (place ..).congr ?_
  filter_upwards [h] with n hn
  rw [hn,map_place]

lemma Ivl.ZRep.map (hi : i.ZRep I) :
    (i.map (zMap k F).toHom).ZRep (fun n => (I n).map F.toHom) :=
  ⟨hi.lo.map F,hi.hi.map F⟩

@[simp] lemma Cut.zMap_zStd (k : ℕ) (x : Cut S) :
    (x.map (zStd k)).map (zMap k F).toHom = (x.map F.toHom).map (zStd k) :=
  ((ZRep.std k x).map F).uniq (.std ..)

@[simp] lemma Ivl.zMap_zStd (k : ℕ) (i : Ivl S) :
    (i.map (zStd k)).map (zMap k F).toHom = (i.map F.toHom).map (zStd k) :=
  ((ZRep.std k i).map F).uniq (.std ..)

end

variable (g : Sym)

lemma Cut.ZRep.smul (hx : x.ZRep X) :
    (g • x).ZRep (fun n => g • X n) := by
  obtain ⟨a,e,p,rfl,h⟩ := hx.exists_place
  rw [smul_place,smul_zCls]
  refine (place ..).congr ?_
  filter_upwards [h] with n hn
  rw [hn,smul_place]

lemma Ivl.ZRep.smul (hi : i.ZRep I) :
    (g • i).ZRep (fun n => g • I n) :=
  ⟨hi.lo.smul g,hi.hi.smul g⟩

lemma Cut.smul_zStd (k : ℕ) (x : Cut S) :
    g • x.map (zStd k) = (g • x).map (zStd k) :=
  ((ZRep.std k x).smul g).uniq (.std ..)

lemma Ivl.smul_zStd (k : ℕ) (i : Ivl S) :
    g • i.map (zStd k) = (g • i).map (zStd k) :=
  ((ZRep.std k i).smul g).uniq (.std ..)

lemma Cut.smul_zLower (h : l ≤ k) (x : Cut (zoom S k)) :
    g • x.map (zLower h) = (g • x).map (zLower h) := by
  obtain ⟨_,hx⟩ := x.exists_zRep
  exact ((hx.lower h).smul g).uniq ((hx.smul g).lower h)

lemma Ivl.smul_zLower (h : l ≤ k) (i : Ivl (zoom S k)) :
    g • i.map (zLower h) = (g • i).map (zLower h) := by
  obtain ⟨_,hi⟩ := i.exists_zRep
  exact ((hi.lower h).smul g).uniq ((hi.smul g).lower h)

variable {s : Set Wire}

lemma Cut.ZRep.supports (hx : x.ZRep X) (h : ∀ᶠ n in thinU.f, Supports s (X n)) :
    Supports s x :=
  fun g hg => (hx.smul g).eq hx (h.mono fun _ hs => hs g hg)

lemma Ivl.ZRep.supports (hi : i.ZRep I) (h : ∀ᶠ n in thinU.f, Supports s (I n)) :
    Supports s i :=
  fun g hg => (hi.smul g).eq hi (h.mono fun _ hs => hs g hg)

@[simp] lemma Cut.supports_zStd {x : Cut S} :
    Supports s (x.map (zStd k)) ↔ Supports s x := by
  simp only [Supports, smul_zStd, zStd_inj]

@[simp] lemma Ivl.zStd_inj {i j : Ivl S} :
    i.map (zStd k) = j.map (zStd k) ↔ i = j := by
  refine ⟨fun h => ?_, congrArg _⟩
  exact Ivl.ext (Cut.zStd_inj.mp (congrArg Ivl.lo h)) (Cut.zStd_inj.mp (congrArg Ivl.hi h))

@[simp] lemma Ivl.supports_zStd {i : Ivl S} :
    Supports s (i.map (zStd k)) ↔ Supports s i := by
  simp only [Supports, smul_zStd, zStd_inj]

namespace Supports

lemma zStd (k : ℕ) {x : Cut S} (hx : Supports s x) :
    Supports s (x.map (zStd k)) := Cut.supports_zStd.mpr hx

lemma zStdI (k : ℕ) {i : Ivl S} (hi : Supports s i) :
    Supports s (i.map (Packet.zStd k)) := Ivl.supports_zStd.mpr hi

lemma zLower (h : l ≤ k) (hx : Supports s x) :
    Supports s (x.map (zLower h)) := by
  intro g hg; rw [Cut.smul_zLower,hx g hg]

lemma zLowerI (h : l ≤ k) (hi : Supports s i) :
    Supports s (i.map (Packet.zLower h)) := by
  intro g hg; rw [Ivl.smul_zLower,hi g hg]

end Supports

variable {V : Type*} [SMul Sym V] {v : V}

@[simp] lemma Cut.zStd_apart {x : Cut S} : Apart (x.map (zStd k)) v ↔ Apart x v := by
  simp [Apart]

@[simp] lemma Cut.apart_zStd {x : Cut S} : Apart v (x.map (zStd k)) ↔ Apart v x := by
  simp [Apart]

@[simp] lemma Ivl.zStd_apart {i : Ivl S} : Apart (i.map (zStd k)) v ↔ Apart i v := by
  simp [Apart]

@[simp] lemma Ivl.apart_zStd {i : Ivl S} : Apart v (i.map (zStd k)) ↔ Apart v i := by
  simp [Apart]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
