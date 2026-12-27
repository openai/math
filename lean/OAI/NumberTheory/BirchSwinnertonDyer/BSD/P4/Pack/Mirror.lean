module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Armed

/-!
# Right spectators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
open CategoryTheory Log Pack

variable {R : Type*} [Ring R]
variable {m n k l : Log.Shape}

lemma Pass.mirror {C : Matrix m n R} {D : Matrix k l R}
    {a : m → R} {b : n → R} (h : Pass D b) (g : Slide a C b) :
    Slide (fun i => a i.1) (mkron C D) (fun j => b j.1) := by
  intro i j
  rw [mkron_apply, ← mul_assoc, g, mul_assoc, h, ← mul_assoc]

lemma scale_left (a : m → R) (C : Matrix m n R) (D : Matrix k l R) :
    rs (fun i => a i.1) (mkron C D) = mkron (rs a C) D := by
  ext
  simp [mkron_apply, rs_apply, mul_assoc]

namespace Patch
variable {W : Window R} {S T U : Subring R}

@[instance_reducible]
def whiskerRight (h : Cross S T U) (a : W.Away T) (Z : RawOver T) (x : ℕ → RawOver S)
    (X : RawOver S) (p : Patch W (fun i => (x i).raw) X.raw) (hp : p.over S) :
    Patch W (fun i => (h.kron.obj (x i) Z).raw) (h.kron.obj X Z).raw where
  tint i := p.tint i.1
  enc i := (h.kron.map (RawOver.liftHom (p.enc i) (hp.1 i)) (𝟙 Z)).raw
  dec i := (h.kron.map (RawOver.liftHom (p.dec i) (hp.2 i)) (𝟙 Z)).raw
  loc i := (a.d_slide Z.raw_over i).mirror (p.loc i)
  glob i := (a.e_slide Z.raw_over p.tint i).mirror (p.glob i)
  enc_slide i := (a.d_slide Z.raw_over i).mirror (p.enc_slide i)
  dec_slide i := (a.e_slide Z.raw_over p.tint i).mirror (p.dec_slide i)
  enc_dec i := by
    change rs (fun j => W.e p.tint i j.1) (mkron (p.enc i).matrix Z.raw.proj *
      mkron (p.dec i).matrix Z.raw.proj) = rs (fun j => W.e p.tint i j.1) (mkron X.raw.proj Z.raw.proj)
    rw [h.mul _ _ _ _ (hp.2 i) Z.raw_over, Proj.proj_idem, scale_left, scale_left, p.enc_dec]
  dec_enc i := by
    change rs (W.loc i) (mkron (p.dec i).matrix Z.raw.proj *
      mkron (p.enc i).matrix Z.raw.proj) = rs (W.loc i) (mkron (x i).raw.proj Z.raw.proj)
    rw [h.mul _ _ _ _ (hp.1 i) Z.raw_over, Proj.proj_idem,
      scale_left (W.loc i), scale_left (W.loc i), p.dec_enc]

end Patch

lemma mirror {S T U : Subring R} (h : Cross S T U) : Cross T S U :=
  ⟨h.right, h.left, fun _ a _ b => (h.commute _ b _ a).symm⟩

variable {I : Type} {L : Plot R} {W : I → Window R}
  {b : Budget I} {s : I → Subring R}
  {u v : I × ℕ → Subring R} {S T : I → Subring R}
  (h : Side W s u S v T)
  {x : I × ℕ → Raw R} {X : I → Raw R} {p : Patching W x X}

@[instance_reducible]
def Align.wing (hp : Align L b u S x X p) {Z} (hz : L.ShowsObj b s Z) :
    Patching W
      (fun j => ((mirror (h.loc j)).kron.obj (hp.loc.lift j) (hz.lift j.1)).raw)
      (fun i => ((mirror (h.glob i)).kron.obj (hp.glob.lift i) (hz.lift i)).raw) :=
  fun i => (p i).whiskerRight (mirror (h.glob i)) (h.away i) (hz.lift i)
    (fun n => (hp.loc.enlarge h.source_le).lift (i,n)) (hp.glob.lift i) (hp.over i)

lemma Align.whiskerRight (hp : Align L b u S x X p) {Z} (hz : L.ShowsObj b s Z) :
    Align L b v T
      (fun j => ((mirror (h.loc j)).kron.obj (hp.loc.lift j) (hz.lift j.1)).raw)
      (fun i => ((mirror (h.glob i)).kron.obj (hp.glob.lift i) (hz.lift i)).raw)
      (hp.wing h hz) where
  loc := hp.loc.tensor (fun i => mirror (h.loc i)) (hz.reindex Prod.fst)
  glob := hp.glob.tensor (fun i => mirror (h.glob i)) hz
  enc := hp.enc.tensor (fun j => mirror (h.glob j.1)) (hz.id.reindex Prod.fst)
    (hp.loc.enlarge h.source_le) (hp.glob.reindex Prod.fst)
    (hz.reindex Prod.fst) (hz.reindex Prod.fst)
  dec := hp.dec.tensor (fun j => mirror (h.glob j.1)) (hz.id.reindex Prod.fst)
    (hp.glob.reindex Prod.fst) (hp.loc.enlarge h.source_le)
    (hz.reindex Prod.fst) (hz.reindex Prod.fst)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
