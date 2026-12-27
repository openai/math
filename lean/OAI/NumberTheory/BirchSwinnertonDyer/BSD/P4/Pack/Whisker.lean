module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Align

/-!
# Tensoring patches by a spectator

The spectator is taken on the left. At the raw level work with
`RawOver` at any supports that cross. Changing supports does not
affect the results (definitionally).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
open Log CategoryTheory

variable {R : Type*} [Ring R]
variable {m n k l : Shape}

def Pass (C : Matrix m n R) (a : k → R) : Prop :=
  ∀ i j t, a t * C i j = C i j * a t

lemma Pass.kron {C : Matrix m n R} {D : Matrix k l R}
    {a : k → R} {b : l → R} (h : Pass C a) (g : Slide a D b) :
    Slide (fun i => a i.2) (mkron C D) (fun j => b j.2) := by
  intro i j
  rw [mkron_apply, ←mul_assoc, h, mul_assoc, g, ←mul_assoc]

lemma Pass.scale {C : Matrix m n R} {a : k → R} (h : Pass C a)
    (D : Matrix k l R) :
    rs (fun i => a i.2) (mkron C D) = mkron C (rs a D) := by
  ext i j
  simp only [mkron_apply, rs_apply]
  rw [← mul_assoc, h, mul_assoc]

/-- A spectator subring commutes with the whole packing window. -/
structure Window.Away (W : Window R) (S : Subring R) : Prop where
  e (t i) : ∀ c ∈ S, Commute ((W.cut t).e i) c
  d (i) : ∀ c ∈ S, Commute (W.d i) c

namespace Window.Away
variable {W : Window R} {S : Subring R} (h : W.Away S)
    {C : Matrix m n R}
include h

theorem e_slide (hc : ∀ i j, C i j ∈ S) (s : k → Tint) (i) :
    Pass C (W.e s i) :=
  fun _ _ _ => h.e _ i _ (hc ..)

theorem d_slide (hc : ∀ i j, C i j ∈ S) (i) : Pass C (W.loc (m := k) i) :=
  fun _ _ _ => h.d i _ (hc ..)

end Window.Away

namespace Patch

variable {W : Window R} {S T U : Subring R} (h : Cross S T U) (a : W.Away S)

/-- Tensor a patch by an external spectator object on the left. -/
@[instance_reducible]
def whiskerLeft (Z : RawOver S) (x : ℕ → RawOver T) (X : RawOver T)
    (p : Patch W (fun i => (x i).raw) X.raw) (hp : p.over T) :
    Patch W (fun i => (h.kron.obj Z (x i)).raw) (h.kron.obj Z X).raw where
  tint i := p.tint i.2
  enc i := (h.kron.map (𝟙 Z) (RawOver.liftHom (p.enc i) (hp.1 i))).raw
  dec i := (h.kron.map (𝟙 Z) (RawOver.liftHom (p.dec i) (hp.2 i))).raw
  loc i := (a.d_slide Z.raw_over i).kron (p.loc i)
  glob i := (a.e_slide Z.raw_over p.tint i).kron (p.glob i)
  enc_slide i := (a.e_slide Z.raw_over p.tint i).kron (p.enc_slide i)
  dec_slide i := (a.d_slide Z.raw_over i).kron (p.dec_slide i)
  enc_dec i := by
    change rs (fun j => W.e p.tint i j.2) (mkron Z.raw.proj (p.enc i).matrix *
      mkron Z.raw.proj (p.dec i).matrix) = rs (fun j => W.e p.tint i j.2) (mkron Z.raw.proj X.raw.proj)
    rw [h.mul _ _ _ _ Z.raw_over (hp.1 i), Proj.proj_idem,
      (a.e_slide Z.raw_over p.tint i).scale, (a.e_slide Z.raw_over p.tint i).scale, p.enc_dec]
  dec_enc i := by
    change rs (W.loc i) (mkron Z.raw.proj (p.dec i).matrix *
      mkron Z.raw.proj (p.enc i).matrix) = rs (W.loc i) (mkron Z.raw.proj (x i).raw.proj)
    rw [h.mul _ _ _ _ Z.raw_over (hp.2 i), Proj.proj_idem,
      (a.d_slide Z.raw_over i).scale, (a.d_slide Z.raw_over i).scale, p.dec_enc]

variable {x y : ℕ → RawOver T} {X Y : RawOver T}
    {p : Patch W (fun i => (x i).raw) X.raw} {q : Patch W (fun i => (y i).raw) Y.raw}

/-- Tensoring preserves packing. -/
theorem Has.whiskerLeft {Z Z' : RawOver S} (g : Z ⟶ Z') {f : ∀ i, x i ⟶ y i} {F : X ⟶ Y}
    (hf : p.Has q (fun i => (f i).raw) F.raw) (hp : p.over T) (hq : q.over T) :
    (p.whiskerLeft h a Z x X hp).Has (q.whiskerLeft h a Z' y Y hq)
      (fun i => (h.kron.map g (f i)).raw) (h.kron.map g F).raw where
  loc i := (a.d_slide g.raw_over i).kron (hf.loc i)
  glob i := (a.e_slide g.raw_over q.tint i).kron (hf.glob i)
  square i := by
    change rs (fun j => W.e q.tint i j.2) (mkron g.raw.matrix F.raw.matrix * mkron Z.raw.proj (p.enc i).matrix) =
      rs (fun j => W.e q.tint i j.2) (mkron Z'.raw.proj (q.enc i).matrix * mkron g.raw.matrix (f i).raw.matrix)
    rw [h.mul _ _ _ _ Z.raw_over F.raw_over, h.mul _ _ _ _ g.raw_over (hq.1 i)]
    rw [Proj.Hom.right_matrix, Proj.Hom.left_matrix,
      (a.e_slide g.raw_over q.tint i).scale, (a.e_slide g.raw_over q.tint i).scale, hf.square]

theorem over_whiskerLeft (Z : RawOver S) (hp : p.over T) :
    (p.whiskerLeft h a Z x X hp).over U :=
  ⟨fun _ => Proj.Hom.raw_over _, fun _ => Proj.Hom.raw_over _⟩

lemma whiskerLeft_enc_matrix (Z : RawOver S) (hp : p.over T) (i) :
    ((p.whiskerLeft h a Z x X hp).enc i).matrix = mkron Z.raw.proj (p.enc i).matrix := rfl

lemma whiskerLeft_dec_matrix (Z : RawOver S) (hp : p.over T) (i) :
    ((p.whiskerLeft h a Z x X hp).dec i).matrix = mkron Z.raw.proj (p.dec i).matrix := rfl

end Patch

variable {I : Type} {L : Plot R} {W : I → Window R}
  {b : Budget I} {s : I → Subring R}
  {u v : I × ℕ → Subring R} {S T : I → Subring R}

/-- Environment for tensoring from support pair u,S to support pair v,T. -/
structure Side (W : I → Window R) (s : I → Subring R)
    (u : I × ℕ → Subring R) (S : I → Subring R)
    (v : I × ℕ → Subring R) (T : I → Subring R) : Prop where
  loc j : Cross (s j.1) (u j) (v j)
  glob i : Cross (s i) (S i) (T i)
  away i : (W i).Away (s i)
  source_le : u ≤ fun j => S j.1
  target_le : v ≤ fun j => T j.1

variable (h : Side W s u S v T)

namespace Fits
variable {x : VP L (b.comp Prod.fst) u} {X : VP L b S} {p : Patches W x X}

/-- Tensor patches by the spectator Z in VP. -/
@[instance_reducible]
def whisker (hp : Fits x X p) (Z : VP L b s) :
    Patches W ((VP.tensor h.loc).obj ((VP.reindex Prod.fst).obj Z) x)
      ((VP.tensor h.glob).obj Z X) :=
  fun i => (p i).whiskerLeft (h.glob i) (h.away i) (Z.overObj i)
    (fun k => ((VP.enlarge hp.le).obj x).overObj (i,k)) (X.overObj i) (hp.over i)

theorem whiskerLeft (hp : Fits x X p) (Z : VP L b s) :
    Fits ((VP.tensor h.loc).obj ((VP.reindex Prod.fst).obj Z) x)
      ((VP.tensor h.glob).obj Z X) (hp.whisker h Z) where
  le := h.target_le
  over i := by unfold whisker; exact Patch.over_whiskerLeft ..
  enc := (VP.tensorMap (fun j : I × ℕ => h.glob j.1)
    (𝟙 ((VP.reindex Prod.fst).obj Z)) hp.encode).good
  dec := (VP.tensorMap (fun j : I × ℕ => h.glob j.1)
    (𝟙 ((VP.reindex Prod.fst).obj Z)) hp.decode).good
  chart := by
    obtain ⟨a,ha⟩ := Z.has
    obtain ⟨c,hc,hcw⟩ := hp.chart
    refine ⟨_, VP.tensor_licensed h.glob ha hc, fun i => ?_⟩
    obtain ⟨v, hv⟩ := hcw i
    refine ⟨fun j => v j.2, fun k => ?_⟩
    exact ⟨((h.away i).e_slide (Z.supported ha i).1 _ k).kron (hv k).1,
      ((h.away i).e_slide (Z.supported ha i).2 _ k).kron (hv k).2⟩

variable {y : VP L (b.comp Prod.fst) u} {Y : VP L b S} {q : Patches W y Y}

theorem has_whiskerLeft (hp : Fits x X p) (hq : Fits y Y q)
    {Z Z' : VP L b s} (g : Z ⟶ Z') (f : x ⟶ y) (F : X ⟶ Y)
    (i : I) (hf : (p i).Has (q i) (fun n => f.raw (i,n)) (F.raw i)) :
    (hp.whisker h Z i).Has (hq.whisker h Z' i)
      (fun n => ((VP.tensor h.loc).map ((VP.reindex Prod.fst).map g) f).raw (i,n))
      (((VP.tensor h.glob).map g F).raw i) :=
  Patch.Has.whiskerLeft (h.glob i) (h.away i) ((VP.evalOver i).map g)
    (f := fun n => (VP.evalOver (i,n)).map ((VP.enlarge hp.le).map f))
    (F := (VP.evalOver i).map F) hf _ _

end Fits

namespace Align

variable {x : I × ℕ → Raw R} {X : I → Raw R} {p : Patching W x X}

@[instance_reducible]
def whisker (hp : Align L b u S x X p) {Z} (hz : L.ShowsObj b s Z) :
    Patching W
      (fun j => ((h.loc j).kron.obj (hz.lift j.1) (hp.loc.lift j)).raw)
      (fun i => ((h.glob i).kron.obj (hz.lift i) (hp.glob.lift i)).raw) :=
  (hp.fits h.source_le).whisker h hz.vp

theorem whiskerLeft (hp : Align L b u S x X p) {Z} (hz : L.ShowsObj b s Z) :
    Align L b v T
      (fun j => ((h.loc j).kron.obj (hz.lift j.1) (hp.loc.lift j)).raw)
      (fun i => ((h.glob i).kron.obj (hz.lift i) (hp.glob.lift i)).raw)
      (hp.whisker h hz) where
  loc := (hz.reindex Prod.fst).tensor h.loc hp.loc
  glob := hz.tensor h.glob hp.glob
  enc := (hz.id.reindex Prod.fst).tensor (fun j => h.glob j.1) hp.enc
    (hz.reindex Prod.fst) (hz.reindex Prod.fst)
    (hp.loc.enlarge h.source_le) (hp.glob.reindex Prod.fst)
  dec := (hz.id.reindex Prod.fst).tensor (fun j => h.glob j.1) hp.dec
    (hz.reindex Prod.fst) (hz.reindex Prod.fst)
    (hp.glob.reindex Prod.fst) (hp.loc.enlarge h.source_le)

end Align

/-! ### Recognizing a patch law by matrices

Useful to transport packing for whiskered patches through base change:
shapes are definitionally unchanged but arrows may have different
types. With known formulas for the encodings on both sides, one can
reuse `Patch.Has` directly.
-/

section

variable {w : Window R}

/-- Matrix test for a packing law. -/
structure Encodes (w : Window R) {u v : ℕ → Shape}
    (s : m → Tint) (t : n → Tint) (e : ∀ i, Matrix m (u i) R)
    (g : ∀ i, Matrix n (v i) R)
    (A : ∀ i, Matrix (v i) (u i) R)
    (B : Matrix n m R) : Prop where
  loc (i) : Slide (w.loc i) (A i) (w.loc i)
  glob (i) : Slide (w.e t i) B (w.e s i)
  square (i) : rs (w.e t i) (B * e i) = rs (w.e t i) (g i * A i)

variable {x y : ℕ → Raw R} {X Y : Raw R}
    {p : Patch w x X} {q : Patch w y Y}
    {f : ∀ i, x i ⟶ y i} {F : X ⟶ Y}

theorem Patch.Has.encodes (h : p.Has q f F) :
    Encodes w p.tint q.tint (fun i => (p.enc i).matrix) (fun i => (q.enc i).matrix)
      (fun i => (f i).matrix) F.matrix :=
  ⟨h.loc,h.glob,h.square⟩

theorem Encodes.has
    (h : Encodes w p.tint q.tint (fun i => (p.enc i).matrix) (fun i => (q.enc i).matrix)
      (fun i => (f i).matrix) F.matrix) :
    p.Has q f F :=
  ⟨h.loc,h.glob,h.square⟩

theorem Encodes.congr {u v : ℕ → Shape}
    {s : m → Tint} {t : n → Tint} {e e' : ∀ i, Matrix m (u i) R} {g g' : ∀ i, Matrix n (v i) R}
    {A A' : ∀ i, Matrix (v i) (u i) R} {B B' : Matrix n m R}
    (h : Encodes w s t e g A B)
    (he : ∀ i, e i = e' i) (hg : ∀ i, g i = g' i)
    (ha : ∀ i, A i = A' i) (hb : B = B') :
    Encodes w s t e' g' A' B' :=
  funext he ▸ funext hg ▸ funext ha ▸ hb ▸ h

lemma Patch.map_enc_matrix {R' : Type*} [Ring R'] (r : R →+* R') (i) :
    ((p.map r).enc i).matrix = (p.enc i).matrix.map r := rfl

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
