module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Transpose
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Whistle
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Loom

/-! # Cokernel formula for Frobenius

On the cokernel side (degree-two compact cohomology mod F) the
pairing formula is also given by residue duality, now restricted to ker V.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable {p : ℕ} [Fact p.Prime] {X Y X' Y' : AGp (Sp (G p))}
  {U : X.UVE} {B : Biext X Y} (P : Pulse p B U)

variable (c : Cart (baseFr p) X' X) (d : Cart (baseFr p) Y' Y)

local notation "B'" => B.base c d

open Depot Column

variable {c d} (σ : SBend (B.base c d) B c.versch d.fr)

variable {x : X'.ratPt} {z : Fin U.n → G p}

lemma versch_rat (hx : c.versch.pt _ x = 0)
    {R : Type} [CommRing R] (s : G p →+* R) :
    c.fr.pt _ (c.versch.pt _ (X'.ratMap (Sp.pt s) x)) = 0 := by
  rw [pt_ratMap,hx,map_zero,map_zero]

def endsF (σ : SBend B' B c.versch d.fr) (hx : c.versch.pt _ x = 0) :
    Unwind B' x (unitsAlbum p) where
  val _ y a := shift σ (X'.ratMap _ x) y a
  move h k φ e y a := by
    rw [← move_rat φ e x, shift_move, versch_rat hx, BiDraft.gap_zero_left,zero_add]
    rfl
  add _ _ _ _ _ := by
    rw [shift_right, versch_rat hx]
    simp

    rfl

lemma endsF_square (hx : c.versch.pt _ x = 0)
    (h : vup U c (.id _) x = U.i _ z) (D : Skein B' x) :
    (dlog p).pocket.comp ((endsF σ hx).law D).pocket =
      (dot (z ^ p)).pocket.comp ((uLaw P d).pocket.comp D.p.pocket) := by
  refine Law.joint ((dlog p).comp ((endsF σ hx).law D))
    ((dot (z ^ p)).comp ((uLaw P d).comp (.raw D.p))) ?_
  intro R _ _ s k w
  have e := whistle_shift P k σ (X'.ratMap _ x) (D.p.pt _ w) (D.ink w)
  rw [vup_rat,h, ← i_rat,whistle_vec,fro_pow_column,sub_eq_zero] at e
  exact e


omit [Fact p.Prime] in
private lemma compare_boundary {A A' V W G G' T T' E : Coeff p}
    {a : A.Hom A'} {b : A'.Hom V} {c : V.Hom W}
    {r : G.Hom G'} {s : G'.Hom T} {t : T.Hom T'}
    {i : G.Hom E} {j : E.Hom A'}
    (e : Pocket.ExactFour a b c) (f : Pocket.ExactFour r s t)
    (D : Pocket.ShortExact i j)
    (u : V.Hom T) (v : W.Hom T') (g : E.Hom G')
    (sq : t.comp u = v.comp c)
    (hi : g.comp i = r)
    (hj : s.comp g = u.comp (b.comp j))
    (y : A'.C.H 2) (w : W.C.H 1)
    (rep : e.snd.C.δ (j := 2) rfl w = hc e.lift 2 y) :
    D.C.δ (j := 3) rfl y =
      f.fst.C.δ rfl (f.snd.C.δ (j := 2) rfl (hc v 1 w)) := by
  let m := Pocket.Hom.kernelMap _ _ _ _ sq
  have em := Pocket.Hom.ι_kernelMap _ _ _ _ sq
  have eg : f.lift.comp g = (m.comp e.lift).comp j := by
    apply Pocket.Hom.kernel_ext
    rw [← Pocket.Hom.comp_assoc, f.ι_lift]
    simp only [← Pocket.Hom.comp_assoc,m,em]
    rw [Pocket.Hom.comp_assoc _ _ e.lift, e.ι_lift, Pocket.Hom.comp_assoc,hj]
  rw [hc_nat e.snd f.snd m _ _ em.symm sq, rep,
      ← AddMonoidHom.comp_apply _ _ y, ← hc_comp,
      hc_nat D f.fst (.id _) g _ (by rw [hi,Pocket.Hom.comp_id]) eg,hc_id]
  rfl

variable [Syn.Cartier] (e : Pocket.ExactFour d.fr.pocket (uLaw P d).pocket (cLaw P).pocket)

include σ in
lemma cotype_formula (tr : Trace p)
    (hz : asOp U z = 0)
    (hx : c.versch.pt _ x = 0)
    (h : vup U c (.id _) x = U.i _ z)
    (y : HC Y' 2) (w : HC (bundle p U.n) 1)
    (rep : e.snd.C.δ (j := 2) rfl w = hc e.lift 2 y) :
    cap tr (B').flip y x = dual tr w z := by
  obtain ⟨D⟩ := skein_exists B' x
  rw [cap_rev tr _ x D, dual_apply,signal]
  simp only [AddMonoidHom.comp_apply,Law.compact]
  exact congrArg tr (compare_boundary e _ D.seq.pocket _ _ _
    (transpose_square P z hz)
    ((endsF σ hx).edge D (power p) (fun _ _ => shift_zero_right ..))
    (endsF_square P σ hx h D) y w rep)

variable [QCEt]

omit [Syn.Cartier] in
lemma represented :
    Surjective (e.snd.C.δ (i := 1) (j := 2) rfl) :=
  Cx.surj_of_exact_zero (e.snd.C.exact_left rfl) (high (by decide))

variable [Crystal.AS] {tr : Trace p} (hr : Rich tr)
include σ hr

/-- Lifting criterion for the compact kernel-class. -/
lemma cotype_lift (y : HC Y' 2) (w : HC (bundle p U.n) 1)
    (hy : ∀ (x : X'.ratPt) (z : Fin U.n → G p),
      c.versch.pt _ x = 0 →
      vup U c (.id _) x = U.i _ z →
      cap tr (B').flip y x = dual tr w z) :
    hc e.lift 2 y = e.snd.C.δ (j := 2) rfl w := by
  obtain ⟨w',rep⟩ := represented P e (hc e.lift 2 y)
  rw [← rep,← sub_eq_zero,← map_sub]
  refine (e.snd.C.exact_right rfl _).mpr (transpose_detect P hr (w' - w) ?_)
  intro z hz
  obtain ⟨x,h⟩ := (exact_vup U c (U.i _ z)).mp hz
  have hx : c.versch.pt _ x = 0 := by
    rw [← vup_proj U c,h]
    exact (U.exact _).apply_apply_eq_zero _
  rw [dual_apply,map_sub,map_sub,sub_eq_zero,← dual_apply,← dual_apply,
      ← cotype_formula P σ e tr hz hx h _ _ rep,hy x z hx h]


include e

lemma cotype_zero (y : HC Y' 2)
    (hy : ∀ x : X'.ratPt, c.versch.pt _ x = 0 → cap tr (B').flip y x = 0) :
    ∃ w, HCmap d.fr 2 w = y := by
  have h := cotype_lift P σ e hr y 0 (fun x z hx _ => by
    rw [hy x hx,dual_apply,map_zero,map_zero])
  rw [map_zero] at h
  exact (e.fst.C.exact_mid 2 y).mp h

lemma cotype_surj (hs : Surjective (cap tr (B').flip)) :
    Surjective (hc e.lift 2) := by
  intro t
  obtain ⟨w,rfl⟩ := represented P e t
  obtain ⟨χ,h⟩ := Circ.extend _ (U.inj _) (dual tr w)
  obtain ⟨y,hy⟩ := hs (χ.comp (vup U c (.id _)))
  exact ⟨y,cotype_lift P σ e hr y w (fun x z _ hx => by
    rw [hy, AddMonoidHom.comp_apply,hx]
    exact DFunLike.congr_fun h z)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
