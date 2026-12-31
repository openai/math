module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Film.Lens
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Studio

/-!
# Edge labs from thin limits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Filter hiding map_inf map_sup map_bot map_top
open _root_.Topology _root_.MeasureTheory

namespace Engine

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [HasRoll] {S : Site K} (E : Engine S)

section
variable {I : Type} [Fintype I] (w : Shape I)

variable {ι : Type} (U : UFrame ι) [U.CI] (V : ι → Tray K I)

omit [HasRoll] in
lemma reads (n) :
    (E.rack (V n) w).Counts w (V n).v S :=
  E.counts _ _

def lens {i j : I} (ne : i ≠ j) : (E.film U V w).Lens S i j where
  ne := ne
  h := E.reads w V
  o n := (E.opened (V n) w ne).some
  Y := Film.get ..

variable [T2Space K] {U V}

def catalogLab (p : Catalog U V) : Lab S I where
  B := E.street U V
  act i j r := E.step U (p i j r).idx
  commute _ _ _ _ _ _ := E.commute ..
  upper i j r hr w := (E.film U V w).kernel_upper (E.reads w V) (p i j r) hr
  same i r hr := Street.Mark.ext (funext fun w =>
    (E.film U V w).kernel_self (E.reads w V) (p i i r) hr)
  rank ne w _ := (E.lens w U V ne).ker_rank (p ..)
  mono ne w _ _ := (E.lens w U V ne).ker_mono (p ..) (p ..)
  press ne w _ _ _ hr hs := (E.lens w U V ne).ker_press (p ..) (p ..) hr hs
  slide ne w _ _ := (E.lens w U V ne).ker_slide (p ..) (p ..) (p ..)
  flip ne w _ := (E.lens w U V ne).ker_flip (p ..) (p ..)

end

variable {P : Pool K} (M : P.Layout) {I : Type} [Fintype I] (w : Shape I)

abbrev reel := E.film P.U (M.tray I ·) w

variable [T2Space K]

def lab (I : Type) [Fintype I] : Lab S I :=
  E.catalogLab (M.catalog I)

/-- The standard lab (no spare). -/
abbrev main (P : Pool K) (I : Type) [Fintype I] := E.lab (P.base 0) I

variable {w} {J : Type} [Fintype J] {f : I ↪ J} {v : Shape J}

def upVia (hw : ∀ i, v (f i) = w i) :=
  E.placeOne (M.route f M.takes_one) hw

def up (hw : ∀ i, v (f i) = w i) :
    BoundedLatticeHom ((E.main P I).B.b w).L ((E.lab M J).B.b v).L :=
  (E.reel (P.base 0) w).pad (E.reel M v) (E.upVia M hw)

variable (hw : ∀ i, v (f i) = w i)

lemma up_cube {s} (hs : UpperEvent s) :
    E.up M hw (((E.main P I).B.b w).cube.cut s) =
      ((E.lab M J).B.b v).cube.cut ((fun x i => x (f i)) ⁻¹' s) := by
  simpa using! E.pad_cube P.U (E.upVia M hw) hs

lemma up_img (i j F x) :
    E.up M hw ((((E.main P I).test i j F).act w).img x) =
      (((E.lab M J).test (f i) (f j) F).act v).img (E.up M hw x) :=
  (E.reel (P.base 0) w).pad_img (E.reel M v) (E.upVia M hw) (M.route_one f i j F.ray) _

lemma up_pre (i j F x) :
    E.up M hw ((((E.main P I).test i j F).act w).pre x) =
      (((E.lab M J).test (f i) (f j) F).act v).pre (E.up M hw x) :=
  (E.reel (P.base 0) w).pad_pre (E.reel M v) (E.upVia M hw) (M.route_one f i j F.ray) _

lemma up_pair {N : Type} [Fintype N] {u : Shape N} {g : N ↪ J}
    (h : Shape.Split w u v f g) (x y) :
    rk (E.up M h.left x ⊓ E.up M h.right y) = rk x * rk y :=
  (E.pair P.U h (M.route f M.takes_one) (M.route g M.takes_one)
    (fun n => M.routes n _ _ _ _ h.sep)).rk_inf x y

end Engine

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
