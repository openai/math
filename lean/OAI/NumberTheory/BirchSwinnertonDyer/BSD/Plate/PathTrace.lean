module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Access
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Duel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CordFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CordFiberOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cabin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoDual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows

/-!
# Basic operations on paths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

/-! ## Comparison with any reader -/

section
open Common TruncPath Mesh
open scoped Common.Analytic

variable {k V : Type} [Field k]


namespace Bar.Reader

variable {X : QP k} [X.Linked] (S : Reader (QP.trivial k) X)
    (b : V → k →+* Qbar) (d : ℕ)

lemma window :
    ((S.W d).cord b).Window (X.path b d S.a S.z) (fun v => S.trace (arch (b v)) d ℚ) := by
  refine ⟨fun _ => S.trace_inj .., ?_⟩
  let T := std S.a S.z
  have ha : T.a ≫ 𝟙 X = S.a := Category.comp_id _
  have hz : T.z ≫ 𝟙 X = S.z := Category.comp_id _
  apply ((X.path_std b d S.a S.z).pre (((T.side S _ ha hz).w d).cord_B b)).congr_apply
  intro v u p
  refine (T.trace_side S _ ha hz (arch (b v)) d u p).trans ?_
  congr 1

  exact mapTo_id (fun _ => rfl) p

lemma duel {X : QP k} [X.AffCurve] (S : Reader (QP.trivial k) X)
    (b : V → k →+* Qbar) (d : ℕ) :
    ((S.W d).cord b).Duel (X.path b d S.a S.z) (fun v => S.trace (arch (b v)) d ℚ) :=
  ⟨fun _ => S.trace_left .., fun _ => S.trace_right .., (S.window b d).pair⟩

end Bar.Reader

namespace QP

variable (X : QP k) [X.Linked] (b : V → k →+* Qbar) (d : ℕ) (x y : X.Seat)
open Bar.Reader

theorem Hom.impl_path {X Y : QP k} [X.Linked] [Y.Linked] (f : X ⟶ Y)
    (b : V → k →+* Qbar) (d : ℕ) {x y : X.Seat} {x' y' : Y.Seat}
    (hx : x ≫ f = x') (hy : y ≫ f = y') :
    (X.path b d x y).Hom (Y.path b d x' y')
      (fun v => mapTo (f.pt (arch (b v))).hom (f.tip_eq hx _) (f.tip_eq hy _)) := by
  let S := std x y
  let T := std x' y'
  exact (T.window b d).mate (S.window b d) (((S.side T f hx hy).w d).cord_B b)
    (fun v => S.trace_side T f hx hy _ d)

theorem impl_path_trunc {m : ℕ} (h : m ≤ d) :
    (X.path b d x y).Hom (X.path b m x y) (fun _ => trunc h) := by
  induction d, h using Nat.le_induction with
  | base => exact (Cord.hom_id _).congr_apply (fun _ _ => (trunc_refl _).symm)
  | succ d h ih =>
    let S := std x y
    have h' := (S.window b d).mate (S.window b (d+1)) ((S.i d).cord_B b)
      (b := fun _ => trunc (Nat.le_succ d)) (fun v => S.trace_i _ d)
    exact (ih.comp h').congr_apply (fun _ => trunc_trunc (Nat.le_succ d) h)


end QP

end

/-! ## Duality on fibers -/

section
open Mesh
open scoped Common.Analytic

variable {R S k V : Type} [CommRing R] [CommRing S] [Field k]

namespace Bar.Reader

variable {X : QP R} (T : Reader (QP.trivial R) X)

lemma window_fiber (i : R →+* k) [(X.bc i).Linked] (b : V → k →+* Qbar) (d : ℕ) :
    ((T.W d).cordFiber i b).Window ((X.bc i).path b d (T.a.bc i) (T.z.bc i))
      (fun v => T.trace (fiberArch i (b v)) d ℚ) :=
  (T.bc i).window b d

lemma duel_fiber (i : R →+* k) [(X.bc i).AffCurve] (b : V → k →+* Qbar) (d : ℕ) :
    ((T.W d).cordFiber i b).Duel ((X.bc i).path b d (T.a.bc i) (T.z.bc i))
      (fun v => T.trace (fiberArch i (b v)) d ℚ) :=
  (T.bc i).duel b d

end Bar.Reader

end

/-! ## Base change for path cords -/

section
open Common TruncPath Mesh
open scoped Common.Analytic

variable {k V : Type} [Field k]


private lemma Bar.Reader.trace_transport {R : Type} [CommRing R] {X : QP R}
    (T : Bar.Reader (QP.trivial R) X)
    {r s : R →+* ℂ} (h : r = s) (d : ℕ) (u p) :
    T.trace r d ℚ (((T.W d).ptTransport h).ribbon u) p =
      T.trace s d ℚ u (X.pathTransport h d T.a T.z p) := by
  subst s
  rw [Dia.ptTransport_rfl, Dia.Iso.ribbon_refl, QP.pathTransport_rfl]
  rfl

namespace QP

variable (X : QP k) [X.Linked]

theorem impl_path_along {l W : Type} [Field l] (i : k →+* l)
    (b : V → l →+* Qbar) (c : W → k →+* Qbar)
    (j : V → W) (h : ∀ v, (b v).comp i = c (j v))
    (d : ℕ) (x y : X.Seat) :
    ((X.bc i).path b d (x.bc i) (y.bc i)).Over
      ((X.path c d x y).restrict (Mesh.along b c i j h))
      (fun v => X.pathSeam i (h v) d x y) := by
  let T := Bar.Reader.std x y
  exact ((T.window c d).restrict (Mesh.along b c i j h)).mate
    (T.window_fiber i b d) ((T.W d).cordFiber_along i b c j h)
    (fun v => T.trace_transport (congrArg arch (h v)) d)

end QP

end

/-! ## Unit and augmentation; parity and honesty -/

section
open Common TruncPath Mesh
open scoped Common.Analytic

variable {k V : Type} [Field k]

namespace QP

variable (X : QP k) [X.Linked] (b : V → k →+* Qbar) (d : ℕ) (x y : X.Seat)

open Bar Sing

omit [X.Linked] in
private theorem root_one (S : Reader (trivial k) X) :
    (S.root.cord b).Fixed (fun v => bOne ((S.read.obj Ar.empty).pt (arch (b v))) ℚ) :=
  (S.read.obj Ar.empty).cord_bOne b

theorem impl_path_aug : (X.path b d x y).Hom (Cord.unit _) (fun _ => aug) := by
  let S := Reader.std x y
  apply ((S.window b d).pair.left (((S.u d).cord_B b).fixed (root_one X b S))).congr_apply
  intro v p
  exact ((S.ends (arch (b v))).pair_seed 1 p).trans (mul_one _)

theorem impl_path_one : (X.path b d x x).Fixed (fun _ => (1 : X.tPath _ _ _ _)) := by
  let S := Reader.std x x
  apply (S.window b d).fixed
  apply (root_one X b S).hom.of_injective
  · intro v u w e
    have : Nonempty ((S.read.obj Ar.empty).pt (arch (b v))) :=
      ⟨(S.ends (arch (b v))).rootDot.pt⟩
    apply bCnst_injective ((S.read.obj Ar.empty).pt (arch (b v))) ℚ
    rw [bCnst_eq_smul, bCnst_eq_smul]; exact e
  · apply ((S.ev rfl d).cord_B b).congr_apply
    intro v c
    let s := S.ends (arch (b v))
    change _ = s.pair d ℚ c 1 • bOne _ ℚ
    erw [s.pair_one (d := d) (R := ℚ) c, ← bCnst_eq_smul]
    exact s.ev_mark c

theorem impl_path_hasMH (v : V) : ∃ H, (X.path b d x y).MH v H := by
  let S := Reader.std x y
  exact ⟨_, (((S.W d).cord_mh b v).dual).comap (S.window b d).pair.flip.curry
    ((S.window b d).right v)⟩

theorem impl_pathQ_honest (X : QP ℚ) [X.Linked] (d : ℕ) (x y : X.Seat) :
    (X.pathQ d x y).Honest := by
  let S := Reader.std x y
  exact ((S.W d).cordQ_honest.dual).of_injective (S.window placeQ d).pair.flip.curry
    ((S.window placeQ d).right ())

end QP

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
