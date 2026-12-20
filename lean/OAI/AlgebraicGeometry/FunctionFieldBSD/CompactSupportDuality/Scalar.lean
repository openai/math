module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.PocketLaw
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.CartierSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Units
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.QC
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Standard

/-! # Scalars: coherent vanishing and the Cartier sequence -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable (p : ℕ) [Fact p.Prime]

abbrev unitsAlbum : Album p where
  gp := GM p
  val {R} _ _ := .of (Additive Rˣ)
  code _ := gmPt _
  move φ _ := (Units.map φ.toMonoidHom).toAdditive
  natural _ _ _ := gmPt_map ..

abbrev GA := GaGroup (G p)

abbrev scalar : Album p where
  gp := GA p
  val {R} _ _ := .of R
  code _ := gaPt _
  move φ _ := φ.toAddMonoidHom
  natural _ _ _ := gaPt_map ..

def power : Law (unitsAlbum p) (unitsAlbum p) :=
  Law.modeled (p • 𝟙 _) (fun _ => nsmulAddMonoidHom p)
    (fun _ _ => map_nsmul _ _ _)

def dlog : Law (unitsAlbum p) (scalar p) :=
  Law.make {
    act h := h.dlog₁
    move h k φ e a := h.dlog₁_map k φ (seed_move φ e) a }

def wild : Law (scalar p) (scalar p) :=
  Law.make {
    act h := h.C₁
    move h k φ e a := h.C₁_map k φ (seed_move φ e) a }

lemma wild_four [Syn.Cartier] : Law.Four (power p) (dlog p) (wild p) :=
  fun h => ⟨Syn.Cartier.injective₁ h, Syn.Cartier.exact_dlog₁ h,
    Syn.Cartier.exact_C₁ h, Syn.Cartier.surjective₁ h⟩

variable {p}

def scale (z : G p) : Law (scalar p) (scalar p) :=
  Law.make {
    act {_} _ _ {s} _ := AddMonoidHom.mulLeft (s z)
    move h k φ e a := by
      subst_vars
      exact (map_mul φ _ _).symm }

lemma ga_vanish [QCEt] {X : Scheme.{0}} [IsAffine X]
    (s : X ⟶ Sp (G p)) {i : ℤ} (hi : 0 < i) :
    Subsingleton (((GA p).et s).H i) :=
  have := QCEt.vanish X hi
  ((gaEt s).bijective_H (gaEt_bijective s) i).1.subsingleton

open Cx

lemma ga_high [QCEt] {i : ℤ} (hi : 1 < i) : Subsingleton (HC (GA p) i) := by
  let A := (GA p).pocket.bank
  have hv (v) : Subsingleton ((A.L v).H (i-1)) := ga_vanish _ (by omega)
  have : Subsingleton (A.allL.H (i-1)) := (pi.HEquiv _ _).injective.subsingleton
  exact zero_of_exact_zero ((fiber.les A.diff).left (sub_add_cancel i 1))
    inferInstance (ga_vanish _ (by omega))

lemma wild_sections {R : Type} [CommRing R] {s : G p →+* R} (h : Seed s)
    (e : Locus (Sp.pt s).hom) (a : R) :
    ((wild p).et e).arrow.onGlobal (Law.sections (scalar p) s a) =
      Law.sections (scalar p) s (h.C₁ a) :=
  (wild p).section_pair s e _ _
    (fun k φ he => h.C₁_map k φ (seed_move φ he) _)

lemma wild_tail (a : Bool → L p) :
    (wild p).compact 1 ((scalar p).tails a) =
      (scalar p).tails (fun v => (seed_end p v).C₁ (a v)) :=
  (wild p).compact_tails a

lemma scale_tail (z : G p) (a : Bool → L p) :
    (scale z).compact 1 ((scalar p).tails a) =
      (scalar p).tails (fun v => ι v z * a v) :=
  (scale z).compact_tails a

lemma tail_exact (a : Bool → L p) :
    (scalar p).tails a = 0 ↔ ∃ z : G p, ∀ v, ι v z = a v := by
  rw [Album.tails_def, AGp.exact_endPair]
  change (∃ y : (GA p).ratPt, ∀ v,
    (GA p).ratMap (tip p v) y = (gaPt _).symm (a v)) ↔ _
  rw [(gaPt (Sp.pt (RingHom.id (G p)))).surjective.exists]
  refine exists_congr fun y => forall_congr' fun v => ?_
  rw [← (gaPt (tip p v)).injective.eq_iff, AddEquiv.apply_symm_apply,gaPt_ratMap]
  simp [tip]

lemma tails_surjective [QCEt] : Surjective (scalar p).tails :=
  Album.surjective_tails (ga_vanish _ (by decide))

lemma power_et {X : Scheme.{0}} {s : X ⟶ Sp (G p)} (h : Locus s) :
    (power p).et h = p • AbSh.Hom.id _ := rfl

lemma power_compact (i : ℤ) :
    (power p).compact i = nsmulAddMonoidHom p := HCmap_nsmul p

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
