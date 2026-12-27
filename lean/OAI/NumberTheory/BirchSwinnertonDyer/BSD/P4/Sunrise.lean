module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Flash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Horizon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SurfPrism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.ToV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Rudder

/-!
# Period transitions at one pinned slot

* Coefficient maps including increasing the cutoff. A clear vector
  maps to a clear vector; the arrow for its column maps to the
  corresponding arrow.
* Edge recentering, in the direction paying at the receiving root.
  After projecting at output to a sector throughout which the
  period vectors match, the two columns agree after transport.

All of this takes place on the same slot. To vary it (e.g. start
on a slot with a different pin), use restriction compatibilities.
The only number bounding input precision required here is a horizon
for the seam and desired output truncation; see [Horizon](../Horizon.lean).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4
open Common.Hodge P2 P3 SharedCat
open scoped _root_.Matrix SharedCat.Cut

variable {p : Nat.Primes} {I : Type}
variable {A B : Primary} {c d : ℝ} {N : ℕ}

namespace Primary

/-- Column image on crystalline periods. -/
abbrev forwardDC (f : A.obj ⟶ B.obj) (v : A.DC p) : B.DC p :=
  Cris.map (base p) (f.localV p) v

lemma forwardDC_id (v : A.DC p) :
    forwardDC (B := A) (𝟙 A.obj) v = v := by
  rw [forwardDC,Coeff.id_localV]
  rfl

private lemma dr (A : Primary) (p : Nat.Primes) : (A.obj.localRep p).IsDR :=
  (A.height_spec.localRep p).isDR

lemma exists_prism (p : Nat.Primes) (f : A.obj ⟶ B.obj) (le : c ≤ d) :
    ∃ F, (A.obj.localRep p).Prism (B.obj.localRep p) c d (f.matrix.castInt _) F :=
  (f.isEquivariant.atPrime p p).exists_prism (A.height_spec.localRep p) (dr B p) le

lemma Clear.forward {v} (h : A.Clear p c N v) (f : A.obj ⟶ B.obj) (le : c ≤ d) :
    B.Clear p d N (forwardDC f v) :=
  let ⟨_,k⟩ := exists_prism p f le
  k.clear (f.isEquivariant.atPrime p p) (dr B p) h

lemma Clear.cutoff {v} (h : A.Clear p c N v) (le : c ≤ d) :
    A.Clear p d N v := by
  rw [← forwardDC_id v]
  exact h.forward (𝟙 A.obj) le

end Primary

namespace Sense

variable {R : Realization} [R.World] [Finite I] [LinearOrder I]
  (S : Sense R p I)
variable {ps : List (Cut (STw p I))} {x : I} {t t' : STw p I}

lemma beam_coeff (h : S.Moored ps x) (le : c ≤ d)
    (f : A.obj ⟶ B.obj)
    {F} (g : (A.obj.localRep p).Prism (B.obj.localRep p) c d (f.matrix.castInt _) F)
    (u) (ht : t ≤ t') :
    (S.reel.beam ps A x c u).app t ≫
      ((WAtom.coeff (A.printAt x c) (B.printAt x d) f.matrix).eval S ps).app t t' (by simpa) =
      (S.slot 1 ps).map (homOfLE ht) ≫ (S.reel.beam ps B x d (F *ᵥ u)).app t' := by
  exact S.beam_coeff_aux h le f g u ht

lemma flash_coeff (h : S.Flood ps x N) (le : c ≤ d)
    (f : A.obj ⟶ B.obj) {v} (hv : A.Clear p c N v)
    (ht : t ≤ t') :
    (S.flash ps A x c v).app t ≫
      ((WAtom.coeff (A.printAt x c) (B.printAt x d) f.matrix).eval S ps).app t t' (by simpa) =
      (S.slot 1 ps).map (homOfLE ht) ≫
        (S.flash ps B x d (Primary.forwardDC f v)).app t' := by
  obtain ⟨u,a⟩ := hv
  obtain ⟨F,g⟩ := Primary.exists_prism p f le
  have b : (B.obj.localRep p).Shines d N (Primary.forwardDC f v) (F *ᵥ u) :=
    g.shines (f.isEquivariant.atPrime p p) (Primary.dr B p) a
  rw [S.flash_eq h a,S.flash_eq h b]
  exact S.beam_coeff h.moored le f g u ht

lemma flash_cutoff (h : S.Flood ps x N) (le : c ≤ d)
    {v} (hv : A.Clear p c N v) (ht : t ≤ t') :
    (S.flash ps A x c v).app t ≫
      ((WAtom.coeff (A.printAt x c) (A.printAt x d) (1 : Matrix A.obj.ι A.obj.ι ℤ)).eval
        S ps).app t t' (by simpa) =
      (S.slot 1 ps).map (homOfLE ht) ≫
        (S.flash ps A x d v).app t' := by
  have e := S.flash_coeff h le (𝟙 A.obj) hv ht
  rw [Primary.forwardDC_id] at e
  exact e

open LegTwist

variable {cx cy : ℝ} {E : Cut Seam} {P : Pole} {D : ℕ}
variable {vx vy : A.DC p}

private lemma beam_tran_pair
    (hc : Forward E.val cx cy) (fee : Pays A E.val true P)
    (hN : E.val.Horizon p D N)
    (a : Bool ↪ I)
    (bare : STw.Bare ps)
    (kill : S.Killed ps (edgeCut (a false) (a true) E))
    (hx : S.Flood ps (a false) D) (hy : S.Moored ps (a true))
    {u v}
    (hu : (A.obj.localRep p).Shines cx D vx u)
    (hv : (A.obj.localRep p).Shines cy N vy v)
    (ht : t.leg = 0) (ht' : t'.leg = 0) (le : t ≤ t')
    (paid : t + STw.ofTT p (WAtom.tran A (a false) (a true) cx cy E true P).cost ≤ t') :
    let proj := ((S.maskingIns A (a false) cx).mask ps a t').cut
      {z | (z false,z true) ∈ (A.obj.localRep p).sync E.val vx vy}
    (S.reel.beam ps A (a true) cy v).app t ≫
      ((WAtom.tran A (a false) (a true) cx cy E true P).eval S ps).app t t' paid ≫ proj =
      (S.slot 1 ps).map (homOfLE le) ≫
        (S.reel.beam ps A (a false) cx u).app t' ≫ proj := by
  exact S.beam_tran_aux hc fee hN a bare kill hx hy hu hv ht ht' le paid

/-- Winding rule for a period vector. Coarse signatures:
* x-input precision D, x-depth D;
* y-input precision N (a horizon for D), y-depth N.

To use larger precision, apply `Clear.mono`. To use slots
nearer the pin, apply `Flood.mono`. -/
lemma flash_tran {J : Type} {x y : J} {a : J ↪ I}
    (hc : Forward E.val cx cy) (fee : Pays A E.val true P)
    (hN : E.val.Horizon p D N)
    (hp : S.Lit 1 ps a) (ne : x ≠ y)
    (kill : S.Killed ps (edgeCut (a x) (a y) E))
    (hx : S.Flood ps (a x) D) (hy : S.Flood ps (a y) N)
    (hvx : A.Clear p cx D vx) (hvy : A.Clear p cy N vy)
    {U : Set (J → Phase p)} (m : MeasurableSet U)
    (sync : ∀ z ∈ U, ∀ d, E.val.Matches (z x,z y) d →
      vx = (A.obj.localRep p).shiftPhi d vy)
    (ht : t.leg = 0) (ht' : t'.leg = 0) (le : t ≤ t')
    (paid : t + STw.ofTT p (WAtom.tran A (a x) (a y) cx cy E true P).cost ≤ t') :
    (S.flash ps A (a y) cy vy).app t ≫
      ((WAtom.tran A (a x) (a y) cx cy E true P).eval S ps).app t t' paid ≫
      ((S.maskingIns A (a x) cx).mask ps a t').cut U =
      (S.slot 1 ps).map (homOfLE le) ≫
        (S.flash ps A (a x) cx vx).app t' ≫
        ((S.maskingIns A (a x) cx).mask ps a t').cut U := by
  obtain ⟨u,hu⟩ := hvx
  obtain ⟨v,hv⟩ := hvy
  rw [S.flash_eq hx hu,S.flash_eq hy hv]
  let b : Bool ↪ J :=
    ⟨fun z => if z then y else x, by rintro (_|_) (_|_) <;> simp [ne, ne.symm]⟩
  let V := {z : Bool → Phase p | (z false,z true) ∈ (A.obj.localRep p).sync E.val vx vy}
  have mv : MeasurableSet V :=
    ((A.obj.localRep p).measurableSet_sync E.val vx vy).preimage
      ((measurable_pi_apply false).prodMk (measurable_pi_apply true))
  have mb : Measurable (fun z : J → Phase p => z ∘ b) :=
    measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  have sub : U ⊆ (fun z => z ∘ b) ⁻¹' V := fun z hz => sync z hz
  have proj :
      ((S.maskingIns A (a x) cx).mask ps (b.trans a) t').cut V ≫
      ((S.maskingIns A (a x) cx).mask ps a t').cut U =
      ((S.maskingIns A (a x) cx).mask ps a t').cut U := by
    rw [← Masking.sub _ (hp.active_ins x) ht' b mv]
    exact MCut.of_superset _ (mb mv) m sub
  rw [← proj]
  simp only [← Category.assoc]
  congr 1
  rw [Category.assoc,Category.assoc]
  exact S.beam_tran_pair hc fee hN (b.trans a) hp.bare kill hx hy.moored hu hv ht ht' le paid

end Sense
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
