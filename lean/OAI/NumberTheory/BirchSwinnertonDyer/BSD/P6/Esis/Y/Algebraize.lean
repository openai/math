module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UltraRing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.AffineCurve

/-!
# Algebraization via germs

Constructing a morphism from a curve into a proper variety, and checking
agreement on complex points with prescribed analytic (or continuous) maps.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology
open BSD.Common
open scoped BSD.Common.Analytic

namespace BSD.P6.Esis.Y

variable {X : Sch ℚ}

section

/-! A probe consists of paths in Spec A and X with coordinates agreeing
through an evaluation map from a field F; in our application F is a field
of packets of functions, evaluated as meromorphic germs on the upper half-plane.
-/


public structure Probe (A : Type) [CommRing A] [Algebra ℚ A]
    {F : Type} [Field F] [Algebra A F] (c : X.AffChart) (coord : c.S → F) where
  τ : ℂ
  val : F → ℂ → ℂ
  val_one : ∀ᶠ z in 𝓝[≠] τ, val 1 z = 1
  val_mul (x y : F) : ∀ᶠ z in 𝓝[≠] τ, val (x * y) z = val x z * val y z
  val_zero : ∀ᶠ z in 𝓝[≠] τ, val 0 z = 0
  val_add (x y : F) : ∀ᶠ z in 𝓝[≠] τ, val (x + y) z = val x z + val y z
  src : ℂ → (Sch.spec (algebraMap ℚ A)).pts ℂ
  cont_src : ContinuousAt src τ
  src_eval (a : A) : ∀ᶠ z in 𝓝[≠] τ, val (algebraMap A F a) z = (src z).val a
  dst : ℂ → X.pts ℂ
  cont_dst : ContinuousAt dst τ
  dst_eval (b : c.S) : ∀ᶠ z in 𝓝[≠] τ,
    c.contains (dst z) ∧ val (coord b) z = c.coord b (dst z)

open Ultra

private lemma compare {I : Type} {A B : Type} [CommRing A] [CommRing B]
    [LocallyOfFiniteType X.scheme.hom]
    (l : Filter I) {a : ℚ →+* A} {b : ℚ →+* B} (x : X.pt a) (y : X.pt b)
    (f : I → A →+* ℂ) (g : I → B →+* ℂ)
    (h : X.map (Ultra.base (A := fun _ => ℂ) l f)
        (g := Ultra.base l (A := fun _ => ℂ) (fun _ => algebraMap ℚ ℂ)) (Subsingleton.elim _ _) x
      = X.map (Ultra.base (A := fun _ => ℂ) l g) (Subsingleton.elim _ _) y) :
    ∀ᶠ i in l, X.map (f i) (g := algebraMap ℚ ℂ) (Subsingleton.elim _ _) x =
      X.map (g i) (Subsingleton.elim _ _) y := by
  let r := fun _ : I => algebraMap ℚ ℂ
  let n := netBase l (A := fun _ => ℂ) r
  let x' := X.map (part (A := fun _ => ℂ) f (full l))
    (g := n.of (full l)) (Subsingleton.elim _ _) x
  let y' := X.map (part (A := fun _ => ℂ) g (full l))
    (g := n.of (full l)) (Subsingleton.elim _ _) y
  have h' : X.map _ (n.ι_of _) x' = X.map _ (n.ι_of _) y' :=
    (X.map_map_eq (incl_part _ _) _).trans (h.trans (X.map_map_eq (incl_part _ _) _).symm)
  obtain ⟨d,hd,e⟩ := n.exists_pt_eq h'
  refine d.eventually.mono (fun i hi => ?_)
  have := congrArg (X.map (Pi.evalRingHom (fun _ : d.s => ℂ) ⟨i,hi⟩)
    (g := algebraMap ℚ ℂ) (Subsingleton.elim _ _)) e
  simp only [x', y', X.map_map] at this
  exact this

variable {A : Type} [CommRing A] [Algebra ℚ A] {F : Type} [Field F] [Algebra A F]
  {c : X.AffChart} {coord : c.S → F} (P : Probe A c coord)

namespace Probe

private lemma bridge :
    ∃ (i : F →+* UProd (𝓝[≠] P.τ) (fun _ => ℂ)) (g : ℂ → c.S →+* ℂ),
      i.comp (algebraMap A F) = Ultra.base _ (fun z => (P.src z).val) ∧
      (∀ b, i (coord b) = Ultra.base _ g b) ∧
      ∀ᶠ z in 𝓝[≠] P.τ, X.map (g z) (Subsingleton.elim _ _) c.pt = P.dst z := by
  classical
  let φ := Ultra.mk (𝓝[≠] P.τ) (fun _ => ℂ)
  let i : F →+* UProd (𝓝[≠] P.τ) (fun _ => ℂ) :=
    { toFun := fun x => φ (P.val x)
      map_one' := ((mk_eq _).mpr P.val_one).trans (map_one φ)
      map_zero' := ((mk_eq _).mpr P.val_zero).trans (map_zero φ)
      map_add' x y := ((mk_eq _).mpr (P.val_add x y)).trans (map_add φ _ _)
      map_mul' x y := ((mk_eq _).mpr (P.val_mul x y)).trans (map_mul φ _ _) }
  obtain ⟨z₀,hz₀,-⟩ := (P.dst_eval 0).exists
  let g (z : ℂ) : c.S →+* ℂ := if hz : c.contains (P.dst z) then c.lift hz else c.lift hz₀
  refine ⟨i,g,RingHom.ext (fun a => (mk_eq _).mpr (P.src_eval a)),fun b => ?_,?_⟩
  · exact (mk_eq _).mpr ((P.dst_eval b).mono (fun z hz => show _ = g z b by
      rw [hz.2,c.coord_of_contains hz.1, show g z = _ from _root_.dite_eq_left hz.1]))
  · exact (P.dst_eval 0).mono (fun z hz =>
      (X.map_congr (show g z = _ from _root_.dite_eq_left hz.1) _).trans (c.map_lift hz.1))

include P in
private lemma coeff : ∃ j : c.S →+* F, ∀ b, j b = coord b := by
  obtain ⟨i,g,-,h,-⟩ := P.bridge
  exact ⟨⟨⟨⟨coord, i.injective (by rw [h,map_one,map_one])⟩,
    fun x y => i.injective (by rw [map_mul,h,h,h,map_mul])⟩,
    i.injective (by rw [h,map_zero,map_zero]),
    fun x y => i.injective (by rw [map_add,h,h,h,map_add])⟩, fun _ => rfl⟩

private lemma agree [IsProper X.scheme.hom] (x : X.pts A) (j : c.S →+* F) (hj : ∀ b, j b = coord b)
    (hx : X.map (algebraMap A F) rfl x = X.map j (Subsingleton.elim _ _) c.pt) :
    (X.ofPt x).onPts ℂ (P.src P.τ) = P.dst P.τ := by
  obtain ⟨i,g,hi,hg,he⟩ := P.bridge
  have h : (fun z => (X.ofPt x).onPts ℂ (P.src z)) =ᶠ[𝓝[≠] P.τ] P.dst := by
    refine EventuallyEq.trans (compare _ x c.pt (fun z => (P.src z).val) g ?_) he
    have e : i.comp j = Ultra.base _ g := RingHom.ext fun b =>
      (congrArg i (hj b)).trans (hg b)
    rw [← X.map_map_eq (hi := rfl) (hj := Subsingleton.elim _ _) hi, hx]
    exact X.map_map_eq e _
  have := X.t2Space_pt (algebraMap ℚ ℂ)
  exact tendsto_nhds_unique_of_eventuallyEq
    (((X.ofPt x).continuous_onPts ℂ).continuousAt.comp P.cont_src).continuousWithinAt
    P.cont_dst.continuousWithinAt h

end Probe

/-- Algebraization. Also records agreement at the generic point. -/
public lemma algebraize [IsDedekindDomain A] (h : ¬ IsField A)
    [IsFractionRing A F] [IsProper X.scheme.hom] (P : Probe A c coord) :
    ∃ x : X.pts A,
      (∀ Q : Probe A c coord, (X.ofPt x).onPts ℂ (Q.src Q.τ) = Q.dst Q.τ) ∧
      ∃ j : c.S →+* F, (∀ b, j b = coord b) ∧
        X.map (algebraMap A F) rfl x = X.map j (Subsingleton.elim _ _) c.pt := by
  obtain ⟨j,hj⟩ := P.coeff
  obtain ⟨x,hx⟩ := lift_dedekind (F := F) X h (a := algebraMap ℚ A)
    rfl (X.map j (Subsingleton.elim _ _) c.pt)
  exact ⟨x,fun Q => Q.agree x j hj hx, j,hj,hx⟩

end

end BSD.P6.Esis.Y

end OAI.NumberTheory.BirchSwinnertonDyer
