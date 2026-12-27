module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Tick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Weft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Glitter.Glitter
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Uniform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.RatchetCulmination
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Grid.Verdict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Horologium

/-!
# Running the phase probes

* Build weft and probe operators.
* `Sky.run`: uniform covariance. The shadow experiments are algebraic
  in the slot projections and leaf pieces, with a priori uniform Laurent
  shapes. Every entry goes through the rank quotient.
* Obtain a phase resolution, pure in the absolutely calibrated chart.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat BSDSpec.Timepiece.Comb P2 Refinement

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n n' : ℕ}

@[expose] public section

variable (A : Drama R z c p n) (P : Carousel p)

abbrev Drama.weft : Weft (A.grid P.fob) :=
  (A.tick P).base

def Drama.Z (e : Bool ↪ Axis z) (k : Bool → P.K) (Z : BSDSpec.Timepiece.Comb.Probe) : End (W R c n) :=
  Z.run (A.weft P) (A.frame P.fob e k)

end

public theorem W_char (R : Realization) (p : Nat.Primes) :
    ((p : ℕ) : End (W R p 1)) = 0 := by
  apply End.ext
  apply ObjectProperty.hom_ext
  let r := (LengthInf.finite R.sat.RAb).ι.mapEndRingHom (W R p 1)
  change r p.val = r 0
  rw [map_zero, map_natCast]
  change ((p : ℕ) : End (R.Wmod (p.val ^ 1))) = 0
  have hc := R.Wmod_end_char (p.val ^ 1)
  exact (congrArg (Nat.cast (R := End (R.Wmod (p.val ^ 1)))) (pow_one p.val).symm).trans hc

public theorem Drama.tuned (A : Drama R z p p 1) (P : Carousel p) :
    ∃ S : Spin len p (W R p 1), Tuned (A.weft P) S := by
  exact ((A.grid P.fob).verdict p (W_char ..)).phase_exists _
    ((A.tick P).tuning (W_char ..)).some

open Glitter

section

variable (A : ℕ → Drama R z c p n) (P : Carousel p)
variable (e : Bool ↪ Axis z) (k : Bool → P.K)

private lemma shape (r a : ℝ) :
    Uniform (fun l => comb ((A l).weft P) ((A l).frame P.fob e k) r a) :=
  Slot.uniform_write
    (fun l => ((A l).weft P).slot ((A l).frame P.fob e k) ((P.fob (k false)).kappa R * r))
    (c := fun b => (P.fob (k b)).kappa R) (fun _ => rfl) false ((P.fob (k false)).kappa R * a)

private lemma chip_eq (l : ℕ) (j : ℤ) (a b : ℝ) :
    chip ((A l).frame P.fob e k) j a b =
      (A l).part (e false) ((P.fob (k false)).wet R) j a b := by
  let X := P.fob (k false)
  change ((A l).rail (e false) X).part j (X.kappa R * a) (X.kappa R * b) = _
  rw [Drama.rail_part, mul_div_cancel_left₀ _ (X.kappa_pos R).ne',
    mul_div_cancel_left₀ _ (X.kappa_pos R).ne']

end

namespace Sky

variable {α : ℝ} {u : Ultrafilter ℕ}
variable {A : ℕ → Drama R z c p n} {A' : ℕ → Drama R z c p n'}
variable {θ : uW u R c n ⟶ uW u R c n'}
variable {e : Bool ↪ Axis z}
variable (η : Sky u A A' (AxBlock.of e) α θ)
variable (P P' : Carousel p) (k : Bool → P.K) (k' : Bool → P'.K)
variable (eq : ∀ b, P'.fob (k' b) = (P.fob (k b)).rot α)
include η eq

private lemma on_chip (j a b) :
    Like (reel R u) _ _ θ
      (fun l => chip ((A l).frame P.fob e k) j a b)
      (fun l => chip ((A' l).frame P'.fob e k') j a b) := by
  simp_rw [chip_eq, Drama.part]
  have h := η.high _ (show ((P.fob (k false)).wet R).rot α =
    (P'.fob (k' false)).wet R by rw [eq, Fob.wet_rot]) false j
  unfold Like
  simp only [End.coeHom_sub, Ultra.rawArrow_sub, Preadditive.sub_comp, Preadditive.comp_sub]
  exact congrArg₂ (· - ·) (h a) (h _)

private lemma on_comb (r a : ℝ) (j t : Bool → ℤ) :
    Like (reel R u) _ _ θ
      (fun l => (comb ((A l).weft P) ((A l).frame P.fob e k) r a).entry t j)
      (fun l => (comb ((A' l).weft P') ((A' l).frame P'.fob e k') r a).entry t j) := by
  let s := (P.fob (k false)).kappa R
  let s' := (P'.fob (k' false)).kappa R
  let m : Glaze p := Fur.coupon ⊤ (s * r)
  let m' : Glaze p := Fur.coupon ⊤ (s' * r)
  let g : Bool → WeilGroup p := fun _ => 1
  have es (x : ℝ) : s' * x = stride α g * (s * x) := by
    unfold s' g
    rw [stride_unit, eq, Fob.kappa_rot, mul_assoc]
  have h : Switch α g m.pack m'.pack := by
    refine Glaze.switch _ (by simp [g]) fun σ τ _ => ?_
    rw [Fur.coupon_top, Fur.coupon_top, mul_max_of_nonneg _ _ (stride_pos α g).le, mul_zero, es]
  exact η.write P.fob P'.fob k k' (fun b => by simp [g, eq])
    m.tight m'.tight h (es a) false j t

/-- Covariance of the probes. Dimensionless recipe stays fixed under
rotation of chart origins; so do the resulting experiments (more precisely,
they intertwine, even under rank-ultralimit comparisons). -/
public theorem run (Z : BSDSpec.Timepiece.Comb.Probe) :
    (reel R u).rawArrow (uW u R c n) _
        (fun l => ((A l).Z P e k Z).coeHom) ≫ θ =
      θ ≫ (reel R u).rawArrow _ (uW u R c n')
        (fun l => ((A' l).Z P' e k' Z).coeHom) :=
  Glitter.run (reel R u) _ _ θ (fun l => (A l).weft P) (fun l => (A' l).weft P')
    (fun l => (A l).frame P.fob e k) (fun l => (A' l).frame P'.fob e k')
    (η.on_chip P P' k k' eq)
    (fun r _ => shape A P e k r)
    (fun r _ => shape A' P' e k' r)
    (fun r _ a t j => η.on_comb P P' k k' eq r a j t) Z

end Sky

open BirchSwinnertonDyer.BSDSpec.Timepiece (depth)

public theorem absolute_transitive (M : Refinement R z p p) :
    ((M.drama 1).weft (.classic p)).TransitiveAt p (phase p (depth p)) := by
  exact absolute_transitive_aux M

public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.pure (M : Refinement R z p p) :
    ∃ S : Spin len p (W R p 1), Tuned ((M.drama 1).weft (.classic p)) S ∧
      S.proj {phase p (depth p)} = 1 := by
  obtain ⟨S, h⟩ := (M.drama 1).tuned (.classic p)
  exact ⟨S, h, h.transitive _ (absolute_transitive M)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
