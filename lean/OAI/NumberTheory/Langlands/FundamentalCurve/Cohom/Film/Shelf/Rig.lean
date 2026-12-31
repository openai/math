module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Fan
import OAI.NumberTheory.Langlands.AFExact

/-!
# Assemble complexes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Shelf

open CategoryTheory.Langlands

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} (s : k.Shelf d)

open Fan Lens

@[instance_reducible]
def rig (w : ℝ) : AF R.C (Q.cat (Prolongation H)) :=
  Q.lift (fun r => (s.c w r).F) (s.res w)

@[instance_reducible]
def gamma (w : ℝ) : AF R.C (Arrow (Prolongation H)) :=
  (s.rig w).seq (tot _)

theorem exact (w) : (s.gamma w).Exact :=
  fun _ _ _ _ _ h => Fan.exact _
    (Q.short_iff.mpr (fun r => (s.c w r).exact h))

@[instance_reducible]
def lens (w Y) : Lens (s.gamma w Y) := scope (s.rig w Y)

theorem detects (w Y) : (s.lens w Y).Detects := Fan.detects _

theorem via (w) {X Y} (f : Mor X Y) :
    (s.lens w X).Via (s.lens w Y) ((s.gamma w).map f)
      (fun r => (s.c w r).F.map f) :=
  Fan.via _

def rigRad (p : Nat.Primes) {u v} (h : u ≤ v) : AT (s.rig u) (s.rig v) where
  app Y := Q.hom (fun r => (s.rad p r h).app Y) (fun b => s.rad_res p b h Y)
  natural f := Q.ext (fun r => (s.rad p r h).natural f)

open Classical in
def gammaRad (p : Nat.Primes) (u v) : AT (s.gamma u) (s.gamma v) :=
  if h : u ≤ v then (s.rigRad p h).post (tot _) else 0


theorem gammaRad_app (p) {u v} (h : u ≤ v) (X) :
    (s.gammaRad p u v).app X = (tot _).map ((s.rigRad p h).app X) := by
  rw [gammaRad,dite_eq_left h]
  rfl

theorem via_rad (p) {u v} (h : u ≤ v) (X) :
    (s.lens u X).Via (s.lens v X) ((s.gammaRad p u v).app X)
      (fun r => (s.rad p r h).app X) := by
  rw [s.gammaRad_app p h]
  exact Fan.via _

@[instance_reducible]
def pair (w : ℝ) : AF R.C (Prolongation H) :=
  ((s.c w left).F).bipTwo (s.c w right).F

def leg (w X) (b : Bool) : Mor (s.pair w X) ((s.c w (side b)).F X) :=
  match b with
  | false => bip.fst
  | true => bip.snd

theorem leg_ext {w X Z} (f g : Mor Z (s.pair w X))
    (h : ∀ b, f ≫ₐ s.leg w X b = g ≫ₐ s.leg w X b) :
    f = g :=
  bip.ext_in (h false) (h true)

theorem pair_exact (w) : (s.pair w).Exact :=
  fun _ _ _ _ _ h => (Arrow.short_iff.mp (s.exact w h)).1

theorem leg_map (w) {X Y} (f : Mor X Y) (b) :
    src.map ((s.gamma w).map f) ≫ₐ s.leg w Y b =
    s.leg w X b ≫ₐ (s.c w (side b)).F.map f :=
  match b with
  | false => s.via w f left
  | true => s.via w f right


theorem leg_rad (p) {u v} (h : u ≤ v) (X b) :
    src.map ((s.gammaRad p u v).app X) ≫ₐ s.leg v X b =
    s.leg u X b ≫ₐ (s.rad p (side b) h).app X :=
  match b with
  | false => s.via_rad p h X left
  | true => s.via_rad p h X right
end Shelf
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
