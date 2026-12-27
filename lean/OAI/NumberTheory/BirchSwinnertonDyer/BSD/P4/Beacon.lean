module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinLane

/-!
# Buoyancy of lanes via star buoyancy

The sum-projector method needs no surjectivity of give at finite poles:
we use a retraction strict at all finite places. At infinity, where
the fee is paid, cutoff invariance anyway follows from the Betti port.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4
open P2 Wide SharedCat Sound

namespace Calm

variable {R : Realization} (p : Nat.Primes) (n : ℕᵒᵖ) {X Y Z : Calm R}

abbrev Hom.testMap (f : X ⟶ Y) : X.test p n ⟶ Y.test p n :=
  f.tide.push ((powerEval R p).obj n)

abbrev Hom.scan (f : X ⟶ Y) (r : ℝ) : (X.test p n).X r ⟶ (Y.test p n).X r :=
  (f.testMap p n).app r

variable (R) in
abbrev testFunctor : Calm R ⥤ Tide (Place ℚ) R.sat.RAb :=
  forget R ⋙ Tide.pushFunctor ((powerEval R p).obj n)

variable (R) in
abbrev scan (r : ℝ) : Calm R ⥤ Wide (Place ℚ) R.sat.RAb where
  obj X := (X.test p n).X r
  map f := f.scan p n r
  map_id X := congrArg (Tide.Hom.app · r) ((testFunctor R p n).map_id X)
  map_comp f g := congrArg (Tide.Hom.app · r) ((testFunctor R p n).map_comp f g)

variable (R) in
instance (r : ℝ) : (scan R p n r).Additive where
  map_add {_ _ f g} :=
    congrArg (Tide.Hom.app · r) ((testFunctor R p n).map_add (f := f) (g := g))

lemma Fits.scan {f : X ⟶ Y} {a : Pole (Place ℚ)} (h : Fits f a) (r : ℝ) :
    (f.scan p n r).Fits (Fee.shift a) :=
  (h r).push _ _ _

/-- No fee at finite places. -/
def Mild (f : X ⟶ Y) : Prop :=
  ∀ r v, ((f.app r).localMap (.finite v)).Fits 1

lemma Fits.mild {f : X ⟶ Y} {a : Pole (Place ℚ)} (h : Fits f a)
    (e : ∀ v, a (.finite v) = 0) : Mild f := by
  intro r v
  have := h r (.finite v)
  change Band.Hom.Fits _ (Toll.shift _) at this
  rwa [e, Toll.shift_zero] at this

lemma Mild.scan {f : X ⟶ Y} (h : Mild f) (r : ℝ) (v : Nat.Primes) :
    ((f.scan p n r).localMap (.finite v)).Fits 1 :=
  (h r v).push _ _ _

variable {ι : Type} [Fintype ι] {S : ι → Calm R}

lemma buoyant_retract (s : ∀ i, X ⟶ S i) (t : ∀ i, S i ⟶ X)
    (e : ∑ i, s i ≫ t i = 𝟙 X) (hs : ∀ i, Mild (s i)) (ht : ∀ i, Mild (t i))
    (b : ∀ i, (S i).Buoyant p) :
    X.Buoyant p := by
  intro n
  refine Tide.Anchored.retract (fun i => b i n)
    (fun i => (s i).testMap p n) (fun i => (t i).testMap p n) (fun r => ?_) ?_
  · let F := scan R p n r
    change ∑ i, F.map (s i) ≫ F.map (t i) = 𝟙 (F.obj X)
    simp only [← F.map_comp, ← F.map_sum, e, F.map_id]
  rintro (v | ⟨⟩) -
  · exact .inl fun i r => ⟨(hs i).scan p n r v,(ht i).scan p n r v⟩
  · exact .inr fun h => Tide.port_inc_strict (X.portTest p n) h

lemma buoyant_fleet (b : ∀ i, (S i).Buoyant p) : (fleet S).Buoyant p :=
  buoyant_retract p _ _ (total S) (fun i => (fits_π S i).mild (fun _ => rfl))
    (fun i => (fits_ι S i).mild (fun _ => rfl)) b

end Calm

namespace Basin

variable (B : Basin) (Y : Primary) (p : Nat.Primes)

def Lights : Prop := ∀ a, (B.buoy Y a).Buoyant p

variable {B Y p} (h : B.Lights Y p)
include h

lemma Lights.harbor (d k n) : (B.harbor d Y k n).Buoyant p :=
  Calm.buoyant_fleet p fun _ => h _

lemma Lights.hub (d n) : (B.hub d Y n).Buoyant p :=
  Calm.buoyant_retract p _ _ (B.take_total d Y n)
    (fun i => (B.fits_take d Y i).mild fun v => by simp [Design.bill])
    (fun i => (B.fits_give d Y i).mild fun _ => rfl)
    (fun _ => h _)

lemma Lights.lane (n) : (B.lane Y n).Buoyant p :=
  h.hub D₀ n

end Basin
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
