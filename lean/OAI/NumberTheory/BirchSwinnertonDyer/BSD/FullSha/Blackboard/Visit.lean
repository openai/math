module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Grid

/-!
# Moving the center along an infinitesimal path
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open PowerSeries BSD.Common

variable {O R S : Type} [CommRing O] [CommRing R] [CommRing S]
variable {n g : ℕ} {M : Sketch O n}
variable {i : O →+* R} {i' : O →+* S}

/-- A visit departing from a given center, with trajectory in `PowerSeries R`. -/
structure Visit (M : Sketch O n) (i : O →+* R) where
  center : M.G.pt i
  arc : M.G.pt (PowerSeries.C.comp i)
  spec : M.G.map (g := i) constantCoeff (by ext; simp) arc = center

namespace Visit

def still (x : M.G.pt i) : Visit M i where
  center := x
  arc := M.G.map C rfl x
  spec := by
    calc
      _ = M.G.map (RingHom.id R) rfl x := by
        apply GS.map_map_eq
        ext
        simp
      _ = x := M.G.map_id x

/-- Position of a site as center moves. -/
def loc (u : Visit M i) (x : M.G.pt i) : M.G.pt (C.comp i) :=
  M.G.map C rfl x + u.arc

lemma center_loc (u : Visit M i) (x : M.G.pt i) :
    M.G.map (g := i) constantCoeff (by ext; simp) (u.loc x) = x + u.center := by
  rw [loc,map_add,u.spec]
  exact congrArg (· + u.center) (still x).spec

lemma still_loc (z x : M.G.pt i) :
    (still z).loc x = M.G.map C rfl (x+z) :=
  (map_add ..).symm


lemma frame_loc [IsLocalRing R] {u : Visit M i} {x : M.G.pt i} {b : Fin n → R}
    (hb : M.Frame b (x + u.center)) : M.Frame (C ∘ b) (u.loc x) := by
  refine (Sketch.frame_map_iff constantCoeff (i' := i) (by ext; simp)).mp ?_
  rw [center_loc,show constantCoeff ∘ C ∘ b = b by ext; simp]
  exact hb

lemma frame_nsmul_loc [IsLocalRing R] {u : Visit M i} {x : M.G.pt i} {b : Fin n → R}
    {k : ℕ} (hb : M.Frame b (k • (x + u.center))) :
    M.Frame (C ∘ b) (k • u.loc x) := by
  refine (Sketch.frame_map_iff constantCoeff (i' := i) (by ext; simp)).mp ?_
  rw [map_nsmul,center_loc,show constantCoeff ∘ C ∘ b = b by ext; simp]
  exact hb

/-- Base change, rescaling the parameter at the same time. -/
def meter (f : R →+* S) (a : S) : PowerSeries R →+* PowerSeries S :=
  (rescale a).comp (PowerSeries.map f)

lemma coeff_meter (f : R →+* S) (a : S) (t : PowerSeries R) (m : ℕ) :
    coeff m (meter f a t) = a ^ m * f (coeff m t) := by
  simp [meter,coeff_rescale]

@[simp] lemma meter_C (f : R →+* S) (a : S) (r : R) : meter f a (C r) = C (f r) := by
  ext m
  rw [coeff_meter]
  by_cases m = 0 <;> simp [*, coeff_C]


@[simp] lemma meter_X (f : R →+* S) (a : S) : meter f a X = C a * X := by
  ext m
  rw [coeff_meter]
  by_cases m = 1 <;> simp [*, coeff_X]

lemma meter_comp (f : R →+* S) (h : f.comp i = i') (a : S) :
    (meter f a).comp (C.comp i) = C.comp i' := by
  ext; simp [←h]

def map (u : Visit M i) (f : R →+* S) (h : f.comp i = i') (a : S) : Visit M i' where
  center := M.G.map f h u.center
  arc := M.G.map (meter f a) (meter_comp f h a) u.arc
  spec := by
    rw [← u.spec,GS.map_map,GS.map_map]
    refine M.G.map_congr ?_ _
    ext t
    have := coeff_meter f a t 0
    simpa using this

lemma map_loc (u : Visit M i) (x : M.G.pt i)
    (f : R →+* S) (h : f.comp i = i') (a : S) :
    M.G.map (meter f a) (meter_comp f h a) (u.loc x) =
    (u.map f h a).loc (M.G.map f h x) := by
  rw [loc,loc,map_add,GS.map_map,GS.map_map]
  exact congrArg (· + _) (M.G.map_congr (by ext; simp) _)


/-- Two visits agree up to re-expansion along the arc. -/
def Drifts (u v : Visit M i) (π : R) : Prop :=
  ∀ {S : Type} [CommRing S] [IsLocalRing S] {i' : O →+* S}
    (φ ψ : PowerSeries R →+* S)
    (hφ : φ.comp (C.comp i) = i') (hψ : ψ.comp (C.comp i) = i'),
    (∀ r, φ (C r) = ψ (C r)) →
    φ X ∈ IsLocalRing.maximalIdeal S → ψ X ∈ IsLocalRing.maximalIdeal S →
    φ X = ψ X + ψ (C π) →
    M.G.map φ hφ u.arc = M.G.map ψ hψ v.arc

lemma Drifts.loc [IsLocalRing S] {u v : Visit M i} {π : R} (h : Drifts u v π)
    (x : M.G.pt i) (φ ψ : PowerSeries R →+* S)
    (hφ : φ.comp (C.comp i) = i') (hψ : ψ.comp (C.comp i) = i')
    (hC : ∀ r, φ (C r) = ψ (C r))
    (h₁ : φ X ∈ IsLocalRing.maximalIdeal S) (h₂ : ψ X ∈ IsLocalRing.maximalIdeal S)
    (hX : φ X = ψ X + ψ (C π)) :
    M.G.map φ hφ (u.loc x) = M.G.map ψ hψ (v.loc x) := by
  rw [Visit.loc,Visit.loc,map_add,map_add,h _ _ hφ hψ hC h₁ h₂ hX,GS.map_map,GS.map_map]
  exact congrArg (· + _) (M.G.map_congr (RingHom.ext hC) _)

end Visit


namespace Sketch.Pins

variable (P : M.Pins g)

variable {K : Type} [Field K] [NumberField K] [Places K] {i : O →+* K}

/-- Each allowed motion incurs a cost depending on a point w; it is stationary,
or the translate of a straight line in pin coordinates, through either 0 or w
with direction coordinates of w. -/
def Cheap (w : M.G.pt i) (u : Visit M i) : Prop :=
  (u = Visit.still u.center ∧ w = 0) ∨
  ∃ (v : FPlace K) (h : Fits i v), M.reduction h w = 0 ∧
  ∃ t : Visit M i, (t.center = 0 ∨ t.center = w) ∧
    u.arc = M.G.map C rfl (u.center - t.center) + t.arc ∧
    P.Here t.arc ∧
    ∀ j, P.coord t.arc j = C (P.coord t.center j) + X * C (P.coord w j)

lemma cheap_still (x : M.G.pt i) : P.Cheap 0 (Visit.still x) :=
  Or.inl ⟨rfl,rfl⟩

end Sketch.Pins
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
