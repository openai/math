module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Good test primes and evaluation grids
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD.Common

namespace BSD.FullSha.Blackboard

open IsLocalRing

variable {O K : Type} [CommRing O] [Field K] [NumberField K] [Places K]

/-- The discrete valuation subring **inside** K, not the completed integers. -/
def ringAt (v : FPlace K) : ValuationSubring K :=
  (localSubring v.Completion).comap (algebraMap K _)

abbrev inc (v : FPlace K) := algebraMap (ringAt v) K

abbrev res (v : FPlace K) := residue (ringAt v)

lemma mem_ringAt {v : FPlace K} {x : K} : x ∈ ringAt v ↔ v.abs x ≤ 1 := Iff.rfl

lemma abs_inc_le {v : FPlace K} (x : ringAt v) : v.abs (inc v x) ≤ 1 :=
  mem_ringAt.mp x.property

def Fits (i : O →+* K) (v : FPlace K) : Prop := ∀ x, v.abs (i x) ≤ 1

namespace Fits
variable {i : O →+* K} {v : FPlace K}

def base (h : Fits i v) : O →+* ringAt v := i.codRestrict _ h

lemma compat (h : Fits i v) : (inc v).comp h.base = i := rfl

end Fits

lemma inc_inj (v : FPlace K) : Function.Injective (inc v) := fun _ _ => Subtype.ext

lemma dvd_ringAt {v : FPlace K} (x y : ringAt v) :
    x ∣ y ↔ v.abs (inc v y) ≤ v.abs (inc v x) := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [map_mul,map_mul]
    exact mul_le_of_le_one_right (v.abs.nonneg _) (abs_inc_le _)
  intro h
  by_cases hx : inc v x = 0
  · rw [hx,map_zero] at h
    have hy := (map_eq_zero v.abs).mp (le_antisymm h (v.abs.nonneg _))
    have : y = 0 := inc_inj v (by rw [hy,map_zero])
    exact this ▸ dvd_zero _
  refine ⟨⟨inc v y / inc v x,?_⟩, inc_inj v ?_⟩
  · rw [mem_ringAt,map_div₀,div_le_one (v.abs.pos hx)]
    exact h
  rw [map_mul]
  exact (mul_div_cancel₀ _ hx).symm

lemma unit_ringAt {v : FPlace K} (x : ringAt v) :
    IsUnit x ↔ v.abs (inc v x) = 1 := by
  rw [isUnit_iff_dvd_one, dvd_ringAt, map_one,map_one]
  exact ⟨fun h => le_antisymm (abs_inc_le _) h,fun h => h.ge⟩

lemma residue_ringAt {v : FPlace K} (x : ringAt v) :
    res v x = 0 ↔ v.abs (inc v x) < 1 := by
  rw [res, residue_eq_zero_iff]
  change ¬ IsUnit x ↔ _
  rw [unit_ringAt]
  exact ⟨fun h => (abs_inc_le _).lt_of_ne h,fun h => h.ne⟩

namespace Sketch
variable {n : ℕ} (M : Sketch O n) {i : O →+* K} {v : FPlace K}

lemma bijective_map_inc (h : Fits i v) :
    Function.Bijective (M.G.map (inc v) h.compat) :=
  M.G.map_bijective_valuation h.compat

def lift (h : Fits i v) : M.G.pt i ≃+ M.G.pt h.base :=
  (AddEquiv.ofBijective _ (M.bijective_map_inc h)).symm

@[simp] lemma map_inc_lift (h : Fits i v) (x : M.G.pt i) :
    M.G.map (inc v) h.compat (M.lift h x) = x :=
  (M.lift h).symm_apply_apply _

def reduction (h : Fits i v) : M.G.pt i →+ M.G.pt ((res v).comp h.base) :=
  (M.G.map (res v) rfl).comp (M.lift h).toAddMonoidHom

/-- The integral lifts coincide modulo π. -/
def Congr (h : Fits i v) (π : ringAt v) (x y : M.G.pt i) : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (f : ringAt v →+* R), f π = 0 →
    M.G.map (g := f.comp h.base) f rfl (M.lift h x) = M.G.map f rfl (M.lift h y)

variable {M} {x y : M.G.pt i} {h : Fits i v} {π : ringAt v}

lemma Congr.reduction_eq (hc : M.Congr h π x y) (hπ : res v π = 0) :
    M.reduction h x = M.reduction h y := hc (res v) hπ

lemma Congr.sub (hc : M.Congr h π x y) : M.Congr h π (y - x) 0 := by
  intro _ _ _ f hf
  rw [map_sub,map_sub,hc f hf,sub_self,map_zero,map_zero]

lemma Congr.add (hc : M.Congr h π x y) (z : M.G.pt i) : M.Congr h π (z+x) (z+y) := by
  intro _ _ _ f hf
  rw [map_add,map_add,map_add,map_add,hc f hf]

variable {g : ℕ}

@[simp] lemma Pins.lift_atPt (P : M.Pins g) (h : Fits i v) (j) :
    M.lift h (P.atPt i j) = P.atPt h.base j := by
  apply (M.bijective_map_inc h).1
  rw [map_inc_lift, map_atPt]

@[simp] lemma Pins.reduction_atPt (P : M.Pins g) (h : Fits i v) (j) :
    M.reduction h (P.atPt i j) = P.atPt ((res v).comp h.base) j := by
  change M.G.map _ _ (M.lift h _) = _
  rw [lift_atPt,map_atPt]

end Sketch

variable {n : ℕ}

/-- One fixed menu at one scale. Sites, menu centres, and framing hyperplane. -/
structure Grid (M : Sketch O n) (i : O →+* K) (s : ℕ) (I menu : Type) where
  site : I → M.G.pt i
  z : menu → M.G.pt i
  b : Fin n → K
  norm (v : Place K) (t : Fin n) : v.abs (b t) ≤ 1
  frame (j : I) (m : menu) : M.Frame b (stride s • (site j + z m))

namespace Grid

variable {M : Sketch O n} {i : O →+* K} {s : ℕ} {I menu : Type} (H : Grid M i s I menu)

def liftB (v : FPlace K) (t : Fin n) : ringAt v :=
  ⟨H.b t,H.norm (.finite v) t⟩

lemma inc_liftB (v : FPlace K) : inc v ∘ H.liftB v = H.b := rfl

variable {g : ℕ}

/-- Additional properties of the grid at the test places and relative to a pinset. -/
structure Sound (P : M.Pins g) (T : Set (FPlace K)) : Prop where
  card : Nat.card I = P.r * stride s ^ (2*g)
  over (j : I) : ∃ t, stride s • H.site j = P.atPt i t
  finite : T.Finite
  nonempty : T.Nonempty
  fits {v} (hv : v ∈ T) : Fits i v
  big {v} (hv : v ∈ T) : Nat.card menu < Nat.card (ResidueField (ringAt v))
  inj {v} (hv : v ∈ T) :
    Function.Injective (fun j => M.reduction (fits hv) (H.site j))
  frame {v} (hv : v ∈ T) (j : I) (m : menu) :
    M.Frame (H.liftB v) (stride s • (M.lift (fits hv) (H.site j) + M.lift (fits hv) (H.z m)))

namespace Sound

variable {H} {P : M.Pins g} {T : Set (FPlace K)} (h : H.Sound P T)

include h

lemma card_pos : 0 < Nat.card I := by
  have := P.pos
  rw [h.card, stride]
  positivity

lemma over_reduction {v} (hv : v ∈ T) (j : I) :
    ∃ t, stride s • M.reduction (h.fits hv) (H.site j) =
      P.atPt ((res v).comp (h.fits hv).base) t := by
  obtain ⟨t,ht⟩ := h.over j
  use t
  rw [← map_nsmul, ht, P.reduction_atPt]

lemma frame_reduction {v} (hv : v ∈ T) (j : I) (m : menu) :
    M.Frame (res v ∘ H.liftB v) (stride s • (M.reduction (h.fits hv) (H.site j) +
      M.reduction (h.fits hv) (H.z m))) := by
  have t := (h.frame hv j m).map (res v) rfl
  rw [map_nsmul,map_add] at t
  exact t

end Sound
end Grid
end BSD.FullSha.Blackboard

end OAI.NumberTheory.BirchSwinnertonDyer
