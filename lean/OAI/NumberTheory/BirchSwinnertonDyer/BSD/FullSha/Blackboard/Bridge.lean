module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Grid

/-!
# Bridge to Surface
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD.Common

namespace BSD.FullSha.Blackboard


open P2
variable {O : Type} [CommRing O]

/-- Compatibility of projective points on the model with a given Surface. -/
structure Bridge (X : Surface) (M : Sketch O X.n) where
  base : O →+* Qbar
  inj : Function.Injective base
  finite : Algebra.FiniteType ℤ O
  equiv : M.G.pt base ≃+ X.Pt
  ps (x : M.G.pt base) : X.image (equiv x) = M.ps x

namespace Bridge

variable {X : Surface} {M : Sketch O X.n} (B : Bridge X M) {K : Level}

def Compatible (i : O →+* K) : Prop := (algebraMap K Qbar).comp i = B.base

variable {i : O →+* K}

def image (hi : B.Compatible i) : M.G.pt i →+ X.Pt :=
  B.equiv.toAddMonoidHom.comp (M.G.map _ hi)

lemma image_image (hi : B.Compatible i) (x : M.G.pt i) :
    X.image (B.image hi x) = (M.ps x).map (algebraMap K Qbar) :=
  (B.ps _).trans (M.ps_map _ hi x)

lemma coords_image (hi : B.Compatible i) {x : M.G.pt i} {a} (ha : M.Coords x a) :
    X.Coords (B.image hi x) (algebraMap K Qbar ∘ a) := by
  rw [Surface.Coords, image_image]
  exact ha.ps.map _

end Bridge

namespace Sketch

variable {n : ℕ} {M : Sketch O n} {R S : Type} [CommRing R] [CommRing S]

lemma Coords.eq_of_cross [IsLocalRing R] {i : O →+* R} {x y : M.G.pt i}
    {a b} (ha : M.Coords x a) (hb : M.Coords y b)
    (h : ∀ j k, a j * b k = a k * b j) : x = y := by
  obtain ⟨j,hj⟩ := ha.exists_unit
  obtain ⟨k,hk⟩ := hb.exists_unit
  obtain ⟨c,hc⟩ := hj.dvd (a := b j)
  have he (t) : b t = c * a t := by
    apply hj.mul_left_cancel
    rw [h,hc]
    ring
  rw [he, IsUnit.mul_iff] at hk
  exact (ha.smul hk.1).unique (show M.Coords y (c • a) from
    (show b = c • a from funext he) ▸ hb)

lemma map_inj (M : Sketch O n) [IsLocalRing R] {i : O →+* R} {i' : O →+* S}
    (f : R →+* S) (hf : Function.Injective f) (h : f.comp i = i') :
    Function.Injective (M.G.map f h) := by
  intro x y e
  obtain ⟨a,ha⟩ := M.exists_coords x
  obtain ⟨b,hb⟩ := M.exists_coords y
  have ha' := (ha.map f h).ps
  rw [e] at ha'
  refine ha.eq_of_cross hb fun j k => hf ?_
  rw [map_mul,map_mul]
  exact ha'.cross (hb.map f h).ps j k
end Sketch

namespace Bridge

variable {X : Surface} {M : Sketch O X.n} (B : Bridge X M) {K : Level} {i : O →+* K}

lemma image_injective (hi : B.Compatible i) : Function.Injective (B.image hi) :=
  fun _ _ h => M.map_inj _ (algebraMap K Qbar).injective hi (B.equiv.injective h)

private lemma abs_ext {u : AbsPlace} {v : FPlace K} (hu : u.res K = .finite v) (x : K) :
    u.abs (algebraMap K Qbar x) = v.abs x := by
  have : u.abs (algebraMap K Qbar x) = (u.res K).abs x := u.abs_coe (F := K) x
  rw [this,hu]


lemma normal_image (hi : B.Compatible i)
    {u : AbsPlace} {v : FPlace K} (hu : u.res K = .finite v)
    (hv : Fits i v) {x : M.G.pt i} {a} (ha : M.Coords (M.lift hv x) a) :
    X.Normal u (B.image hi x) (algebraMap K Qbar ∘ inc v ∘ a) where
  coords := by
    have h := ha.map _ hv.compat
    rw [M.map_inc_lift] at h
    exact B.coords_image hi h
  small j := by
    rw [Function.comp_apply,abs_ext hu]
    exact abs_inc_le _
  some := by
    obtain ⟨j,hj⟩ := ha.exists_unit
    use j
    rw [Function.comp_apply,abs_ext hu]
    exact (unit_ringAt _).mp hj

lemma congr_of_close (hi : B.Compatible i)
    {u : AbsPlace} {v : FPlace K} (hu : u.res K = .finite v)
    (hv : Fits i v) (π : ringAt v) {x y : M.G.pt i}
    (hc : X.Close u (v.abs (inc v π)) (B.image hi x) (B.image hi y)) :
    M.Congr hv π x y := by
  obtain ⟨a,ha⟩ := M.exists_coords (M.lift hv x)
  obtain ⟨b,hb⟩ := M.exists_coords (M.lift hv y)
  intro R _ _ f hf
  refine (ha.map f rfl).eq_of_cross (hb.map f rfl) fun j k => ?_
  have hd : π ∣ a j * b k - a k * b j := by
    rw [dvd_ringAt, ← abs_ext hu]
    simp only [map_sub,map_mul]
    exact hc (B.normal_image hi hu hv ha) (B.normal_image hi hu hv hb) j k
  have he := map_dvd f hd
  rw [hf, zero_dvd_iff,map_sub,map_mul,map_mul, sub_eq_zero] at he
  exact he

/-- The pins interpreted on the Surface. -/
def pin (P : M.Pins X.g) (j : Fin P.r) : X.Pt :=
  B.equiv (P.atPt B.base j)

lemma image_pin (hi : B.Compatible i) (P : M.Pins X.g) (j) :
    B.image hi (P.atPt i j) = B.pin P j :=
  congrArg B.equiv (P.map_atPt _ hi j)

/-- Site indexing, also records a torsion point and an alias index. -/
abbrev Sites (X : Surface) (r s : ℕ) :=
  Fin r × {t : X.Pt // stride s • t = 0}

open Filter

/-- Existence of arithmetic grids above any chosen aliases. -/
structure Supplies (P : M.Pins X.g) (S : Finset Nat.Primes) : Prop where
  levels : ∀ᶠ K : Level in atTop, ∃ i : O →+* K, B.Compatible i
  sites_finite (s) : Finite (Sites X P.r s)
  aliases (s) : ∃ a : Fin P.r → X.Pt, ∀ j, stride s • a j = B.pin P j
  grids (T : Finset Nat.Primes) (hne : T.Nonempty) (hT : Disjoint S T)
    {menu : Type} [Finite menu] (z : menu → X.Pt)
    (s) (a : Fin P.r → X.Pt) (ha : ∀ j, stride s • a j = B.pin P j) :
    ∀ᶠ K : Level in atTop, ∀ (i : O →+* K) (hi : B.Compatible i),
      ∃ H : Grid M i s (Sites X P.r s) menu,
        H.Sound P {v | v.p ∈ T} ∧
        (∀ t, B.image hi (H.site t) = a t.1 + t.2.val) ∧
        (∀ m, B.image hi (H.z m) = z m)

end Bridge
end BSD.FullSha.Blackboard

end OAI.NumberTheory.BirchSwinnertonDyer
