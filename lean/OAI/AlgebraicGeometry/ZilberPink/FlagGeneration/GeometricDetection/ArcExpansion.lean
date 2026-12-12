module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.MatrixSpecialization

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Formal expansions on linear arcs and the chain rule
-/

open PowerSeries Matrix

variable {K L : Type} [Field K] [CharZero K] [Field L] {Y : Type*} {I : Type}

variable (K L I Y) in
/-- Coordinates, center and embeddings with one distinguished embedding. -/
structure ArcCoordinates where
  x : Y → I → L
  center : I → K
  picks : Set (K →+* L)
  home : K →+* L
  here : Y
  member : home ∈ picks
  at_home (i) : x here i = home (center i)

namespace ArcCoordinates

variable (w : ArcCoordinates K L Y I) (a : I → K)

structure ArcPoint (σ : K →+* L) where
  s : L
  y : Y
  on_arc (i) : w.x y i = σ (w.center i) + s * σ (a i)

def initialPoint : w.ArcPoint a w.home := ⟨0,w.here,fun i => by simp [w.at_home]⟩

def path (i : I) : K⟦X⟧ := C (w.center i) + X * C (a i)

/-- Compatibility along the arc under each chosen embedding. -/
def Along (f : Y → L) (p : K⟦X⟧) : Prop :=
  ∀ σ ∈ w.picks, RationalSpecialization σ (ArcPoint.s (w := w) (a := a) (σ := σ)) p (fun d => f d.y)

variable [Fintype I]

/-- Along an arc, with compatible derivatives satisfying the chain rule
for all derivations. -/
structure ArcDerivative (f : Y → L) (df : I → Y → L)
    (p : K⟦X⟧) (dp : I → K⟦X⟧) : Prop where
  along : w.Along a f p
  deriv (i) : w.Along a (df i) (dp i)
  chain (D : Derivation ℚ K⟦X⟧ K⟦X⟧) :
    D p = ∑ i, D (w.path a i) * dp i

/-- A function with formal expansions and compatible partials along
all linear arcs. -/
def HasExpansion (f : Y → L) (df : I → Y → L) : Prop :=
  ∀ a, ∃ p dp, w.ArcDerivative a f df p dp

namespace HasExpansion

variable {w a} {f g : Y → L} {df dg : I → Y → L}

lemma add (h : w.HasExpansion f df) (k : w.HasExpansion g dg) :
    w.HasExpansion (fun y => f y + g y) (fun i y => df i y + dg i y) := by
  intro a
  obtain ⟨p,d,hp⟩ := h a
  obtain ⟨q,e,hq⟩ := k a
  exact ⟨p+q, fun i => d i + e i,
    fun σ s => (hp.along σ s).add (hq.along σ s),
    fun i σ s => (hp.deriv i σ s).add (hq.deriv i σ s),
    fun D => by simp only [map_add,mul_add,Finset.sum_add_distrib,hp.chain,hq.chain]⟩

lemma mul (h : w.HasExpansion f df) (k : w.HasExpansion g dg) :
    w.HasExpansion (fun y => f y * g y) (fun i y => f y * dg i y + g y * df i y) := by
  intro a
  obtain ⟨p,d,hp⟩ := h a
  obtain ⟨q,e,hq⟩ := k a
  refine ⟨p*q,fun i => p*e i + q*d i,
    fun σ s => (hp.along σ s).mul (hq.along σ s),
    fun i σ s => ((hp.along σ s).mul (hq.deriv i σ s)).add
      ((hq.along σ s).mul (hp.deriv i σ s)),
    fun D => ?_⟩
  rw [D.leibniz,hp.chain,hq.chain,smul_eq_mul,smul_eq_mul,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros; ring

lemma inv (h : w.HasExpansion f df) (e : ∀ y, f y * g y = 1) :
    w.HasExpansion g (fun i y => -(g y * g y * df i y)) := by
  intro a
  obtain ⟨p,d,hp⟩ := h a
  have u : IsUnit p := by
    rw [isUnit_iff_constantCoeff]
    have eq : w.home (constantCoeff p) = f w.here :=
      (hp.along _ w.member).initial (y := w.initialPoint a) rfl
    exact isUnit_iff_ne_zero.mpr <| fun hz =>
      left_ne_zero_of_mul_eq_one (e _) (by rw [← eq,hz,map_zero])
  obtain ⟨q,hq⟩ := isUnit_iff_exists_inv.mp u
  have along : w.Along a g q :=
    fun σ s => (hp.along σ s).of_inverse hq (fun _ => e _)
  refine ⟨q, fun i => -(q*q*d i), along,
    fun i σ s => (((along σ s).mul (along σ s)).mul (hp.deriv i σ s)).neg, fun D => ?_⟩
  have t := D.leibniz p q
  rw [hq,D.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at t
  have de : D q = -(q*q*D p) := by linear_combination -q*t - D q*hq
  rw [de,hp.chain,Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intros; ring

lemma coord [DecidableEq I] (j : I) :
    w.HasExpansion (fun y => w.x y j) (fun i _ => if i = j then 1 else 0) := by
  intro a
  refine ⟨w.path a j,fun i => if i = j then 1 else 0, ?_,?_,?_⟩
  · intro σ _
    simp_rw [ArcPoint.on_arc]
    exact (RationalSpecialization.constant _).add (RationalSpecialization.s.mul (RationalSpecialization.constant _))
  · intro i σ _
    split_ifs
    · exact RationalSpecialization.one
    · exact RationalSpecialization.zero
  · intro
    simp

lemma const (b : L) (p : K) (he : ∀ σ ∈ w.picks, σ p = b)
    (hd : ∀ D : Derivation ℚ K⟦X⟧ K⟦X⟧, D (C p) = 0) :
    w.HasExpansion (fun _ => b) (fun _ _ => 0) := by
  intro a
  refine ⟨C p,fun _ => 0, ?_,fun _ _ _ => RationalSpecialization.zero,fun D => by simp [hd]⟩
  intro σ s
  rw [← he σ s]
  exact .constant _
