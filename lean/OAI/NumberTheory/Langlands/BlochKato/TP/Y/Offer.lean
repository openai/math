module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Port.Landing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Plain
public import OAI.NumberTheory.Langlands.BlochKato.TP.Color.Bounded
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas

/-!
# Offering a torsion point against any integer pulse

The interpolation targets, in linear form.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Cap ED Filter

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable (B : Budget R U)
variable (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable {M : ℕ}

def post (β : J M) : ZMod M →+ J M where
  toFun k := k • β
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

def offer : J M →+ (Pulse B (ZMod M) →ₗ[E.R] Pulse B (J M)) where
  toFun β := Color.mapLinear E _ (post β)
  map_zero' := by
    ext
    rw [Color.mapLinear_apply, LinearMap.zero_apply, show post (0 : J M) = 0 by
      ext k : 1; exact smul_zero k]
    rw [show Color.map _ 0 = 0 from map_zero (Color.mapHom B.quiet)]
    rfl
  map_add' α β := by
    ext
    rw [LinearMap.add_apply,Color.mapLinear_apply,Color.mapLinear_apply,Color.mapLinear_apply]
    change Color.mapHom _ _ _ = Color.mapHom _ _ _ + Color.mapHom _ _ _
    rw [show post (α + β) = post α + post β from AddMonoidHom.ext
      (fun k => smul_add k α β),map_add]
    rfl

omit [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
theorem offer_label (β : J M) (t : Label B.Trunc ℤ) :
    offer B E β (Color.intOf B.quiet M t) =
      Color.of B.quiet (t.map (· • β)) := by
  change Color.map _ (post β) _ = _
  rw [Color.intOf_apply, Color.map_of]
  congr 1
  ext p : 1
  change (↑(t p) : ZMod M) • β = t p • β
  rw [Int.cast_smul_eq_zsmul]

variable {B}

theorem offer_mem (h : B.Closed) (β : J M) {d : U} {x : Pulse B (ZMod M)}
    (hx : x ∈ B.slot E _ d) :
    offer B E β x ∈ B.slot E _ d :=
  (Budget.mem_slot h).mpr (Color.map_mem_part _ ((Budget.mem_slot h).mp hx))

theorem integer_slot (h : B.Closed) {d : U} {t : Label B.Trunc ℤ}
    (ht : Label.Meas (B.ear d) t) :
    Color.intOf B.quiet M t ∈ B.slot E _ d :=
  (Budget.of_mem_slot h).mpr (fun k => (Budget.mem_ear h).mp (ht.map _ k))

namespace Port

variable [Algebra K0 R] [Quartic] [Package]
variable {ι : Type}

def Picks (P : Port B ι) (η : ι → J M) (d a : U)
    (x : Pulse B (ZMod M)) (y : Pulse B (J M)) : Prop :=
  Answers (P.row E (J M) d a 1) (fun i => offer B E (η i) x) y

structure Opened (P : Port B ι) (η : ι → J M) (m : ℕ) (w : Line R)
    (d a L : U) (V : ℝ) : Prop extends P.Safe E M d a L V where
  float : ∃ t : ℝ, 0 ≤ t ∧ ∀ i,
    Ground (P.wall i) ((floatFee / (m:ℝ)^2) • (L+t • a)) (w - tor R (J.into M (η i)))

variable {E} {P : Port B ι} {η : ι → J M} {m : ℕ} {w : Line R}
  {d a L : U} {V : ℝ}

namespace Opened

variable (h : P.Opened E η m w d a L V) (hc : B.Closed)
include h hc

variable {x : Pulse B (ZMod M)}

private theorem here (hx : x ∈ B.slot E _ d) :
    ∀ᶠ t in atTop, ∀ i, offer B E (η i) x ∈ (P.row E (J M) d a 1 t).W :=
  (eventually_ge_atTop (0:ℝ)).mono fun _ ht _ =>
    Budget.slot_mono hc (le_add_of_nonneg_right (smul_nonneg ht h.out)) (offer_mem E hc _ hx)

theorem get (hx : x ∈ B.slot E _ d) : ∃ y, P.Picks E η d a x y :=
  (h.ripe _ le_rfl).answers (h.here hc hx)

theorem choose_map {T : Type} [AddCommGroup T] [Module E.R T]
    {A : Submodule E.R (Pulse B (J M))}
    (hp : Pew (P.row E (J M) d a 1) A)
    (f : T →ₗ[E.R] Pulse B (ZMod M)) (hf : ∀ u, f u ∈ B.slot E _ d) :
    ∃ g : T →ₗ[E.R] Pulse B (J M), ∀ u, g u ∈ A ∧ P.Picks E η d a (f u) (g u) :=
  hp.section_map (fun i => (offer B E (η i)).comp f) (fun u => h.here hc (hf u))

variable [NeZero M] [B.Scalar] [Nonempty ι] [SMulCommClass K0 E.R R]

theorem deal (p : Fare) (hm : p.m = m)
    {t : Label B.Trunc ℤ}
    (tiny : ∀ s, |(t s : ℝ)| ≤ p.T)
    (input : Label.Meas (B.ear d) t)
    {y : Pulse B (J M)} (hy : P.Picks E η d a (Color.intOf B.quiet M t) y) :
    E.Force (V*p.price)
      (Bargain E P.score d a L p.loss y (zap t (map B.truncateAlg w))) := by
  refine h.passive hc p η w ?_ t tiny input y ?_
  · simpa only [Fare.fee,hm] using h.float
  · simp only [Picks, offer_label] at hy
    exact hy

end Opened
end Port

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
