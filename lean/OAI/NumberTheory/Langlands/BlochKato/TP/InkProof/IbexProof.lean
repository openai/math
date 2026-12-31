module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ibex
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Resin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.ArityAPI.Arity
public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
import OAI.NumberTheory.Langlands.BlochKato.TP.InkProof.IbexEll
import OAI.NumberTheory.Langlands.BlochKato.TP.InkProof.IbexScalar
import OAI.NumberTheory.Langlands.BlochKato.TP.InkProof.IbexCompact
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Gauge.Detect

/-!
# Both Ink estimates on boxes

Packaging the pulse estimates.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.InkProof

set_option autoImplicit false

open Budget Studio Pad ED
open Cap hiding Cost

private theorem pull {E : Point} {X Y : Type} [MulAction E.M X] [MulAction E.M Y]
    {f : X → Y} (hf : E.Equivar f) (hi : Function.Injective f)
    {s : Set Y} (hs : E.Compact s) (hr : s ⊆ Set.range f) : E.Compact (f ⁻¹' s) := by
  rcases hs with rfl | ⟨y, rfl⟩
  · exact .inl rfl
  obtain ⟨x, rfl⟩ := hr (MulAction.mem_orbit_self y)
  exact .inr ⟨x, Set.ext fun _ =>
    exists_congr fun g => by dsimp only; rw [← hf, hi.eq_iff]⟩

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [CommRing R] (B : Budget R (Cost (Pole K)))
variable (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable (w : Widths) (d : ℕ →₀ Pole K)

local notation "D" => B.cadre E w
local notation "a" => (d, 0)

private def ι (G : Coef) : ((D).X G d) →ₗ[E.R] Pulse B G :=
  (B.includeCadre E w G).comp ((D).X G d).subtype

local notation "ιd" => ι B E w d

private theorem inj (G : Coef) : Function.Injective (ιd G) :=
  (B.includeCadre_injective E w G).comp Subtype.val_injective

private theorem mem (G : Coef) (hc : B.Closed) (x) : ιd G x ∈ B.pulse G a :=
  (B.mem_slot (E := E) hc).mp x.prop

private theorem lift (G : Coef) (hc : B.Closed) {y} (h : y ∈ B.pulse G a) :
    ∃ x, ιd G x = y := by
  have hy := (B.mem_slot (E := E) hc).mpr h
  rw [← B.includeCadre_image E w G d] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨⟨x, hx⟩, rfl⟩

private theorem compact (G : Coef) (hc : B.Closed) {s : Set (Pulse B G)}
    (hs : E.Compact s) (hm : ∀ x ∈ s, x ∈ B.pulse G a) : E.Compact (ιd G ⁻¹' s) :=
  pull (fun g x => map_smul (ιd G) (E.of g) x) (inj ..) hs
    (fun _ hx => lift B E w d G hc (hm _ hx))

local notation "Z" m:arg => Coef.of (ZMod m)

private theorem scalar (hc : B.Closed) :
    ((D).piano d).Ink 8 (B.resin E w d) where
  zero _ _ := Bounded.zero zero_le_one
  mono _ _ _ _ _ h _ hx := Bounded.mono hx h
  compact m _ _ hr :=
    compact B E w d (Z m) hc (compact_bounded E hc a (zero_le_one.trans hr))
      (fun _ => Bounded.mem)
  neg m _ r hr x hx :=
    Bounded.mono (Bounded.neg (x := ιd (Z m) x) hx) (by norm_num; linarith)
  sum m _ k _ r hr x hx := by
    change B.Bounded a _ (ιd (Z m) (∑ i, x i))
    rw [map_sum]
    have hr₀ := zero_le_one.trans hr
    exact (bounded_sum hx).mono (le_mul_of_one_le_left (by positivity) (by norm_num))
  detect m _ n hd r hr h x hx := by
    apply inj B E w d (Z m)
    exact Bounded.detect (y := ιd (Z m) x) hx hd (by norm_num at h; linarith)
  red hd _ hr _ hx := (bounded_red hd hx).mono (by linarith)
  div m n _ _ x _ hr hx :=
    (bounded_div (x := ιd (Z (n * m)) x) hx).mono (by norm_num; linarith)

variable [Algebra K0 R] [SMulCommClass K0 E.R R] [B.Scalar]
variable [IsReduced R] [RadAPI] [Quartic] [Package] [ArityAPI]

private theorem elliptic (h : B.Radial E) :
    ((D).tower d).Ink 8 ((B.dye E w).banks d) where
  zero _ _ := Gauge.zero h.closed zero_le_one
  mono _ _ _ _ _ hr _ hx := Gauge.mono hx h.closed hr
  compact m _ _ hr :=
    compact B E w d (Coef.pair m) h.closed (compact_gauge E h.closed a (one_pos.trans_le hr))
      (fun _ => Gauge.mem)
  neg m _ r hr x hx :=
    (Gauge.neg (x := ιd (Coef.pair m) x) hx h.closed).mono h.closed (by norm_num; linarith)
  sum m _ k _ r hr x hx := by
    change B.Gauge a ((8 : ℕ) * (k * r)) (ιd (Coef.pair m) (∑ i, x i))
    rw [map_sum, Nat.cast_ofNat]
    exact gauge_sum h.closed (zero_le_one.trans hr) hx
  detect m _ n hd r hr h' x hx := by
    apply inj B E w d (Coef.pair m)
    rw [Nat.cast_ofNat] at h'
    exact Gauge.detect (y := ιd (Coef.pair m) x) hx h hd (one_pos.trans_le hr) h'.le
  red hd _ _ _ hx := gauge_red h.closed hd hx
  div m n _ _ x r hr hx := by
    rw [Nat.cast_ofNat]
    exact gauge_div h.closed (one_pos.trans_le hr) (mem B E w d (Coef.pair (n * m)) h.closed x) hx

theorem ibex (h : B.Radial E) : (D).Ibex (B.dye E w) (B.resin E w) where
  ink := ⟨8, by decide, fun d => ⟨elliptic B E w d h, scalar B E w d h.closed⟩⟩
  all_sm d m _ :=
    Set.eq_univ_of_forall fun x => Bounded.all (mem B E w d (Z m) h.closed x)
  exact_sm d m n _ _ hd r _ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact bounded_red hd hy
    · intro hx
      obtain ⟨y, hy, e⟩ := bounded_lift hd hx
      obtain ⟨z, rfl⟩ := lift B E w d (Z n) h.closed hy.mem
      exact ⟨z, hy, inj B E w d (Z m) e⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.InkProof
