module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Promo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.LatticeModifications.Revenue.Unit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-! Unary tiling extends along skiffs. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Supply Cuisine Emission

open Tide UV Origin
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {n : Nat.Primes} {l : S.Scope n} {a : S.QuakeShape} {z : Origin l a}
variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Theme I} {x : Years K T} {m : T.Records} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {G : Face} {σ : Bay G} {r : Fleet l U (x.lamp m)}

omit [Serre.Available] in
private theorem top_of {C : Ac} [Abel C] [Measured C] {X : C} {p : Sb X}
    (h : len C p.quot = 0) : p = ⊤ := by
  have a := (len C).sb_add_quot p
  rw [h,add_zero, ← Sb.rk_top] at a
  by_contra e
  exact (rk_strictMono (lt_of_le_of_ne le_top e)).ne a

theorem tiled [Coast]
    (a : Primed U p s G m)
    (live : ∀ f, z.Valid f → Live (m.station U G) (r f) σ.Wide)
    (pay : ∀ f, z.Valid f → (r f).Good (m.station U G) σ.Wide (UV.fare (z.rent f)))
    (tiles : ∀ t : Buoy I K, t.Valid (x.harbor U G m) → σ.Wide t.fare →
      ∀ f, z.Valid f → ∀ π : Finpartition f.u,
        UV.cut r t.fare (t.batch (x.harbor U G m)) f =
          π.parts.inf fun v => UV.cut r t.fare (t.batch (x.harbor U G m)) (f.shrink v)) :
    Tiled z m σ r := by
  intro w A y k c hw sw
  have cost (f) (hf : z.Valid f) : len _ (UV.cut r w A f).quot = c * z.rent f :=
    ((pay f hf).earns hw sw).unit_length Set.univ |>.trans (congrArg (c * ·) (fare_univ ..))
  have nn : 0 ≤ c := ge_of_tendsto sw.mass (.of_forall fun _ =>
    mul_nonneg (weight_nonneg ..) (PIT.Station.unit_pos ..).le)
  constructor
  · intro f hf π
    obtain e|e := nn.eq_or_lt
    · subst c
      have eq (g) (hg : z.Valid g) : UV.cut r w A g = ⊤ := top_of ((cost g hg).trans (zero_mul _))
      rw [eq f hf]
      exact top_unique (Finset.le_inf fun v hv => (eq _ (hf.shrink (π.le hv))).ge) |>.symm
    obtain ⟨t,ht,rfl,i,d⟩ := a.moored sw e
    have eq (g) (hg : z.Valid g) :
        i.sub (UV.cut r t.fare (t.batch (x.harbor U G m)) g) = UV.cut r t.fare A g :=
      (live g hg).skiff hw d Set.univ
    erw [← eq f hf,tiles t ht hw f hf π,map_finset_inf]
    exact Finset.inf_congr rfl fun v hv => eq _ (hf.shrink (π.le hv))
  · intro f hf π
    rw [cost f hf,← z.sum_rent f π,Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv => cost _ (hf.shrink (π.le hv))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
