module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Tango
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Normalize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Upper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column.Displacement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent.API

/-!
# At the residue field

Final reduction to the column comparison. We realize a column from a
normalized board over the residue field, compare breaks to the actual
(left) column, and apply the unique **inertia** comparison, making it
equivariant also for each other needed operator by conjugation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern

open Filter Function
open scoped LaurentSeries
open BSD BSD.P3 BSD.P3.Timepiece BSD.Common.Hodge
open WeilGroup Cyc Hub

variable {p : Nat.Primes} {W : Subgroup (WeilGroup p)}
  {H K : Level p} {σ : J p}
  {D : Board W (k0 p)}

lemma supply (p : Nat.Primes) : Supply p where
  unbounded H n := by
    obtain ⟨K,ψ,h⟩ := wild_exists H ((p : ℕ)*n+1) (by
      rw [Nat.dvd_add_right (dvd_mul_right ..)]
      exact p.2.not_dvd_one)
    exact ⟨K,_,(Nat.le_mul_of_pos_left n p.2.pos).trans (Nat.le_succ _),
      h.step,h.rel_eq,h.lower⟩
  breaks st mem ne := exists_lower ((under_step st).stable mem) ne

namespace Face

variable (e : Face D)

def digit (H : Level p) : e.sea := ⟨_, e.parameter_sea H⟩

lemma digit_spec (H : Level p) :
    e.digit H ∈ layerField e.sea H ∧ ‖e.digit H‖ = ρ H :=
  ⟨(e.sea_stage ..).mpr ⟨_,rfl⟩,(e.norm exact_T).trans (zpow_one _)⟩

/-- The second tower. -/
abbrev column : Column p where
  F := e.sea
  S := e.s
  norm_S x := e.act_norm e.anchor_acts x.val
  S_smul σ x := Subtype.ext (e.interlace e.anchor_acts σ x.val)
  κ := e.coeff
  S_κ a := by
    apply Subtype.ext
    have h := e.act_κ e.anchor_acts a
    rw [power,deg_anchor,neg_neg,Int.toNat_one,pow_one] at h
    exact h
  smul_κ σ a := by
    apply Subtype.ext
    have h := e.act_κ (e.inertia_acts σ) a
    rw [power,σ.property.1,neg_zero,Int.toNat_zero,pow_zero,pow_one] at h
    exact h
  residue {x} := e.residue x.val
  periodic x := by
    obtain ⟨m,pos,fix⟩ := (eventually_pos.and (e.period.mp x.2)).exists
    exact ⟨m,pos,Subtype.ext ((e.s_pow ..).trans fix)⟩
  smooth x := by
    obtain ⟨H,h⟩ := e.jointly x.val
    exact ⟨H,(e.sea_stage ..).mpr h⟩
  parameter H := ⟨_,e.digit_spec H⟩
  discrete H x hx ne := by
    obtain ⟨y,hy⟩ := (e.sea_stage ..).mp hx
    have yn : y ≠ 0 := fun g => ne (Subtype.ext (by rw [← hy,g,map_zero]; rfl))
    exact ⟨_,(congrArg (‖·‖) hy.symm).trans (e.norm (scroll_exact yn))⟩
  complete_of_tb H _ hm _ := e.complete_sea H hm

lemma lower (st : Step H K) (mem : σ ∈ H) (ne : σ ∉ K)
    {b} (h : Lower K σ b) : e.column.Lower K σ b := by
  refine ⟨_,(e.digit_spec K).1,(e.digit_spec K).2,?_⟩
  change ‖e.act σ.val (e.i K (T _)) - e.i K (T _)‖ = _
  rw [e.act_stable ((under_step st).stable mem), ← map_sub, ← zpow_natCast,
    Nat.cast_add_one]
  exact e.norm (D.breaks st mem ne h)

lemma match_column : (left p).Match e.column := by
  intro H K st σ mem ne b
  rw [left_lower]
  refine ⟨e.lower st mem ne,fun h => ?_⟩
  obtain ⟨b',h'⟩ := e.supply.breaks st mem ne
  rwa [h.unique (e.lower st mem ne h')]

end Face

universe u

/-- From the column comparison in its inertia-uniqueness aspect. -/
theorem focus (p : Nat.Primes) : Recognizes.{u} (enamel p) := by
  intro W hw R _ _ _ D
  have adm : Admits W := hw
  have hD : Solved D := by
    refine reduction adm (supply p) ?_ D
    intro D' normal
    obtain ⟨e⟩ := has_face adm (supply p) normal
    apply e.solved
    obtain ⟨P,norm,inertia,-,uniq⟩ :=
      BSD.P3.Timepiece.Recognition.Tangent.match_iso (left_closed p) e.match_column
    exact ⟨P.toRingHom,⟨norm,inertia⟩,fun Q hQ => RingHom.ext (uniq Q hQ.norm hQ.inertia)⟩
  obtain ⟨s,hs,uniq⟩ := hD
  exact ⟨s,reads.mp hs,fun t ht => uniq t (reads.mpr ht)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern
