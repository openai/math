module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PathUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Summing places, and transitivity of sector inclusion. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {u : R.Place} {ι : Type}

private noncomputable def degAdd (R : Arith) : R.UnitForm →+ ℝ where
  toFun := Form.deg
  map_zero' := by
    change R.unit.form.deg = _
    exact R.unit.deg_form.trans R.deg_unit
  map_add' L M := by
    change ((L.tensor M).reframe (tLUnit _)).deg = _
    rw [Form.deg_reframe, Form.deg_tensor, R.rank_unit, one_mul, mul_one, add_comm]

public theorem exists_sum [fi : Fintype ι] [Nonempty ι] (v : ι → R.Place)
    (hc : Pairwise fun i j => (v i).Coprime (v j)) :
    ∃ u : R.Place, u.Groups v ∧ ∀ t, u.path t = ∑ i, (v i).path t := by
  let u : R.Place := {
    path t := manyPath v (fun _ => t)
    weight := ∑ i, (v i).weight
    weight_pos := Finset.sum_pos (fun i _ => (v i).weight_pos) Finset.univ_nonempty
    path_mono := fun _ _ h => manyPath_mono _ (fun _ => h)
    path_zero := map_zero (manyPath v)
    path_add := fun a b => map_add (manyPath v) (fun _ => a) (fun _ => b)
    path_deg := fun t => by
      rw [manyPath_apply, Finset.sum_mul]
      exact (map_sum (degAdd R) _ _).trans (Finset.sum_congr rfl fun i _ => (v i).path_deg _) }
  have p (t) : u.path t = ∑ i, (v i).path t := manyPath_apply ..
  refine ⟨u, ⟨inferInstance, ?_, hc, ?_⟩, p⟩
  · intro i t ht
    rw [p]
    exact Finset.single_le_sum (fun j _ => ((v j).path_zero).ge.trans ((v j).path_mono ht))
      (Finset.mem_univ i)
  · intro f
    obtain rfl := Subsingleton.elim f fi
    rfl

public theorem Groups.paths [Grouping R] [Fintype ι] {v : ι → R.Place}
    (h : u.Groups v) (t) :
    u.path t = ∑ i, (v i).path t := by
  have : Nonempty ι := by
    by_contra! he
    have := h.sum_weight
    exact u.weight_pos.ne (by simpa using this)
  obtain ⟨w,hw,hp⟩ := exists_sum v h.coprime
  rw [h.api.unique hw]
  exact hp t

public theorem SectorOf.in_sector [Grouping R] {w v : R.Place}
    (hw : w.SectorOf v) (hv : v.SectorOf u) : w.SectorOf u := by
  classical
  obtain ⟨ι,v,hv,i,rfl⟩ := hv
  obtain ⟨κ,w,hw,k,rfl⟩ := hw
  have := hv.finite
  have := hw.finite
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let z : κ ⊕ {j // j ≠ i} → R.Place := Sum.elim w (fun j => v j.1)
  refine ⟨_,z,⟨inferInstance, ?_, ?_, ?_⟩, .inl k, rfl⟩
  · rintro (a | a)
    · exact (hw.under a).trans (hv.under i)
    · exact hv.under a.1
  · rintro (a | a) (b | b) h
    · exact hw.coprime (fun e => h (congrArg _ e))
    · exact (hw.api.coprime_iff _).mp (hv.coprime b.2.symm) a
    · exact ((hw.api.coprime_iff _).mp (hv.coprime a.2.symm) b).symm
    · exact hv.coprime (fun e => h (congrArg _ (Subtype.ext e)))
  · suffices ∑ a, (z a).weight = u.weight by
      intro f
      exact (Finset.sum_congr (by ext; simp) (fun a _ => rfl)).trans this
    rw [Fintype.sum_sum_type, ← hv.sum_weight,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => (v j).weight) i]
    exact congrArg (· + _) hw.sum_weight

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
