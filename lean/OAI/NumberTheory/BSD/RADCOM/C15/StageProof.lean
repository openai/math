module
public import OAI.NumberTheory.BSD.RADCOM.C14.SimultaneousReturns
public import OAI.NumberTheory.BSD.RADCOM.C15.Propagation
public import OAI.NumberTheory.BSD.RADCOM.C15.Support
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Independence

namespace OAI.NumberTheory.BSD.RADCOM.C15
open Mix

variable {a : ℕ}

/-- Five lanes per axis: 0 (final), 1 (return), 2 (key),
3 and 4 (comparison low/high). -/
private def post (n : ℕ) (i : Fin a) : Post a := ⟨i + a*n, (i,n)⟩

private lemma twin {n m : ℕ} (h : n ≠ m) (i : Fin a) :
    (post n i).Twin (post m i) := by
  have e : a*n ≠ a*m := mt (Nat.eq_of_mul_eq_mul_left i.pos) h
  refine ⟨Post.apart_iff.mpr ?_, rfl⟩
  simpa [post] using And.intro e h

private lemma five (i : Fin a) : List.Pairwise Post.Twin
    [post 1 i, post 0 i, post 2 i, post 3 i, post 4 i] := by
  have : List.Pairwise (· ≠ ·) [1, 0, 2, 3, (4 : ℕ)] := by decide
  change List.Pairwise _ (List.map (fun n => post n i) [1,0,2,3,4])
  exact List.pairwise_map.mpr (this.imp (fun h => twin h i))

public theorem stage
    [RestorationThm] [ReturnsThm] [PropagationThm] [ComparisonThm] [SupportThm] [Independence] :
    Stage := by
  constructor
  intro T _ _ _ W _ _ _ Ps _ a M _ _ _ _ h
  have : M.Restores := RestorationThm.restores M h.scalars

  apply independent M h.pos
  obtain ⟨p,hp⟩ := Ps.exists_mem
  obtain ⟨R₁,prop⟩ := PropagationThm.propagates M
  obtain ⟨R₂,comp⟩ := ComparisonThm.comparison Ps M h
  intro R₀
  let C := max (max R₀ (200 * a)) (max R₁ R₂)
  obtain ⟨R,hR,c,hc⟩ := ReturnsThm.simultaneous M h hp C (post 1) (fun _ => rfl)
  have ca : 200 * (a : ℝ) ≤ C := le_max_of_le_left (le_max_right ..)
  have rpos : 0 < R := lt_of_le_of_lt ((by positivity : 0 ≤ 200 * (a : ℝ)).trans ca) hR
  obtain ⟨⟨r0,_⟩,r1,r2⟩ := (by simpa [C] using hR.le :
    (R₀ ≤ R ∧ 200 * (a : ℝ) ≤ R) ∧ R₁ ≤ R ∧ R₂ ≤ R)
  refine ⟨R,r0,?_⟩
  intro i
  obtain ⟨large,ret⟩ := hc i
  have found := prop R r1 (W.place_weight _) (W.extended _) (five i) ret
  have pair : (post 3 i).Twin (post 4 i) := twin (by decide) _
  have cmp := comp R r2 p hp (c i) pair
  refine ⟨c i, ?_, SupportThm.support Ps M h rpos pair.apart cmp found⟩
  rw [Rat.cast_intCast]
  exact (mul_le_mul_of_nonneg_right ca rpos.le).trans large.le

end OAI.NumberTheory.BSD.RADCOM.C15
