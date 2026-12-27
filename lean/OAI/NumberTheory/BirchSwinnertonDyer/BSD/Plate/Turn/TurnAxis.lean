module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Module Function
open scoped ComplexOrder ComplexConjugate

namespace BSD.Plate

variable {E F G K : Type}
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
  [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
variable {m n : ℕ}

namespace Turn

variable (J : Turn E) (L : Turn F) {vs : List E} {a b : Blade E}

/-- Interlace v,Jv pairs. -/
def pairs (vs : List E) : List E := vs.flatMap (fun v => [v,J.i v])

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Respects.map_pairs {J : Turn E} {L : Turn F} {f : E →ₗ[ℝ] F}
    (h : J.Respects L f) (vs : List E) :
    (J.pairs vs).map f = L.pairs (vs.map f) := by
  simp [pairs, List.map_flatMap,List.flatMap_map,h _]

omit [FiniteDimensional ℝ E] in
theorem length_pairs (vs : List E) : (J.pairs vs).length = 2 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      change (v :: J.i v :: J.pairs vs).length = _
      simp [ih, Nat.mul_add]

omit [FiniteDimensional ℝ E] in
theorem pairs_length (hlen : vs.length = finrank ℝ E / 2) :
    (J.pairs vs).length = finrank ℝ E := by rw [length_pairs, hlen, J.twice]

omit [FiniteDimensional ℝ E] in
theorem pairs_length_iff : (J.pairs vs).length = finrank ℝ E ↔ vs.length = finrank ℝ E / 2 := by
  rw [length_pairs]
  have := J.twice
  omega

omit [FiniteDimensional ℝ E] in
theorem eval_pairs_sq (ha : J.Right 0 a) (hlen : vs.length = n) :
    Blade.eval (J.pairs vs) (Complex.I ^ (n^2) • (a * Blade.bar a)) =
      ↑((2:ℝ) ^ n * ‖Blade.eval vs a‖^2) := by
  subst n
  exact J.eval_pairs_bar ha _

private theorem exists_calibration :
    ∃ a : Blade E,
      (∀ vs : List E, vs.length = finrank ℝ E / 2 → 0 ≤ Blade.eval (J.pairs vs) a) ∧
      ∃ vs : List E, vs.length = finrank ℝ E / 2 ∧ 0 < Blade.eval (J.pairs vs) a := by
  obtain ⟨z,h⟩ := J.exists_coframe
  have ha := (J.both_wedge h.blue).right
  refine ⟨Complex.I ^ ((finrank ℝ E / 2)^2) •
      (Blade.wedge _ z * Blade.bar (Blade.wedge _ z)), fun vs hlen => ?_, List.ofFn h.vec, by simp, ?_⟩
  · rw [J.eval_pairs_sq ha hlen]
    positivity
  · rw [J.eval_pairs_sq ha (by simp), ← Blade.alt_apply, h.alt_vec,norm_one]
    positivity

theorem exists_axis :
    ∃ o : Axis E, (∃ vs : List E, o.Frame (J.pairs vs)) ∧
      ∀ vs : List E, vs.length = finrank ℝ E / 2 →
        (∀ a, Blade.eval (J.pairs vs) a = 0) ∨ o.Frame (J.pairs vs) := by
  obtain ⟨a,ha,vs,hlen,he⟩ := J.exists_calibration
  obtain ⟨e,hv⟩ := Axis.basis_of_eval_ne (J.pairs_length hlen) he.ne'
  have h : (Axis.ofBasis e).Frame (J.pairs vs) := hv.symm ▸ Axis.frame_ofBasis e
  refine ⟨_,⟨_,h⟩,fun ws hw => ?_⟩
  obtain ⟨c,hc⟩ := h.ratio (J.pairs_length hw)
  rcases (ha ws hw).eq_or_lt with hz | hp
  · rw [hc] at hz
    have : c = 0 := (smul_eq_zero.mp hz.symm).resolve_right he.ne'
    exact Or.inl fun b => by rw [hc,this,zero_smul]
  · exact Or.inr ((((h.pos_iff _).mpr he).frame_iff (J.pairs_length hw)).mpr hp)

/-- The canonical orientation of complex space: interlace v,Jv,... -/
def axis : Axis E := J.exists_axis.choose

theorem exists_pairs_frame : ∃ vs : List E, J.axis.Frame (J.pairs vs) :=
  J.exists_axis.choose_spec.1

theorem eval_pairs_or_frame (hlen : vs.length = finrank ℝ E / 2) :
    (∀ a, Blade.eval (J.pairs vs) a = 0) ∨ J.axis.Frame (J.pairs vs) :=
  J.exists_axis.choose_spec.2 _ hlen

theorem pairs_frame (hlen : vs.length = finrank ℝ E / 2)
    (he : Blade.eval (J.pairs vs) a ≠ 0) : J.axis.Frame (J.pairs vs) :=
  (J.eval_pairs_or_frame hlen).resolve_left fun h => he (h _)

theorem axis_pos_iff : J.axis.Pos a ↔
    ∃ vs : List E, vs.length = finrank ℝ E / 2 ∧ 0 < Blade.eval (J.pairs vs) a := by
  constructor
  · intro ha
    obtain ⟨vs,h⟩ := J.exists_pairs_frame
    exact ⟨vs,J.pairs_length_iff.mp h.length,ha.eval h⟩
  · rintro ⟨vs,hlen,he⟩
    exact ((J.pairs_frame hlen he.ne').pos_iff _).mpr he

theorem axis_nonneg_iff : J.axis.Nonneg a ↔
    ∀ vs : List E, vs.length = finrank ℝ E / 2 → 0 ≤ Blade.eval (J.pairs vs) a := by
  constructor
  · intro ha vs hv
    rcases J.eval_pairs_or_frame hv with h|h
    · exact (h _).ge
    exact ha.eval h
  · intro ha
    obtain ⟨vs,h⟩ := J.exists_pairs_frame
    exact (h.nonneg_iff _).mpr (ha _ (J.pairs_length_iff.mp h.length))

theorem axis_eq_of_pairs_frame {o : Axis E} (h : o.Frame (J.pairs vs)) : J.axis = o := by
  obtain ⟨a,ha⟩ := o.exists_pos
  exact (J.axis_pos_iff.mpr ⟨vs,J.pairs_length_iff.mp h.length,ha.eval h⟩).unique ha

theorem Respects.preserves {J : Turn E} {L : Turn F} {f : E →ₗ[ℝ] F}
    (h : J.Respects L f) (hf : Bijective f) : J.axis.Preserves L.axis f := by
  let e := LinearEquiv.ofBijective f hf
  obtain ⟨vs,hv⟩ := J.exists_pairs_frame
  have h' := (J.axis.preserves_map e).frame hv
  change Axis.Frame _ ((J.pairs vs).map f) at h'
  rw [h.map_pairs] at h'
  rw [L.axis_eq_of_pairs_frame h']
  exact J.axis.preserves_map e

theorem axis_prod : (J.prod L).axis = J.axis.prod L.axis := by
  obtain ⟨vs,h⟩ := J.exists_pairs_frame
  obtain ⟨ws,k⟩ := L.exists_pairs_frame
  apply (J.prod L).axis_eq_of_pairs_frame (vs := vs.map (·,0) ++ ws.map (0,·))
  simpa [pairs, List.map_flatMap, List.flatMap_map] using h.prod k

theorem axis_nonneg_sq (ha : J.Right 0 a) :
    J.axis.Nonneg (Complex.I ^ ((finrank ℝ E / 2)^2) • (a * Blade.bar a)) := by
  apply J.axis_nonneg_iff.mpr
  intro vs hv
  rw [J.eval_pairs_sq ha hv]
  positivity

theorem axis_pos_sq (ha : J.Right 0 a) :
    J.axis.Pos (Complex.I ^ ((finrank ℝ E / 2)^2) • (a * Blade.bar a)) ↔
      Blade.part ((finrank ℝ E / 2 : ℕ) : ℤ) a ≠ 0 := by
  rw [axis_pos_iff, Ne, Blade.part_eq_zero_iff, not_forall]
  constructor
  · rintro ⟨vs,hv,h⟩
    rw [J.eval_pairs_sq ha hv] at h
    obtain ⟨v,rfl⟩ : ∃ v : Fin (finrank ℝ E / 2) → E, vs = List.ofFn v := by
      rw [← hv]
      exact ⟨_,(List.ofFn_get _).symm⟩
    refine ⟨v, fun e => ?_⟩
    rw [Blade.alt_apply] at e
    simp [e] at h
  · rintro ⟨v,e⟩
    refine ⟨List.ofFn v, by simp, ?_⟩
    rw [J.eval_pairs_sq ha (by simp), ← Blade.alt_apply]
    positivity

omit [FiniteDimensional ℝ E] in
theorem eval_pairs_neg (vs : List E) (a : Blade E) :
    Blade.eval ((-J).pairs vs) a = ((-1:ℝ)^vs.length) • Blade.eval (J.pairs vs) a := by
  induction vs generalizing a with
  | nil => simp [pairs]
  | cons v vs ih =>
    change Blade.eval (v :: -(J.i v) :: (-J).pairs vs) a =
      _ • Blade.eval (v :: J.i v :: J.pairs vs) a
    simp [Blade.eval_cons, ih, pow_succ]

theorem signed_neg :
    J.axis.Signed (-J).axis LinearMap.id ((-1) ^ (finrank ℝ E / 2)) := by
  refine ⟨bijective_id, by simp [abs_pow], fun {a} ha => ?_⟩
  obtain ⟨vs,hv,e⟩ := (-J).axis_pos_iff.mp ha
  apply J.axis_pos_iff.mpr
  refine ⟨vs,hv,?_⟩
  rwa [Blade.pull_id, LinearMap.map_smul_of_tower, ← hv, ← J.eval_pairs_neg]

theorem Coframe.pairs_frame {J : Turn E} {z : Fin n → Cov E} (h : J.Coframe z) :
    J.axis.Frame (J.pairs (List.ofFn h.vec)) := by
  have ha := (J.both_wedge h.blue).right
  apply J.pairs_frame (a := Complex.I ^ (n^2) •
    (Blade.wedge _ z * Blade.bar (Blade.wedge _ z))) (by simp [h.finrank_div])
  rw [J.eval_pairs_sq ha (by simp), ← Blade.alt_apply, h.alt_vec,norm_one]
  positivity

theorem pairs_frame_basis [Module ℂ E] [IsScalarTower ℝ ℂ E] (e : Basis (Fin n) ℂ E) :
    (std E).axis.Frame ((std E).pairs (List.ofFn e)) := by
  have he := funext (coframe_basis_vec e)
  rw [← he]
  exact (coframe_basis e).pairs_frame

theorem frame_complex : (std ℂ).axis.Frame [1,Complex.I] := by
  simpa [pairs] using pairs_frame_basis (Basis.singleton (Fin 1) ℂ)

theorem axis_eq_of_pairs {e : Basis (Fin n) ℝ E} (h : J.pairs vs = List.ofFn e) :
    J.axis = Axis.ofBasis e :=
  J.axis_eq_of_pairs_frame (h.symm ▸ Axis.frame_ofBasis e)

end Turn
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
