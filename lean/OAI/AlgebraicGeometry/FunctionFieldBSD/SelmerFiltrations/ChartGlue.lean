module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Disk

/-! # Tangent sections: intersection with the local lattice -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

open La

private lemma glue_free
    {A B C D X Y Z W : Type}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
    [Module A X] [Module B Y] [Module C Z] [Module D W]
    [Module.Free A X] [Module.Finite A X]
    {a : A →+* B} {b : A →+* C} {c : B →+* D} {d : C →+* D}
    (glue : ∀ y z, c y = d z → ∃ x, a x = y ∧ b x = z)
    (f : X →ₛₗ[a] Y) (g : X →ₛₗ[b] Z) (h : Y →ₛₗ[c] W) (k : Z →ₛₗ[d] W)
    (sq : ∀ x, h (f x) = k (g x))
    (hf : IsBC a f) (hg : IsBC b g) (hh : IsBC c h)
    (y z) (e : h y = k z) :
    ∃ x, f x = y ∧ g x = z := by
  classical
  let bs := Module.Free.chooseBasis A X
  let β := hh.basis (hf.basis bs)
  obtain ⟨u,rfl⟩ := (hf.basis bs).equivFun.symm.surjective y
  obtain ⟨v,rfl⟩ := (hg.basis bs).equivFun.symm.surjective z
  have eqn : c ∘ u = d ∘ v := by
    apply β.equivFun.symm.injective
    simpa only [β,Module.Basis.equivFun_symm_apply,IsBC.basis_apply,
      map_sum,map_smulₛₗ,sq,comp_apply] using e
  choose w aw bw using fun i => glue (u i) (v i) (congrFun eqn i)
  exact ⟨bs.equivFun.symm w, by
    simp [Module.Basis.equivFun_symm_apply,map_smulₛₗ,aw,bw]⟩

variable {p : ℕ} [Fact p.Prime]

lemma glue_series (v : Bool) (y : G p) (z : O (ZMod p))
    (e : ι v y = invU _ z) :
    ∃ x, Line.toLaur _ v x = y ∧ Polynomial.coeToPowerSeries.ringHom x = z := by
  let n := y.coeff.support.sup Int.natAbs + 1
  let x := PowerSeries.trunc n z
  have hz : Polynomial.coeToPowerSeries.ringHom x = z := by
    ext i
    change PowerSeries.coeff i (↑(PowerSeries.trunc n z) : PowerSeries (ZMod p)) = _
    rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
    split
    · rfl
    have he : PowerSeries.coeff i z = (ι v y).coeff i := by
      rw [e]
      change _ = ((z : PowerSeries (ZMod p)) : LaurentSeries (ZMod p)).coeff i
      simp [PowerSeries.coeff_coe]
    rw [he,coeff_ι]
    symm; by_contra h
    have := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr h)
    cases v <;> simp only [sgn,one_mul,neg_one_mul] at this <;> omega
  exact ⟨x, ι_injective v (by rw [← RingHom.comp_apply,Line.iota_toLaur,
    RingHom.comp_apply,hz,e]), hz⟩

variable (p)

abbrev pp (v : Bool) : (Line.B p).X.pt (Polynomial (ZMod p)) :=
  ⟨ProjectiveLine.ofPoly _ (Line.idx v)⟩

abbrev tt : (Line.B p).X.pt (G p) := ⟨Line.j p⟩

lemma pp_tt (v : Bool) : (pp p v).map (Line.toLaur _ v) = tt p :=
  Scheme.pt.ext (Line.chart_j ..)

lemma pp_ar (v : Bool) :
    (pp p v).map Polynomial.coeToPowerSeries.ringHom = (ar p v).s :=
  Scheme.pt.ext (Line.seriesPt_chart ..).symm

lemma tt_ar (v : Bool) :
    (tt p).map (ι v) = (ar p v).s.map (invU _) :=
  (ar p v).comm

variable {p} (M : AGp (Line.B p).X)

lemma chart_sq (v) (x : M.Tan (pp p v)) :
    M.tanMap _ (tt_ar p v) (M.tanMap _ (pp_tt p v) x) =
      M.tanMap (invU _) rfl (M.tanMap _ (pp_ar p v) x) := by
  rw [AGp.tanMap_tanMap, AGp.tanMap_tanMap]
  exact AGp.tanMap_congr (Line.iota_toLaur ..) x

lemma chart_inj (v) : Injective (M.tanMap _ (pp_tt p v)) := by
  refine tan_injective _ ?_ _
  intro x y e
  replace e := congrArg (ι v) e
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, Line.iota_toLaur] at e
  exact Polynomial.coe_injective _ (invU_inj e)

lemma chart_glue [Smooth M.alg.π] (v) (y : M.Tan (tt p)) (z : M.Tan (ar p v).s)
    (e : M.tanMap _ (tt_ar p v) y = M.tanMap (invU _) rfl z) :
    ∃ x, M.tanMap _ (pp_tt p v) x = y ∧ M.tanMap _ (pp_ar p v) x = z := by
  have : Module.Free (Polynomial (ZMod p)) (M.Tan (pp p v)) := Module.free_of_finite_type_torsion_free'
  exact glue_free (glue_series v) _ _ _ _ (chart_sq M v)
    (M.isBC_tanMap ..) (M.isBC_tanMap ..) (M.isBC_tanMap ..) y z e

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
