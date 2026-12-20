module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Gauge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Triangle
public import OAI.NumberTheory.Transcendence.Geo.ModSh.TopAlgebra
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom

/-! Acyclicity implies degree-one Čech vanishing on raws, via an extension. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

open ModSh

variable {M : X.Mod}

private def shear {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] (n : N) :
    (N × R) ≃ₗ[R] (N × R) where
  toFun p := (p.1 + p.2 • n, p.2)
  invFun p := (p.1 - p.2 • n, p.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  map_add' := by simp [add_smul, add_add_add_comm]
  map_smul' := by simp [smul_add, mul_smul, smul_eq_mul]

lemma raw_lift {ι : Type} (U : ι → X.Opens) (hc : ∀ x, ∃ i, x ∈ U i)
    (t : ι → M.Raw) (ht : ∀ i j, M.RegOn (U i ⊓ U j : X.Opens) (t i - t j))
    (hv : M.Acyclic) : ∃ s : M.Raw, ∀ i, M.RegOn (U i) (s + t i) := by
  let g : Gauges U (M.prod X.𝒪.self) := {
    chart := fun i x ↦ shear (t i x)
    cover := hc
    overlap := by
      intro x i j s hi hj r
      obtain ⟨r₁, r₂⟩ := regAt_prod_iff.mp r
      refine regAt_prod_iff.mpr ⟨?_, r₂⟩
      have r₂ : X.𝒪.RegAt x (fun y ↦ (s y).2) := r₂
      convert r₁.add (r₂.smul (ht j i ⟨hj, hi⟩)) using 1
      funext y
      let a : M y := (s y).1
      let b : X.𝒪 y := (s y).2
      change a + b • t j y = a + b • t i y + b • (t j y - t i y)
      rw [smul_sub]
      abel }
  let u : M.Hom g.realize := ⟨fun _ ↦ LinearMap.inl _ _ _, Sheets.map_of_regAt (by
    intro x s rs
    obtain ⟨i, h⟩ := hc x
    refine (g.regAt h).mpr (regAt_prod_iff.mpr ⟨?_, X.𝒪.self.regAt_zero _⟩)
    convert rs using 1
    funext y
    change s y + (0 : X.𝒪 y) • _ = _
    rw [zero_smul, add_zero])⟩
  let v : g.realize.Hom X.𝒪.self := ⟨fun _ ↦ LinearMap.snd _ _ _, Sheets.map_of_regAt (by
    intro x s rs
    obtain ⟨i, h⟩ := hc x
    exact (regAt_prod_iff.mp ((g.regAt h).mp rs)).2)⟩
  have se : ModSh.ShortExact u v := {
    inj := fun _ _ _ e ↦ congrArg Prod.fst e
    exact := fun _ p ↦ ⟨fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩
    surj := fun _ r ↦ ⟨(0, r), rfl⟩ }
  obtain ⟨s, e⟩ := se.surjective_sections hv (1 : X.𝒪.Sections)
  refine ⟨fun y ↦ (s y ()).1, fun i x hx ↦ ?_⟩
  have rs : g.realize.RegAt x (fun y ↦ s y ()) := s.isGlobal.regAt _
  convert (regAt_prod_iff.mp ((g.regAt hx).mp rs)).1 using 1
  funext y
  let b : X.𝒪 y := (s y ()).2
  have eb : b = 1 := congrArg (fun z : X.𝒪.Sections ↦ z y ()) e
  change (s y ()).1 + t i y = (s y ()).1 + b • t i y
  rw [eb, one_smul]

lemma oneVanish (U : Fin 3 → X.Opens) (hc : ∀ x, ∃ i, x ∈ U i)
    {L : X.Line} (hv : L.toMod.Acyclic) : OneVanish U L := by
  intro z rz ez
  let t : Fin 3 → X.Raw := ![z 0, 0, -(z 1)]
  have e (i) : t i - t (i + 1) = z i := by
    rw [Fin.sum_univ_three] at ez
    fin_cases i
    · exact sub_zero _
    · change 0 - -z 1 = z 1
      abel
    · change -z 1 - z 0 = z 2
      rw [← neg_eq_of_add_eq_zero_right ez]
      abel
  have ht (i j) : L.RegOn (U i ⊓ U j : X.Opens) (t i - t j) := by
    rcases show i=j ∨ j=i + 1 ∨ i=j + 1 from by revert i j; decide with rfl|rfl|rfl
    · rw [sub_self]; exact L.regOn_zero _
    · rw [e]; exact rz _
    · rw [inf_comm, ← neg_sub, e]; exact (rz _).neg
  obtain ⟨s, h⟩ := raw_lift (M := L.toMod) U hc t ht hv
  let r : X.Raw := s
  exact ⟨fun i ↦ r + t i, h, fun i ↦ by rw [add_sub_add_left_eq_sub, e]⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
