module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Additional DSL lemmas

`Palette.Installed.inv_sqrt` for the retarded program
normalization. `GroundTheory.fixed`, `BasisSet.fixed` for
restricting grammars to scenario-independent coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Hull

variable [Zoom] {β ρ : Type}

section

/-! ## Installation of the stretch normalization -/

variable [ElemTheory] [ArcTheory]

private theorem hol_isq {w : ℝ} {a : K} (ha : 0 < a) (la : Low w a) :
    Hol (fun y => KC.ofK y.sqrt⁻¹) (disc w a) := by
  obtain ⟨r,hr⟩ := exists_exact ha.ne'
  have ex (x) (hx : High w (x - a)) : ExactPrice (r/2) x.sqrt := by
    have eq := hr.add (hx.mono (hr.low_iff.mp la))
    rw [add_sub_cancel] at eq
    apply eq.sqrt
    have m := hx.abs_lt la
    rw [abs_of_pos ha, abs_lt] at m
    simpa [lt_sub_iff_add_lt] using (lt_sub_iff_add_lt.mp m.1).le
  have hol := (hol_sqrt la).inv (fun x hx => ex x hx)
  exact fun _ hg h => (hol hg h).ofK

/-- On an admissible annulus, we have a shape for inverse square root. -/
private theorem uniform_isq {w : ℝ} {e : K} (he : 0 < e) (le' : Low w e)
    {χ} (hχ : Ringlet χ) :
    UniformZ w (fun y => KC.ofK y.sqrt⁻¹ * χ (y/e)) := by
  let l : K := (1/2)*e
  have hl : 0 < l := mul_pos (by norm_num) he
  have small : Low w l := by
    have lo : Low 0 ((1:K)/2) := by
      simpa only [map_div₀, map_one, map_ofNat] using
        (ExactPrice.real (by norm_num : (1:ℝ)/2 ≠ 0)).low
    simpa only [zero_add] using lo.mul le'
  have low (x) (hx : χ (x/e) ≠ 0) : l ≤ x := (le_div_iff₀ he).mp (hχ.support hx).1
  constructor
  · -- The factor itself is not liftable at zero; clip below the annulus.
    have c : Lifts (fun y : K => KC.ofK (max y l).sqrt⁻¹) :=
      ((LiftsOn.id.max (.const l)).sqrt.inv
        (fun y _ => (K.sqrt_pos.mpr (hl.trans_le (le_max_right y l))).ne')).ofK
    have d : Lifts (fun y => χ (y/e)) :=
      hχ.uniform.lifts.comp (LiftsOn.id.div (.const e) (fun _ _ => he.ne')) (Set.mapsTo_univ ..)
    refine (c.mul d).congr (fun x _ => ?_)
    beta_reduce
    by_cases hx : χ (x/e) = 0
    · rw [hx, mul_zero, mul_zero]
    · rw [max_eq_left (low x hx)]
  · intro y
    by_cases h : ∀ x ∈ disc w y, χ (x/e) = 0
    · exact (Hol.const 0).congr (fun x hx => by rw [h x hx, mul_zero])
    push Not at h
    obtain ⟨x,hx,h⟩ := h
    rw [← disc_eq hx]
    apply Hol.mul
    · apply hol_isq (hl.trans_le (low x h)) (small.of_abs_le ?_)
      exact (abs_of_pos hl).le.trans ((low x h).trans (le_abs_self x))
    · apply (hχ.uniform.hol (x/e)).comp
      · simp only [div_eq_mul_inv]
        exact Hol.id.mul (.const _)
      · intro z (hz : High w (z-x))
        change High 0 (z/e - x/e)
        simpa only [sub_self, sub_div] using hz.div le'

variable [ChartTheory] [SepTheory] [Finite ρ]

/-- The pilot Jacobian normalization is admitted if the probe
bandwidth covers the cost. -/
theorem Palette.Installed.inv_sqrt {p : Palette β ρ} {W w η cost P}
    (i : p.Installed W P) (q : p.Quality w η cost) (a : BasisSet P)
    (h : cost ≤ W) :
    p.Allows P (fun b z =>
      KC.ofK ((p.warp b z.1).gSlope ((p.warp b z.1).bend z.2)).sqrt⁻¹) := by
  let g (b) (z : (ρ → K) × Coord K) := (p.warp b z.1).gSlope ((p.warp b z.1).bend z.2)
  let f (b) (z) := KC.ofK (g b z).sqrt⁻¹
  have lift (b) : Lifts (g b) := by
    have u := (q.vision.warp b).gSlope.lifts.comp (q.vision.warp b).bend.lifts (Set.mapsTo_univ ..)
    exact u
  have pos (b z) : 0 < g b z := ((q.vision.warp b).rich z.1).gSlope_pos _
  have low (b z) : Low W (g b z) :=
    (((q.vision.warp b).rich z.1).low_gSlope _).mono h
  have good : Good f := fun b =>
    ((lift b).sqrt.inv (fun z _ => (K.sqrt_pos.mpr (pos b z)).ne')).ofK
  have A := ChartTheory.access q a i
  -- Apply shape on each annulus. If too small to use, there's no contribution.
  refine (A.stable.dyad good lift (fun b z _ => (pos b z).ne') ?_).2
  intro e _ χ hχ
  by_cases hh : ∀ b z, χ (g b z / e) = 0
  · have ez : (fun b z => f b z * χ (g b z / e)) = 0 :=
      funext (fun b => funext fun z => by rw [hh, mul_zero]; rfl)
    rw [ez]
    exact A.stable.zero
  push Not at hh
  obtain ⟨b,z,hz⟩ := hh
  have box := hχ.support hz
  have he : 0 < e := (div_pos_iff_of_pos_left (pos b z)).mp
    (lt_of_lt_of_le (by norm_num) box.1)
  have le' : Low W e := (low b z).of_abs_le (by
    rw [abs_of_pos (pos _ _), abs_of_pos he]
    simpa using (div_le_iff₀ he).mp box.2)
  have un := uniform_isq he le' hχ
  exact ⟨fun b => un.lifts.comp (lift b) (Set.mapsTo_univ ..),
    A.shape (q.cost_nonneg.trans h) i.gSlope un⟩

end

/-! ## Restriction to scenario-independent coefficients -/

variable [HullTheory] [Finite ρ]

private theorem stable_fixed {P : Ground β ρ → Prop} (s : Stable P) :
    Stable (fun f => P f ∧ ∀ a b, f a = f b) := by
  refine (s.and_forall (fun i : β × β × (ρ → K) × K4 =>
    stable_eqAt i.1 i.2.2 i.2.1 i.2.2)).congr (fun f => and_congr_right (fun hf => ?_))
  exact ⟨fun h a b => funext (fun x => (h (a,b,x)).2),
    fun h i => ⟨s.good hf, congrFun (h i.1 i.2.1) _⟩⟩

theorem BasisSet.fixed {P : Ground β ρ → Prop} (s : BasisSet P) :
    BasisSet (fun f => P f ∧ ∀ a b, f a = f b) where
  toStable := stable_fixed s.toStable
  one := ⟨s.one, fun _ _ => rfl⟩
  mul hf hg := ⟨s.mul hf.1 hg.1, fun a b => congrArg₂ (· * ·) (hf.2 a b) (hg.2 a b)⟩
  dx hf i := ⟨s.dx hf.1 i, fun a b => by unfold Ground.dx; rw [hf.2 a b]⟩
  hol hf := s.hol hf.1

theorem GroundTheory.fixed {C σ : Type} [LinearOrder C] {N : ℕ}
    {D : Set (MI σ)} {p : C → Palette β ρ} {G : Ticket C N → GroundGrammar σ β ρ}
    (t : GroundTheory D p G) (h : ∀ i a b, (p i).rule a = (p i).rule b) :
    GroundTheory D p (fun q d f => G q d f ∧ ∀ a b, f a = f b) where
  alg q := {
    down := (t.alg q).down
    stable hd := stable_fixed ((t.alg q).stable hd)
    one := ⟨(t.alg q).one, fun _ _ => rfl⟩
    mul hd hf hg :=
      ⟨(t.alg q).mul hd hf.1 hg.1, fun a b => congrArg₂ (· * ·) (hf.2 a b) (hg.2 a b)⟩ }
  dx hd hf i := ⟨t.dx hd hf.1 i, fun a b => by unfold Ground.dx; rw [hf.2 a b]⟩
  mono hq hd hf := ⟨t.mono hq hd hf.1, hf.2⟩
  edge hi hm hd hf := ⟨t.edge hi hm hd hf.1,
    fun a b => by unfold Palette.act; rw [hf.2 a b, h _ a b]⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL
