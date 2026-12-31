module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Crossing
public import OAI.NumberTheory.Langlands.BlochKato.TP.ColorFactor

/-!
# Recovering a crossing from color and left badge

At broad fields the color and the left badge suffice to recover, at a
coarser level, the projections of both badge sides and of the local
element. In particular the crossing matrix is determined modulo
a fixed precision. We also record the simpler color-only determination
in case the representation extends.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Local Function Filter

variable (p : ℕ) [Fact p.Prime]

theorem eventually_local {X : Type*} {f : Gp p → X} (h : IsLocallyConstant f) :
    ∀ᶠ F : GField in atTop, FactorsThrough f (F.localProj (base p)) :=
  eventually_factors h
    (fun F => F.continuous_proj.comp (base p).galMap.continuous)
    (fun _ _ le _ _ e => factors_proj_proj le e)
    (fun _ _ e => congrArg f (galMap_base_injective p (eq_of_proj_eq e)))

variable {p} {F : GField}

private abbrev code (F : GField) (x y : Face p) (z : Gp p) : F.G :=
  label p F (F.proj x.side) (F.proj y.side) z

private theorem place (x y : Face p) (z : Gp p) :
    code F x y z • y.loc F = x.loc F := by
  rw [← y.proj_side, ← x.proj_side]
  exact (exists_label ..).mp ⟨z,rfl⟩

private theorem recover (p : ℕ) [Fact p.Prime] (E : GField) :
    ∀ᶠ F : GField in atTop, ∀ (x y x' y' : Face p) (z z' : Gp p),
      F.proj x.side = F.proj x'.side → code F x y z = code F x' y' z' →
      E.proj x.side = E.proj x'.side ∧ E.proj y.side = E.proj y'.side ∧
        E.localProj (base p) z = E.localProj (base p) z' := by
  obtain ⟨G,r⟩ := (Face.step_iff _).mp (Face.step_side p E)
  filter_upwards [eventually_ge_atTop E, eventually_ge_atTop G] with F e g x y x' y' z z' h k
  have loc : y.loc F = y'.loc F := by
    apply MulAction.injective (code F x y z)
    dsimp only
    rw [place,k,place,← x.proj_side,← x'.proj_side,h]
  have hx := factors_proj_proj e h
  have hy : E.proj y.side = E.proj y'.side := r (Face.loc_eq_below g loc)
  refine ⟨hx,hy,?_⟩
  have j := congrArg (GField.res e) k
  unfold code at j
  rw [res_label,res_label] at j
  simp only [GField.res_proj,hx,hy] at j
  exact mul_left_cancel (mul_right_cancel j)

variable {I : Type} [Fintype I] (m : ℕ) {ρ : AbsGal ℚ → Matrix I I ℤ_[p]}

theorem locallyConstant_print {X : Type*} [TopologicalSpace X] {f : X → Matrix I I ℤ_[p]}
    (h : Continuous f) :
    IsLocallyConstant (fun x => (f x).map (digit.trunc p m)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [((locallyConstant_shot m).comp_continuous h).eventually_eq x] with y e
  change shot m (f y) = shot m (f x) at e
  rw [Prints.iff_map.mp (prints_shot _ _), Prints.iff_map.mp (prints_shot _ _), e]


namespace Shader

variable [DecidableEq I] {S : Shader p I} (h : Continuous ρ)

include h

theorem eventually_left (hom : Continuous S.ρ) :
    ∀ᶠ F : GField in atTop, ∀ (x y : Face p) (z : Gp p) {Z},
      Prints m Z (S.crossing ρ x.side y.side z) → ∀ s,
      S.PrintsTag ρ m F (label p F (F.proj x.side) (F.proj y.side) z) (F.proj x.side) s Z := by
  obtain ⟨E,a,b⟩ := ((eventually_factors_proj (locallyConstant_print m h)).and
    (eventually_local p (locallyConstant_print m hom))).exists
  filter_upwards [recover p E] with F r x y z Z k s x' y' hx hy z' hz
  have e : code F x' y' z' = code F x y z := by rw [code,hx,hy,hz]
  obtain ⟨hx',hy',hz'⟩ := r _ _ _ _ _ _ hx e
  have hx'' := a hx'
  have hy'' := a (show E.proj (y'.side⁻¹) = E.proj (y.side⁻¹) by rw [map_inv,map_inv,hy'])
  have hz'' := b hz'
  rw [Prints.iff_map,crossing,Matrix.map_mul,Matrix.map_mul] at k ⊢
  dsimp only at hx'' hy'' hz''
  rw [hx'',hy'',hz'']
  exact k

theorem eventually_all_tags
    (mul : ∀ g t, ρ (g * t) = ρ g * ρ t)
    (res : ∀ v, ρ ((base p).galMap v) = S.ρ v) :
    ∀ᶠ F : GField in atTop, ∀ σ {Z},
      Prints m Z (ρ σ) → ∀ r s, S.PrintsTag ρ m F (F.proj σ) r s Z := by
  filter_upwards [eventually_factors_proj (locallyConstant_print m h)] with F a σ Z k r s x y hx hy z hz
  rw [crossing_eq _ mul res, Prints.iff_map]
  have e : F.proj (x.side * (base p).galMap z * y.side⁻¹) = F.proj σ := by
    rw [map_mul,map_mul,map_inv,hx,hy]; exact hz
  exact (a e).trans (Prints.iff_map.mp k)

end Shader
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
