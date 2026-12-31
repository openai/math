module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Optic

/-!
# Canonical thermal descent

Refine the Thermal lemmas to exhibit not just a suitable map with
range containment, but the actual unique downscaled map of a given
localized bridge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Function Filter Tower
open scoped ENNReal

variable {E : Point} {Ω : Type} {U : Ultrafilter Ω} {α : Ω → ℝ≥0∞} {μ : Ω → Cardinal.{0}}
  (P : Point.Transfer (fun _ => E) U α μ) (k : Ω → ℕ)
  {X Y : Tower E.R} {p : ℕ}

/-- Cleared denominators: for some a, F realizes p^a f on lattices,
and its transfer realizes p^a g. -/
def Descends (f : X.L p →ₗ[E.R] Y.L p)
    (g : scan P k X →ₗ[P.target.R] scan P k Y) :=
  ∃ (a : ℕ) (F : X.lim →ₗ[E.R] Y.lim),
    (∀ x, Y.lim.inc p (F x) = p^a • f (X.lim.inc p x)) ∧
    ∀ x, P.lin (fun i => Y.π (k i) ∘ₗ F) x = p^a • g (P.lin (fun i => X.π (k i)) x)

namespace Descends
variable {P k} [Fact p.Prime]
  {f : X.L p →ₗ[E.R] Y.L p} {g : scan P k X →ₗ[P.target.R] scan P k Y}
  (d : Optic p P k) (hx : X.Thin p) (hy : Y.Thin p)

include d hx hy

omit d hx hy [Fact p.Prime] in
private lemma factor {R X Y Z : Type} [Ring R]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module R X] [Module R Y] [Module R Z]
    (a : X →ₗ[R] Y) (b : X →ₗ[R] Z)
    (ha : Surjective a) (h : a.ker ≤ b.ker) :
    ∃ g : Y →ₗ[R] Z, ∀ x, b x = g (a x) := by
  let e := a.quotKerEquivOfSurjective ha
  refine ⟨a.ker.liftQ b h ∘ₗ e.symm.toLinearMap, fun x => ?_⟩
  have t : e.symm (a x) = a.ker.mkQ x := e.symm_apply_eq.mpr (by
    simp [e, LinearMap.quotKerEquivOfSurjective])
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, t]
  rfl

theorem exists_descent (f : X.L p →ₗ[E.R] Y.L p) : ∃ g, Descends P k f g := by
  obtain ⟨a,F,lift⟩ := Rank.Has.lift hx.lat.stone hy.lat (Y.lim.localizes p) (f ∘ₗ X.lim.inc p)
  let A := P.lin (fun i => X.π (k i))
  let B := P.lin (fun i => Y.π (k i) ∘ₗ F)
  have ker : A.ker ≤ B.ker := by
    rw [← P.submodule_ker, ← P.submodule_ker]
    refine P.submodule_mono (Eventually.of_forall fun i x h => ?_)
    rw [LinearMap.mem_ker, hx.budget.π_eq_zero_iff] at h
    obtain ⟨z,rfl⟩ := h
    rw [LinearMap.mem_ker, LinearMap.comp_apply, map_nsmul, hy.budget.π_eq_zero_iff]
    exact ⟨_,rfl⟩
  have ker' : (p^a • A).ker ≤ B.ker := by
    refine le_trans ?_ ker
    intro x h
    rw [LinearMap.mem_ker]
    exact (d.free hx a).1 (by rw [map_zero]; exact h)
  obtain ⟨g,eg⟩ := factor _ _ ((d.free hx a).2.comp (d.surjective hx)) ker'
  exact ⟨g, a, F, lift, fun x => by rw [← map_nsmul]; exact eg x⟩

omit hx in
lemma agree (dg : Descends P k f g) (x : P.Obj fun _ => X.lim) (y : P.Obj fun _ => Y.lim)
    (h : ∀ᶠ w in P.env, f (X.lim.inc p (P.rep x w)) = Y.lim.inc p (P.rep y w)) :
    g (P.lin (fun i => X.π (k i)) x) = P.lin (fun i => Y.π (k i)) y := by
  obtain ⟨a,F,lift,proj⟩ := dg
  refine (d.free hy a).1 ?_
  rw [Resonance.shift_apply, ← proj, Resonance.shift_apply, ← LinearMap.smul_apply,
    ← lin_nsmul]
  refine P.eq_of_eventually ?_
  filter_upwards [h, P.rep_lin (fun i => Y.π (k i) ∘ₗ F) x,
    P.rep_lin (fun i => p ^ a • Y.π (k i)) y] with w hw a1 a2
  have e : F (P.rep x w) = p ^ a • P.rep y w :=
    hy.budget.inc_injective (by rw [lift, hw, map_nsmul])
  rw [a1,a2,LinearMap.comp_apply,e,map_nsmul]
  rfl

lemma unique (dg : Descends P k f g) {g'} (dg' : Descends P k f g') : g = g' := by
  obtain ⟨a,F,lift,proj⟩ := dg
  obtain ⟨b,F',lift',proj'⟩ := dg'
  have e i : p^b • (Y.π (k i) ∘ₗ F) = p^a • (Y.π (k i) ∘ₗ F') := by
    refine LinearMap.ext fun x => ?_
    have h : p^b • F x = p^a • F' x := hy.budget.inc_injective (by
      rw [map_nsmul, map_nsmul, lift, lift', smul_comm])
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      ← map_nsmul, h, map_nsmul]
    rfl
  have t := congrArg P.lin (funext e)
  rw [lin_nsmul, lin_nsmul] at t
  refine LinearMap.ext fun y => ?_
  obtain ⟨x,rfl⟩ := d.surjective hx y
  have c := DFunLike.congr_fun t x
  rw [LinearMap.smul_apply, LinearMap.smul_apply, proj, proj', smul_comm] at c
  exact (d.free hy b).1 ((d.free hy a).1 c)

variable {Z : Tower E.R}

omit hx in
lemma cover (dg : Descends P k f g) (hz : Z.Thin p)
    (j : Z ⟶t Y) (hf : (j.L p).range ≤ f.range) :
    (scanned P k j).range ≤ g.range := by
  obtain ⟨a,F,lift,proj⟩ := dg
  obtain ⟨z,gen⟩ := hz.lat.stone.compact.resolve_left Set.univ_nonempty.ne_empty
  obtain ⟨x',hx'⟩ := hf ⟨Z.lim.inc p z,rfl⟩
  obtain ⟨b,x,ex⟩ := (X.lim.localizes p).surj x'
  have hit : F x = (p^(a+b) • j.lim) z := by
    apply hy.budget.inc_injective
    rw [lift, ← ex, map_nsmul, hx', Hom.L_inc,
      LinearMap.smul_apply, map_nsmul, pow_add, mul_smul]
  suffices t : (scanned P k j).range ≤ (P.lin fun i => Y.π (k i) ∘ₗ F).range by
    refine t.trans ?_
    rintro _ ⟨x,rfl⟩
    rw [proj, ← map_nsmul]
    exact ⟨_,rfl⟩
  rw [← Submodule.map_top, ← LinearMap.range_eq_top.mpr (Thermal.leaf P d.high d.rate hz (a+b)),
    ← P.submodule_range, ← P.submodule_range, ← P.submodule_map]
  refine P.submodule_mono (Eventually.of_forall fun i => ?_)
  rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
  obtain ⟨r,rfl⟩ : w ∈ MulAction.orbit E.M z := by rw [gen]; trivial
  refine ⟨r • x, ?_⟩
  rw [LinearMap.comp_apply, E.equivar_linearMap, hit, ← E.equivar_linearMap]
  simp

omit hx hy in
lemma kill (dg : Descends P k f g) {A : Tower E.R} (ha : A.Thin p) (hz : Z.Thin p)
    (l : A ⟶t X) (m : Y ⟶t Z)
    (hf : ∀ x, m.L p (f (X.lim.inc p (l.lim x))) = 0) (x) :
    scanned P k m (g (scanned P k l x)) = 0 := by
  obtain ⟨a,F,lift,proj⟩ := dg
  have t y : m.lim (F (l.lim y)) = 0 := hz.budget.inc_injective (by
    rw [← Hom.L_inc, lift, map_nsmul, hf, smul_zero, map_zero])
  obtain ⟨z,rfl⟩ := d.surjective ha x
  have e i : l.f (k i) ∘ₗ A.π (k i) = X.π (k i) ∘ₗ l.lim := rfl
  unfold scanned
  rw [← LinearMap.comp_apply (P.lin (fun i => l.f _)), ← lin_comp, funext e, lin_comp,
    LinearMap.comp_apply]
  refine (d.free hz a).1 ?_
  rw [map_zero, Resonance.shift_apply, ← map_nsmul, ← proj,
    ← LinearMap.comp_apply (P.lin (fun i => Y.π _ ∘ₗ F)), ← LinearMap.comp_apply,
    ← lin_comp, ← lin_comp]
  have zero i : m.f (k i) ∘ₗ ((Y.π (k i) ∘ₗ F) ∘ₗ l.lim) = 0 := by
    refine LinearMap.ext fun y => ?_
    change Z.π (k i) (m.lim (F (l.lim y))) = 0
    rw [t,map_zero]
  rw [funext zero, lin_zero, LinearMap.zero_apply]

end Descends
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
