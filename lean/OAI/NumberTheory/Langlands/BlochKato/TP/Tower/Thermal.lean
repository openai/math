module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slope
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Transfer of rational comparison from thin towers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Tower
open Function Filter
open scoped ENNReal Topology

namespace Thermal

/-! ### Saturated (“core”) subtower -/

variable {E : Point} {X Y Z : Tower E.R} {p : ℕ}

/-- Images of limit projections. -/
abbrev core (X : Tower E.R) : X.Sub where
  space n := LinearMap.range (X.π n)
  down_mem := by
    rintro m n h _ ⟨x,rfl⟩
    exact ⟨x,(X.down_π h x).symm⟩

lemma flat (h : X.Thin p) : (core X).obj.Flat p := by
  let s := h.budget.step
  have comm (n) (x) : s.u n (X.π n x) = X.π (n+1) (p • x) :=
    by simpa using s.u_down n (X.π (n+1) x)
  have u (n) : ∀ x ∈ (core X).space n, s.u n x ∈ (core X).space (n+1) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(comm n x).symm⟩
  constructor
  · refine ⟨⟨fun n => (s.u n).restrict (u n), ?_, ?_, ?_⟩⟩
    · intro n x y e
      exact Subtype.ext (s.inj n (congrArg Subtype.val e))
    · intro n x; constructor
      · intro e
        obtain ⟨_,x,rfl⟩ := x
        have hx : X.π 1 x = 0 := by
          simpa using congrArg Subtype.val e

        rw [h.budget.π_eq_zero_iff,pow_one] at hx
        obtain ⟨y,rfl⟩ := hx
        exact ⟨⟨_,y,rfl⟩,Subtype.ext (comm n y)⟩
      · rintro ⟨x,rfl⟩
        exact Subtype.ext ((s.exact n).apply_apply_eq_zero x.1)
    · intro n x
      exact Subtype.ext (s.u_down n x.1)
  · rintro m n hm ⟨_,x,rfl⟩
    exact ⟨⟨_,x,rfl⟩,Subtype.ext (X.down_π hm x)⟩

lemma thin (h : X.Thin p) : (core X).obj.Thin p :=
  ⟨(flat h).budget, fun n =>
    (h.stone n).submodule (h.lat.stone.linear_range _),
    ne_top_of_le_ne_top h.finite (E.length_submodule_le _)⟩

lemma core_iso (X : Tower E.R) (p) :
    Surjective ((core X).incl.L p) :=
  Ob.Lmap_surjective p fun x =>
    ((core X).mem_range_lim x).mpr fun _ => ⟨x,rfl⟩

lemma slope_project [Fact p.Prime] (h : X.Thin p) (d : ℕ) :
    Tendsto (fun n =>
      (E.length ↥(p^d • X.π n).range).toReal / (n * Real.log p))
      atTop (𝓝 (X.slope p)) := by
  let j := p^d • (core X).incl
  have sur : Surjective (j.L p) := by
    rw [Hom.nsmul_L]
    exact ((X.lim.inverts_loc p).pow d).surjective.comp (core_iso X p)
  obtain ⟨r, hr, conv⟩ := (thin h).range h j (j.ker_budget (flat h) h.budget)
  rw [LinearMap.range_eq_top.mpr sur] at hr
  rw [← hr.eq h.rank (Submodule.topEquiv ..)]
  have eq (n) : (p^d • X.π n).range = (j.f n).range := by
    ext
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨_,x,rfl⟩,rfl⟩
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
  exact conv.congr fun n => by rw [eq]

/-! ### Transfer -/

variable {ι : Type} {u : Ultrafilter ι} {s : ι → ℝ≥0∞} {μ : ι → Cardinal.{0}}
  {k : ι → ℕ} (P : Point.Transfer (fun _ => E) u s μ)
  (hk : Tendsto k u atTop)
  (hs : Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1))

lemma full {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module E.R (M i)]
    (A : ∀ i, Submodule E.R (M i))
    (eq : P.target.length (P.submodule A) = P.target.length (P.Obj M))
    (fin : P.target.length (P.Obj M) ≠ ⊤) : P.submodule A = ⊤ := by
  apply top_unique
  rw [← P.submodule_top]
  refine P.reflect _ _
    (Point.Transfer.submoduleStable (fun i => (⊤ : Submodule E.R (M i))))
    (Point.Transfer.submoduleStable A) ?_
  change P.target.h (P.submodule (fun i => (⊤ : Submodule E.R (M i))) : Set (P.Obj M))
    (P.submodule A) = 0
  rw [P.submodule_top]
  have e := P.target.h_add_length (le_top (a := P.submodule A))
  rw [eq,P.target.length_top] at e
  exact (ENNReal.add_left_inj fin).mp (e.trans (zero_add _).symm)

include hs hk in
lemma cost [Fact p.Prime] (h : X.Thin p) :
    P.target.length (P.Obj fun i => X.X (k i)) =
      ENNReal.ofReal (X.slope p) :=
  tendsto_nhds_unique (P.tendsto_length _)
    (slope_rescale h.finite_all h.tendsto_slope hk hs _ fun _ => rfl)

include hs hk in
lemma leaf [Fact p.Prime] (h : X.Thin p) (d : ℕ) :
    Surjective (P.lin fun i => p^d • X.π (k i)) := by
  have tot := cost P hk hs h
  rw [← LinearMap.range_eq_top, ← P.submodule_range]
  refine full P _ (Eq.trans ?_ tot.symm) (tot.trans_ne ENNReal.ofReal_ne_top)
  refine tendsto_nhds_unique (P.tendsto_submodule_length _)
    (slope_rescale ?_ (slope_project h d) hk hs _ fun _ => rfl)
  exact fun n => ne_top_of_le_ne_top (h.finite_all n) (E.length_submodule_le _)

/-! ### Descend an integral map on limits to a map on the zoomed objects -/

include hs hk in
lemma descend [Fact p.Prime] (hx : X.Thin p) (hy : Y.Thin p)
    (F : X.lim →ₗ[E.R] Y.lim) :
    ∃ g : (P.Obj fun i => X.X (k i)) →ₗ[P.target.R] (P.Obj fun i => Y.X (k i)),
      g.range = P.submodule fun i => (Y.π (k i) ∘ₗ F).range := by
  rw [P.submodule_range]
  let a := P.lin fun i => X.π (k i)
  let b := P.lin fun i => Y.π (k i) ∘ₗ F
  have ker : a.ker ≤ b.ker := by
    rw [← P.submodule_ker, ← P.submodule_ker]
    apply P.submodule_mono
    filter_upwards with i x h
    rw [LinearMap.mem_ker, hx.budget.π_eq_zero_iff] at h
    obtain ⟨z,rfl⟩ := h
    rw [LinearMap.mem_ker, LinearMap.comp_apply, map_nsmul, hy.budget.π_eq_zero_iff]
    exact ⟨_,rfl⟩
  have sur : Surjective a := by simpa using leaf P hk hs hx 0
  exact ⟨a.ker.liftQ b ker ∘ₗ (a.quotKerEquivOfSurjective sur).symm.toLinearMap, by
    rw [LinearEquiv.range_comp, Submodule.range_liftQ]⟩

include hs hk in
/-- Compare the zoomed objects along a given tower morphism `j`.
If the range of the localized j is contained in the range of f, we can suitably
descend f so the same inclusion holds in the zoom. -/
lemma comparison [Fact p.Prime] (hx : X.Thin p) (hy : Y.Thin p)
    (hz : Z.Thin p) (j : Z ⟶t Y)
    (f : X.L p →ₗ[E.R] Y.L p) (hf : (j.L p).range ≤ f.range) :
    ∃ g : (P.Obj fun i => X.X (k i)) →ₗ[P.target.R] (P.Obj fun i => Y.X (k i)),
      (P.submodule fun i => (j.f (k i)).range) ≤ g.range := by
  -- Descend a multiple of f.
  obtain ⟨a,F,lift⟩ := Rank.Has.lift hx.lat.stone hy.lat (Y.lim.localizes p)
    (f ∘ₗ X.lim.inc p)
  obtain ⟨g,hg⟩ := descend P hk hs hx hy F
  refine ⟨g, ?_⟩
  rw [hg,P.submodule_range, ← Submodule.map_top]
  -- Lift a multiple of the image of the generic element z to x.
  obtain ⟨z,gen⟩ := hz.lat.stone.compact.resolve_left Set.univ_nonempty.ne_empty
  obtain ⟨x',hx'⟩ := hf ⟨Z.lim.inc p z,rfl⟩
  obtain ⟨b,x,ex⟩ := (X.lim.localizes p).surj x'
  have hit : F x = (p^(a+b) • j.lim) z := by
    apply hy.budget.inc_injective
    rw [lift, LinearMap.comp_apply, ← ex, map_nsmul, hx', Hom.L_inc,
      LinearMap.smul_apply, map_nsmul, pow_add, mul_smul]

  rw [← LinearMap.range_eq_top.mpr (leaf P hk hs hz (a+b)), ← P.submodule_range,
      ← P.submodule_map]
  apply P.submodule_mono
  filter_upwards with i
  rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
  obtain ⟨r,rfl⟩ : w ∈ MulAction.orbit E.M z := by rw [gen]; trivial
  refine ⟨r • x, ?_⟩
  rw [LinearMap.comp_apply, E.equivar_linearMap, hit, ← E.equivar_linearMap]
  simp

include hs hk in
lemma steam [Fact p.Prime] (hx : X.Thin p) (D : Blades E.R) (h : D.Valid p)
    (f : X.L p →ₗ[E.R] D.T.L p) (hf : (D.L p).K ≤ f.range) :
    ∃ (A : Submodule P.target.R (P.Obj fun i => X.X (k i)))
      (g : A →ₗ[P.target.R] (P.grindstone D k).K), Surjective g := by
  have af := h.A.prod h.F
  have epi := h.A_epi.prod h.F_epi
  have t := af.ker h.B_stone _ (D.relation.ker_budget ⟨af.budget, epi⟩ h.B_budget)
  obtain ⟨g,hg⟩ := comparison P hk hs hx h.T t D.result f
    ((D.range_result_L p).trans_le hf)
  have range : (P.grindstone D k).K ≤ g.range := by
    unfold Point.Transfer.grindstone
    rw [P.hilt_K]
    simpa only [D.range_result] using hg
  refine ⟨(P.grindstone D k).K.comap g, g.restrict (fun _ h => h), ?_⟩
  rintro ⟨z,hz⟩
  obtain ⟨x,rfl⟩ := range hz
  exact ⟨⟨x,hz⟩,rfl⟩

end Thermal
end OAI.NumberTheory.Langlands.BlochKato.TP.Tower
