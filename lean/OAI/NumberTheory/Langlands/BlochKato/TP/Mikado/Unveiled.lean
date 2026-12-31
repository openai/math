module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.KernelView
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Veil
import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Penumbra
import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Optic.Faith

/-!
# A veil from a shade

Given `Counted`, explicit choice of zoom veil: take the penumbra of
each rational local shade. Preservation of intersections and inverse
images does most of the work.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Tower Function
open scoped ENNReal

variable {P : Point} {Ω : Type} {U : Ultrafilter Ω} {α : Ω → ℝ≥0∞} {μ : Ω → Cardinal.{0}}
  {T : Point.Transfer (fun _ => P) U α μ} {k : Ω → ℕ}
  {p : ℕ} {X Y : Tower P.R}

open Optic

namespace MapsIso

variable {A : Type} [AddCommGroup A] [Module P.R A]
  {f : A →ₗ[P.R] X.L p} {H : Submodule T.target.R (scan T k X)}
  [Fact p.Prime] (d : Optic p T k) (m : MapsIso T k f H)
include d m

open Thermal in
lemma injective : Injective f := by
  obtain ⟨Y, hy, ⟨e⟩⟩ := m.presents
  let j := (LinearEquiv.ofBijective ((core Y).incl.L p)
      ⟨(core Y).L_injective p, core_iso Y p⟩).trans e
  obtain ⟨g, hg⟩ := m.iso (Thermal.thin hy) j
  have h := d.injective (Thermal.thin hy) (flat hy).epi m.thin hg
      (Subtype.val_injective.comp g.injective)
  intro x y eq
  obtain ⟨x, rfl⟩ := j.surjective x
  obtain ⟨y, rfl⟩ := j.surjective y
  exact congrArg j (h eq)

private lemma reaches : penumbra T k m.thin f.range ≤ H := by
  obtain ⟨Y, hy, ⟨e⟩⟩ := m.presents
  obtain ⟨g, hg⟩ := m.iso hy e
  have range : (H.subtype ∘ₗ g.toLinearMap).range = H := by
    rw [LinearEquiv.range_comp, Submodule.range_subtype]
  refine le_trans ?_ range.le
  refine d.penumbra_le _ _ _ ((d.stone hy).linear_range _) ?_
  intro _ hz j h
  apply hg.cover d m.thin hz
  rw [LinearEquiv.range_comp]
  rintro _ ⟨x, rfl⟩
  exact h _

end MapsIso

section

variable [Fact p.Prime] (d : Optic p T k)
include d

/-- Abstract chase on a blade with a shade. -/
private lemma chase {D : Blades P.R} (ha : D.A.Thin p) (hb : D.B.Thin p)
    {s : Shade (D.L p)} {H : Submodule T.target.R (scan T k D.T)}
    (m : MapsIso T k s.project H)
    (a : scan T k D.A) (dark : scanned T k D.d a ∈ penumbra T k hb s.edge) :
    scanned T k D.o a ∈ H ∧
    (scanned T k D.o a = 0 → a ∈ penumbra T k ha s.vertex) := by
  let I := s.edge.comap (D.d.L p)
  have ha' : a ∈ penumbra T k ha I := by
    unfold I
    rw [d.penumbra_comap ha hb]
    exact dark
  have lands : I ≤ s.project.range.comap (D.o.L p) :=
    fun x hx => ⟨⟨_, (s.mem_kernel x).mpr hx⟩, rfl⟩
  have uniq : I ⊓ (D.o.L p).ker ≤ s.vertex := by
    rintro x ⟨hx, ez⟩
    have z : (⟨_, (s.mem_kernel x).mpr hx⟩ : s.kernel) = 0 :=
      m.injective d (by rw [map_zero]; exact ez)
    have z' : s.vertex.mkQ x = 0 := congrArg Subtype.val z
    simpa using z'
  constructor
  · have h := penumbra_mono T k ha lands
    rw [d.penumbra_comap ha m.thin] at h
    exact m.reaches d (h ha')
  · have h := penumbra_mono T k ha uniq
    rw [d.penumbra_inf, d.penumbra_ker ha m.thin] at h
    exact fun z => h ⟨ha', z⟩

private lemma piecewise {I : Type} [Finite I] {X : I → Tower P.R}
    (hx : ∀ i, (X i).Thin p) (h : (pi X).Thin p)
    {M : Submodule P.R ((pi X).L p)} {N : ∀ i, Submodule P.R ((X i).L p)}
    (hn : ∀ x, x ∈ M ↔ ∀ i, piL X p x i ∈ N i)
    (a : scan T k (pi X)) :
    a ∈ penumbra T k h M ↔
      ∀ i, scanned T k (proj X i) a ∈ penumbra T k (hx i) (N i) := by
  have eq : M = ⨅ i, (N i).comap ((proj X i).L p) := by
    refine SetLike.ext fun x => ?_
    rw [Submodule.mem_iInf, hn, piL_apply]
    rfl
  rw [eq, d.penumbra_iInf, Submodule.mem_iInf]
  refine forall_congr' fun i => ?_
  rw [d.penumbra_comap h (hx i)]
  rfl

private lemma beam (hx : X.Thin p) (hy : Y.Thin p) (f : X ⟶t Y)
    {M : Submodule P.R (X.L p)} {N : Submodule P.R (Y.L p)}
    {a} (ha : a ∈ penumbra T k hx M)
    (h : ∀ x ∈ M, f.L p x ∈ N) :
    scanned T k f a ∈ penumbra T k hy N := by
  have le : M ≤ N.comap (f.L p) := fun x hx => h x hx
  have t := penumbra_mono T k hx le ha
  rw [d.penumbra_comap hx hy] at t
  exact t

end

private lemma justOne {I : Type} [Finite I] {X : I → Tower P.R}
    {M : ∀ i, Submodule P.R ((X i).L p)} {i : I} {x : (X i).L p}
    (hx : x ∈ M i) :
    ∃ a, (∀ j, piL X p a j ∈ M j) ∧ piL X p a i = x ∧
      ∀ j, j ≠ i → piL X p a j = 0 := by
  classical
  obtain ⟨a, h⟩ := (piL X p).surjective (Pi.single i x)
  refine ⟨a, ?_⟩
  rw [h]
  refine ⟨fun j => ?_, Pi.single_eq_same _ _, fun j hj => Pi.single_eq_of_ne hj _⟩
  by_cases e : j = i
  · subst j; rw [Pi.single_eq_same]; exact hx
  · rw [Pi.single_eq_of_ne e]; exact Submodule.zero_mem _

open FIN
variable {V E : Type} [Finite V] [Finite E] {x y : E → V} {M : Mill P.R x y}
  [Fact p.Prime] (d : Optic p T k)
include d

/-- The map from a rational counting kernel is an isomorphism onto H
after scan; this is all we need to get the zoom unveiling criterion.
In the application H is the actual test, so this says a zoom incidence
kernel does the job as well. -/
theorem Counted.unveiled {H} (c : Counted T k p M H) :
    Unveiled T k M H := by
  obtain ⟨h, s, l, m⟩ := c
  obtain ⟨v, hv⟩ := l.vertex
  obtain ⟨e, he⟩ := l.edge
  have ha i : (M.A i).Thin p := (h.v i).w.toThin
  have hb i : (M.B i).Thin p := (h.w i).w.toThin
  let ν : Veil T k M :=
    ⟨fun i => penumbra T k (ha i) (v i), fun i => penumbra T k (hb i) (e i)⟩
  have key a (h' : ν.dark (scanned T k (M.blade h.t_cart).d a)) :=
    chase d h.valid.A (thin_pi hb) m a
      ((piecewise d hb (thin_pi hb) he _).mpr h')
  -- Key gives both lands and uniq, the latter via `piecewise`.
  -- All remaining checks local, reduction per side via
  -- testing on single coordinates.
  refine ⟨h.t_cart, ν, ?_, ?_, ?_, fun a h' z => ?_, fun a h' => (key a h').1,
    fun i => d.penumbra_stone (ha i) (v i), fun i => d.penumbra_stone (hb i) (e i)⟩
  · rintro i _ ⟨x, rfl⟩
    apply beam d (h.sleekF i).toThin (hb i) _ (M := ⊤) (by rw [penumbra_top]; trivial)
    intro x _
    obtain ⟨b, -, rfl, -⟩ := justOne (M := fun _ => ⊤) (x := x) trivial
    have hb := (he _).mp (s.ample ⟨b, rfl⟩) i
    have eq : piL M.B p (h.hilT.f b) = _ := pi_L_map M.sum b
    rw [eq] at hb
    exact hb
  · intro i
    have le : v i ≤ ((M.cut h.t_cart i).L p).ker := by
      intro x hx
      obtain ⟨a, ha, rfl, -⟩ := justOne hx
      have ez : h.hilT.o a = 0 := s.forget ((hv a).mpr ha)
      have eq : piL M.T p (h.hilT.o a) = _ := pi_L_map (M.cut h.t_cart) a
      rw [ez, map_zero] at eq
      exact congrFun eq.symm i
    rw [← d.penumbra_ker (ha i) (h.t i).d]
    exact penumbra_mono T k (ha i) le
  · intro i ne u hu w hw
    apply (ν.e i).sub_mem
    · refine beam d (ha _) (hb _) _ hw ?_
      intro w hw
      obtain ⟨a, ha, rfl, ez⟩ := justOne hw
      have hx := (he _).mp (s.send ((hv a).mpr ha)) i
      rw [h.diff, ez _ ne, map_zero, sub_zero] at hx
      exact hx
    · refine beam d (ha _) (hb _) _ hu ?_
      intro u hu
      obtain ⟨a, ha, rfl, ez⟩ := justOne hu
      have hx := (he _).mp (s.send ((hv a).mpr ha)) i
      rw [h.diff, ez _ ne.symm, map_zero, zero_sub, neg_mem_iff] at hx
      exact hx
  · exact (piecewise d ha h.valid.A hv _).mp ((key a h').2 z)

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
