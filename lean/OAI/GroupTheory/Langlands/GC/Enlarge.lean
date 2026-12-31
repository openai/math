module

public import OAI.GroupTheory.Langlands.GC.Restriction
public import OAI.GroupTheory.Langlands.Global
import OAI.GroupTheory.Langlands.GS.GSInflation

/-!
# Enlarging S to detect characters
-/

public section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Filter

@[expose] def Samples (K : Type) [Field K] [NumberField K] :=
  ∀ N : OpenNormalSubgroup (AbsGal K), (∀ (v : Place K) t, v.loc.galMap t ∈ N) → ∀ g, g ∈ N

variable {K : Type} [Field K] [NumberField K] {S : Finset (Place K)}

private theorem detect_ev (s : Samples K) {A : GMod (GS S)} [DiscreteTopology A]
    (t : A.Triv) (x : A.H 1) :
    ∀ᶠ T : Finset (Place K) in atTop, (∀ v ∈ T, ∀ g, t.ev (GS.loc S v g) x = 0) → x = 0 := by
  by_cases h : ∀ v g, t.ev (GS.loc S v g) x = 0
  · let f : AbsGal K →* Multiplicative A :=
      MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (t.ev (GS.pi S g) x))
        (fun g g' ↦ by rw [map_mul,t.ev_mul,ofAdd_add])
    have o : IsOpen (f.ker : Set (AbsGal K)) :=
      (isOpen_discrete ({0} : Set A)).preimage
        ((t.continuous_ev x).comp (GS.pi S).continuous)
    have hx := s ⟨⟨f.ker,o⟩, f.normal_ker⟩ (fun v g ↦ h v g)
    exact Eventually.of_forall fun _ _ ↦ t.ext fun g ↦ by
      obtain ⟨g,rfl⟩ := GS.surjective S g
      rw [map_zero]
      exact hx g
  · push Not at h
    obtain ⟨v,g,h⟩ := h
    exact (eventually_ge_atTop {v}).mono fun _ hv h' ↦
      (h (h' v (hv (Finset.mem_singleton_self _)) g)).elim

variable {G J : Type} [Group G] [TopologicalSpace G] [Group J] [TopologicalSpace J]

private theorem transfer {p : ℕ} {M : GMod G} {A : GMod J}
    (b : Line p M) (l : Line p A) (r : G →ₜ* J) :
    ∃ f : GMod.Hom M (A.res r), Function.Injective (f.H 1) := by
  have := b.disc
  have t : (A.res r).Triv := fun _ ↦ l.triv _
  let f : GMod.Hom M (A.res r) :=
    ⟨(b.b.trans l.b.symm).toAddMonoidHom, continuous_of_discreteTopology,
      fun _ _ ↦ by rw [b.triv,t]⟩
  have i : Function.Injective f.f := (b.b.trans l.b.symm).injective
  exact ⟨f, fun x y e ↦ b.triv.ext fun g ↦ i (by rw [← b.triv.ev_map t,← b.triv.ev_map t,e])⟩

private theorem twice_ev {L : Type} [Group L] [TopologicalSpace L]
    (r : G →ₜ* J) (s : L →ₜ* G)
    {A : GMod J} (t : A.Triv) (y) (g : L)
    (h : (A.res r).resH s 1 (A.resH r 1 y) = 0) :
    t.ev (r (s g)) y = 0 := by
  rw [GMod.Triv.ev, ← GMod.evalH1_res, ← GMod.evalH1_res, h, map_zero]

theorem detect_lines (s : Samples K) (p : ℕ) :
    ∀ᶠ T : Finset (Place K) in atTop, ∀ {M : GMod (GS T)},
      Line p M → Finite (M.H 1) → Function.Injective ((GS.locs T).locH M 1) := by
  by_cases h : ∃ S : Finset (Place K), ∃ A : GMod (GS S), Nonempty (Line p A) ∧ Finite (A.H 1)
  case neg => exact Eventually.of_forall fun T M l fin ↦ (h ⟨T,M,⟨l⟩,fin⟩).elim
  obtain ⟨S,A,⟨l⟩,_⟩ := h
  let := l.disc
  filter_upwards [eventually_ge_atTop S,eventually_all.mpr (detect_ev s l.triv)] with T h det
  intro M b _
  let B := A.res (GS.restrict h)
  obtain ⟨f,i⟩ := transfer b l (GS.restrict h)
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have z (v) (hv : v ∈ T) : B.resH (GS.loc T v) 1 (f.H 1 x) = 0 := by
    have he : M.resH (GS.loc T v) 1 x = 0 := congrFun hx ⟨v,hv⟩
    rw [GMod.resH_map,he,map_zero]
  obtain ⟨y,hy⟩ := GS.mem_range_restrict_one h A (f.H 1 x) (fun v hv _ ↦ z _ hv)
  have ey : y = 0 := det y (fun v hv g ↦ by
    rw [← GS.restrict_loc h]
    exact twice_ev _ _ _ _ _ (hy.symm ▸ z v hv))
  apply i
  rw [map_zero, ← hy, ey, map_zero]

end OAI.GroupTheory.Langlands.GC
