module

public import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# A propagation lemma

On a simply connected cover, check a fiber-equivalence condition with
generators of the fundamental group. Using Curves.Covering.
-/
open OAI.NumberTheory.Transcendence Curves Covering

variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  {p : Y → X} {x : X} {ι : Type}

lemma propagate (h : IsCoveringMap p) {R : Y → Y → Prop} (e : Equivalence R)
    (deck : ∀ d : C(Y,Y), (∀ u, p (d u) = p u) → ∀ u, R u (d u) → ∀ v, R v (d v))
    {g : ι → FundamentalGroup X x} (gen : Subgroup.closure (Set.range g) = ⊤)
    (a : Pfiber p x) (t : ∀ i, R a (h.monodromy (g i) a)) :
    ∀ u v, p u = p v → R u v := by
  have lift (u v : Y) (uv : p u = p v) : ∃ d : C(Y,Y), d u = v ∧ ∀ w, p (d w) = p w := by
    obtain ⟨d,⟨l,r⟩,-⟩ := h.existsUnique_continuousMap_lifts ⟨p,h.continuous⟩ u v uv.symm
    exact ⟨d,l, congrFun r⟩
  let m := h.monodromyPerm x
  have move (b c : Pfiber p x) (r : R b c) (w) : R (m w b) (m w c) := by
    obtain ⟨d,l,k⟩ := lift b c (Eq.trans b.prop (Eq.symm c.prop))
    have z : fiberOver k x b = c := Subtype.ext l
    have eq := map_fiberOver h h d.continuous k w b
    change m w (fiberOver k x b) = fiberOver k x (m w b) at eq
    rw [← z, eq]
    exact deck d k _ (l.symm ▸ r : R b (d b)) _
  have all (w) : R a (m w a) := by
    have hw : w ∈ Subgroup.closure (Set.range g) := gen.symm ▸ Subgroup.mem_top w
    induction hw using Subgroup.closure_induction with
    | mem w hw => obtain ⟨i,rfl⟩ := hw; exact t i
    | one => rw [map_one]; exact e.refl _
    | mul w v _ _ r s => rw [map_mul]; exact e.trans r (move _ _ s w)
    | inv w _ r =>
      have b := move _ _ r w⁻¹
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one] at b
      exact e.symm b
  intro u v uv
  obtain ⟨d,l,k⟩ := lift u v uv
  obtain ⟨w,hw⟩ := (exists_monodromy_eq h a (fiberOver k x a)).mpr (PathConnectedSpace.joined ..)
  change m w a = _ at hw
  exact l ▸ deck d k _ (show R a (fiberOver k x a) from hw ▸ all w) u
