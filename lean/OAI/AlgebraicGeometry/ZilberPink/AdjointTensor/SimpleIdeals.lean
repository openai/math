module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
public import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Targets
public import OAI.NumberTheory.Transcendence.Groups.Lie.Generate

/-!
# Absolute factors of the Lie algebra

For adjoint rational groups.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AdjointTensor

open Matrix
open OAI.NumberTheory.Transcendence Groups
open Pink

namespace FaithfulTensor

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TangentTheory.assemblyStep

/-- Conditions on our rational group. -/
structure Adj (G : QGrp) : Prop where
  conn : G.Conn
  red : Reductive G.sub
  center : Subgroup.center G.sub = ⊥

variable (G : QGrp)

abbrev L := (lieOf G.sub).toSubmodule
abbrev Ad := ambientAd G.sub

/-- Irreducible submodules of the adjoint representation. -/
@[ext] structure Atom where
  U : Submodule ℂ G.Mat
  stable : RepStable (Ad G) U
  le : U ≤ L G
  ne : U ≠ ⊥
  min (V : Submodule ℂ G.Mat) : RepStable (Ad G) V → V ≤ U → V ≠ ⊥ → V = U

lemma stable_L : RepStable (Ad G) (L G) :=
  fun g _ hx => conj_mem_lieOf g.property hx

variable {G} (A : Adj G)
include A

lemma Adj.cover : (⨆ i : Atom G, i.U) = L G := by
  apply le_antisymm (iSup_le fun i => i.le)
  suffices h : ∀ V : Submodule ℂ G.Mat, RepStable (Ad G) V → V ≤ L G →
      V ≤ ⨆ i : Atom G, i.U from h _ (stable_L G) le_rfl
  intro V
  induction V using WellFoundedLT.induction with
  | ind V ih =>
    intro hv le
    by_cases n : V = ⊥
    · exact n ▸ bot_le
    by_cases m : ∀ W, RepStable (Ad G) W → W ≤ V → W ≠ ⊥ → W = V
    · exact le_iSup Atom.U (⟨V, hv, le, n, m⟩ : Atom G)
    push Not at m
    obtain ⟨W, hw, w, b, t⟩ := m
    obtain ⟨P, hp, c⟩ := A.red.exists_isCompl (coeffRegular_ambientAd _) hw
    have small : V ⊓ P < V := by
      refine lt_of_le_of_ne inf_le_left fun e => b ?_
      exact bot_unique (c.disjoint le_rfl (w.trans <| e.ge.trans inf_le_right))
    have ew : V ⊓ P ⊔ W = V := by rw [inf_sup_assoc_of_le _ w, c.symm.sup_eq_top, inf_top_eq]
    rw [← ew]
    exact sup_le (ih _ small (hv.inf hp) (small.le.trans le))
      (ih _ (lt_of_le_of_ne w t) hw (w.trans le))

lemma Atom.bracket (i : Atom G) {x y : G.Mat} (hx : x ∈ L G) (hy : y ∈ i.U) :
    ⁅x, y⁆ ∈ i.U :=
  (repStable_ambientAd_iff G.closed A.conn _).mp i.stable x hx y hy

lemma Adj.apart {i j : Atom G} (ne : i ≠ j)
    {x y : G.Mat} (hx : x ∈ i.U) (hy : y ∈ j.U) : ⁅x, y⁆ = 0 := by
  have b : i.U ⊓ j.U = ⊥ := by
    by_contra n
    have s := i.stable.inf j.stable
    exact ne (Atom.ext ((i.min _ s inf_le_left n).symm.trans (j.min _ s inf_le_right n)))
  suffices ⁅x, y⁆ ∈ i.U ⊓ j.U from b.le this
  exact ⟨lie_skew x y ▸ i.U.neg_mem (i.bracket A (j.le hy) hx), j.bracket A (i.le hx) hy⟩

lemma Adj.noCenter {x : G.Mat} (hx : x ∈ L G)
    (c : ∀ y ∈ L G, ⁅y, x⁆ = 0) : x = 0 := by
  have fix := G.closed.lieAPI.fixed A.conn (coeffRegular_ambientAd _) x fun y =>
    (lieDeriv_ambientAd ..).trans (c _ y.property)
  have h := (G.closed.lieAPI.mem_lieOf_subgroupCenter ⟨x, hx⟩).mpr fun g =>
    Subtype.ext ((coe_lieConj ..).trans (fix g))
  rw [← map_subtype_center, A.center, Subgroup.map_bot, lieOf_bot] at h
  exact h

lemma Adj.noAtomCenter (i : Atom G) {x : G.Mat} (hx : x ∈ i.U)
    (c : ∀ y ∈ i.U, ⁅y, x⁆ = 0) : x = 0 := by
  refine A.noCenter (i.le hx) fun y hy => ?_
  rw [← A.cover] at hy
  refine Submodule.iSup_induction _ (motive := fun y => ⁅y, x⁆ = 0) hy
    (fun j z hz => ?_) (zero_lie _) (fun u v a b => by
      rw [add_lie, a, b, add_zero])
  by_cases e : j = i
  · exact c z (e ▸ hz)
  · exact A.apart e hz hx

lemma Adj.independent : iSupIndep fun i : Atom G => i.U := by
  intro i
  refine Submodule.disjoint_def.mpr fun x hx h => A.noAtomCenter i hx fun y hy => ?_
  refine Submodule.iSup_induction _ (motive := fun x => ⁅y, x⁆ = 0) h
    (fun j u hu => ?_) (lie_zero _)
    (fun u v a b => by rw [lie_add, a, b, add_zero])
  refine Submodule.iSup_induction _ (motive := fun x => ⁅y, x⁆ = 0) hu
    (fun ne z hz => A.apart ne.symm hy hz) (lie_zero _)
    (fun u v a b => by rw [lie_add, a, b, add_zero])

lemma Adj.finite : Finite (Atom G) :=
  WellFoundedGT.finite_of_iSupIndep A.independent Atom.ne

lemma Adj.faithful (g : G) (h : ∀ x ∈ L G, Ad G g x = x) : g = 1 := by
  have cancel (u : G) (x) (e : Ad G u x = x) : u.val.val * x = x * u.val.val := by
    calc
      _ = Ad G u x * u.val.val := by
        rw [Ad, ambientAd_apply, mul_assoc, Units.inv_mul, mul_one]
      _ = _ := by rw [e]
  have f := G.closed.lieAPI.fixed A.conn (coeffRegular_ambientAd _) g.val.val fun x => by
    rw [lieDeriv_ambientAd, LieRing.of_associative_ring_bracket,
      cancel g _ (h _ x.property), sub_self]
  suffices g ∈ Subgroup.center G.sub from A.center.le this
  exact Subgroup.mem_center_iff.mpr fun u => Subtype.ext (Units.ext (cancel u _ (f u)))

/-- Torus fixed vector on every atom. -/
lemma Adj.fixed (T : Subgroup (GL G.n ℂ)) (le : T ≤ G.sub) (tor : IsTorus T)
    (i : Atom G) :
    ∃ x ∈ i.U, x ≠ 0 ∧ ∀ g : T, ambientAd T g x = x := by
  obtain ⟨p, hp, e⟩ := i.stable.exists_proj (A.red.ssRep (coeffRegular_ambientAd _))
  by_cases c : ∀ y ∈ lieOf T, p y = 0
  · obtain ⟨x, hx, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot i.ne
    refine ⟨x, hx, n, tor.closed.lieAPI.fixed tor.connected (coeffRegular_ambientAd _) x
      fun y => ?_⟩
    have stable : RepStable (Ad G) (LinearMap.ker p) := by
      intro g z hz
      rw [LinearMap.mem_ker] at hz ⊢
      rw [e, hz, map_zero]
    have k := (repStable_ambientAd_iff G.closed A.conn _).mp stable x (i.le hx)
      y.val (c _ y.property)
    have m := i.bracket A (lieOf_mono le y.property) hx
    rw [lieDeriv_ambientAd, ← hp.map_id _ m, ← lie_skew]
    exact (LinearMap.ker p).neg_mem k
  · push Not at c
    obtain ⟨y, m, n⟩ := c
    refine ⟨_, hp.map_mem y, n, fun g => ?_⟩
    have ct : T ≤ subgroupCenter T := fun u hu =>
      mem_subgroupCenter.mpr ⟨hu, fun v hv => tor.commute hv hu⟩
    have z := (tor.closed.lieAPI.mem_lieOf_subgroupCenter ⟨y, m⟩).mp (lieOf_mono ct m) g
    let t : G := ⟨g.val, le g.property⟩
    have f : Ad G t y = y :=
      (coe_lieConj g ⟨y, m⟩).symm.trans (congrArg Subtype.val z)
    exact (e t y).symm.trans (congrArg p f)

omit A

/-! ## Galois action -/

lemma twist_ad (σ : GalC) (g : G) (x : G.Mat) :
    twist σ (Ad G g x) = Ad G (G.gal σ g) (twist σ x) := by
  have i : twist σ (g.val⁻¹).val = ((G.gal σ g).val⁻¹).val :=
    congrArg Units.val (twist_inv σ g.val)
  rw [Ad, ambientAd_apply, twist_mul, twist_mul, i]
  rfl

lemma stable_twist (σ : GalC) (U : Submodule ℂ G.Mat) (h : RepStable (Ad G) U) :
    RepStable (Ad G) (twistSub σ U) := by
  intro g x hx
  rw [mem_twistSub] at hx ⊢
  rw [twist_ad]
  exact h _ hx

def conjugate (σ : GalC) (i : Atom G) : Atom G where
  U := twistSub σ i.U
  stable := stable_twist _ _ i.stable
  le := ((twistSub σ).monotone i.le).trans
    (G.rational.lieOf.twistSub_eq (S := L G) (.rat σ)).le
  ne := by
    rw [← map_bot (twistSub σ (X := G.Mat))]
    exact (twistSub σ).injective.ne i.ne
  min V h le n := by
    apply (twistSub σ).symm.injective
    rw [OrderIso.symm_apply_apply]
    apply i.min
    · rw [symm_twistSub]
      exact stable_twist _ _ h
    · simpa only [OrderIso.symm_apply_apply] using (twistSub σ).symm.monotone le
    · rw [← map_bot (twistSub σ (X := G.Mat)).symm]
      exact (twistSub σ).symm.injective.ne n

/-- Galois permutes the atoms. -/
def perm (σ : GalC) : Equiv.Perm (Atom G) where
  toFun := conjugate σ
  invFun := conjugate σ.symm
  left_inv i := Atom.ext (by
    change twistSub σ.symm (twistSub σ i.U) = i.U
    rw [← symm_twistSub, OrderIso.symm_apply_apply])
  right_inv i := Atom.ext (by
    change twistSub σ (twistSub σ.symm i.U) = i.U
    rw [← symm_twistSub, OrderIso.apply_symm_apply])

end FaithfulTensor
end OAI.AlgebraicGeometry.ZilberPink.AdjointTensor
