module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Lifts
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Pullback

/-!
# Tangential ray of a thread
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : Pink.System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

namespace Scene
variable {E sng k} (r : Scene E sng k)
open scoped unitInterval

open Tangent

namespace Thread
variable {r} {x w : r.X.H.Mark} (a : r.Thread x)

def point (i : I) : r.D.R.Pt := if 0 < i then r.inStar (a.v i) else r.foot x

def ray : Tangent.Ray r.edge.A where
  point i := (a.point i).toRingHom
  z i := (a.y i).2

lemma start : a.ray.point 0 = (r.X.H.loc x).toRingHom.comp r.edge.base := by
  change Sol.toRingHom (a.point 0) = _
  rw [point,ite_eq_right (lt_irrefl _)]; rfl

lemma pos {i} (h : a.ray.point i r.edge.t ≠ 0) : 0 < i := by
  refine (show 0 ≤ i from bot_le).lt_of_ne ?_
  rintro rfl
  rw [a.start,RingHom.comp_apply,r.edge.zero,map_zero] at h
  exact h rfl

abbrev Channel := {p : I × I | 0 < p.2}

structure Family {p : I → r.X.H.Mark} (g : ∀ i, r.Thread (p i)) : Prop where
  cv : ContinuousOn (fun ij => (g ij.1).v ij.2) Channel
  cb : ContinuousOn (fun ij => (g ij.1).b ij.2) Channel
  cy : ContinuousOn (fun ij => (g ij.1).y ij.2) Channel
  lim (i) : Tendsto (fun ij => r.inStar ((g ij.1).v ij.2))
    (𝓝 i ×ˢ 𝓝[>] 0) (𝓝 (r.foot (p i)))

lemma constant : Family (p := fun _ => x) (fun _ => a) where
  cv := a.cv.comp continuous_snd.continuousOn (fun _ h => h)
  cb := a.cb.comp continuous_snd.continuousOn (fun _ h => h)
  cy := a.cy.comp continuous_snd.continuousOn (fun _ h => h)
  lim _ := a.lim.comp tendsto_snd

lemma Family.family {p : I → r.X.H.Mark} {g : ∀ i, r.Thread (p i)}
    (h : Family g) (c : Continuous p) : r.edge.Family (fun i => (g i).ray) where
  arg := h.cy.snd.mono (fun _ h => (g _).pos h)
  cont := by
    refine (forget r.D.R.H).continuous.comp ?_
    have z := r.continuous_foot.comp (c.comp (continuous_fst (Y:=I)))
    have e : frontier Channel ⊆ {ij | 0 = ij.2} :=
      frontier_lt_subset_eq continuous_const continuous_snd
    refine continuous_if' ?_ ?_ (r.inStar.continuous.comp_continuousOn h.cv) z.continuousOn
    · rintro ⟨i,j⟩ m
      obtain rfl : 0 = j := e m
      rw [ite_eq_right (lt_irrefl _),show {ij : I × I | 0 < ij.2} = univ ×ˢ Ioi 0 from by ext; simp,
        nhdsWithin_prod_eq,nhdsWithin_univ]
      exact h.lim _
    · intro ij m
      rw [ite_eq_right (not_lt.mpr (show 0 = ij.2 from e m).ge)]
      exact z.continuousWithinAt

lemma point_pos {i} (h : 0 < i) :
    a.ray.point i = (a.v i).toRingHom.comp r.edge.loc := by
  change Sol.toRingHom (a.point i) = _
  rw [point,ite_eq_left h]; rfl

lemma runs : r.edge.Runs a.ray (r.X.H.loc x).toRingHom (a.v 1).toRingHom where
  start := a.start
  finish := a.point_pos zero_lt_one
  cont := (a.constant.family continuous_const).cont.comp
    ((continuous_const (y := 0)).prodMk continuous_id)
  arg := a.cy.snd.mono (fun _ h => a.pos h)
  exp i h := by
    rw [a.point_pos (a.pos h)]
    exact congrArg Prod.snd (a.coord (a.pos h)).symm

lemma ray_eq (d : r.Thread w) (e : r.X.H.loc x = r.X.H.loc w)
    (v : ∀ i, 0 < i → a.v i = d.v i)
    (y : ∀ i, a.y i = d.y i) : a.ray = d.ray := by
  refine Tangent.Ray.ext (funext fun i => congrArg Sol.toRingHom ?_)
    (funext fun i => congrArg Prod.snd (y i))
  unfold point
  split
  · exact congrArg _ (v _ ‹_›)
  · exact congrArg r.σ.pt e

structure Same (d : r.Thread w) : Prop where
  v (i) : 0 < i → a.v i = d.v i
  b (i) : 0 < i → a.b i = d.b i
  y (i) : a.y i = d.y i

lemma same : a.Same a := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

lemma ray_turn : a.turn.ray = a.ray.turn 1 := by
  refine Tangent.Ray.ext rfl (funext fun i => ?_)
  exact (congrArg ((a.y i).2 + ·) (Int.cast_one (R:=ℂ))).symm

end Thread
end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
