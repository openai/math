module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stellar.Connection

/-!
# Pushing along two markers

Defines `Pin`, the exact sequence diagram corresponding to insertion
of a marker, and proves the diagram lemma for two pins.

-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

namespace Stellar

open Fabric CX Function

section
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
  [IsOrderedAddMonoid D] {F : Fabric R D} {K L M : Set D}
  {a b d e g r : D} {i j : ℤ}

lemma res_surj (h : F.Row K L d e) (hv : (F.slot K d).Van (i+1)) :
    Surjective ((F.res h.sub e).H i) :=
  fun w => (h.exact_res_delta rfl w).mp (hv.elim ..)

lemma up_via {v : F.Op F K r} (hv : v.Relay b)
    (k : d ≤ g) (m : g+r ≤ e) (n : d+b ≤ e)
    (de : d ≤ e) (z : (F.slot K d).H i) :
    (F.up K de).H i z = (v.map m).H i ((F.up K k).H i z) := by
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, hv.pre k m n]

lemma delta_surj_via (p : F.Pierce K L b) (q : F.Monic K a) (h : F.Guard (insert a K) b)
    (de : d+b=e) (dg : d+a=g) (ij : i+1=j)
    (hv : (F.slot K g).Van j) :
    Surjective (F.delta K L d e i j) := by
  subst e
  subst g
  intro z
  apply ((p.add d).exact_delta_up ij z).mp
  rw [up_via (q.relay_ok h) (le_add_of_nonneg_right q.nonneg)
    (by rw [add_assoc, add_sub_cancel]) le_rfl]
  rw [hv.elim ((F.up K (le_add_of_nonneg_right q.nonneg)).H j z) 0, map_zero]

lemma pushes_res (h : F.Row K L d e) (k : F.Row K M d g)
    (eg : e ≤ g) (v : F.To L e M g) (z : (F.slot K e).H i) :
    v.map.H i ((F.res h.sub e).H i z) =
      (F.res k.sub g).H i ((F.up K eg).H i z) := by
  have hom : v.map.comp (F.res h.sub e) = (F.res k.sub g).comp (F.up K eg) := by
    apply DC.Hom.ext
    apply LinearMap.ext
    exact (F.to_res h.sub e).delta_sq v (F.to_up K eg) (F.to_res k.sub g)
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, hom, DC.Hom.comp_H]
  rfl

lemma pushes_delta (h : F.Row K L d e) (k : F.Row K M d g)
    (eg : e ≤ g) (v : F.To L e M g) (ij : i+1=j) (z : (F.slot L e).H i) :
    F.delta K L d e i j z = F.delta K M d g i j (v.map.H i z) := by
  have hom : (F.to_up K (le_refl d)).map = (F.slot K d).id :=
    DC.Hom.ext (LinearMap.ext ((F.to_up K (le_refl d)).map_self))
  rw [h.delta_to ij k (F.to_up K le_rfl) (F.to_up K eg), hom]
  simp

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : Point} {I : Batch} {U P X : Hull E I K} {m : Dock U P X}
  {ι τ : Type}
  {k : Rack ι τ m}

/-- High vanishing sufficient for vanishing up-maps. -/
structure Vanishes (k : Rack ι τ m) (J : Set (HD I K)) (d : HD I K) : Prop where
  p : (P.F.slot J d).Van 2
  x : (X.F.slot J d).Van 2
  u : ∀ A, k.allowed A →
    (U.F.slot (insert (k.cut A) J) (d - k.r + k.cut A)).Van 1

/-- Data supporting an exact triangle (also on stencil generators). -/
structure Pin (k : Rack ι τ m) (J : Set (HD I K)) (a d e : HD I K) : Prop where
  eqn : d+a=e
  td : k.Track J d
  te : k.Track J e
  tm : k.Track (insert a J) e
  p : P.F.Monic J a
  x : X.F.Monic J a
  u : ∀ A, k.allowed A → U.F.Monic (insert (k.cut A) J) a
  pc : ∀ A, k.allowed A → P.F.Monic (insert (k.cut A) J) a
  xc : ∀ A, k.allowed A → X.F.Monic (insert (k.cut A) J) a

namespace Pin

variable {J : Set (HD I K)} {a b d e g : HD I K} {A : HS I K}
  (h : Pin k J a d e)
include h

lemma le : d ≤ e := h.eqn ▸ le_add_of_nonneg_right h.p.nonneg

lemma prow : P.F.Row J (insert a J) d e := h.p.pierce.row h.eqn

lemma xrow : X.F.Row J (insert a J) d e := h.x.pierce.row h.eqn

lemma upierce (ha : k.allowed A) : U.F.Pierce (insert (k.cut A) J)
    (insert (k.cut A) (insert a J)) a :=
  ⟨h.u _ ha, Set.insert_comm ..⟩

lemma shift (A) : d - k.r + k.cut A + a = e - k.r + k.cut A := by
  rw [add_right_comm, sub_add_eq_add_sub, h.eqn]

variable [Fintype ι]

lemma out : Cable k (P.F.delta J (insert a J) d e 1 2) (X.F.delta J (insert a J) d e 1 2)
    (fun _ _ => - U.F.delta ..) :=
  ⟨P.spin.dots_delta _ _ _ _ _ _, X.spin.dots_delta _ _ _ _ _ _,
    k.carries_delta h.td h.tm h.p.pierce h.x.pierce h.u h.pc h.xc h.eqn rfl⟩

theorem attach (v : Vanishes k J d) (left : (line k J d 1).Cover)
    (center : (line k J e 1).Iso) :
    (line k (insert a J) e 1).Iso := by
  have r := restrict h.te h.tm (Set.subset_insert a J) 1
  have i := climb h.td h.te h.le 1
  refine Tether.Edge.cokernel i.edge r.edge
    (i.pair r (h.prow.short.exact_H _) (h.xrow.short.exact_H _))
    (good h.te) (r.back ?_) (r.onto (res_surj h.prow v.p) (res_surj h.xrow v.x))
    center left
  exact fun A ha => res_surj ((h.upierce ha).row (h.shift A)) (v.u A ha)

omit h in
/-- Push pays in two ways:
* On the left of the exact triangle, up already hits the relation
  on each side.
* On the right, δ is onto and even maps Γ₁ onto Γ₂. -/
structure Opens (h : Pin k J a d e) : Prop where
  hit : (climb h.td h.te h.le 1).edge.Hit
  onto : h.out.edge.Onto
  back : h.out.edge.Back

lemma exactPair :
    (restrict h.te h.tm (Set.subset_insert a J) 1).edge.ExactPair h.out.edge :=
  Cable.pair _ _ (h.prow.exact_res_delta rfl) (h.xrow.exact_res_delta rfl)

theorem solve (i : Pin k J b e g) (hi : Pin k J (a+b) d g)
    (oh : h.Opens) (oi : i.Opens)
    (first : (line k (insert a J) e 1).Iso) (last : (line k (insert (a+b) J) g 1).Iso) :
    (line k J d 2).Iso := by
  refine ⟨?_, h.out.edge.cover oh.onto first.2⟩
  have r := restrict h.te h.tm (Set.subset_insert a J) 1
  have t := climb i.td i.te i.le 1
  have r' := restrict hi.te hi.tm (Set.subset_insert _ J) 1
  have widen (F : Fabric E.R (HD I K)) : F.Hop (insert a J) (insert (a+b) J) e g :=
    .widen (.up i.le) h.p.nonneg hi.p.nonneg
      (by rw [← h.eqn, ← hi.eqn, add_sub_cancel_right, add_sub_cancel_right])
  have w := hop h.tm hi.tm (widen _) (widen _) (widen _) 1
  refine Tether.Edge.descend r.edge h.out.edge t.edge w.edge r'.edge hi.out.edge
    ?_ ?_ ?_ ?_ h.exactPair hi.exactPair (good h.tm) oh.back last.1 oi.hit
  · exact fun z => funext fun t => pushes_res h.prow hi.prow i.le (widen _).run (z t)
  · exact fun z => funext fun t => pushes_res h.xrow hi.xrow i.le (widen _).run (z t)
  · exact fun z => funext fun t => pushes_delta h.prow hi.prow i.le (widen _).run rfl (z t)
  · exact fun z => funext fun t => pushes_delta h.xrow hi.xrow i.le (widen _).run rfl (z t)

theorem via (g : HD I K) (v : Vanishes k J g) (cover : (line k J g 1).Cover)
    (tg : k.Track J g) {b : HD I K} (lb : Laid I.all b) (eqn : d + b = g)
    (p : P.F.Ratio J b a) (x : X.F.Ratio J b a)
    (u : ∀ A, k.allowed A → U.F.Ratio (insert (k.cut A) J) b a)
    (pc : ∀ A, k.allowed A → P.F.Monic (insert (k.cut A) J) b)
    (xc : ∀ A, k.allowed A → X.F.Monic (insert (k.cut A) J) b) :
    h.Opens := by
  refine ⟨?_, h.out.onto
    (delta_surj_via h.p.pierce p.monic p.guard h.eqn eqn rfl v.p)
    (delta_surj_via h.x.pierce x.monic x.guard h.eqn eqn rfl v.x),
    h.out.back ?_⟩
  · have dg : d ≤ g := eqn ▸ le_add_of_nonneg_right p.monic.nonneg
    have ge : g + (a-b) ≤ e := by rw [← eqn, add_assoc, add_sub_cancel, h.eqn]
    have sp := p.stirs P.spin (lb.of_all I.e)
    have sx := x.stirs X.spin (lb.of_all I.e)
    have step := Cable.mk (sp.dots ge 1) (sx.dots ge 1)
      (k.carries_ratio tg h.te.laid lb p x u pc xc ge 1)
    exact Cable.via (climb h.td tg dg 1) step (climb h.td h.te h.le 1)
      (up_via p.relay dg ge h.eqn.le _)
      (up_via x.relay dg ge h.eqn.le _) cover
  · intro A ha z
    have step : d - k.r + k.cut A + b = g - k.r + k.cut A := by
      rw [add_right_comm, sub_add_eq_add_sub, eqn]
    obtain ⟨w,hw⟩ := delta_surj_via (h.upierce ha)
      (u A ha).monic (u A ha).guard (h.shift A) step
      (show (1:ℤ)-1+1=2-1 from rfl) (v.u A ha) (-z)
    refine ⟨w, ?_⟩
    rw [LinearMap.neg_apply, hw, neg_neg]

end Pin
end Stellar

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
