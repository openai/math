module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange

/-!
# Changing coefficients in scalar diagrams

Base-change a VP-bundle and therefore also a scalar core, strictly
compatible with the base change of individual VP objects. Identity
and composition are definitional.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD
open Log

variable {A R R' R'' : Type*} [Ring R] [Ring R'] [Ring R'']
variable {L : Plot R} {L' : Plot R'} {L'' : Plot R''}
variable {M : Support A R} {M' : Support A R'} {M'' : Support A R''}

namespace Log

namespace PlotHom

/-- A plot map respects supports. -/
@[instance_reducible]
def Supported (F : PlotHom L L') (M : Support A R) (M' : Support A R') : Prop :=
  ∀ s x, x ∈ M s → F.f x ∈ M' s

theorem supported_id (L : Plot R) (M : Support A R) : (id L).Supported M M :=
  fun _ _ h => h

theorem Supported.trans {F : PlotHom L L'} {G : PlotHom L' L''}
    (h : F.Supported M M') (k : G.Supported M' M'') :
    (F.trans G).Supported M M'' :=
  fun s x hx => k s _ (h s x hx)

theorem Supported.via {F : PlotHom L L'} (h : F.Supported M M')
    {ι : Type*} (Ω : ι → Set A) :
    ∀ i x, x ∈ M (Ω i) → F.f x ∈ M' (Ω i) :=
  fun i => h (Ω i)

end PlotHom

namespace VPBundle

variable {X : Type*} {G : Scope X} {live : X → Set A}
variable (B : VPBundle G live L M)
variable (F : PlotHom L L') (h : F.Supported M M')

include h in
@[instance_reducible]
def baseChange : VPBundle G live L' M' where
  raw hx := (Raw.baseChange F.f).obj (B.raw hx)
  over hx i j := h _ _ (B.over hx i j)
  Rep hx := F.push _ (B.Rep hx)
  has hx := by
    obtain ⟨_,p⟩ := B.has hx
    exact ⟨_, F.push_iff.mpr ⟨_,p,rfl⟩⟩
  supported hp := by
    obtain ⟨_,p,rfl⟩ := F.push_iff.mp hp
    exact fun i => Presentation.baseChange_over _ (h _) (B.supported p i)
  compare hp hq := by
    obtain ⟨_,p,rfl⟩ := F.push_iff.mp hp
    obtain ⟨_,q,rfl⟩ := F.push_iff.mp hq
    have := F.map_present (B.compare p q)
    exact this
  rep_pull hp r _ hr := by
    obtain ⟨_,p,rfl⟩ := F.push_iff.mp hp
    exact F.push_iff.mpr ⟨_,B.rep_pull p r hr,rfl⟩

theorem baseChange_obj {ι : Type} {b : Budget ι} {Ω x} (hx : G.Fits live b Ω x) :
    (B.baseChange F h).obj hx = (F.vp (h.via Ω)).obj (B.obj hx) := rfl

theorem baseChange_id : B.baseChange _ (PlotHom.supported_id _ _) = B := rfl

theorem baseChange_trans (H : PlotHom L' L'') (k : H.Supported M' M'') :
    (B.baseChange F h).baseChange H k = B.baseChange (F.trans H) (h.trans k) := rfl

end VPBundle
end Log

namespace P2.ScalarCore

variable {P S : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] {r : P}
variable {G G' : Layout A P S r}
variable (W : ScalarCore G L M)
variable (F : PlotHom L L') (h : F.Supported M M') (H : PlotHom L' L'') (k : H.Supported M' M'')

include h in
/-- Change coefficients in a scalar core. -/
@[instance_reducible]
def baseChange : ScalarCore G L' M' where
  toVPBundle := W.toVPBundle.baseChange F h
  rawMap d e f := (Raw.baseChange F.f).map (W.rawMap d e f)
  rawMap_id d := by
    rw [W.rawMap_id]
    rfl
  rawMap_comp d e z p q := by
    rw [← W.rawMap_comp d e z p q]
    exact ((Raw.baseChange F.f).map_comp ..).symm
  lift_map := by
    intro ι b Ω _ _ d e f
    have k : IsSplitMono ((F.vp (h.via Ω)).map (W.map d e f)) := inferInstance
    exact VP.Hom.liftWith _ k


theorem baseChange_id : W.baseChange _ (PlotHom.supported_id _ _) = W := rfl

theorem baseChange_trans :
    (W.baseChange F h).baseChange H k = W.baseChange (F.trans H) (h.trans k) := rfl

theorem baseChange_restrict (g : G' ≤ G) :
    (W.restrict g).baseChange F h = (W.baseChange F h).restrict g := rfl

variable {ι : Type} {b : Budget ι} {Ω : ι → Set A}

theorem baseChange_obj {D} (d : G.Fits b Ω D) :
    (W.baseChange F h).obj d = (F.vp (h.via Ω)).obj (W.obj d) := rfl

theorem baseChange_raw {D} (d : G.Good D) :
    (W.baseChange F h).raw d = (Raw.baseChange F.f).obj (W.raw d) := rfl

theorem baseChange_rawMap {D E} (d : G.Good D) (e : G.Good E) (f : D ≤ E) :
    (W.baseChange F h).rawMap d e f = (Raw.baseChange F.f).map (W.rawMap d e f) := rfl

theorem baseChange_map {D E} (d : G.Fits b Ω D) (e : G.Fits b Ω E) (f : D ≤ E) :
    (W.baseChange F h).map d e f = (F.vp (h.via Ω)).map (W.map d e f) := rfl

theorem baseChange_diagram (b : Budget ι) (Ω : ι → Set A) :
    (W.baseChange F h).diagram b Ω = W.diagram b Ω ⋙ F.vp (h.via Ω) := rfl


namespace Eqv

variable {W} {V V' : ScalarCore G L M}

/-- Change coefficients on an equivalence. -/
@[instance_reducible]
def baseChange (e : Eqv W V) (F : PlotHom L L') (h : F.Supported M M') :
    Eqv (W.baseChange F h) (V.baseChange F h) where
  rawApp d := (Raw.baseChange F.f).map (e.rawApp d)
  naturality d z g := by
    have n := congrArg ((Raw.baseChange F.f).map) (e.naturality d z g)
    rw [Functor.map_comp, Functor.map_comp] at n
    exact n
  lift_app := by
    intro ι b Ω _ d
    have k : IsIso ((F.vp (h.via Ω)).map (e.app d)) := inferInstance
    exact VP.Hom.liftWith _ k

variable (e : Eqv W V)

theorem baseChange_id : e.baseChange _ (PlotHom.supported_id _ _) = e := rfl

theorem baseChange_trans :
    (e.baseChange F h).baseChange H k = e.baseChange (F.trans H) (h.trans k) := rfl

theorem baseChange_restrict (g : G' ≤ G) :
    (e.restrict g).baseChange F h = (e.baseChange F h).restrict g := rfl

theorem refl_baseChange :
    (refl W).baseChange F h = refl (W.baseChange F h) := rfl

theorem trans_baseChange (g : Eqv V V') :
    (e.trans g).baseChange F h = (e.baseChange F h).trans (g.baseChange F h) := by
  apply Eqv.ext
  intro D d
  exact (Raw.baseChange F.f).map_comp (e.rawApp d) (g.rawApp d)

theorem symm_baseChange :
    e.symm.baseChange F h = (e.baseChange F h).symm := by
  apply Eqv.ext
  intro D d
  exact (Raw.baseChange F.f).map_inv (e.rawApp d)

theorem baseChange_rawApp {D} (d : G.Good D) :
    (e.baseChange F h).rawApp d = (Raw.baseChange F.f).map (e.rawApp d) := rfl

theorem baseChange_app {D} (d : G.Fits b Ω D) :
    (e.baseChange F h).app d = (F.vp (h.via Ω)).map (e.app d) := rfl

end Eqv
end P2.ScalarCore
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
