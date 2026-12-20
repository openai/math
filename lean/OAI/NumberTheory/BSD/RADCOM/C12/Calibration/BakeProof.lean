module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Bake
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Flat
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr

/-!
# Flattened witnesses

In the vertical case there are several translated versions; the generic
links are literally equal by canonicity, allowing a direct application
of the flattening theorem.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open Sheet Coh Diag Filter
open scoped Quaternion

namespace Germ
namespace Usable

variable [UPTheory] {T : Tower}
  {ι κ : Type 1} {U : Ultrafilter ι} {H : Ultrafilter κ}
  {W V D₀ D : Coh} [D₀.Here]
  {G : QGroup}
  {a : ℕ} {I : Type} [Fintype I]
  {c : CalBase D₀ a I (ZSeq G ι)}
  {p : c.Germ κ} {e : I → κ → Stencil T c.X}
  (h : p.Usable row e H)
  (M : Joint H D₀ D)
include h

open Pen in
lemma pass (i ρ) {u} (hu : u ∈ all {1}) :
    M.Pass (fun k => (p.pen row e i ρ k).obj u)
      (links M.toUltra (p.pen row e i ρ) u).g
      (((p.stage row e M).F i ρ).obj u) := by
  have hp := (links M.toUltra (p.pen row e i ρ) u).pass
  rw [(h.adm i ρ).src M.toUltra hu] at hp
  exact hp

variable [FlatTheory.{1,1,1}] [FreeUl U] [FreeUl H] [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {Φ : CoreAction W G}
  {L : Joint U V D₀} {R₀ : Rig F L Φ}
  {M} {N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D}
  (ν : Limit.Flatten Prod.mk (fun _ => V) (fun _ => L) M N)
  (vis : ∀ k, Visible R₀ (p.unary k))
include ν vis

open Pen

lemma horizontal (i q) : BakeH F N ((p.stage row e M).F i (.hor q)) := by
  choose P tgt graph using fun k => (vis k).hor q
  let ρ : Setting (ZSeq G (κ × ι)) := .hor q
  let m u := (links M.toUltra (p.pen row e i ρ) u).g
  let X u k := P k ((e i k).line u)
  let Y u := Pack.flatten ν (X u) (m u)
  have fl {u} (hu : u ∈ all {1}) :
      Pack.Flat ν (X u) (m u) (Y u) ∧ (Y u).tgt = ((p.stage row e M).F i ρ).obj u := by
    apply Pack.flatten_pass ν
    have ex : (fun k => (X u k).tgt) = (fun k => (p.pen row e i ρ k).obj u) :=
      funext fun k => tgt k _
    rw [ex]
    exact h.pass M i ρ hu
  refine BakeH.make Y (fun hu => (fl hu).2) ?_
  intro u v s hu hv hs
  apply (fl hu).1.graph (fl hv).1 (((h.adm i ρ).bPass M.toUltra {1}).arr hu hv hs).eta
  filter_upwards [h.secure i hu hv hs] with k hk
  exact graph k _ _ _ hk

lemma vertical {R : Rig F N Φ} (hr : Rig.Flat ν (fun _ => R₀) R)
    (i q) : BakeV R (fun z => (p.stage row e M).F i (.vert q z)) := by
  choose d P ready graph using fun k => (vis k).vert q
  let ρ (z : ZSeq G (κ × ι)) : Setting _ := .vert q z
  let m z u := (links M.toUltra (p.pen row e i (ρ z)) u).g
  let B u k z := (p.unary k (.vert q z)).obj ((e i k).line u)
  have rd u k : R₀.Ready (d k) (P k) (B u k) := ready k _
  have eta z u k : D₀.η.ob ((p.pen row e i (ρ z) k).obj u) = (P k).base :=
    (rd u k).eta (row k z)
  have eq z {u} (hu : u ∈ all {1}) : m z u = m 1 u :=
    (h.adm i (ρ z)).g_eq M.toUltra (h.adm i (ρ 1)) hu hu fun k =>
      (eta z u k).trans (eta 1 u k).symm
  let Y u := Pack.flatten ν P (m 1 u)
  have fl {u} (hu : u ∈ all {1}) :
      Pack.Flat ν P (m 1 u) (Y u) ∧ (Y u).NL := by
    apply Pack.flatten_nl ν (.of_forall fun k => (rd u k).nl)
    have he := (links M.toUltra (p.pen row e i (ρ 1)) u).eta_src
    rw [(h.adm i (ρ 1)).src M.toUltra hu] at he
    exact he.mono fun k e => (eta 1 u k).symm.trans e
  refine BakeV.make (Function.uncurry d) Y (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro u hu
    refine hr.ready (fl hu).1 (fl hu).2 (.of_forall (rd u))
      (.of_forall fun _ => .of_forall fun _ => rfl) ?_
    intro z
    rw [← eq z hu]
    exact h.pass M i (ρ z) hu
  · intro u v s hu hv hs
    let f z k := D₀.η.arr ((p.pen row e i (ρ z) k).map u v s)
    let g z := D.η.arr (((p.stage row e M).F i (ρ z)).map u v s)
    have arr z : (m 1 u).Arr (m 1 v) (f z) (g z) := by
      rw [← eq z hu, ← eq z hv]
      exact (((h.adm i (ρ z)).bPass M.toUltra {1}).arr hu hv hs).eta
    have ev : ∀ᶠ k in H, (P k).Graph (P k) (f 1 k) ∧ ∀ z, f z k = f 1 k := by
      filter_upwards [h.secure i hu hv hs] with k hk
      obtain ⟨a,ga,ea⟩ := graph k _ _ _ hk
      have e z : f z k = a := ea (row k z)
      rw [e 1]
      exact ⟨ga, e⟩
    exact ⟨g 1, (fl hu).1.graph (fl hv).1 (arr 1) (ev.mono fun _ e => e.1),
      fun z => (arr z).unique_of (arr 1) (ev.mono fun _ e => e.2 z)⟩

end Usable
end Germ

public theorem bake [FlatTheory.{1,1,1}] : BakeThm where
  bake := by
    intros
    rename_i ν vis h good
    exact ⟨_, good, h.horizontal ν vis, h.vertical ν vis (Rig.flat_flatten ν _)⟩

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
