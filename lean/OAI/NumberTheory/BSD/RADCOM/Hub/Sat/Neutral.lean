module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Linear
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.MonIso
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.N
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Transfer
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Quasi

/-!
# Neutral functors near identity and on returns

`Return.n` is a map on neutral categories, defined using a quasi-inverse of
`via.n`: trims give equivalence on neutral categories by reflection of
neutrality, fullness on bundles and object surjectivity. It has a monoidal
comparison with `back.n` on composing with `via.n`, and hence also with
`roundtrip.n` on composing with `F.n`.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Sheet.Map
open Arr

variable {C D : Sheet}

theorem cutSurj_of_full_essSurj [D.Reg] (F : C.Map D) [F.PP] [F.Full] [F.EssSurj] :
    F.CutSurj where
  cut_surj X d Y y := by
    obtain ⟨l,e⟩ := EssSurj.ess_surj (F := F) ((F.ob X).sub Y)
    obtain ⟨f,hf,r⟩ := F.arr_surj l.dom d (g := (F.ob X).incl Y ⊚ l.iso) (by wt)
    refine ⟨f.im, by wt, ?_⟩
    rwₒ [F.cut_im, r, l.isIso.epi.im_comp, Ob.im_incl y]

end Sheet.Map

namespace Coh
open Sheet Filter Sheet.Map

variable {Z W V D : Coh}

section
variable (W) [W.Strict] [W.Metric]

theorem near_n_ob (x : W.N.Ob) : ∀ᶠ F in W.near, F.n.ob x = x :=
  (W.near_c_ob x.widen).mono fun _ h ↦ Ob.widen_injective h

theorem near_n_arr (x : W.N.Arr) : ∀ᶠ F in W.near, F.n.arr x = x :=
  (W.near_c_arr x.widen).mono fun _ h ↦ Arr.widen_injective h

theorem near_n_cut (x : W.N.Cut) : ∀ᶠ F in W.near, F.n.cut x = x :=
  (W.near_c_cut x.widen).mono fun _ h ↦ Cut.widen_injective h

end

variable [Z.Core] [W.Core] [V.Core] [D.Core] [D.Dense] [D.Trimmed]

namespace Strong

theorem trim_surj_n (F : D.Strong V) [F.Trim] : Function.Surjective F.n.ob := by
  intro x
  obtain ⟨y,e⟩ := Trim.surj (F := F) x.widen
  exact ⟨y.narrow (F.neutral_of (e.symm ▸ x.widen_property)), Ob.widen_injective e⟩

instance trim_equiv_n (F : D.Strong V) [F.Trim] : F.n.IsEquiv := by
  have full : F.n.Full :=
    F.n.full_of_comp V.NIncl (by intros; wt) (by rw [F.NIncl_comp_n]; infer_instance)
  have surj : F.n.EssSurj := ⟨fun x ↦ by
    obtain ⟨y,rfl⟩ := F.trim_surj_n x
    exact ⟨_, F.n.tgt_link (by wt)⟩⟩
  exact {
    toReflects := inferInstance
    toEssSurj := surj
    toCutSurj := cutSurj_of_full_essSurj F.n }

def CompEq.monIso {G : W.Strong V} {F : Z.Strong W} {H : Z.Strong V}
    (e : G.CompEq F H) :
    (G.n.comp F.n).MonIso H.n :=
  .ofEqStrict (fun _ ↦ Ob.widen_injective (e.c_ob _))
    (fun _ ↦ Arr.widen_injective (e.c_arr _))

end Strong

namespace Return

variable {F : W.Strong V} (r : Return F D)

/-- On neutral categories, the return (not necessarily strict). -/
def n : V.N.Map W.N := r.back.n.comp r.via.n.quasi

instance : r.n.Total := by unfold n; infer_instance
@[no_expose] instance : r.n.PP := by unfold n; infer_instance
@[no_expose] instance : r.n.Sym := by unfold n; infer_instance

/-- Comparison over the intermediate system. -/
def nVia : (r.n.comp r.via.n).MonIso r.back.n := by
  let G := r.via.n
  let t : (G.quasi.comp G).MonIso D.N.idMap :=
    ⟨_, G.isIso_quasiSource, G.monoidal_quasiSource⟩
  exact (MonIso.assoc r.back.n G.quasi G).trans ((t.post r.back.n).trans
    (.ofEqStrict (fun _ ↦ rfl) (fun _ ↦ rfl)))

/-- Comparison over the initial system. -/
def nRoundtrip : (r.n.comp F.n).MonIso r.roundtrip.n :=
  (r.out.monIso.symm.post r.n).trans (((MonIso.assoc r.n r.via.n r.up.n).symm.trans
    (r.nVia.pre r.up.n)).trans r.roundtrip_eq.monIso)

instance : r.n.LengthPreserving := by
  apply LengthPreserving.of_rk
  rintro A _
  obtain ⟨B,rfl⟩ := r.via.trim_surj_n A
  have e := (r.nVia.isIso B (by wt)).rk_eq
  rwₒ [Trans.src_app, Trans.tgt_app, r.back.n.rk_ob] at e
  exact e.trans (r.via.n.rk_ob (by wt)).symm

instance {K : Type*} [Field K] [W.Linear K] [V.Linear K]
    [F.Linear K] [r.roundtrip.Linear K] : r.n.Linear K := by
  obtain ⟨_, _, _, _⟩ := r.exists_linear K
  unfold n
  infer_instance

end Return
end Coh
end OAI.NumberTheory.BSD.RADCOM
