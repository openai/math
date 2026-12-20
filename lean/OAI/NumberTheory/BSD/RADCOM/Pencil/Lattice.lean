module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BundleDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic

/-!
# Recovering pencil module structures from generic data

* Reflecting the action laws.
* Exactness criterion: generic exactness + epi row + degree identity.
* Neutral case.
* `form`: lift generic module on prescribed bundles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

namespace Coh

/-- Exactness by degree, assuming epi. -/
theorem shortExact_of_degree (W : Coh) {A B C : W.C.Ob} {f g : W.C.Arr}
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ C) (ha : W.Bundle A) (hc : W.Bundle C)
    (h : ShortExact (W.η.arr f) (W.η.arr g)) (d : W.d B = W.d A + W.d C)
    (e : g.Epi) : ShortExact f g := by
  have mono := ha.mono hf.src h.mono
  have m := hf.tgt.trans hg.src.symm
  have eta : W.η.cut f.im = W.η.cut g.ker := by rw [W.η.cut_imT, W.η.cut_kerT, h.eq]
  refine ⟨⟨m, W.eq_of_charge_le ?_ g.ker_le_full eta ?_⟩, mono, e⟩
  · apply hc.le_ker hg.tgt
    · rw [← m]; exact f.im_le_full
    · rw [eta, W.η.cut_kerT]
  · rw [W.d_im hf.src mono]
    linarith only [d, W.d_epi_eq hg e]

theorem Neutral.epi_of_eta {W : Coh} {A B : W.C.Ob} {f : W.C.Arr}
    (a : W.Neutral A) (b : W.Neutral B) (hf : f :ₒ A ⟶ B)
    (h : (W.η.arr f).Epi) : f.Epi := by
  unfold Arr.Epi at *
  rw [hf.tgt]
  apply (a.saturated_im b hf).eq_of_eta (W.saturated_full B)
  rw [W.η.cut_imT, h, W.η.tgt_arr, hf.tgt, W.η.cut_fullT]

end Coh

namespace Pen

variable {W : Coh} {T : Tower} {F : Pen T W.C}

theorem Bun.act (b : F.Bun) (h : F.gen.Act) : F.Act where
  toWidths := h.toWidths
  map_one hu := by
    apply (b hu).ext (F.map_on ..) ⟨rfl,rfl⟩
    rw [W.η.arr_idT]
    exact h.map_one hu
  map_add hu hv hs ht := by
    apply (b hv).ext (F.map_on ..) (by constructor <;> simp)
    rw [W.η.arr_addT ((F.map_on ..).par (F.map_on ..))]
    exact h.map_add hu hv hs ht
  map_comp hu hv hw hs ht := by
    apply (b hw).ext ((F.map_on ..).comp (F.map_on ..)) (F.map_on ..)
    rw [W.η.arr_compT (by simp)]
    exact h.map_comp hu hv hw hs ht

theorem Bun.linear [W.C.Linear KB] [W.G.Linear KB] [W.η.Linear KB]
    (b : F.Bun) (h : F.gen.Linear) : F.Linear where
  map_sca hu a := by
    apply (b hu).ext (F.map_on ..) (by constructor <;> simp)
    rw [Map.Linear.sca _ (W.η.dom_all _) a]
    exact h.map_sca hu a

theorem Bun.exAt (b : F.Bun) {u d s t} (hu : u ∈ F.dom) (hw : u+d+d ∈ F.dom)
    (h : F.gen.ExAt u d s t)
    (deg : W.d (F.obj (u+d)) + W.d (F.obj (u+d)) =
      W.d (F.obj u) + W.d (F.obj (u+d+d)))
    (epi : (F.row u d s t).Epi) : F.ExAt u d s t := by
  exact W.shortExact_of_degree (F.col_on ..) (F.row_on ..) (b hu) (b hw)
    ((push_exAt_iff W.η (W.η.dom_all _) (W.η.dom_all _) (W.η.dom_all _)).mp h)
    (by rw [W.d_plus, deg]) epi

theorem neutral_ex (b : F.All W.Neutral) (h : F.gen.Ex) : F.Ex := by
  have bun : F.Bun := fun _ hu => (b hu).bundle
  refine ex_iff.mpr ⟨h.toDomain, bun.act h.toAct, ?_⟩
  intro u d s t hu hd step hp
  have hv := h.toDomain.add_step hu hd step
  have hw := h.toDomain.add_step hv hd step
  have gen := h.exAt hu hd step hp
  apply bun.exAt hu hw gen
  · rw [(b hu).eq, (b hv).eq, (b hw).eq]
  · exact ((b hv).plus (b hv)).epi_of_eta (b hw) (F.row_on ..)
      ((push_row_epi_iff W.η (W.η.dom_all _) (W.η.dom_all _)).mp gen.epi)

variable (G : Pen T W.G) (X : HMat ℕ → W.C.Ob)

structure Realizes : Prop where
  bundle {u} : u ∈ G.dom → W.Bundle (X u)
  obj {u} : u ∈ G.dom → W.η.ob (X u) = G.obj u
  integral {u v s} : u ∈ G.dom → v ∈ G.dom → s ∈ T.H (v-u) →
    W.Integral (X u) (X v) (G.map u v s)

def form : Pen T W.C where
  supp := G.supp
  dom := G.dom
  obj := X
  map u v s := W.lift (X u) (X v) (G.map u v s)
  map_on _ _ _ := by apply W.lift_on

@[simp] theorem form_supp : (G.form X).supp = G.supp := rfl

@[simp] theorem form_dom : (G.form X).dom = G.dom := rfl

@[simp] theorem form_obj : (G.form X).obj = X := rfl

theorem form_map (u v s) :
    (G.form X).map u v s = W.lift (X u) (X v) (G.map u v s) := rfl

namespace Realizes
variable {G X} (r : G.Realizes X)
include r

theorem bun : (G.form X).Bun := fun _ => r.bundle

theorem map {u v s} (hu : u ∈ G.dom) (hv : v ∈ G.dom) (hs : s ∈ T.H (v-u)) :
    W.η.arr ((G.form X).map u v s) = G.map u v s :=
  (r.integral hu hv hs).eta_lift

theorem eqOn : (G.form X).gen.EqOn G G.dom :=
  ⟨fun hu => r.obj hu, fun hu hv hs => r.map hu hv hs⟩

theorem linear [T.BasicLaws] [W.C.Linear KB] [W.G.Linear KB] [W.η.Linear KB]
    (h : G.Linear) : (G.form X).Linear :=
  r.bun.linear (r.eqOn.linear h le_rfl)

theorem act [T.BasicLaws] (h : G.Act) : (G.form X).Act :=
  r.bun.act (r.eqOn.act_congr h rfl rfl)

theorem ex_gen [T.BasicLaws] (h : G.Ex) : (G.form X).gen.Ex :=
  r.eqOn.ex_congr h rfl rfl

end Realizes
end Pen
end OAI.NumberTheory.BSD.RADCOM
