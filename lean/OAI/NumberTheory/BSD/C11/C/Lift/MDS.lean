module

public import OAI.NumberTheory.BSD.C11.C.Gauge.Defs
public import OAI.NumberTheory.BSD.C11.C.Axis.Base
public import OAI.NumberTheory.BSD.C11.H.W.QNeutral
public import OAI.NumberTheory.BSD.Cat.Form.ChartOps
import OAI.NumberTheory.BSD.C09.Chart.PiSheet

/-!
# Integral interpolation from neutral codes

A path code of total degree zero in a neutral chart has integral
systematic coefficients: one reads their graphs by PP formulas.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

namespace Degree.Neutral

variable {L : Type*} [RankLat L] {D : Degree L} (h : D.Neutral)

lemma extd_top (h : D.Neutral) : D.extd ⊤ = 0 := by rw [D.extd_top,h.top]; rfl

lemma extd_zero_sup (h : D.Neutral) {x y : L} (hx : D.extd x = 0) (hy : D.extd y = 0) :
    D.extd (x ⊔ y) = 0 := by
  have hle := D.supermod_extd x y
  rw [hx,hy,zero_add] at hle
  exact le_antisymm (h.extd_nonpos _) (hle.trans (add_le_of_nonpos_left (h.extd_nonpos _)))

lemma extd_zero_iSup (h : D.Neutral) {ι : Type*} [Finite ι] {f : ι → L}
    (hf : ∀ i, D.extd (f i) = 0) : D.extd (⨆ i, f i) = 0 := by
  let := Fintype.ofFinite ι
  rw [show (⨆ i, f i) = Finset.univ.sup f by simp [Finset.sup_eq_iSup]]
  exact Finset.sup_induction (p := fun x => D.extd x = 0) D.extd_bot
    (fun _ ha _ hb => h.extd_zero_sup ha hb) (fun i _ => hf i)

end Degree.Neutral

variable {C : Stage} [C.Full]

namespace Chart.Integral

variable {P : Palette C} {D : Chart P} {x y : P.Expr} {f : P.obj x ⟶ₒ P.obj y}
    (hf : D.Integral x y f) (hx : (D.d x).Neutral) (hy : (D.d y).Neutral)
    {u} (hu : (D.d x).extd u = 0)
include hf hx hy hu

lemma extd_zero_map : (D.d y).extd (f.map u) = 0 :=
  le_antisymm (hy.extd_nonpos _) (hu.ge.trans ((hf.le_ker_add u).trans
    (add_le_of_nonpos_left (hx.extd_nonpos _))))

lemma extd_zero_inf_ker : (D.d x).extd (u ⊓ f.ker) = 0 :=
  le_antisymm (hx.extd_nonpos _) (hu.ge.trans ((hf.le_ker_add u).trans
    (add_le_of_nonpos_right (hy.extd_nonpos _))))

end Chart.Integral

variable {W : C.Obj}

namespace ColumnChart

variable {D : ColumnChart W}

def intRing (D : ColumnChart W) : Subring W.End where
  carrier := {e | D.Integral e}
  one_mem' := D.chart.integral_id (.one W)
  mul_mem' := Chart.Integral.comp
  zero_mem' := D.chart.integral_zero _ _
  add_mem' := Chart.Integral.add
  neg_mem' := Chart.Integral.neg

lemma Neutral.read {A : Type} [Finite A] (h : D.Neutral) (u : (C.copies A W).Cut)
    (hz : (D.copies A).extd u = 0)
    {B : Type} [Finite B] (p : B → A) (i j : A) (e : W.End)
    (he : ∀ x y : W, e x = y ↔ ∃ z ∈ u, (∀ k, z (p k) = 0) ∧ z i = x ∧ z j = y) :
    D.Integral e := by
  let c : C.copies A W ⟶ₒ C.copies B W := Hom.pi (fun k => eval _ (p k))
  have hc : D.chart.Integral (.copies W A) (.copies W B) c :=
    (D.integral_into ..).mpr fun k => D.integral_copies_eval (p k)
  let d : C.copies A W ⟶ₒ (W ×ₒ W) :=
    (Palette.sheets W).lift (.one W) (.one W) (eval _ i) (eval _ j)
  have hd : D.chart.Integral (.copies W A) (.pair (.one W) (.one W)) d :=
    (D.integral_copies_eval i).lift (D.integral_copies_eval j)
  have ed (z) : d z = (z i,z j) :=
    (Iso.refl (W ×ₒ W)).symm_apply_apply _
  have hg : e.graph = d.map (u ⊓ c.ker) := by
    ext ⟨x,y⟩
    rw [Hom.mem_graph, he, Hom.mem_map]
    constructor
    · rintro ⟨z,hz,he,rfl,rfl⟩
      exact ⟨z, ⟨hz, Hom.mem_ker.mpr (funext he)⟩, ed z⟩
    · rintro ⟨z,⟨hz,hk⟩,he⟩
      rw [ed] at he
      exact ⟨z,hz,congrFun (Hom.mem_ker.mp hk),congrArg Prod.fst he,congrArg Prod.snd he⟩
  rw [Integral, Chart.Integral, D.paired, hg]
  exact (hd.extd_zero_map (h.copies A) (h (.pair (.one W) (.one W)))
    (hc.extd_zero_inf_ker (h.copies A) (h.copies B) hz)).trans
    (h.base.extd_top).symm

end ColumnChart

namespace C11.Gauge.MDS

open AG AuxGeom Filter
open scoped AuxFast

variable {ι : Type} [Fintype ι] {G : Gauge W ι} {t : ι → Tors} {w : ι → ℤ}
  {H : Line M.sp} {n : ℕ} {D : ColumnChart W}

omit [C.Full] in
lemma axis_mds (h : G.MDS t w H n) : Axis.MDS (G.pool t w H) n := by
  intro I hI v
  have hb := h I (by exact_mod_cast hI)
  obtain ⟨z, hz⟩ := hb.surjective v
  refine ⟨fun r => G.read t w H r z, ⟨mem_pool.mpr ⟨z,fun _ => rfl⟩, congrFun hz⟩, ?_⟩
  rintro f ⟨hf,hv⟩
  obtain ⟨y,hy⟩ := mem_pool.mp hf
  obtain rfl : y = z := hb.injective
    (funext fun i => (hy _).trans ((hv i).trans (congrFun hz i).symm))
  exact (funext hy).symm

lemma coeffsIn (h : G.MDS t w H n) (hd : D.Neutral)
    (hz : ∀ᶠ A : Finset Tors in atTop, (D.copies A).extd (G.code t w H A) = 0) :
    Axis.CoeffsIn (G.pool t w H) n D.intRing := by
  classical
  intro I hI i r e he
  obtain ⟨A,hz,ha⟩ := (hz.and (eventually_ge_atTop (insert r I))).exists
  let p (j : I) : A := ⟨_, ha (Finset.mem_insert_of_mem j.property)⟩
  let a : A := ⟨r, ha (Finset.mem_insert_self ..)⟩
  change D.Integral e
  apply hd.read _ hz (fun j : {j : I // j ≠ i} => p j.val) (p i) a
  intro x y
  obtain ⟨f,hf,hx,hzero,hr⟩ := he x
  constructor
  · rintro rfl
    exact ⟨_, restrict_mem_code hf A, fun j => hzero j.val j.property,hx,hr⟩
  · rintro ⟨z,hz,hzero',hx',hr'⟩
    obtain ⟨g,hg,hgz⟩ := mem_code_pool.mp hz
    obtain rfl : f = g := by
      refine h.axis_mds.unique hI.ge hf hg fun j => ?_
      refine Eq.trans ?_ (hgz (p j)).symm
      by_cases hj : j = i
      · rw [hj,hx,hx']
      · exact (hzero j hj).trans (hzero' ⟨j,hj⟩).symm
    exact hr.symm.trans ((hgz a).trans hr')

end C11.Gauge.MDS
end OAI.NumberTheory.BSD
