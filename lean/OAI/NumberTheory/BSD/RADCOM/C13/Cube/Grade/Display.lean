module
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Box
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI

/-!
# Displaying the quotient by a cut as an exact pencil

Here for bundle pencils. The display is by a pointwise epic pencil
homomorphism whose kernel over the generic fibre is the given cut.
We will use the product of a display with an identity, with all
pencils being families.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {W : Coh} {F G H Q R : Pen T W.C}
    {X X' : HMat ℕ → W.G.Cut}

structure Display (F : Pen T W.C) (X : HMat ℕ → W.G.Cut) (Q : Pen T W.C) : Prop where
  supp : F.supp = Q.supp
  dom : F.dom = Q.dom
  arrow : ∃ a, F.HomOn Q a F.dom ∧
    ∀ ⦃u⦄, u ∈ F.dom → (a u).Epi ∧ (W.η.arr (a u)).ker = X u

namespace Display

variable (d : F.Display X Q)
include d

theorem reg (hf : F.Bun) : F.RegCut X := by
  obtain ⟨a,ha,he⟩ := d.arrow
  intro u hu
  rw [← (he hu).2]
  exact (hf hu).reg_ker (ha.src hu)

theorem iso {g} (hg : Q.IsoOn R g Q.dom) (hs : Q.supp = R.supp) (hd : Q.dom = R.dom) :
    F.Display X R := by
  obtain ⟨a,ha,he⟩ := d.arrow
  rw [← d.dom] at hg
  refine ⟨d.supp.trans hs, d.dom.trans hd, _, hg.toHomOn.comp ha, ?_⟩
  intro u hu
  have mid := (ha.tgt hu).trans (hg.src hu).symm
  refine ⟨(hg.isIso hu).epi.comp (he hu).1 mid, ?_⟩
  rw [W.η.arr_compT mid, (W.η.iso_arrT (hg.isIso hu)).mono.ker_comp _,
    (he hu).2]
  rw [W.η.tgt_arr, W.η.src_arr, mid]

theorem rank {u} (hu : u ∈ F.dom) :
    OAI.NumberTheory.HeckeWeil.AR.len (X u) = W.r (F.obj u) - W.r (Q.obj u) := by
  obtain ⟨a,ha,he⟩ := d.arrow
  have h := (W.η.arr (a u)).len_add_ker
  rw [← Arr.len_im, (W.η.epi_arrT (he hu).1).im, (he hu).2,
    W.η.src_arr, W.η.tgt_arr, ha.src hu, ha.tgt hu, add_comm] at h
  exact eq_sub_of_add_eq h

theorem degree (hq : Q.Bun) {u} (hu : u ∈ F.dom) :
    W.deg (F.obj u) (X u) = W.d (F.obj u) - W.d (Q.obj u) := by
  obtain ⟨a,ha,he⟩ := d.arrow
  rw [← (he hu).2, Coh.deg, (hq (d.dom.subset hu)).sat_ker (ha.on hu),
    W.d_epi_eq (ha.on hu) (he hu).1, add_sub_cancel_left]

end Display

variable [W.Linear KB] [T.Laws] [W.Strict] [W.Metric] [FamilyService]

lemma Family.product_of_joint
    (hh : H.Family) (hf : F.Family) (hg : G.Family) (j : H.Joint F G) :
    H.Product F G := by
  refine ⟨j, ?_⟩
  rw [hh.dom, j.supp]
  exact ((hf.prod hg j.disjoint).dom).symm


lemma Display.product [Laws]
    (d : F.Display X Q)
    (hf : F.Family) (hq : Q.Family) (hg : G.Family)
    (hh : H.Family) (hr : R.Family)
    (j : H.Joint F G) (k : R.Joint Q G)
    (flat : H.gen.FlatCut X')
    (split : ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom → X' (u+v) = X u * G.gen.full v) :
    H.Display X' R := by
  have supp : H.supp = R.supp := by rw [j.supp, k.supp, d.supp]
  have dom : H.dom = R.dom := by rw [hh.dom, hr.dom, supp]
  obtain ⟨a,ha,hea⟩ := d.arrow
  let b := H.jointMap R F G Q G a G.id
  have h := j.prodHom k hh.act hr.lex
    (hf.fine.located hq.fine d.supp) (hg.fine.located hg.fine rfl)
    (ha.mono Set.inter_subset_left) (Hom.refl G)
  have hb : H.HomOn R b H.dom := h.1.mono (Set.subset_inter .rfl dom.subset)
  have hb' : H.HomOn R b R.dom := dom ▸ hb
  have split' {u v} (hu : u ∈ F.dom) (hv : v ∈ G.dom) :
      b (u+v) = a u * (G.obj v).id := h.2 ⟨hu,d.dom.subset hu⟩ ⟨hv,hv⟩
  refine ⟨supp,dom,b,hb,fun {w} hw => ⟨?_,?_⟩⟩
  · refine (hr.product_of_joint hq hg k).epi_of_split hq.domain hg.domain hr.ex hb'
      ?_ w (dom.subset hw)
    intro u v hu hv
    rw [← d.dom] at hu
    rw [split' hu hv]
    exact (hea hu).1.mul_id _
  · refine ((hh.product_of_joint hf hg j).pushT W.η).cut_eq_of_split'
      hf.domain hg.domain (hb.pushT W.η).stable_ker flat ?_ hw
    intro u v hu hv
    rw [split' hu hv, W.η.arr_mulT, W.η.arr_idT, split hu hv, ← (hea hu).2]
    exact (W.η.epi_arrT (hea hu).1).ker_mul_id _

end OAI.NumberTheory.BSD.RADCOM.Pen
