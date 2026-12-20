module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Prep
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointOps
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.HereComp
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw

/-!
Normalize the vertical asset family; tensor with neutral pads. Preserve all pairs.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM

namespace Renew
open Sheet Coh Diag Filter Topology
universe u

section

variable {T : Tower} {D : Coh} [T.Laws] [D.Here] [D.Linear KB]
  [Pen.FamilyService] [Pen.Laws]
variable {x y : ℕ} {F G H I : Pen T D.C}

abbrev stepMix (x y : ℕ) := (QMat.unitRow x + QMat.unitRow y).sq

omit [Pen.FamilyService] [Pen.Laws] in
theorem stepMixWidth (col : color x = color y) :
    (stepMix x y).Width ({x} ∪ {y}) := by
  have xr : (QMat.unitRow x).Ray (color x) := QMat.Graded.unitRow x
  have yr : (QMat.unitRow y).Ray (color x) := by rw [col]; exact QMat.Graded.unitRow y
  exact (xr.add yr).width ((QMat.cols_unitRow (by simp)).add (QMat.cols_unitRow (by simp)))

theorem stepMixDegree (col : color x = color y)
    (hf : Unary x F) (hg : Unary x G) (hh : Unary y H)
    {a} (ha : F.Iso G a) (h : I.Family) (j : I.Joint F H) :
    D.d ((G.prod H).obj (stepMix x y)) = D.d (I.obj (stepMix x y)) := by
  have eq := hf.supp.trans hg.supp.symm
  have hd : Disjoint G.supp H.supp := eq ▸ j.disjoint
  have g := hg.family.prod hh.family hd
  have k := (hg.family.product hh.family hd).toJoint
  have i := (j.prodIso k h.lex g.lex
    (hf.family.fine.located hg.family.fine eq)
    (hh.family.fine.located hh.family.fine rfl)
    ha (Pen.Iso.refl H)).1
  have m : stepMix x y ∈ I.dom ∩ (G.prod H).dom :=
    ⟨h.mem (by rw [j.supp, hf.supp, hh.supp]; exact stepMixWidth col),
     g.mem (by rw [k.supp, hg.supp, hh.supp]; exact stepMixWidth col)⟩
  exact (D.d_iso (i.on m) (i.isIso m)).symm

omit [Pen.Laws] in
theorem Unary.tensor (hf : Unary x F) {X} (hx : D.Bundle X) : Unary x (F.tensR X) :=
  ⟨hf.family.tensR hx, hf.supp⟩

theorem stepMixTensor (ne : x ≠ y) (col : color x = color y)
    (hf : Unary x F) (hh : Unary y H) {X} (hx : D.Neutral X) (r : D.r X = 1) :
    D.d (((F.tensR X).prod H).obj (stepMix x y)) = D.d ((F.prod H).obj (stepMix x y)) := by
  have hd : Disjoint F.supp H.supp := by simp [hf.supp, hh.supp, ne]
  have l : Unary x (F.tensL X) := ⟨hf.family.tensL hx.bundle, hf.supp⟩
  have g := hf.family.prod hh.family hd
  have j := (hf.family.product hh.family hd).toJoint
  rw [stepMixDegree col l (hf.tensor hx.bundle) hh (F.tens_iso X)
      (g.tensL hx.bundle) (j.tensL X),
    Pen.tensL_obj, D.d_mul hx.bundle, hx.eq, r]
  ring

end

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [D.Linear KB]
    {G : QGroup} {T : Tower} [T.Laws]
    {L : Joint U W D} [Shifted L]
    {Φ : CoreAction W G} [Φ.Optimal]
    {x : ℕ} {K : ZSeq G ι → Pen T D.C}
    [BareTheory.{u}] [Pen.FamilyService] [Pen.Laws]

public theorem normalized (h : VerticalInput L Φ x K) :
    ∃ K' : ZSeq G ι → Pen T D.C, ∃ A : HMat ℕ → Part L, ∃ c : ι → ℝ,
      Anchor x K' A ∧
      (∀ {u : HMat ℕ}, u.Width {x} → Bare Φ c (A u) (fun z => (K' z).obj u)) ∧
      ∀ {y H g}, PairInput L x K y H g → PairInput L x K' y H g := by
  obtain ⟨M, bake⟩ := h.bake
  obtain ⟨c,b,hb⟩ := bake.lenses
  let a z u := ((b u).i z).inv
  let K' z := (K z).relabelTo (fun u => (b u).obj z) (a z)
  let A u := (b u).pack
  have iso (z) : (K z).IsoOn (K' z) (a z) (K z).dom := by
    apply Pen.isoOn_relabelTo
    · intro u hu
      have e := (hb.fits (u := u) (bake.dom z ▸ hu)).on z
      unfold a
      wt
    · exact fun _ hu => ((hb.fits (bake.dom z ▸ hu)).iso z).inv
  have unary (z) : Unary x (K' z) := by
    have old := h.unary z
    exact ⟨⟨(iso z).symm.ex_congr old.family.ex rfl rfl,
      (iso z).symm.linear old.family.linear le_rfl,
      fun _ hu => (old.bun hu).of_iso ((iso z).on hu) ((iso z).isIso hu),
      old.family.dom⟩, old.supp⟩
  have vert : Vertical x K' := by
    refine ⟨unary, ?_, ?_⟩
    · rw [← h.rank]
      have m := (h.unary 1).family.zero_mem
      exact (D.r_iso ((iso 1).on m) ((iso 1).isIso m)).symm
    · intro u hu
      have m := (h.unary 1).mem hu
      exact (h.semi hu).of_iso ((iso 1).on m) ((iso 1).isIso m)
  have bare {u : HMat ℕ} (hu : u.Width {x}) :
      Bare Φ c (A u) (fun z => (K' z).obj u) :=
    Rig.Ready.bare (M := M) (hb.fits ((h.unary 1).mem hu)).valid
  have linked {u v : HMat ℕ} (hu : u.Width {x}) (hv : v.Width {x}) {s}
      (hs : s ∈ T.H (v-u)) :
      ∃ g, (A u).Graph (A v) g ∧ ∀ z, D.η.arr ((K' z).map u v s) = g := by
    have mu := (h.unary 1).mem hu
    obtain ⟨g,gg,e⟩ := (hb.witness mu ((h.unary 1).mem hv) hs).seen
    refine ⟨g, gg, fun z => ?_⟩
    unfold K'
    rw [Pen.relabelTo_map (X := fun i => (b i).obj z) (K z) ((iso z).on ((h.unary z).mem hu)).tgt
      ((iso z).on ((h.unary z).mem hv)).tgt,
      show (a z u).inv = _ from ((hb.fits mu).iso z).inv_inv]
    exact e z
  refine ⟨K', A, c, ⟨vert, fun hu => (bare hu).toPlaced, ?_, ?_, ?_⟩, bare, ?_⟩
  · intro u v hu hv s hs z
    obtain ⟨_,_,e⟩ := linked hu hv hs
    exact (e z).trans (e 1).symm
  · intro u v hu hv s hs
    obtain ⟨_,gg,e⟩ := linked hu hv hs
    rwa [e]
  · intro z
    rw [(bare HMat.Width.zero).d z, (vert.semi HMat.Width.zero).eq, HMat.diagonal_zero,
      zero_mul, mul_zero]
  · intro y H g p
    refine { p with mixed := fun z => ?_ }
    have f := h.unary z
    have hd : Disjoint (K z).supp H.supp := by simp [f.supp, p.unary.supp, p.ne]
    exact (stepMixDegree p.color f (unary z) p.unary
      ((iso z).mono Set.inter_subset_left)
      (f.family.prod p.unary.family hd)
      (f.family.product p.unary.family hd).toJoint).trans (p.mixed z)

omit [Shifted L] in
public theorem Anchor.pad {A : HMat ℕ → Part L} (h : Anchor x K A)
    {Q : Part L} {B : ZSeq G ι → D.C.Ob} (b : Placed Q B)
    (n : ∀ z, D.Neutral (B z)) (r : D.r Q.tgt = 1) :
    Anchor x (fun z => (K z).tensR (B z)) (fun u => A u * Q) ∧
    ∀ {y H g}, PairInput L x K y H g →
      PairInput L x (fun z => (K z).tensR (B z)) y H g := by
  have rk (z) : D.r (B z) = 1 := by rw [← r]; exact congrArg Ob.rk (b.eta z)
  refine ⟨⟨⟨fun z => (h.unary z).tensor (b.bundle z), ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [(h.unary 1).family.rk_tensR (b.bundle 1), rk, mul_one, h.rank]
  · intro u hu
    simpa only [Pen.tensR_obj, add_zero] using (h.semi hu).mul (n 1).semi
  · intro u hu
    have p := h.placed hu
    exact ⟨p.nl.mul b.nl, fun z => (p.bundle z).mul (b.bundle z), fun z => by
      rw [Pen.tensR_obj, D.η.ob_mulT, p.eta, b.eta, Pack.base_mul]⟩
  · intro u v hu hv s hs z
    simp only [Pen.tensR_map, D.η.arr_mulT, D.η.arr_idT, b.eta]
    rw [h.consistent hu hv hs z]
  · intro u v hu hv s hs
    rw [Pen.tensR_map, D.η.arr_mulT, D.η.arr_idT, b.eta]
    exact (h.graph hu hv hs).mul (.id Q)
  · intro z
    rw [Pen.tensR_obj, D.d_mul ((h.unary z).bundle HMat.Width.zero), h.d_zero, (n z).eq]
    ring
  · intro y H g p
    exact { p with mixed := fun z =>
      (stepMixTensor p.ne p.color (h.unary z) p.unary (n z) (rk z)).trans (p.mixed z) }

end Renew

end OAI.NumberTheory.BSD.RADCOM
