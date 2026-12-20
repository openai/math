module

public import OAI.NumberTheory.BSD.C12.Test.API
public import OAI.NumberTheory.BSD.C06.Poly.LinkAPI
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.C06.Poly.Scaling
import OAI.NumberTheory.BSD.C06.XP.BoxOK
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.C06.XP.BinaryOps

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Probes.Rules

open ShaFiniteness Stage LexMod EP
open RankCircuits.EC (Geo)

variable {E : Geo} {C : Stage} [C.Tensor] {P : Probes E C} {k : C.KLin Kalg}
variable {s J : Scope} {t : Test}
variable {F : LexMod (widthChart E s) C} {R : LexMod (widthChart E J) C}

variable (hp : P.Rules k)
include hp

omit hp in
lemma testOK {v : Test} (d : Disjoint s v.scope) : OK Set.univ s {v} :=
  ok_singleton.mpr ⟨d, .univ _⟩

lemma sym_prod (hF : F.Regular k)
    (ht : OK Set.univ s {t}) {T} (hT : OK Set.univ (s ∪ t.scope) T) :
    sym s t (P.xp k F) T = P.xp k F (insert t T) := by
  obtain ⟨W,hW⟩ := hF.hasGood
  obtain ⟨g,d⟩ := ok_block_union.mp hT
  exact (hp.xp_ok hF).sym_eq ht hT
    (hW.valid.2.mono Finset.subset_union_left)
    (hp.xp_nonneg hF.linear hW (g.insert ht d))

variable [XPStageAPI]
variable {W : Width} {x : MarkRow}

section
variable [LexCogenAPI]

omit hp in
/-- Readout volume via any external product witness. -/
theorem read_isBox
    (e : IsBox₂ F (P.one t) R) (p : FParts₂ s t.scope J) :
    P.read F t = R.volEuler := by
  obtain rfl := p.union
  have h : CanBox₂ (s ∪ t.scope) F (P.one t) := ⟨_,⟨e⟩⟩
  exact (h.isBox.compare e (p.boxDense E)).volEuler_eq

lemma vol_sym (hF : F.Regular k)
    (e : IsBox₂ F (P.one t) R) (p : FParts₂ s t.scope J) :
    R.volEuler = sym s t (P.xp k F) ∅ := by
  rw [hp.sym_prod hF (testOK p.disj) .empty,
    show insert t ∅ = ({t} : Finset Test) by simp,
    hp.xp_singleton hF p.disj]
  exact (read_isBox e p).symm

public theorem volEuler_gear [LinkAPI] (hF : F.Regular k)
    (e : IsBox₂ (P.one t) F R) (p : FParts₂ t.scope s J)
    (hx : RealRowIn s t.a.color x) (hW : W.In s) (c r : ℝ) :
    R.volEuler (W + t.diag (-c) c + r • FMat.outer (x - t.a.row)) =
      r * F.volEuler W := by
  have ht := testOK p.swap.disj
  have ok := hp.xp_ok hF
  rw [hp.vol_sym hF e.swap p.swap, Poly.add_smul_outer _ (Test.real_link hx).1.sqRow,
    ok.sym_eval ht hW]
  have h := ok.link_eval ht hx hW (-c) c
  rw [link, Pi.smul_apply] at h
  rw [h, hp.xp_empty hF, neg_add_cancel, mul_zero, zero_mul, add_zero, zero_add]

end

variable [XPAPI] [C.TensorFlat] [TestAPI]

lemma H_sym (hF : F.Regular k) (lin : R.IsLinear k.toScalars)
    (e : IsBox₂ F (P.one t) R) (p : FParts₂ s t.scope J) :
    P.H R = EP.H (s ∪ t.scope) (sym s t (P.xp k F)) := by
  obtain rfl := p.union
  have ht := testOK p.disj
  funext V
  refine (((hp.xp_ok hF).sym_xp ht).readsOn V |>.congr ?_).readH_eq
  intro v dv
  rw [hp.sym_prod hF ht (testOK dv)]
  have q : FParts₂ _ _ _ := ⟨dv, rfl⟩
  have b := q.canBox k lin (hp.good.linear v) (fun _ => Obj.flat _) (fun _ => Obj.flat _)
  exact hp.xp_pair hF e b.isBox p q

public theorem H_gear [LinkAPI] (hF : F.Regular k) (lin : R.IsLinear k.toScalars)
    (e : IsBox₂ (P.one t) F R) (p : FParts₂ t.scope s J)
    (hx : RealRowIn s t.a.color x) (hW : W.In s) (c r : ℝ) :
    P.H R (W + t.diag (-c) c + r • FMat.outer (x - t.a.row)) =
      F.volEuler W • t.gram + r • (P.H F W).comp (t.linkMap x.toQ) := by
  have ht := testOK p.swap.disj
  have ok := hp.xp_ok hF
  have ha := Test.real_link hx
  have h := ok.H_link ht hx hW (-c) c
  unfold link at h
  rw [hp.H_sym hF lin e.swap p.swap,
    (ok.sym_xp ht).H_affine ha.1.sqRow ha.2,
    ok.H_sym ht hW, h, neg_add_cancel, zero_smul, zero_add, zero_smul, add_zero,
    hp.xp_empty hF, hp.H_eq hF]

end OAI.NumberTheory.BSD.Probes.Rules
