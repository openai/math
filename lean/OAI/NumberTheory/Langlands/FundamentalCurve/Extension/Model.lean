module

public import OAI.NumberTheory.Langlands.ResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.NeutralEmb
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.ActOver
public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UniqueContinuous
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts

/-!
# Horizontal models and maps along a compatible strong extension

To cover form completion even when the ambient category isn't form complete
we only require agreement with the ambient degrees on the horizontal wire system;
we do not insist on realization into the ambient category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension

open ArithmeticIntersections Arith WireSys

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor] {G : Type} [Group G]

abbrev Model (D : R.wires.SubRightAct (TimeGroup G)) := D.sub.sys.ArithModel

variable {D : R.wires.SubRightAct (TimeGroup G)} {E : S.wires.SubRightAct (TimeGroup G)}
  {M : Model D} {N : Model E} {c c' : Bool}

structure Valid (D : R.wires.SubRightAct (TimeGroup G)) (c : Bool) (M : Model D) : Prop where
  full : M.Full
  generates : M.F.FormGenerates c
  complete : c = true → M.R.FormComplete
  degree {X : R.N} (p : D.sub.sys.pred X) : M.d p = D.sub.arithModel.d p

lemma valid_horiz [ResolutionAPI c] (hc : c = true → R.FormComplete) :
    Valid D c (D.sub.horiz c).toArithModel :=
  let h := D.sub.horiz_valid _ hc
  ⟨h.full,h.generates,h.complete,h.d_eq⟩

abbrev translate (D : R.wires.SubRightAct (TimeGroup G)) (M : Model D) (z : TimeGroup G) :=
  M.liftEnd (D.action.act z)

namespace Valid

lemma translated [BasedLiftAPI c] (h : Valid D c M) (sd : D.ScalesDegree) (z : TimeGroup G) :
    M.ScaledLift M (D.action.act z) (translate D M z) := by
  apply M.liftEnd_spec_of_exists
  have hd {X : R.N} (p : D.sub.sys.pred X) :
      M.d (D.action.act z p) = (TimeGroup.scale z : EReal) * M.d p := by
    rw [h.degree, h.degree]
    change R.wireDeg (D.sub.incl _) = _
    rw [← D.eval_incl]
    exact sd z (D.sub.incl_mem p)
  obtain ⟨m,hl,ha⟩ := h.full.exists_lift h.generates M h.complete (D.action.act z)
    (fun _ p _ => hd p)
  exact ⟨m,hl,_,TimeGroup.scale_pos z,ha⟩

lemma rank [BasedLiftAPI c] [BasedTestAPI] (h : Valid D c M) (sd : D.ScalesDegree)
    (z : TimeGroup G) (X : M.R.G) :
    M.R.rank ((translate D M z).g X) = M.R.rank X := by
  have k := (h.translated sd z).1
  suffices hh : (translate D M z).ScalesRank 1 by rw [hh X, one_mul]
  apply BasedTestAPI.scales_rank (translate D M z).toBasedAddMap h.generates.generic
  intro X p
  obtain ⟨q,rfl⟩ := h.full p
  rw [one_mul,k]
  change rk (M.emb _) = rk (M.emb _)
  rw [M.emb.rk_app, M.emb.rk_app, Emb.rk_app]

end Valid

section

variable {f : Map R S} {hf : f.Strong} (car : hf.wireEmb.Carries D E)

/-- Based horizontal maps respecting the generic embedding. -/
def Lift (M : Model D) (N : Model E) (m : BasedMap M.F (hf.neutral.seq N.F)) : Prop :=
  ∀ ⦃X : R.N⦄ (p : D.sub.sys.pred X), m.cut (M.cut p) = N.cut (car.emb p)

@[instance_reducible]
def pullModel (N : Model E) : Model D where
  R := N.R
  F := hf.neutral.seq N.F
  emb := embOverToEmb (((N.emb.pull hf.neutral).comp car.emb.toEmb).asOver)

lemma pullModel_cut {X : R.N} (p : D.sub.sys.pred X) :
    (pullModel car N).cut p = N.cut (car.emb p) := rfl

variable [R.Coherent] [S.Coherent]

lemma degree {X : R.N} (p : D.sub.sys.pred X) :
    E.sub.arithModel.d (car.emb p) = D.sub.arithModel.d p :=
  hf.neutralBased.d_cut hf.d (D.sub.incl p)

lemma pullModel_d (h : Valid E c' N) {X : R.N} (p : D.sub.sys.pred X) :
    (pullModel car N).d p = D.sub.arithModel.d p :=
  (h.degree _).trans (degree car p)

lemma exists_lift [BasedLiftAPI c] (h : Valid D c M) (h' : Valid E c' N) (le : c ≤ c') :
    ∃ m, Lift car M N m := by
  have hc (e : c = true) : N.R.FormComplete := h'.complete (le_antisymm (by cases c' <;> decide) (e ▸ le))
  obtain ⟨m,hm⟩ := h.full.exists_lift_map h.generates (pullModel car N) hc (.id _)
    (fun _ p _ => (pullModel_d car h' p).trans (h.degree p).symm)
  exact ⟨m,hm⟩

include car in
lemma exists_valid [ResolutionAPI c] (h : Valid E c N) :
    ∃ M, Valid D c M := by
  have v := ResolutionAPI.valid (close := c) (pullModel car N) h.complete
  exact ⟨_,v.full,v.generates,v.complete,
    fun p => (v.d_eq p).trans (pullModel_d car h p)⟩

end

variable {f : Map R S} {hf : f.Strong} {car : hf.wireEmb.Carries D E}
    {m : BasedMap M.F (hf.neutral.seq N.F)}

lemma Lift.cutExact [R.Coherent] [S.Coherent] [BasedTestAPI]
    (hm : Lift car M N m) (h : Valid D c M) (h' : Valid E c' N) :
    m.CutExact := by
  apply BasedTestAPI.cutExact m h.generates
  intro X p
  obtain ⟨q,rfl⟩ := h.full p
  rw [hm]
  exact (pullModel_d car h' q).trans (h.degree q).symm

lemma Lift.square_iso [BasedLiftAPI c] [BasedLiftAPI c'] [BasedUniqueAPI]
    (hm : Lift car M N m) (h : Valid D c M) (h' : Valid E c' N)
    (sd : D.ScalesDegree) (se : E.ScalesDegree) (z : TimeGroup G) :
    Nonempty (((translate D M z).seq m.toBasedTMap).Iso
      (m.toBasedTMap.seq ((translate E N z).restrict hf.neutral))) := by
  obtain ⟨hd,a,_,ad⟩ := h.translated sd z
  obtain ⟨he,b,_,ae⟩ := h'.translated se z
  have ad' : ((translate D M z).seq m.toBasedTMap).Affine a 0 := fun X =>
    (m.deg_eq _).trans (ad X)
  have ae' : (m.toBasedTMap.seq ((translate E N z).restrict hf.neutral)).Affine b 0 := by
    intro X
    refine (ae (m.c X)).trans ?_
    rw [m.deg_eq]
    simp
  rw [BasedTMap.nonempty_iso_iff _ _ h.generates
    (fun _ => ad'.continuousForms) (fun _ => ae'.continuousForms)]
  intro X p
  obtain ⟨q,rfl⟩ := h.full p
  simp only [BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut,
    BasedTMap.restrict_toBasedAddMap, BasedAddMap.restrict_cut]
  rw [hd, hm, hm, he, car.act]

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension
