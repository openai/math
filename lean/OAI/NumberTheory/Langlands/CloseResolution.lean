module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionPersistence
public import OAI.NumberTheory.Langlands.ResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SquareProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport

/-!
# Completion variant of resolution

Construct on the actual form completion of any uncompleted resolution,
so the action on generics can stay fixed. Obtain into the complete
ambient arithmetic via the lift theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
  (M : S.ArithModel) (Q : M.R.FormCompletion)

abbrev completeMap : BasedMap M.F (M.F.seq Q.incl.bundleT) :=
  Q.incl.based (.refl _)

/-- Completed model, same generics. -/
abbrev completeModel : S.ArithModel where
  R := Q.S
  F := M.F.seq Q.incl.bundleT
  emb := (M.completeMap Q).emb.comp M.emb

variable {M Q}

lemma completeMap_lifts :
    M.Lifts (M.completeModel Q) (.id _) (M.completeMap Q).toBasedTMap :=
  fun _ _ => rfl

lemma completeModel_cut {X} (p : S.pred X) : (M.completeModel Q).cut p = M.cut p := by
  let O : Q.S.B := Q.incl.bundle (M.bundle X)
  change (Q.S.gen.map (aid O)).push (Q.incl.g.sub (M.cut p)) = _
  rw [Q.incl_sub,AF.map_aid,Mor.aid_push]

lemma completeModel_d (v : Q.Valid) {X} (p : S.pred X) :
    (M.completeModel Q).d p = M.d p := by
  rw [d,completeModel_cut]
  exact v.d_bundle ..

lemma completeModel_full (h : M.Full) : (M.completeModel Q).Full := by
  intro X p
  obtain ⟨q,hq⟩ := @h X p
  exact ⟨q,(completeModel_cut q).trans hq⟩

lemma completeModel_generates (v : Q.Valid) (g : M.F.FormGenerates false) :
    (M.completeModel Q).F.FormGenerates true where
  generic := g.generic
  forms Y := by
    suffices Set.range (Q.form (X := Y)) ⊆ (M.completeModel Q).F.intervals Y from
      (v.dense Y).mono this
    rintro _ ⟨L,rfl⟩
    obtain ⟨X,h⟩ := g.interval L
    have t := Q.incl.interval h
    rw [Q.incl.form_bundle] at t
    exact ⟨X,t⟩

variable [BasedLiftAPI true] [BasedTestAPI]

/-- Given a resolution and a form completion of its arithmetic,
the completion is the underlying model of a resolution too,
provided the ambient is form-complete. -/
lemma Resolution.Valid.resolve_complete
    {H : M.Resolution} (h : H.Valid false) {P : H.R.FormCompletion} (v : P.Valid)
    (hc : M.R.FormComplete) :
    ∃ m, Resolution.Valid (M := M) ⟨H.completeModel P,m⟩ true := by
  let K := H.completeModel P
  have e {X} (p : S.pred X) : M.d p = K.d p :=
    ((completeModel_d v p).trans (h.d_eq p)).symm
  have f : K.Full := completeModel_full h.full
  have g := completeModel_generates v h.generates
  obtain ⟨m,hm⟩ := f.exists_lift_map g M (fun _ => hc) (.id _) (fun _ p _ => e p)
  refine ⟨m, f, g, fun _ => v.complete, (fun p => hm p), BasedTestAPI.cutExact m g ?_⟩
  intro X q
  obtain ⟨p,rfl⟩ := f q
  rw [hm]
  exact e p

end OAI.NumberTheory.Langlands.WireSys.ArithModel

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem resolutions_of_api [ResolutionAPI false] [BasedLiftAPI true]
    [BasedTestAPI] [HaveFormCompletion] : Resolutions := by
  constructor
  intro c
  cases c
  · exact inferInstance
  constructor
  intro _ _ _ M hc
  apply M.res_valid_of_exists
  have h : (M.res false).Valid false := ResolutionAPI.valid M (by simp)
  obtain ⟨_,hm⟩ := h.resolve_complete (HaveFormCompletion.valid _) (hc rfl)
  exact ⟨_,hm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
