module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Single
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Correspondence.Travel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Direct global transfer; both routes to splitting

There are two routes to a global splitting, according to
whether the source provides recovery at one set of depths
or at perturbed depths:

* Transfer the colength of the global kernel join, at a
  price also providing local splitting (`Single`).
* Transfer selectors directly (here).

Either gives global splitting at an initial cost. It can
then be sharpened by local estimates for just the desired mask
(`shine`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Jets Filter

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {L : ProCompletion C} {R : Theatre L} {u : Factorial}

variable {I : Type} [Fintype I]

namespace Transfer
open Pole Table

variable (r : R.Trained u) (A : Program Unit)
variable {T : Table (A.P ()) (A.a ()) I}
include r

lemma selector (h : T.Valid) {S : Set I} {c : Pole} (hc : 0 ≤ c) (pin : c.IsPin)
    {F₀ E}
    (sel : ∀ t : ℚ, |t| < 1 → (T.perturb S t).Full ∧ (T.perturb S t).Rec F₀ E c) :
    (T.deck (A.s ())).Can R S c := by
  refine Deck.can_of_cover (detect r A h) hc (fun q => ?_)
  obtain ⟨F,⟨P,rfl⟩,hF,lev,hq⟩ := ((Plate.eventually_plate A () h).and
    ((eventually_ge_atTop F₀).and (c.eventually_atLevel.and q.eventually_atLevel))).exists
  have := Plate.arithmetic A ()
  have cv : c.Valid F := ⟨pin,lev⟩
  obtain ⟨p,hp,hw,-⟩ := Plate.pin_shadow hq c
  obtain ⟨_,h⟩ := h
  obtain ⟨i⟩ := h.nonempty
  let W := r.global A hp hw
  have flags j := W.jet () _ (P.good j)
  have top j : A.jet u F p () (P.pt j) 0 = ⊤ := Canvas.jetScore_zero hp (P.good j)
  unfold Deck.cut
  rw [← Deck.cut_eq, ← Deck.cut_eq]
  refine le_trans (W.perturb (s := 0) (fun x => LengthLattice.sup_iInf x)
    P.pos flags top (flags i) (W.pin_pair c cv hc) (by rw [top]; exact le_top) S ?_)
    (sup_le_sup le_rfl inf_le_left)
  intro t ht
  have full := Full.density (fun q hq => (sel q hq).1) ht
  have reco := Rec.density (fun q hq => (sel q hq).2) ht
  let Q : Plate A F () I := ⟨P.perturb S t,P.good,full.dep_pos⟩
  obtain ⟨g,hg⟩ := Gear.available (A := A) u (T := Q.toTable) full reco hc hF cv
  have go := g.op_cover full hp S
  rw [hg] at go
  rw [top, inf_top_eq]
  refine go.trans (sup_le_sup (le_iInf₂ fun j hj => ?_) (le_iInf₂ fun j hj => ?_))
  · rw [← perturb_on P.toTable hj]
    exact iInf_le _ (⟨j,hj⟩ : S)
  · rw [← perturb_off P.toTable hj]
    exact iInf_le _ (⟨j,hj⟩ : (Sᶜ : Set I))

/-- First pole obtained from the global recovery certificate. -/
lemma coarse (h : T.Valid) (S) :
    ∃ c, c.IsPin ∧ (T.deck (A.s ())).Can R S c := by
  obtain ⟨_,ad⟩ := h
  cases ad.certified with
  | single hc pin reco cheap =>
    exact ⟨_,pin,single r A ad.valid hc pin reco cheap⟩
  | @direct d F E c hd hc pin all =>
    obtain ⟨sets,sep,p⟩ := all
    have univ := (show (T.deck (A.s ())).Can R ∅ 0 from .empty).compl
    rw [Set.compl_empty] at univ
    refine ⟨d • c, by simpa [Nat.cast_smul_eq_nsmul] using pin.smul (d:ℝ), .of_singletons (by positivity) ?_ S⟩
    exact sep.close (Q := (T.deck (A.s ())).Can R) univ Shuttle.Can.inter
      (fun B hB => selector r A ad.valid hc pin (p B hB))

lemma fine {S c} (h : T.Pays S c) :
    (T.deck (A.s ())).Can R S c := by
  have reg : (T.deck (A.s ())).Regular R := fun _ => r.regular _ (A.fit ())
  obtain ⟨_,pin,can⟩ := coarse r A h.valid S
  refine reg.shine can pin h.nonneg ((eventually_geared A u h.valid).mono ?_)
  rintro F ⟨P,rfl,⟨g⟩⟩
  exact Plate.bright r g h

end Transfer

lemma transfer (r : R.Trained u) (s : PencilSlot) (hs : s.P.Fit)
    {T : Table s.P s.a I} {S c} (h : T.Pays S c) :
    R.Split ((T.deck s).job S) ((T.deck s).job Sᶜ) c := by
  exact Deck.split (Transfer.detect r (.single s hs) h.valid) (Transfer.fine r (.single s hs) h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
