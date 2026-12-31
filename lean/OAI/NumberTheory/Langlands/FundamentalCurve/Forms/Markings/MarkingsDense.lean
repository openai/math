module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Joint

/-! Transfer of approvals. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings

open Sites CategoryTheory Opposite

variable {k : Type} [Field k] [HaveComponent k] {C D : Display k}
  [IsSite C] [IsSite D] {M : Markings D} (F : DisplayMap C D) [IsDense F]

/-- Extend a root on the dense source. -/
lemma extend_root (s : Root (fun i => (M i).restrict F)) :
    ∃ r : Root M, ∀ X, r.val (F.obj X) = s.val X := by
  let x : (F.functor.op ⋙ Component.presheaf D).sections :=
    ⟨fun X => s.val X.unop, by
      intro X Y f
      change Component.map (baseMap (F.map f.unop)).unop (s.val X.unop) = _
      rw [F.base_map]
      exact s.natural f.unop⟩
  obtain ⟨y,ey⟩ := (F.sections_bijective _ (Component.isSheaf D)).surjective x
  let z (X : D.Test) : Component X.base.unop := y.1 (op X)
  have eq (X) : z (F.obj X) = s.val X := congrArg (fun a => a.1 (op X)) ey
  have nat {X Y : D.Test} (f : X ⟶ Y) :
      (z Y).map (baseMap f).unop = z X := y.2 f.op
  refine ⟨⟨z,nat,?_⟩,eq⟩
  intro Y n
  refine Locally.open_le ((F.hit Y).mono ?_)
  rintro W _ ⟨X,g,f,rfl⟩
  have t := Component.locus_map (baseMap f).unop (z Y) n
  rw [nat, eq] at t
  change (s.val X).locus n = preimage (baseMap f) ((z Y).locus n) at t
  rw [baseMap_comp, preimage_comp, preimage_comp, ← t, (M n).map]
  intro w hw
  exact s.compatible X n (show spaceMap (baseMap g) w ∈ (s.val X).locus n from hw)

variable {E : Display k} {M' : Markings E} (G : DisplayMap C E) (e : ℕ ↪ ℕ)

/-- Approve across a span with matching marks (compatibility suffices). -/
lemma transfer
    (m : ∀ i, (M' (e i)).restrict G ≤ (M i).restrict F)
    {X c} (hc : c ∈ M'.approvals.approved (G.obj X)) :
    c.select e ∈ M.approvals.approved (F.obj X) := by
  have h := select_mem (M := fun i => (M i).restrict F) G e m X hc
  obtain ⟨s,hs⟩ := h
  obtain ⟨r,eq⟩ := extend_root F s
  exact ⟨r,(eq X).trans hs⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings
