module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Dock

/-!
# Transport arbitrary desks (oscillator renamings) to dock form
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {p : ℕ} [Fact p.Prime] {N L : Type}

open Narrow

namespace Straight

variable {c : LocalScene p N} (d : Desk c L)

abbrev unname : Desk c L :=
  { d with
    e := .refl _
    H := d.H.rename d.e.symm
    T := d.T.rename d.e.symm }

lemma image (K : Kit c.s p N L) :
    (unname d).image K = (d.image K).rename d.e.symm := by
  simp only [Desk.image, Kit.pull_rename, Kit.rename_symm, unname, Kit.rename_refl]

lemma after (J : Kit c.s p N L) :
    (unname d).after J = unname (d.after J) := by
  unfold Desk.after
  rw [image]
  simp only [unname, Kit.rename_union]

variable {d} {P : Page c.s p N L} {S : Sale o c.s p N L}

lemma apart {K J : Kit c.s p N L} (h : d.Open K J) :
    (unname d).Open K J := by
  rw [Desk.Open, image, image]
  exact Kit.Apart.rename h _

lemma base [Process] [Helpers] (hg : d.H.Good) (hl : d.T.Legal d.H.osc) :
    (unname d).base.price = d.base.price :=
  congrArg Probe.price (total_rename hg hl d.e.symm)

/-- Transport tests to literal extensions of P (e.g. P extending S.page). -/
lemma dock (hp : P.Good)
    (hd : d.Tests (S.literal c) S.pins (P.kit c.frame)) :
    ∃ u : Dock c o P, unname d = u.desk S (.refl _) := by
  obtain ⟨Q, U, hq, _, hu, ⟨b, hb⟩, he, ht⟩ := hd.allows
  have gm : (unname d).H.Good := hd.good.rename _
  have hs : ((P.pull d.g).kit c.frame).Sub (unname d).H := by
    rw [Page.kit_pull]
    have := hd.sub.rename d.e.symm
    rw [← image, Desk.image] at this
    simpa only [unname, Kit.rename_refl] using this
  have pgn : Paginated c.frame (unname d).H.osc (unname d).H.stock := by
    dsimp only [unname]
    rw [he, ← Page.kit_rename]
    exact (hq.rename _).paginated _
  obtain ⟨H, hg, hs', he'⟩ := Page.extension (hp.pull _) hs gm pgn
  have ex : Extra o (H.kit c.frame).osc (U.rename d.e.symm) := by
    rw [he']
    dsimp only [unname]
    rw [he]
    exact hu.rename hq.valid.toValid _
  have hp' : S.pin.rename d.e.symm = S.pin :=
    S.extra.legal.rename_self _ S.good.valid.toValid fun v hv =>
      d.e.symm_apply_eq.mpr (hd.pins v hv).symm
  refine ⟨⟨_, _, b, H, hg, hs', _, ex⟩, ?_⟩
  dsimp only [Dock.desk, Dock.sleeve]
  rw [he', ← hb]
  dsimp only [unname]
  rw [ht, Stamp.rename_pair, Stamp.rename_pull, hp']

end Straight

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
