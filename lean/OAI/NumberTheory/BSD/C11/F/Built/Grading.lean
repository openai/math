module

public import OAI.NumberTheory.BSD.C11.F.Built.Basic
public import OAI.NumberTheory.BSD.C09.Chart.Pull
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Degree

/-! Grading from indicated cell profiles. -/

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

variable {ι β L : Type*} [RankLat L] {D : ι → Degree L}
  {bs : List β} {w : β → Profile ι}

lemma Profile.Sits.iso [Nonempty ι] {w : Profile ι} {a b : L} [Fact (a ≤ b)]
    (h : w.Sits D a b) (ha : ∀ i, (D i).reg a) (hb : ∀ i, (D i).reg b) :
    ∃ e : ShaFiniteness.RIso w.L (Set.Icc a b), ∀ i,
      w.d i = ((D i).interval (ha i) (hb i)).pullIso e.toOrderIso := by
  obtain ⟨f, rfl, rfl, hf⟩ := h
  have h0 := hf (Classical.arbitrary ι)
  let p : w.L ↪o Set.Icc (f ⊥) (f ⊤) := OrderEmbedding.ofMapLEIff
    (fun x => ⟨f x, h0.le_iff.mpr bot_le, h0.le_iff.mpr le_top⟩) (fun _ _ => h0.le_iff)
  let e : w.L ≃o Set.Icc (f ⊥) (f ⊤) := OrderIso.ofSurjective p fun y => by
    obtain ⟨x, hx⟩ := h0.convex y.prop.1 y.prop.2
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨⟨e, fun x => ?_⟩, fun i => ?_⟩
  · change len (f x) - len (f ⊥) = len x
    rw [h0.rank x, add_sub_cancel_left]
  · refine Degree.ext _ _ (fun x => (hf i).reg.symm) ?_
    intro x hx
    rw [d_pullIso]
    refine Eq.trans ?_ (d_interval _ ?_).symm
    · change (w.d i).d x = (D i).d (f x) - _
      rw [(hf i).d hx, add_sub_cancel_left]
    · exact (hf i).reg.mpr hx


private lemma gradeAux {a c : L} (h : BuiltBetween D a c (bs.map w)) :
    ∃ lo hi : Fin bs.length → L,
      (∀ j, a ≤ lo j) ∧ (∀ j, lo j ≤ hi j) ∧ (∀ j k, j < k → hi j ≤ lo k) ∧
      (∀ f : L → ℝ, ∑ j, (f (hi j) - f (lo j)) = f c - f a) ∧
      ∀ j, (∀ i, (D i).reg (lo j) ∧ (D i).reg (hi j)) ∧
        (w (bs.get j)).Sits D (lo j) (hi j) := by
  induction bs generalizing a with
  | nil =>
    cases h
    refine ⟨Fin.elim0, Fin.elim0, ?_⟩
    simp
  | cons y bs ih =>
    cases h with
    | @cons _ b _ _ _ ha hab h t =>
      obtain ⟨lo, hi, ha', hab', ord, tele, s⟩ := ih t
      refine ⟨Fin.cons a lo, Fin.cons b hi, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        cases j using Fin.cases
        · exact le_rfl
        · exact hab.trans (ha' _)
      · intro j
        cases j using Fin.cases
        · exact hab
        · exact hab' _
      · intro j k
        cases k using Fin.cases
        · simp
        cases j using Fin.cases
        · exact fun _ => ha' _
        · exact fun lt => ord _ _ (Fin.succ_lt_succ_iff.mp lt)
      · intro f
        refine (Fin.sum_univ_succ (n := bs.length) _).trans ?_
        simp [tele]
      · intro j
        cases j using Fin.cases
        · exact ⟨fun i => ⟨ha i, t.reg i⟩, h⟩
        · exact s _

/-- Extract an actual grading of the asserted profiles.

If the profiles are computed from a list of tags, recover a tagging
of the grading with any sum matching its value over the list. -/
theorem BuiltFrom.grading [Nonempty ι] (h : BuiltFrom D (bs.map w)) :
    ∃ g : Grading L, ∃ hg : ∀ i, (D i).GradingRegular g,
      ∃ t : g.I → β,
        (∀ j, t j ∈ bs) ∧
        (∀ j, ∃ e : ShaFiniteness.RIso (w (t j)).L (g.Cell j), ∀ i,
          (w (t j)).d i = ((D i).cell (hg i) j).pullIso e.toOrderIso) ∧
        ∀ f : β → ℝ, ∑ j, f (t j) = (bs.map f).sum := by
  obtain ⟨lo, hi, _, hab, ord, tele, s⟩ := gradeAux h.between
  refine ⟨⟨_, lo, hi, hab, fun {i j} => ord i j, tele⟩,
    fun i j => (s j).1 i, bs.get, bs.get_mem, ?_, ?_⟩
  · intro j
    have : Fact (lo j ≤ hi j) := ⟨hab j⟩
    exact (s j).2.iso (fun i => ((s j).1 i).1) (fun i => ((s j).1 i).2)
  · intro f
    conv_rhs => rw [← List.ofFn_get bs, List.map_ofFn, List.sum_ofFn]
    rfl

end OAI.NumberTheory.BSD.Degree
