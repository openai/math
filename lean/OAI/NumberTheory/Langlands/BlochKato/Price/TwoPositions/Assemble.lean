module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Realizer
public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems
public import OAI.NumberTheory.Langlands.BlochKato.Price.PhaseAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.BridgeUse
import OAI.NumberTheory.Langlands.BlochKato.Price.Post

/-! # Classification and common extensions -/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions

open scoped Ac

public theorem classify [VenueRealizer] : Classification := by
  intro k I _ _ _ i j ne w hw p
  constructor
  · rintro ⟨R, e, rfl⟩
    obtain ⟨D, d, pay, g, _⟩ := bridge ne R hw e
    exact ⟨D, d, pay, g.symm⟩
  · rintro ⟨C, r, pay, rfl⟩
    exact VenueRealizer.to_room r ne hw pay

section
variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {i j : I} {w : ℝ} {C D : Venue (o k)} {r : Rank C} {d : Rank D}
  {R : Room k ({i, j} : Set I)}

lemma cut_le [VenueRealizer] (H : ThermalRoom d i j w)
    (F : TFun C D) (l : VLinear F) (h : r.Keeps d F) (hw : 0 < w) :
    r.profile i j w ≤ H.R.profile.cut {i, j} :=
  (VenueRealizer.occurs (H.m.before F) (l.seq H.linear) r hw
    (fun _ _ f => by rw [PairMap.val_before, H.price, h])).2

/-- PairMap after attaching into the gluing room. -/
lemma attach (H : ThermalRoom r i j w) (e : H.R.Embeds R) :
    ∃ (B : TFun C.ac.op (R.toPre.venue (input i j)))
      (A : TFun C (R.toPre.venue (output i j)))
      (m : PairMap R.toPre (input i j) (output i j) B A),
    m.Priced r w ∧ VLinear (C := C.op) B ∧ A.Faithful := by
  obtain ⟨g, h⟩ := e
  refine ⟨_, _, H.m.after g.toHom,
    ⟨H.linear.seq (g.linear_carry _), fun _ _ f => (g.preserves _).trans (H.price f)⟩,
    H.linearB.seq (g.linear_carry _), ?_⟩
  intro X Y x y eq
  exact H.equiv.faithful (stamp_inj (h.site _ (congrArg stamp eq)))

end

public theorem extensions [VenueRealizer] [PhaseAPI] (rl : Realization) :
    CommonExtensions := by
  classical
  intro k I _ _ i j ne w hw L _ C r pay
  constructor
  · rintro ⟨D, d, pay', ext⟩
    obtain ⟨H⟩ := (rl ne hw d pay').2.1
    have patch : Active {i, j} {i, j} := ⟨⟨i, by simp⟩, by simp⟩
    obtain ⟨p, phase, le⟩ := HomeAPI.home H.R patch
    rw [Finset.coe_insert, Finset.coe_singleton] at phase le
    refine ⟨p, phase, ?_⟩
    intro l
    obtain ⟨F, f, h⟩ := ext l
    exact (cut_le H F f h hw).trans le

  · intro p phase le
    let H (l : L) := (rl ne hw (r l) (pay l)).2.1.some
    have n : ({i, j} : Set I).Nonempty := ⟨i, by simp⟩
    obtain ⟨R, prof, emb⟩ := PhaseAPI.simultaneous ((PhaseAPI.phase_iff n).mp phase)
      (fun l => (H l).R) (fun _ => n) (fun _ => Set.Subset.rfl) (fun l => by
        rw [(H l).profile]
        exact le l)
    have e : R.width {i, j} = w := by
      obtain ⟨l⟩ := ‹Nonempty L›
      obtain ⟨_, _, _, m, _⟩ := attach (H l) (emb l)
      exact m.width
    obtain ⟨D, d, pay', pd, lift⟩ := bridge ne R hw e
    refine ⟨D, d, pay', pd.symm.trans prof, ?_⟩
    intro l
    obtain ⟨_, _, m, hp, f, fa⟩ := attach (H l) (emb l)
    exact lift m hp f fa

end OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions
