module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.RollTrail

/-! Loss trail for bounded brackets. -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {p : Nat.Primes} {g : Gap F} {x : F} {s r : ℝ}
  {Y : ℝ → F}

lemma Film.sandwich (f : Film g p x r) (hs : 0 < s) (moves : F.Rolls p s Y) {a b : ℝ}
    (hi : ∀ t, g (Y t) (F.triangle p s (t+a) x) = 0)
    (lo : ∀ t, g (F.triangle p s (t+b) x) (Y t) = 0) :
    ∃ e, Trail s (fun t => g x (Y t)) r e := by
  let Z t := x ⊓ Y (t-b)
  let H t := F.triangle p s t x
  have sub (t) : Z t ≤ x := inf_le_left
  have rolls : F.Rolls p s Z := (Fam.Rolls.const x).inf (moves.roll b)
  have k : Packs 0 (fun t => g (Z t) (H t)) :=
    ⟨fun h => by rw [show H _ = x from F.triangle_nonpos p s h x]; exact g.zero (sub _),
     fun u v => by simpa only [sub_zero] using f.gain_add hs rolls sub u v⟩
  have split t : g x (H t) = g x (Y (t-b)) + g (Z t) (H t) := by
    have lower : g (H t) (Z t) = 0 := g.inf_zero.mpr
      ⟨g.zero (F.triangle_le ..),by simpa [H] using lo (t-b)⟩
    rw [g.split' (sub t), g.congr_right
      (g.sup_zero.mpr ⟨g.zero le_rfl,lower⟩) (g.zero le_sup_left)]
    exact congrArg (· + _) (g.inf x _)
  have tr := f.intrinsic hs
  obtain ⟨_,_,u⟩ := Trail.packs_add hs k (tr.shift (a-b)) tr (Eventually.of_forall (fun t => by
    rw [add_comm,show t+(a-b) = (t-b)+a by ring]
    exact (add_le_add (g.anti_right_zero (hi _)) le_rfl).trans_eq (split t).symm))
  have v := (tr.drop u (Eventually.of_forall split)).shift b
  exact ⟨_, by simpa using v⟩
