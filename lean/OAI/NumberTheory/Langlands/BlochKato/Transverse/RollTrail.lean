module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Film.Triangle
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Trail

/-!
# Rolling trails

Against a rolling output containing intrinsic triangles, gain
packs. A trail lower bound with correct rank forces trail existence.
The lower bound can be a formal difference, avoiding cancellations.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {p : Nat.Primes} {s r : ℝ}
variable {x k : F} {g : Gap F}

namespace Film

lemma intrinsic (f : Film g p x r) (hs : 0 < s) :
    Trail s (fun t => g x (F.triangle p s t x)) r 0 :=
  (Trail.area hs f.nonneg).transfer
    ((eventually_ge_atTop 0).mono fun _ => f.triangle hs)

lemma rolls (f : Film g p x r) (hs : 0 < s) {Y}
    (h : F.Rolls p s Y)
    (big : ∀ t, F.triangle p s t x ≤ Y t)
    {lo hi q d e} (a : Trail s lo (r+q) d) (b : Trail s hi q e)
    (le : ∀ᶠ t in atTop, lo t ≤ g x (Y t) + hi t) :
    ∃ u, 0 ≤ u ∧ u ≤ e-d ∧ Trail s (fun t => g x (Y t)) r (-u) := by
  let gain t := g (x ⊓ Y t) (F.triangle p s t x)
  have eq t : g x (F.triangle p s t x) = g x (Y t) + gain t :=
    g.split _ (big t)
  have k : Packs 0 gain := {
    vanish := fun ht => g.zero (inf_le_left.trans_eq (F.triangle_nonpos p s ht x).symm)
    add := fun ha hb => by
      rw [sub_zero]
      exact f.gain_add hs ((Fam.Rolls.const x).inf h) (fun _ => inf_le_left) ha hb }
  have intrinsic := f.intrinsic hs
  obtain ⟨u,hu,trail⟩ := Trail.packs_add hs k a ((intrinsic.add b).cast rfl (zero_add _))
    (le.mono fun _ ht => (add_le_add le_rfl ht).trans_eq (by rw [eq, add_left_comm, add_assoc]))
  exact ⟨u, trail.nonneg hs, hu, (intrinsic.drop trail (Eventually.of_forall eq)).cast
    (sub_zero _) (zero_sub _)⟩

variable {A : ℝ → F}

lemma rail (f : Film g p F.free.val 1) (hs : 0 < s) (a) :
    Trail s (fun t => g F.free.val (F.rail p s a t)) 1 (-a) :=
  ((f.intrinsic hs).shift (-a)).cast rfl (by simp) |>.transfer
    (Eventually.of_forall fun _ => by simp [Fam.rail, sub_eq_add_neg])

lemma track (f : Film g p F.free.val 1) (hs : 0 < s) (ha : F.Track p s A) :
    ∃ h, Trail s (fun t => g F.free.val (A t)) 1 h := by
  obtain ⟨a,b,lo,hi⟩ := ha.bounds
  let Y t := A (t+a)
  have hY : F.Rolls p s Y := by
    rw [show Y = roll A (-a) by funext t; simp [Y,roll]]; exact ha.toRolls.roll (-a)
  have big (t) : F.triangle p s t F.free.val ≤ Y t := by
    simpa [Fam.rail] using lo (t+a)
  obtain ⟨u,_,_,h⟩ := f.rolls hs hY big
    (((f.rail hs b).shift a).cast (add_zero _).symm rfl) Trail.zero
    (Eventually.of_forall fun _ => (g.anti_right (hi _)).trans_eq (add_zero _).symm)
  exact ⟨_,(h.shift (-a)).transfer (Eventually.of_forall fun _ => by simp [Y])⟩

end Film
end OAI.NumberTheory.Langlands.BlochKato.Transverse
