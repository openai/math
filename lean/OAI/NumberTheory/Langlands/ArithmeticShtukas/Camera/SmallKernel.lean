module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Hear
public import OAI.NumberTheory.Langlands.SplitExact
public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Echo test from coefficients

In a split system, to test the Echo criterion it suffices to factor
each reading through the tagged one, with factors having small joint
kernel at the coefficient level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {C : Ac.{0}} [Abel C] {X Y Z : C}

def Splits (C : Ac.{0}) [Abel C] : Prop :=
  ∀ {Y Z : C} (p : Mor Y Z), p.Epic → p.SplitEpi

lemma Splits.split (hs : Splits C) (s : Sb Y) : s.incl.SplitMono := by
  obtain ⟨t,e⟩ := hs _ s.proj_epic
  obtain ⟨r,a,-⟩ := s.short.left_of_right_split t e
  exact ⟨r,a⟩

lemma Splits.desc (hs : Splits C) {f : Mor X Y} {g : Mor X Z} (h : f.ker ≤ g.ker) :
    ∃ t : Mor Y Z, f ≫ₐ t = g := by
  obtain ⟨r,a⟩ := hs.split f.range
  obtain ⟨d,e⟩ := f.factor_epic.exists_desc g (by simpa)
  refine ⟨r ≫ₐ d, ?_⟩
  nth_rw 1 [← f.factor_incl]
  rw [Mor.seq_assoc, ← Mor.seq_assoc _ r, a, Mor.aid_seq, e]

section
variable {C' : Ac.{0}}

lemma Splits.lift (hs : Splits C) (F : AF C C') (f : Mor X Y)
    {W : C'} {g : Mor W (F X)} (h : g ≫ₐ F.map f = 0) :
    ∃ u, g = u ≫ₐ F.map f.ker.incl := by
  obtain ⟨d,t⟩ := hs.desc (f := f) (g := f.factor) (by simp)
  have z : g ≫ₐ F.map f.factor = 0 := by rw [← t, F.map_seq, ← Mor.seq_assoc, h, Mor.zero_seq]
  obtain ⟨s,e⟩ := hs _ f.factor_epic
  obtain ⟨r,-,a⟩ := f.short_factor.left_of_right_split s e
  refine ⟨g ≫ₐ F.map r, ?_⟩
  have w := congrArg (fun x => g ≫ₐ F.map x) a
  simpa only [F.map_add, Mor.seq_add, F.map_seq, ← Mor.seq_assoc, z, Mor.zero_seq,
    add_zero, F.map_aid, Mor.seq_aid] using w.symm

lemma Splits.bipro (hs : Splits C) (F : AF C C')
    {K : Type} [Fintype K] {Y : K → C} (f : ∀ i, Mor X (Y i))
    {W : C'} {g : Mor W (F X)} (h : ∀ i, g ≫ₐ F.map (f i) = 0) :
    ∃ u, g = u ≫ₐ F.map (bipro.lift f).ker.incl := by
  refine hs.lift F _ ?_
  rw [← Mor.seq_aid (bipro.lift f), ← bipro.total]
  simp only [Mor.seq_sum, bipro.lift_proj_seq, AF.map_sum, F.map_seq]
  exact Finset.sum_eq_zero fun i _ => by rw [← Mor.seq_assoc, h, Mor.zero_seq]

end


/-- Criterion convenient when the reading target and coordinate targets each
come with a tag after evaluation in a TriCat. -/
lemma echo_of_kernel
    {D : TriCat.{0}} {Q : Price D} {X Y : D} {p ε : ℝ}
    {K M : Type} [Fintype K] {tests : M → Prop} {Z : K → D}
    {a : M → (X ⟶ Y)} {b : M → ∀ i, X ⟶ Z i}
    (hs : Splits C) (F : AF C D.ac)
    (low : ∀ x, Q.Low 0 (D.unpack (F x)))
    {y : C} {z : K → C}
    (j : D.unpack (F y) ≅ Y)
    (k : ∀ i, D.unpack (F (z i)) ≅ Z i)
    (u : ∀ i, Mor y (z i))
    (tiny : Q.r p (D.unpack (F (bipro.lift u).ker.obj)) ≤ ε)
    (agree : ∀ m, tests m → ∀ i,
      a m ≫ j.inv ≫ (F.map (u i)).untri = b m i ≫ (k i).inv) :
    Echo Q tests a b p ε := by
  refine ⟨Q.low_iso (low _) j, fun i => Q.low_iso (low _) (k i),
    fun i => j.inv ≫ (F.map (u i)).untri ≫ (k i).hom,
    fun m h i => ?_, fun W g h => ?_⟩
  · dsimp only
    rw [← Category.assoc j.inv, ← Category.assoc, agree m h]
    simp
  · have h' : ∀ i, (g ≫ j.inv) ≫ (F.map (u i)).untri = 0 := by
      intro i
      rw [← cancel_mono (k i).hom]
      simpa using h i
    obtain ⟨v,e⟩ := hs.bipro F u (g := (show Mor (D.pack W) (F y) from g ≫ j.inv)) h'
    have w : g ≫ j.inv = v.untri ≫ (F.map (bipro.lift u).ker.incl).untri := e
    erw [← Category.comp_id g, ← j.inv_hom_id, ← Category.assoc, w, Category.assoc]
    exact (Q.rk_comp_le_left ..).trans ((Q.rk_le_target ..).trans tiny)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
