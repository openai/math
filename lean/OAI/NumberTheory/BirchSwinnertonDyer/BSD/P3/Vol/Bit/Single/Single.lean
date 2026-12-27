module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.Propagation.Depth

/-!
Reduction of bit lemma in depth zero to bit lemma for depth matrices.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Depth BSD.Bound

namespace BSD.P3.Vol.Bit.Single

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C]
    {I : Type*} {X : I → C}
    {u : I → ℝ} {B : ∀ i, Bit (X i)}

private abbrev s (A : C) : PropCat C := (DSeq.single 0 A).prop

section

variable {A : C}

private def π : End (s A) →ₐ[ℝ] End A where
  toFun f := f.asHom () ()
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := Mat.id_self _
  map_mul' f g := by
    change (g.asHom.mat.comp f.asHom.mat) () () = _
    rw [Mat.comp_apply, tsum_fintype, Fintype.sum_unique]
    rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change r • (Mat.id (s A).seq () ()) = _
    rw [Mat.id_self]
    rfl

private lemma π_injective : Function.Injective (π (A := A)) := by
  intro f g h
  apply MatSystem.hom_ext
  ext _ _
  exact h

private lemma atExp (x : End (s A)) :
    assemble (Formal.Exp x) () () = (Formal.Exp (π x) : Series A A) := by
  funext n
  simp only [assemble_apply, Formal.Exp_apply, ← map_pow, ← map_smul]
  rfl

private lemma atTerm {D : Bit (s A)} {b : Bit A}
    (h : ∀ n, π (D.bit n) = b.bit n) (n : ℕ) :
    π (D.term n) = b.term n := by rw [term, term, map_smul, h]

private lemma atPref {D : Bit (s A)} {b : Bit A}
    (h : ∀ n, π (D.bit n) = b.bit n) (n : ℕ) :
    π (D.pref n) = b.pref n := by simp only [pref, map_sum, atTerm h]

end

private lemma realize
    (h : Weight (fun p : I × ℕ => |u p.1| + ell p.2) (fun _ => 0)
      (fun p => (B p.1).bit p.2)) :
    ∃ D : ∀ i, Bit (s (X i)), Propagation u (fun _ => Label.basic) 0 D ∧
      (∀ i n, π ((D i).bit n) = (B i).bit n) := by
  let M (i : I) (n : ℕ) : Mat (s (X i)).seq (s (X i)).seq :=
    Mat.of fun _ _ => (B i).bit n
  have hw : PWt (fun p : I × ℕ => |u p.1| + ell p.2) (fun _ => Label.basic)
      (fun _ => 0) (fun p => M p.1 p.2) := by
    refine ⟨Format.single ..,Format.single ..,Regular.const ..,of_weight ?_⟩
    apply ((h.reindex Entry.i).mono (Entry.poly _)).of_le
    intro e; change 0 ≤ 0 + Label.basic.phi (0:ℤ) (0:ℤ); simp
  let b (i : I) (n : ℕ) : End (s (X i)) := ⟨M i n, (hw.pbound (i,n)).isPropagator⟩
  let D (i : I) : Bit (s (X i)) := {
    bit := b i
    idem n := by apply π_injective; rw [map_mul]; exact (B i).idem n
    commute n m := by apply π_injective; rw [map_mul, map_mul]; exact (B i).commute _ _
  }
  refine ⟨D,⟨Real.log_pos (by norm_num), fun _ => rfl, fun _ => rfl, ?_⟩,fun _ _ => rfl⟩
  simp only [zero_mul]; exact hw

private lemma atSum {D : ∀ i, Bit (s (X i))} (hp : Propagation u (fun _ => Label.basic) 0 D)
    (hd : ∀ i n, π ((D i).bit n) = (B i).bit n) (i : I) :
    HasSum (B i).term (π (D i).dtime) := by
  rw [show (B i).term = fun n => π ((D i).term n) from funext fun n => (atTerm (hd i) n).symm]
  exact Mat.hasSum_iff.mp (hp.hasSum i) () ()

private lemma atTime {D : ∀ i, Bit (s (X i))} (hp : Propagation u (fun _ => Label.basic) 0 D)
    (hd : ∀ i n, π ((D i).bit n) = (B i).bit n) (i : I) :
    π (D i).dtime = (B i).time :=
  (atSum hp hd i).tsum_eq.symm

private lemma entry {w : I → ℝ}
    {f : ∀ i, Mat (s (X i)).seq.formal (s (X i)).seq.formal}
    (hw : PMWt u (fun _ => Label.basic) (fun _ => (0,1)) w f) :
    PMWeight u (fun _ => 0) (fun _ => 1) w (fun i => f i () ()) := by
  have := hw.entry (fun _ => ()) (fun _ => ()) (Moderate.const u (0:ℤ)) (Moderate.const u (0:ℤ))
  exact this.pmweight.of_le (fun _ => add_le_of_nonpos_right (Label.phi_nonpos ..))

variable (h : Weight (fun p : I × ℕ => |u p.1| + ell p.2) (fun _ => 0)
      (fun p => (B p.1).bit p.2))
include h

lemma hasSum (i : I) : HasSum (B i).term (B i).time := by
  obtain ⟨D,hp,hd⟩ := realize h
  rw [← atTime hp hd i]
  exact atSum hp hd i

lemma exp :
    PMWeight u (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun i => Formal.Exp (B i).time) := by
  obtain ⟨D,hp,hd⟩ := realize h
  apply (entry hp.exp).congr
  intro i
  exact (atExp _).trans (by rw [atTime hp hd])

lemma exp_tail {n : I → ℕ} (hn : Moderate u (fun i => n i)) :
    PMWeight u (fun _ => 0) (fun _ => 1) (fun i => -(Real.log 2 * n i))
      (fun i => Formal.Exp (B i).time - Formal.Exp ((B i).pref (n i))) := by
  obtain ⟨D,hp,hd⟩ := realize h
  have h' := hp.exp_tail hn
  simp only [sub_zero] at h'
  apply (entry h').congr
  intro i
  change assemble (Formal.Exp (D i).dtime) () () - assemble (Formal.Exp ((D i).pref (n i))) () () = _
  rw [atExp, atExp, atTime hp hd, atPref (hd i)]

end BSD.P3.Vol.Bit.Single

end OAI.NumberTheory.BirchSwinnertonDyer
