module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Body

/-!
# The padded feasible body is a fresh test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol
open scoped ENNReal
variable (R : Realization)

open P3.Support P3.Precision Ban
variable {R} {m n : Type} [Finite m] [Finite n]

namespace Feasible
variable (A : Matrix n m (End R.W.arch)) (j : m)

abbrev coords (m n : Type) := (m ⊕ Unit) ⊕ (n ⊕ Unit)

def display : R.W.arch.pow (m ⊕ Unit) ⟶ R.W.arch.pow (coords m n) :=
  liftPi <| Sum.elim (π _) <| Sum.elim
    (fun i => R.W.arch.select Sum.inl ≫ matrixPi A ≫ π _ i)
    (fun _ => π _ (.inl j) + π _ (.inr ()))

variable (r : ℝ)

def bounds (R : Realization) (m n : Type) (r : ℝ) : coords m n → R.W.arch.obj.Part :=
  Sum.elim (Sum.elim (fun _ => R.W.arch.ball 1) (fun _ => R.W.arch.ball r))
    (Sum.elim (fun _ => R.W.arch.ball r) (fun _ => ⊤))

abbrev src := (R.W.arch.pow m).ball 1 ⊓ ((R.W.arch.pow n).ball r).preimage (matrixPi A).hom

private theorem fits {U} (x : (R.W.arch.pow (m ⊕ Unit)).obj U) :
    Part.pi (bounds R m n r) ((display A j).hom x) ↔
      src A r (fun i => x (.inl i)) ∧ R.W.arch.ball r (x (.inr ())) := by
  rw [Part.pi_apply, Sum.forall,Sum.forall,Sum.forall]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2 ()⟩,
    fun h => ⟨⟨h.1.1, fun _ => h.2⟩, h.1.2,fun _ => trivial⟩⟩

private theorem same :
    feasibleMat A j r + R.W.arch.ball r =
      ((Part.image ⊤ (display A j).hom) ⊓ Part.pi (bounds R m n r)).image
        (proj _ (.inr (.inr ()))) := by
  rw [← Part.image_preimage, ← Part.image_comp]
  apply le_antisymm
  · intro U x hx
    rw [Part.add_apply] at hx
    rw [Part.image_apply]
    apply hx.bind
    rintro V a ⟨y,z,hy,hz,e⟩
    change ((src A r).image (proj _ j)).has y at hy
    rw [Part.image_apply] at hy
    apply hy.mono
    rintro W b ⟨w,hw,k⟩
    refine ⟨Sum.elim w (fun _ => R.W.arch.obj.res b z),
      (fits A j r _).mpr ⟨hw,(R.W.arch.ball r).res b hz⟩, ?_⟩
    rw [Pre.res_comp,← e,PreAb.res_add,← k]
    rfl
  · refine Part.image_le_iff.mpr fun U x hx => ?_
    obtain ⟨p,q⟩ := (fits A j r x).mp hx
    exact Part.mem_add (Part.mem_image (proj _ j) p) q

private theorem left (R : Realization) (i : m) :
    ι (fun _ : m ⊕ Unit => R.W.arch) (.inl i) ≫ R.W.arch.select Sum.inl = ι (fun _ => R.W.arch) i := by
  apply Ban.pi_ext
  intro j
  by_cases e : i = j
  · simp [e]
  · simp [e]

private theorem right (R : Realization) :
    ι (fun _ : m ⊕ Unit => R.W.arch) (.inr ()) ≫ R.W.arch.select Sum.inl = 0 := by
  apply Ban.pi_ext
  intro j
  simp

private theorem entries (S : Subring (End R.W.arch))
    (h : ∀ i k, A i k ∈ S) (k i) :
    End.of (ι _ k ≫ display A j ≫ π _ i) ∈ S := by
  rw [display, liftPi_π]
  have coeff (l) : End.of (ι (fun _ => R.W.arch) k ≫ π _ l) ∈ S := by
    by_cases e : k = l
    · rw [e,ι_π_self]; exact S.one_mem
    · rw [ι_π_ne _ e]; exact S.zero_mem
  rcases i with i | (i|_)
  · exact coeff i
  · simp only [Sum.elim_inr,Sum.elim_inl]
    rw [← Category.assoc]
    rcases k with k|_
    · rw [left,ι_matrixPi_π]
      exact h i k
    · rw [right,Limits.zero_comp]
      exact S.zero_mem
  · simp only [Sum.elim_inr,Preadditive.comp_add]
    exact S.add_mem (coeff _) (coeff _)

theorem test (h : ∀ i k, A i k ∈ (R.grid.kit R.W.finite).operators)
    (hr : 0 < r) (r1 : r ≤ 1) :
    Test R (feasibleMat A j r + R.W.arch.ball r) := by
  refine ⟨(add_le_add (feasibleMat_le ..) le_rfl).trans
    ((R.W.arch.gauge.add_ball zero_le_one hr.le).trans
      (R.W.arch.gauge.ball_mono (by linarith))), _,inferInstance,_,_,_,
      ?_,?_,?_, same ..⟩
  · intro a _
    rw [dilate_image]
    exact Part.image_mono _ le_top
  · rw [← Subobject.part_image]
    exact (R.grid.kit R.W.finite).standard_image _ (entries A j _ h)
  · rintro ((k|_)|(i|_))
    · exact .inr ⟨_,one_pos,rfl⟩
    · exact .inr ⟨_,hr,rfl⟩
    · exact .inr ⟨_,hr,rfl⟩
    · exact .inl rfl

theorem fixed {S : Set ℝ} (h : ∀ i k, A i k ∈ R.realSupport S) :
    Fixed R.axis R.archAction.toAction.partPerm S (feasibleMat A j r + R.W.arch.ball r) := by
  intro g hg
  exact ((R.archAction.act g).part_add ..).trans
    (congrArg₂ (· + ·) (R.feasibleMat_fixed h j r g hg) (R.archAction.part_ball g r))

end Feasible
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
