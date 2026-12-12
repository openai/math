module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Truncation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.CechComplex

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# The finite matrix solves the cochain problem
-/
open LaurentPolynomial Matrix
variable {K : Type} [Field K] [Algebra ℚ K]
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

namespace LaurentComplex
variable {U : LaurentComplex K d n}

namespace Sound

variable (s : U.Sound) {M : ℕ} {p : ℤ}
include s

lemma reading_at (r : U.Room M) (x : Src n d M → K) (h : U.cycleConstraints M p x = 0) :
    U.At p (U.reading M p x) (U.left M p x) := by
  have hf : U.left M p x ∈ U.step p := U.face_mem.mpr (shade_mem _ _ _)
  have hb : U.right M p x ∈ U.step (p-1) := s.toPatch.tail_mem.mpr (shade_mem _ _ _)
  have hm : Wt U.δ (U.right M p x) d := by
    rw [right_eq]
    exact s.toPatch.tail_symm.mpr (((pack_up _ _).mono (by intro; omega)).shade _ _)
  have hs : U.slotsRaw M p x ∈ std U.grade (p-1) :=
    U.mem_step.mp (Submodule.add_mem _ hb (s.D_step hf))
  rw [reading_eq]
  refine ⟨⟨s.toPatch.face_symm.mpr (Caps.cut_le fun _ _ h => h), ?_⟩,
    U.face_mem.mpr (cut_mem_std hs _), hf⟩
  have hw := r.backward (deep_of_window_zero (U.listen_zero hs h))
  rw [map_sub] at hw
  generalize he : U.slotsRaw M p x = z at hw ⊢
  have ez : U.face.symm z = U.right M p x + U.D (U.left M p x) := by
    rw [← he, slotsRaw_eq, LinearEquiv.symm_apply_apply]
  rw [ez, add_comm, ← sub_sub] at hw
  simpa only [sub_add_cancel] using (hw.wt_mono (show _ ≤ (d:ℤ) by omega)).add hm

lemma draw (r : U.Room M) {b f}
    (bm : Wt U.δ b d) (hb : b ∈ U.step (p-1)) (hf : f ∈ U.step p) :
    ∃ x y, Plus y ∧
      UpTo (U.face (b + U.D f - U.D y) - U.slotsRaw M p x) (-M-1) := by
  obtain ⟨z,hz,lo,up,_⟩ := draw_cut (U.mem_step.mp hf) 0
  obtain ⟨l,hl⟩ := draw_pack (Submodule.sub_mem _ (U.mem_step.mp hf) hz)
    (-(M:ℤ)) M (by simpa using up)
  let y := U.face.symm z
  let g := U.face.symm (shade U.grade p (pack (-(M:ℤ)) l))
  have minus : Wt U.δ (f-y-g) 0 := by
    have hw := r.backward hl
    rw [map_sub, map_sub, LinearEquiv.symm_apply_apply] at hw
    exact hw.wt_mono (by omega)
  let b' := b + U.D (f-y-g)
  have bm' : Wt U.δ b' d := bm.add (s.toReg.D_minus.mpr minus)
  have hb' : b' ∈ U.step (p-1) :=
    Submodule.add_mem _ hb (s.D_step (Submodule.sub_mem _
      (Submodule.sub_mem _ hf (U.face_mem.mpr hz))
      (U.face_mem.mpr (shade_mem _ _ _))))
  obtain ⟨v,hv⟩ := draw_pack (s.tail_step.mpr hb')
    (-2*M) (2*M+d+1) ((s.tail_wt.mpr bm').mono (by intro; omega))
  let x := Sum.elim l v
  refine ⟨x,y,s.toPatch.face_symm.mpr lo, ?_⟩
  rw [slotsRaw_eq, show U.left M p x = g from rfl, ← map_sub,
    show b + U.D f - U.D y - (U.right M p x + U.D g) = b' - U.right M p x by
      unfold b'; rw [map_sub, map_sub]; abel]
  have wm : Wt U.δ (b' - U.right M p x) (-2*M-1) :=
    s.tail_wt.mp (by rw [map_sub, right_eq, LinearEquiv.apply_symm_apply]; exact hv)
  exact (r.forward wm).mono (by intro; omega)

lemma cycleConstraints_surjective (r : U.Room M) :
    Function.Surjective (U.cycleConstraints M p) := by
  intro v
  obtain ⟨z,hz,rfl⟩ := U.exists_listen v
  obtain ⟨a,b,f,n,h⟩ := s.gap_surj _
    (Submodule.neg_mem _ (U.face_mem.mpr hz))
  obtain ⟨x,y,hy,hu⟩ := s.draw r n.minus n.hb n.hf
  refine ⟨x, ?_⟩
  rw [show b + U.D f = U.face.symm z + a from by
    rw [← neg_neg (U.face.symm z), ← h]; abel, add_sub_assoc, map_add,
    LinearEquiv.apply_symm_apply] at hu
  have he := window_zero_low (b := -(M:ℤ)) (m := M) hu (by omega)
  rw [map_sub, sub_eq_zero, map_add,
    window_zero_high (s.face_plus.mpr (n.plus.sub (s.toReg.D_plus hy))) (by omega),
    add_zero] at he
  exact funext fun i => congrFun he.symm i.1

lemma reading_surjective (r : U.Room M) {v} (hv : v ∈ U.F p) :
    ∃ x, U.cycleConstraints M p x = 0 ∧ U.cl (U.reading M p x) = v := by
  obtain ⟨a,f,n,rfl⟩ := s.toReg.mem_F.mp hv
  obtain ⟨x,y,hy,hu⟩ := s.draw r n.minus (s.at_minus n) n.hf
  rw [sub_add_cancel] at hu
  have hp := s.face_plus.mpr (n.plus.sub (s.toReg.D_plus hy))
  refine ⟨x, ?_, ?_⟩
  · have he := window_zero_low (b := -(M:ℤ)) (m := M) hu (by omega)
    rw [map_sub, sub_eq_zero, window_zero_high hp (by omega)] at he
    exact funext fun i => congrFun he.symm i.1
  · have he := cut_zero (b := 0) hu (by omega)
    rw [map_sub, sub_eq_zero, cut_top hp] at he
    rw [reading_eq, ← he, LinearEquiv.symm_apply_apply,
      s.toReg.cl_sub, s.toReg.cl_D hy, sub_zero]
