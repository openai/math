module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.CutMass
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Pencil
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Twist
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.C11.World.Coherent

/-!
# Proof of deterministic mass theorem

Along any primitive column form p, the degree increment for a theta
letter, at an x-probe with direction z, is biquadratic in (p,z),
nonnegative and vanishes when p·z = 0. Hence the increment is a
constant times (p·z)². Thus every choice of basis gives the same
answer at x (taking the first basis direction and its dual column).
Using consistency across phases, these answers are given by the mass
matrices.

Pencil linearity and nonnegativity use the chart bounds, bpf doubled
and tripled theta, and general line degree calculus. For increments
at an invariant cut we use the line degrees on the subscene.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
open CategoryTheory AG C11EC

section

/-- Biquadratic argument; vanishing only needed with p primitive. -/
private lemma rigidity (g : BVec → BVec → ℝ) (nn : ∀ p z, 0 ≤ g p z)
    (left : ∀ z, Para (fun p => g p z)) (right : ∀ p, Para (g p))
    (vanish : ∀ p z, IsCoprime (p 0) (p 1) → p ⬝ᵥ z = 0 → g p z = 0) :
    ∀ p z, IsCoprime (p 0) (p 1) → p ⬝ᵥ z = 1 →
      g p z = g fstDir fstDir := by
  have coord (p : BVec) : p = p 0 • fstDir + p 1 • sndDir := by
    ext i; fin_cases i <;> simp
  have trans (p z v : BVec) (hp : IsCoprime (p 0) (p 1))
      (hz : p ⬝ᵥ z = 1) :
      ((p ⬝ᵥ v : ℤ) : ℝ)^2 * g p z = g p v := by
    rw [← smul_eq_mul, ← (right p).zsmul]
    refine (right p).eq_of_sub_null (nn p) (vanish _ _ hp ?_)
    rw [dotProduct_sub, dotProduct_smul, hz, smul_eq_mul, mul_one, sub_self]
  have bridge (p z v w : BVec) (hp : IsCoprime (p 0) (p 1))
      (hz : p ⬝ᵥ z = 1) (ne : p ⬝ᵥ v ≠ 0) (null : g w v = 0)
      (basis : p = (p ⬝ᵥ v) • v + (p ⬝ᵥ w) • w) :
      g p z = g v v := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (Int.cast_ne_zero (α := ℝ) |>.mpr ne))
    rw [trans p z v hp hz]
    conv_lhs => rw [basis]
    have lg := left v
    have nul : g ((p ⬝ᵥ w) • w) v = 0 :=
      (lg.zsmul _ _).trans (by simp [null])
    exact (lg.add_null (fun u => nn u _) nul _).trans (lg.zsmul _ _)
  have fst (p z : BVec) (hp : IsCoprime (p 0) (p 1)) (hz : p ⬝ᵥ z = 1)
      (ne : p 0 ≠ 0) : g p z = g fstDir fstDir :=
    bridge p z fstDir sndDir hp hz (by simpa)
      (vanish _ _ ⟨0,1,by simp⟩ (by simp)) (by simpa using coord p)
  have snd (p z : BVec) (hp : IsCoprime (p 0) (p 1)) (hz : p ⬝ᵥ z = 1)
      (ne : p 1 ≠ 0) : g p z = g sndDir sndDir :=
    bridge p z sndDir fstDir hp hz (by simpa)
      (vanish _ _ ⟨1,0,by simp⟩ (by simp)) (by rw [add_comm]; simpa using coord p)
  intro p z hp hz
  by_cases h : p 0 = 0
  · have h' : p 1 ≠ 0 := by intro h'; simp [h,h'] at hz
    rw [snd _ _ hp hz h', ← snd bothDir fstDir ⟨1,0,by simp⟩ (by simp) (by simp)]
    exact fst _ _ ⟨1,0,by simp⟩ (by simp) (by simp)
  · exact fst _ _ hp hz h

end

variable {I : Type} [Fintype I]

open FreeAbelianGroup (of)

private def letter (p : BVec) (a : Channel I) :=
  onlyLine p (of a)

private lemma pull_letter (u : I → BVec) (a : Channel I) :
    (monoLine (of a)).pull (pick u) =
      theta.pull (markG a (fun i => u i 0 • axis (i,0) + u i 1 • axis (i,1))) := by
  rw [monoLine_of, ← Line.pull_comp, comp_markG]
  rfl

private lemma letter_eq (p : BVec) (a : Channel I) :
    letter p a = theta.pull (markG a (fun i => p 0 • axis (i,0) + p 1 • axis (i,1))) :=
  pull_letter _ a

private lemma letter_igi (p : BVec) (a : Channel I) :
    (letter p (gi • a)).pic = (letter p a).pic := by
  rw [letter_eq, letter_eq, markG_gi_smul, Line.pull_comp, Line.pic_pull, Line.pic_pull,
    Line.pic_pull, show kbRootI.hom.pic theta.pic = theta.pic from kbRootI.pic_theta]

private lemma only_mem (p : BVec) (U : MonoWord I) :
    onlyLine p U ∈ pencilSpan _ := by
  induction U using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a => rw [← letter, letter_eq]; exact theta_mem_pencilSpan _
  | neg _ ih => rw [map_neg]; exact neg_mem ih
  | add _ _ iu iv => rw [map_add]; exact add_mem iu iv

section
variable {d : Line (mp (I × Fin 2)) → ℝ} (h : LinePencilDegree d)
include h
private lemma nn (p : BVec) (a : Channel I) : 0 ≤ gain d 0 (letter p a) := by
  rw [letter_eq]
  exact h.theta_nonneg _ _

variable [CubeLaw]

private lemma para_right (p : BVec) :
    Para (fun a => gain d 0 (letter p a)) := by
  refine h.gain_para _ _ (fun _ => only_mem _ _) ?_
  intro a b
  simp only [letter_eq, map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
  exact Curve.aux.parallelogram _ _

private lemma para_left (a : Channel I) :
    Para (fun p => gain d 0 (letter p a)) := by
  refine h.gain_para _ _ (fun _ => only_mem _ _) ?_
  intro p q
  let v (r : BVec) (i : I) := r 0 • axis (i,(0:Fin 2)) + r 1 • axis (i,(1:Fin 2))
  have add : v (p+q) = v p + v q :=
    funext fun i => by simp [v, add_smul]; abel
  have sub : v (p-q) = v p - v q :=
    funext fun i => by simp [v, sub_smul]; abel
  simp only [letter_eq]
  unfold v at add sub
  rw [add, sub, map_add, map_sub]
  exact Curve.aux.parallelogram _ _

end

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
variable {S : Shell C} {β : Beta} [DecidableEq I]

namespace Scene

variable (D : Scene S β I)

private def delta (K : C.Cut) (L : Line (mp (I × Fin 2))) :=
  D.c.deg (D.line L) K - D.c.deg D.base K

private def d (K : C.Cut) (x : QCol I) (z : BVec) (L : Line (mp (I × Fin 2))) :=
  (D.col x z).deg (D.line L) K

namespace Invariant

variable {D} {K} (h : D.Invariant K)
include h

private lemma d_eq (x z) : D.d K x z =
    (D.sub h).op.lineDegree (D.col x z) D.sh (D.sub h).base := by
  funext L
  have g := (h.sub_line (probePhase x) (β.sq_nonneg (probeVec x z)) L).deg_im_mono
    (D.law _ (β.sq_nonneg _)) (D.W.mono_incl K)
  rw [D.W.im_incl h.le] at g
  exact g

private lemma pencil (x z) : LinePencilDegree (D.d K x z) := by
  rw [h.d_eq]
  exact ((D.sub h).good _ (β.sq_nonneg _)).linePencilDegree
    (fun _ => (D.setup _).bdd (β.sq_nonneg _))

private lemma d_zero (x z) : D.d K x z 0 = (D.col x z).deg D.base K := by
  rw [h.d_eq]
  refine ((D.sub h).good (probePhase x) (β.sq_nonneg (probeVec x z))).lineDegree_zero.trans
    (Eq.symm ?_)
  have g := (h.sub (probePhase x) (β.sq_nonneg (probeVec x z))).deg_im_mono
    (D.law _ (β.sq_nonneg _)) (D.W.mono_incl K)
  rw [D.W.im_incl h.le] at g
  exact g

private lemma coh (L) : Plane.Coherent (D.delta K L) :=
  (D.coherent ((D.reg_line L).mpr h.reg)).sub (D.coherent h.reg)

private lemma delta_gain (L x z) :
    (D.delta K L (probePhase x)).quad (probeVec x z) = gain (D.d K x z) 0 L := by
  rw [← β.sq_dot, delta, Pi.sub_apply, map_sub, gain, zero_add, h.d_zero]
  rfl

private lemma measures : D.Measures K (D.mass K) := by
  refine Classical.epsilon_spec ?_
  choose v e using fun a => (h.coh (letter fstDir a)).first_column
  refine ⟨v, fun a x => ?_⟩
  rw [← e, h.delta_gain, gain, zero_add, h.d_zero]
  rfl

private lemma measures_eq (a x) :
    (D.mass K a).quad x = gain (D.d K x fstDir) 0 (letter fstDir a) := by
  rw [gain, zero_add, h.d_zero]; exact h.measures a x

variable [AmpleFacts]

private lemma vanishes_pull (u : I → BVec) (x z)
    (hp : ∀ i, IsCoprime (u i 0) (u i 1))
    (hy : ∀ i, u i ⬝ᵥ z = 0 ∨ x i () = 0) (L : Line (mp I)) :
    gain (D.d K x z) 0 (L.pull (pick u)) = 0 := by
  have ht (i) : ∑ j, (u i j : ℝ) * probeVec x z (i,j) = 0 := by
    rcases hy i with hz|hx
    · rw [dotProduct] at hz
      simp only [probeVec, ← mul_assoc, ← Finset.sum_mul]
      exact mul_eq_zero_of_left (by exact_mod_cast hz) _
    · simp [probeVec, hx]
  have p := (D.sub h).purity (probePhase x) (probeVec x z) hp ht
  let e := (D.sub h).splitter.edge u
  have f := e.spot.lframe_spec L
  have g := (D.sub h).good (probePhase x) (β.sq_nonneg (probeVec x z))
  have a := g.isom_pull_line (AmpleFacts.presentable I) p f
  rw [h.d_eq, gain, zero_add, sub_eq_zero]
  refine Eq.trans (g.d_objL (e.map.lframe f)).symm (Eq.trans ?_ g.lineDegree_zero.symm)
  exact (a.d_eq g.law).symm

private lemma transverse (x : QCol I) (a : Channel I)
    (hx : ∀ i, a i = 0 ∨ x i () = 0) :
    (D.mass K a).quad x = 0 := by
  classical
  let u i := if a i = 0 then sndDir else fstDir
  have hp (i) : IsCoprime (u i 0) (u i 1) := by
    dsimp only [u]
    split
    · exact BiDir.std.swap.primitive_z
    · exact BiDir.std.primitive_z
  have hy (i) : u i ⬝ᵥ fstDir = 0 ∨ x i () = 0 := by
    rcases hx i with hz|hz
    · left; simp [u,hz]
    · right; exact hz
  have e : letter fstDir a = (monoLine (of a)).pull (pick u) := by
    rw [letter_eq, pull_letter, markG_apply, markG_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      by_cases g : a i = 0 <;> simp [u,g]
  rw [h.measures_eq, e, h.vanishes_pull _ _ _ hp hy]

variable [CubeLaw]

private lemma isMass : IsMass (D.mass K) where
  para x := by
    simp only [h.measures_eq]
    exact para_right (h.pencil ..) _
  nonneg x a := by rw [h.measures_eq]; exact nn (h.pencil ..) _ _
  i_mul x a := by
    rw [h.measures_eq, h.measures_eq]
    exact (h.pencil ..).gain_iso _ (letter_igi _ _)
  transverse := h.transverse

private lemma letter_gain (B : BiDir) (x a) :
    gain (D.d K x B.z) 0 (letter B.p a) = (D.mass K a).quad x := by
  rw [h.measures_eq]
  refine rigidity (fun p z => gain (D.d K x z) 0 (letter p a))
    (fun p z => nn (h.pencil ..) _ _) (fun z => para_left (h.pencil ..) a)
    ?_ ?_ B.p B.z B.primitive_p B.pz
  · intro p
    simp only [← h.delta_gain]
    exact quad_probeVec_para _ _
  · exact fun p z hp hy =>
      h.vanishes_pull (fun _ => p) x z (fun _ => hp) (fun _ => .inl hy) _

private lemma only_gain (B : BiDir) (x U) :
    gain (D.d K x B.z) 0 (onlyLine B.p U) = monoScore (D.mass K) x U := by
  let g : MonoWord I →+ ℝ :=
    .mk' (fun U => gain (D.d K x B.z) 0 (onlyLine B.p U)) fun U V => by
      rw [map_add, (h.pencil ..).gain_add _ (only_mem _ _) (only_mem _ _)]
  have e : g = monoScore (D.mass K) x := by
    ext a
    rw [monoScore_of]
    exact h.letter_gain ..
  exact DFunLike.congr_fun e U

private lemma pure_gain (B : BiDir) (x U V) :
    gain (D.d K x B.z) 0 (B.pureLine U V) = monoScore (D.mass K) x U := by
  rw [BiDir.pureLine, (h.pencil ..).gain_add _ (only_mem _ _) (only_mem _ _),
    h.only_gain, add_eq_left]
  exact h.vanishes_pull (fun _ => B.r) _ _ (fun _ => B.swap.primitive_p)
    (fun _ => .inl B.rz) _

private lemma finish : D.HasMass K where
  isMass := h.isMass
  col B x U V := by
    rw [← h.pure_gain B x U V, gain, zero_add, h.d_zero, sub_add_cancel]
    rfl
  lens B l U V := by
    rw [← sub_eq_iff_eq_add, Chart.deg_test, Chart.deg_test, ← map_sub]
    let L := B.pureLine U V
    change (l.test β B.z).dot (D.delta K L (probePhase l.x)) = _
    rw [l.dot, l.value_apply, h.delta_gain, h.pure_gain]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(h.coh L).axis _ (probePhase (QMat.unitCol i)), h.delta_gain, h.pure_gain]

end Invariant
end Scene

public theorem massTheorem [AmpleFacts] [CubeLaw] : MassTheorem where
  holds h := h.finish

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
