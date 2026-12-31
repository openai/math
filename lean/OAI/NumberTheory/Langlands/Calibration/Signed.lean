module

public import OAI.NumberTheory.Langlands.Calibration.Wedge
import OAI.NumberTheory.Langlands.Calibration.Cone
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Signed floor synthesis

For probes supported in the heart band, **any real linear combination**
whose Euler sum is the appropriate imaginary part certifies the floor
reading as a probe.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

open Price Law ActionA _root_.CategoryTheory

variable {C : TriCat.{0}} {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {S : ActionA C.ac A} {P : Price C} {p : ℝ} {u v : C → ℝ}

@[expose] public def band (S : ActionA C.ac A) (P : Price C) (p : ℝ) :
    Submodule ℝ (C → ℝ) :=
  Submodule.span ℝ {x | ∃ w, Probe S w ∧ Supported P w p (p+1) ∧ chi w = x}

variable [TensorMeasured A] [Calc]

omit [Calc] in
private lemma reduce {D : Ac.{0}} [Abel D] [Measured D] {F G : AF C.ac D} (hg : G.Cohom)
    (l : ∀ X, len D (F.sample X) = u X) (m : ∀ X, len D (G.sample X) = v X)
    (s : Supported P v p (p+1)) (le : ∀ X, u X ≤ v X) {X Y} (f : X ⟶ Y) :
    (len D).rk (F.onTri f) ≤ (len D).rk (G.onTri f) := by
  obtain ⟨R,i,t⟩ := C.fiber f
  let c := P.cut p R
  obtain ⟨j,_,e⟩ := c.ext
  obtain ⟨V,h,a⟩ := C.cone (j ≫ i)
  obtain ⟨_,k,b,_,rfl⟩ := e.oct t a
  obtain ⟨_,a'⟩ := a.rot (C.shift_one _)
  have epi := hg.epic a' ((len_faithful D) _ (by
    rw [m, s.high ((P.high_susp (C.shift_one _)).mpr c.high)]))
  have mono := hg.monic' b ((len_faithful D) _ (by rw [m, s.low c.low]))
  rw [F.onTri_comp, G.onTri_comp, (len D).rk_seq_monic _ mono, (len D).rk_epic epi, m]
  exact ((len D).rk_seq_le_left ..).trans (((len D).rk_le_tgt _).trans ((l V).trans_le (le V)))

private lemma signed [EnvelopeAPI] [Lifting.DeformationAPI] (join : JoinPrinciple A)
    (s : ActionShift S) (a : Probe S u) (b : Probe S v)
    (x : Supported P u p (p+1)) (y : Supported P v p (p+1))
    (eq : chi v - chi u = fun X => turnIm p (P.Z X)) :
    Probe S (P.r p) := by
  obtain ⟨D, _, _, T, F, G, t, real, opt, hf, hg, l, m⟩ := together join a b
  obtain ⟨w, probe, _, cost⟩ := probe_cone join s real t hf hg l m a.bounded b.bounded
  have value (X) : v X - u X = P.r p X := by
    rw [b.via_piece y, a.via_piece x]
    exact congrFun eq _
  have kernel (X) : (len D).sb (t.app X).ker = 0 := by
    refine le_antisymm (opt.kernel_le hf hg ?_) ((len D).sb_nonneg _)
    intro _ _ _ f
    rw [zero_mul, add_zero]
    exact reduce hg l m y (fun X => sub_nonneg.mp ((value X).symm ▸ P.r_nonneg ..)) f.untri
  suffices w = P.r p from this ▸ probe
  funext X
  have h := (len D).ker_add_rk (t.app (C.pack X))
  rw [kernel, zero_add] at h
  rw [cost, kernel, zero_add, ← value, ← m, ← l]
  exact (eq_sub_iff_add_eq').mpr ((congrArg (· + _) h.symm).trans ((len D).sb_add_quot _))

variable [AllLengths A]

omit [Calc] in
private lemma combine (z : Probe S 0) {f} (h : f ∈ band S P p) :
    ∃ u v, Probe S u ∧ Probe S v ∧ Supported P u p (p+1) ∧ Supported P v p (p+1) ∧
      chi v - chi u = f := by
  have s : Supported P 0 p (p+1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  induction h using Submodule.span_induction with
  | zero => exact ⟨_,_,z,z,s,s,sub_self _⟩
  | mem f h =>
    obtain ⟨_,a,x,rfl⟩ := h
    have c : chi (0 : C → ℝ) = 0 := funext fun X => by simp [chi]
    exact ⟨_,_,z,a,s,x,by rw [c, sub_zero]⟩
  | add f g _ _ i j =>
    obtain ⟨_,_,a,b,x,y,rfl⟩ := i
    obtain ⟨_,_,c,d,m,n,rfl⟩ := j
    have plus {u v} (x : Supported P u p (p+1)) (y : Supported P v p (p+1)) :
        Supported P (u+v) p (p+1) :=
      ⟨fun _ l => by simp [x.low l, y.low l], fun _ l => by simp [x.high l, y.high l]⟩
    exact ⟨_,_,a.add c,b.add d,plus x m,plus y n,by
      rw [chi_add a.bounded c.bounded, chi_add b.bounded d.bounded, add_sub_add_comm]⟩
  | smul c _ _ i =>
    obtain ⟨_,_,a,b,x,y,rfl⟩ := i
    have mul {u} (d : ℝ) (x : Supported P u p (p+1)) : Supported P (d • u) p (p+1) :=
      ⟨fun _ l => by simp [x.low l], fun _ l => by simp [x.high l]⟩
    rcases le_total 0 c with k | k
    · exact ⟨_,_,a.smul k,b.smul k,mul _ x,mul _ y,by rw [chi_smul,chi_smul,smul_sub]⟩
    · exact ⟨_,_,b.smul (neg_nonneg.mpr k),a.smul (neg_nonneg.mpr k),mul _ y,mul _ x,by
        rw [chi_smul,chi_smul,← smul_sub,neg_smul,← smul_neg,neg_sub]⟩

public lemma signed_floor [EnvelopeAPI] [Lifting.DeformationAPI] (join : JoinPrinciple A)
    (s : ActionShift S) (z : Probe S 0)
    (h : (fun X => turnIm p (P.Z X)) ∈ band S P p) :
    Probe S (P.r p) := by
  obtain ⟨_,_,a,b,x,y,e⟩ := combine z h
  exact signed join s a b x y e

end OAI.NumberTheory.Langlands.Calibration
