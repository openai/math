module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Eval
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.CoeffMer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.ScalarPP

/-!
# Obstruction arithmetic on Laurent jets

`srel` and `vrel` are the spaces of relations (computing H¹ for neutral
bundles). Multiplication by a global section respects relations.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d q n n' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]


namespace Panel

open Scheme
variable (P : Panel k d)

def smer (n T : ℕ) := P.merLine n (P.HD n ^ T)
def srel (n T : ℕ) := P.zeroLine n (P.HD n ^ T)
def vrel (E : (P.D n).TB ι) := P.mer E ⊔ vertical

structure GlobalJet (E : (P.D n).TB ι) (x : ι → Jet k (Mark d) n) : Prop where
  mer : x ∈ P.mer E
  vert : x ∈ vertical

variable {a b : Jet k (Mark d) n} {T U : ℕ}
variable {x y : ι → Jet k (Mark d) n} {E : (P.D n).TB ι}

omit [IsAlgClosed k] in
section

lemma rec_line_cut (h : n' ≤ n) (T : ℕ) :
    (P.X.thickIncl P.F.x h).lineMap (P.HD n ^ T) = P.HD n' ^ T := by
  have he := (Tilt.id P).onD_line (m := n') (n := n) (by simpa)
  rw [pow_one] at he
  exact (map_pow _ _ _).trans (congrArg (· ^ T) he)

lemma rec_thin_more (h : n' ≤ n) (T) (E : (P.D n).TB ι) :
    P.thin h (P.more T E) = P.more T (P.thin h E) := by
  unfold thin more
  rw [TB.pull_twist, P.rec_line_cut]

lemma rec_more_zero (E : (P.D n).TB ι) : P.more 0 E = E := by
  rw [more, pow_zero, TB.twist_one]

lemma rec_more_more (T U) (E : (P.D n).TB ι) :
    P.more T (P.more U E) = P.more (U+T) E := by
  unfold more
  rw [TB.twist_twist, pow_add]

end

lemma srel_zero : P.srel n 0 = P.zeroLine n 1 := by rw [srel, pow_zero]

lemma srel_iff : a ∈ P.srel n T ↔ ∃ x ∈ P.smer n T, (a - x).Vert 0 := by
  constructor
  · intro h
    obtain ⟨x,hx,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨x,hx,by rw [add_sub_cancel_left]; exact hv⟩
  · rintro ⟨x,hx,hv⟩
    exact Submodule.mem_sup.mpr ⟨x,hx,_,hv,add_sub_cancel ..⟩

variable [ExpansionLaw]

lemma smer_cut (h : n' ≤ n) (ha : a ∈ P.smer n T) :
    Jet.cut h a ∈ P.smer n' T := by
  have e := P.merLine_cut h ha
  rwa [P.rec_line_cut] at e

lemma smer_mul (ha : a ∈ P.smer n T) (hb : b ∈ P.smer n U) :
    a * b ∈ P.smer n (T+U) := by
  rw [smer, pow_add]
  exact P.merLine_mul ha hb

lemma smer_mu (ha : a ∈ P.smer n T) (U i) :
    Jet.mu U i * a ∈ P.smer n (T+U) := by
  rw [mul_comm]
  exact P.smer_mul ha (P.mu_mem_merLine _ _)

lemma srel_mu (ha : a ∈ P.srel n T) (U i) :
    Jet.mu U i * a ∈ P.srel n (T+U) := by
  obtain ⟨x,hx,hv⟩ := P.srel_iff.mp ha
  exact P.srel_iff.mpr ⟨_,P.smer_mu hx U i,by rw [← mul_sub]; exact hv.mul_left (Jet.vert_mu ..)⟩

lemma GlobalJet.of_reg {v} (hv : E.Reg v) :
    P.GlobalJet E (fun i => P.expn n (v i)) :=
  ⟨P.expn_mem_mer hv, fun _ => P.vert_expn _⟩

lemma vrel_cut (h : n' ≤ n) (hx : x ∈ P.vrel E) :
    cutVec h x ∈ P.vrel (P.thin h E) := by
  obtain ⟨y,hy,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (P.mer_cut h hy) (cutVec_vertical h hv)

variable {P}
namespace GlobalJet

lemma cut (hx : P.GlobalJet E x) (h : n' ≤ n) :
    P.GlobalJet (P.thin h E) (cutVec h x) :=
  ⟨P.mer_cut h hx.mer, cutVec_vertical h hx.vert⟩

lemma cut_dual (hx : P.GlobalJet (P.more T E.dual) x) (h : n' ≤ n) :
    P.GlobalJet (P.more T (P.thin h E).dual) (cutVec h x) := by
  have e := hx.cut h
  rwa [rec_thin_more, thin, TB.pull_dual] at e

lemma smul (hx : P.GlobalJet E x) (ha : a ∈ P.srel n T) :
    a • x ∈ P.vrel (P.more T E) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ha
  rw [add_smul]
  exact Submodule.add_mem_sup (P.mer_smul hu hx.mer) (smul_vertical hv hx.vert)

lemma mu (hx : P.GlobalJet E x) (T i) :
    P.GlobalJet (P.more T E) ((Jet.mu T i : Jet k (Mark d) n) • x) :=
  ⟨P.mer_smul (P.mu_mem_merLine T i) hx.mer, smul_vertical (Jet.vert_mu ..) hx.vert⟩

lemma dot (hx : P.GlobalJet (P.more T E.dual) x) (hy : y ∈ P.vrel E) :
    x ⬝ᵥ y ∈ P.srel n T := by
  obtain ⟨m,hm,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  rw [dotProduct_add]
  exact Submodule.add_mem_sup (P.mer_dual_dot hx.mer hm)
    (Jet.Bound.sum (fun i _ => (hv i).mul_left (hx.vert i)))

end GlobalJet

variable (P)
omit [IsAlgClosed k] [ExpansionLaw] in
lemma rec_dual_more (T U) (E : (P.D n).TB ι) :
    P.more (T+U) (P.more T E).dual = P.more U E.dual := by
  unfold more
  rw [TB.dual_twist, TB.twist_twist, pow_add, inv_mul_cancel_left]

lemma GlobalJet.dot_more {P : Panel k d} {F : (P.D n).TB ι}
    (hx : P.GlobalJet (P.more U F.dual) x) (hy : y ∈ P.vrel (P.more T F)) :
    x ⬝ᵥ y ∈ P.srel n (T+U) :=
  GlobalJet.dot (by rw [rec_dual_more]; exact hx) hy

lemma mer_dot_more (hx : x ∈ P.mer (P.more U E.dual)) (hy : y ∈ P.mer (P.more T E)) :
    x ⬝ᵥ y ∈ P.smer n (T+U) :=
  P.mer_dual_dot (show x ∈ P.mer (P.more (T+U) (P.more T E).dual) by rwa [rec_dual_more]) hy

variable [PrincipalLaw] {P}

lemma TestsH.jet (h : P.TestsH T E) (he : E.Neutral)
    (hx : ∀ i, (Jet.mu T i : Jet k (Mark d) n) • x ∈ P.vrel (P.more T E)) :
    x ∈ P.vrel E := by
  apply (P.boundary_eq_zero_iff he).mp
  apply h
  intro i
  rw [P.boundary_hom he (he.twist _), P.boundary_eq_zero_iff (he.twist _)]
  rw [Matrix.rmap_smul, Matrix.rmap_one, P.expn_coeffR0, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact hx i

end Panel
end OAI.AlgebraicGeometry.FunctionFieldBSD
