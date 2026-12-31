module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow.Plate.Scan

/-!
# Price from a scan
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

section Raw
open scoped Ac
open bipro

variable {C : Ac} [Abel C] {X Y Z : C} {I : Type} [Finite I]

private lemma dose [Measured C]
    (m : Bool → I → Mor X Y) (l : Bool → I → Mor Z Z)
    {μ : Mor X Z} {g : Mor Y Z} {H : Sb Y} {W : Sb X} {A : Sb Z}
    (pass : ∀ b i, μ ≫ₐ l b i = m b i ≫ₐ g)
    (kill : H ≤ g.ker) (lift : A ≤ μ.push W) (c : Mor Z Z) :
    ∃ S : Sb Z, rk S ≤ rate m W H ∧
      ∀ i, (l false i + (l true i ≫ₐ c)).Sends A S := by
  let u := (proj (fun _ => Y) false ≫ₐ g) + (proj (fun _ => Y) true ≫ₐ g ≫ₐ c)
  have ker : rep Bool H ≤ u.pull ⊥ := by
    intro y hy
    simp only [Mor.mem_pull, u, Mor.add_apply, Mor.seq_apply, Sb.mem_bot]
    rw [Mor.mem_ker.mp (kill (hy false)), Mor.mem_ker.mp (kill (hy true))]
    simp
  refine ⟨u.push ((matrix m).push (rep I W)), ?_, ?_⟩
  · have h := gap_anti_right ker ((matrix m).push (rep I W))
    rw [← u.gap_gc] at h
    simpa [rate,gap,Sb.rk_bot] using h
  intro i z hz
  obtain ⟨x,hx,rfl⟩ := Mor.mem_push.mp (lift hz)
  rw [← Mor.seq_apply]
  have eq : μ ≫ₐ (l false i + (l true i ≫ₐ c)) =
      bipro.incl (fun _ => X) i ≫ₐ matrix m ≫ₐ u := by
    unfold u
    rw [Mor.seq_add, ← Mor.seq_assoc μ, pass,pass, ← Mor.seq_assoc (bipro.incl ..),
      incl_matrix, Mor.seq_add]
    rw [← Mor.seq_assoc _ (proj _ false), ← Mor.seq_assoc _ (proj _ true),
      lift_proj, lift_proj, Mor.seq_assoc]
  rw [eq,Mor.seq_apply,Mor.seq_apply]
  refine Mor.mem_push.mpr ⟨_,Mor.mem_push.mpr ⟨incl (fun _ => X) i x,?_,rfl⟩,rfl⟩
  intro j
  rw [← Mor.seq_apply]
  by_cases e : i = j
  · rwa [e,incl_proj,Mor.aid_apply]
  rw [incl_proj_ne _ e,Mor.zero_apply]
  exact W.zero_mem

end Raw

open ED ArithmeticIntersections FundamentalCurve ArithmeticGeometry.Langlands.Script
open scoped Ac

attribute [local instance] scriptScalar tensorScalar stageSea openSea

variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}


open ED.Torsion
variable [TorsionData] [TorsionLaws] [HaveManyScalars] [HaveDiffuse]

namespace Glow.Plate
variable {g : Glow q χ w} {D : B.R.G} (P : g.Plate D)


variable [Framed.FlatProductLaw] [Division.Laws] [PencilExtension.{0}]

lemma billed_scan {f} (kill : P.Masks f)
    {A : Sb (D ⊗ₒ g.master.space)} {W : Sb (g.square (origin g))}
    (lift : A ≤ (P.scan (origin g)).push W)
    (v : Vect d) {ε : ℝ} (t : g.Step × g.Step)
    (hx : t.1.val = quad (-v)) (hy : t.2.val = quad v)
    (h : ∀ p : Option Bool → ED.Torsion.P → K0, (∀ i, p i ∈ unary 2) →
      rate (g.pair.mix (-v) v p Pattern.col (origin g) t) W (g.seam f t) ≤ rk A + ε) :
    P.water.Billed v A ε := by
  intro c u hu
  let p := fun i : Option Bool => i.elim u Pattern.col
  have hp : ∀ i, p i ∈ unary 2
    | none => hu
    | some i => col_mem i
  let m := g.pair.mix (-v) v p Pattern.col (origin g) t
  let l := fun b i => P.water.mix v (p i) (Pattern.col b)
  have pass b i : P.scan _ ≫ₐ l b i = m b i ≫ₐ P.scan t := by
    unfold l Still.mix
    rw [←hx,←hy]
    exact P.scan_go t (by rw [hx,hy]; exact mixFn_mem _ _ (hp i) (col_mem b))
  obtain ⟨S,r,s⟩ := dose m l pass (kill t) lift (algebraMap _ _ c)
  refine ⟨_,r.trans (h p hp),?_,fun i => ?_⟩
  · rw [Still.bleach, Algebra.smul_def,Mor.mul_def]
    exact s none
  · rw [Still.bleach, Algebra.smul_def,Mor.mul_def]
    exact s (some i)

end Glow.Plate
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
