module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Refine.Ratio
import OAI.NumberTheory.Langlands.BlochKato.TP.Refine.Divide
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Actor
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Bills

/-!
# Pulling an integral wall cut
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Refine

open ED ED.Torsion ED.Code

open Edges Wall
variable [Division] [TorsionData] [TorsionLaws]

private def many (q : ℚ) (f : Fn) : Fn := fun p => f (q • p)

private lemma many_mem {d : Width I} {f : Fn} (hf : f ∈ gamma d) (q : ℚ) :
    many q f ∈ gamma (q^2 • d) := by
  have hw : d.pull (q • 1) = q^2 • d := by
    apply Subtype.ext
    simp [Width.pull_val,sq,mul_smul]
  have h := gamma_pull hf (q • 1 : Matrix I I P)
  simpa [hw,Matrix.smul_mulVec] using! h

private lemma many_compensation {e : ℚ} {d : D} {q : ℚ} (hq : q ≠ 0) {f : Fn}
    (hf : f ∈ gamma (Width.diag d - sumWidth (q^2*e))) :
    ∃ (a : D), q^2 • a = d ∧
      ∃ g ∈ gamma (Width.diag a - sumWidth e), many q g = f := by
  refine ⟨q⁻¹^2 • d, by simp [hq], many q⁻¹ f, ?_, by ext; simp [many,hq]⟩
  simpa [sumWidth,hq,smul_sub,← smul_smul] using many_mem hf q⁻¹

variable [Division.Laws] {R : Type} [CommRing R] [Algebra K0 R]
variable {w v : Wall R} {q : ℚ}

private lemma actor_runs (hx : Runs w.x v.x q) (hy : Runs w.y v.y q) (hz : Runs w.z v.z q)
    (d : D) :
    ∃ c, ∀ f ∈ gamma (Width.diag d),
      w.actor (q^2 • d) (many q f) = c * v.actor d f := by
  obtain ⟨c0,e0⟩ := hx (d 0)
  obtain ⟨c1,e1⟩ := hy (d 1)
  obtain ⟨c2,e2⟩ := hz (d 2)
  refine ⟨c0*c1*c2, fun f hf => diag_ind hf ?_ ?_⟩
  · intro f0 h0 f1 h1 f2 h2
    rw [show many q (sep f0 f1 f2) = sep (pull q f0) (pull q f1) (pull q f2) by
      ext; simp [many,sep,pull,Rat.smul_def]]
    rw [actor_sep,actor_sep]
    simp only [Pi.smul_apply,smul_eq_mul,e0 _ h0,e1 _ h1,e2 _ h2]
    ring
  · intro a b ha hb
    rw [show many q (a+b) = many q a + many q b from rfl,map_add,map_add,mul_add,ha,hb]

lemma rel_runs (hq : q ≠ 0) (hx : Runs w.x v.x q) (hy : Runs w.y v.y q) (hz : Runs w.z v.z q)
    {d f g} (hf : f ∈ unary d) (hg : g ∈ unary d) {r s} (h : v.Rel d f g r s) :
    w.Rel (q^2*d) (pull q f) (pull q g) r s := by
  intro a t ht
  obtain ⟨b,rfl,t',ht',rfl⟩ := many_compensation hq ht
  have em f : along (pull q f) * many q t' = many q (along f * t') := by
    ext; simp [along,pull,many,mul_add,Rat.smul_def]
  obtain ⟨c,e⟩ := actor_runs hx hy hz b
  rw [em,em,e _ (along_test hg ht'),e _ (along_test hf ht'),mul_assoc,h _ _ ht',← mul_assoc]

omit [Division.Laws] [TorsionLaws] in
private lemma rel_cancel {d f g r s} {c : K0} (hc : c ≠ 0)
    (h : w.Rel d (c • f) (c • g) r s) : w.Rel d f g r s := by
  intro a t ht
  have e f : along (c • f) = c • along f := rfl
  have i := h _ _ ht
  simp only [e,smul_mul_assoc,map_smul] at i
  exact smul_right_injective _ hc i

omit [Division.Laws] in
private lemma pull_surj (hq : q ≠ 0) {d f} (hf : f ∈ unary (q^2*d)) :
    ∃ g ∈ unary d, pull q g = f := by
  refine ⟨pull q⁻¹ f, ?_, by ext; simp [pull,hq]⟩
  unfold pull
  simpa [hq] using unary_scale hf q⁻¹

variable [Phases] [InfiniteLaws]

lemma cut_runs (hq : q ≠ 0) (hx : Runs w.x v.x q) (hy : Runs w.y v.y q) (hz : Runs w.z v.z q)
    {a b : Bill} (hw : a.total = q^2*b.total)
    {c : K0} (hc : c ≠ 0) (e : pull q (theta b) = c • theta a)
    (M : Set R) :
    v.cut M b ⊆ w.cut M a := by
  rintro _ ⟨hr,h⟩
  refine ⟨hr, fun t ht => ?_⟩
  rw [hw] at ht ⊢
  obtain ⟨g,hg,hp⟩ := pull_surj hq (Submodule.smul_mem _ c ht)
  obtain ⟨s,hs,i⟩ := h g hg
  have j := rel_runs hq hx hy hz (theta_mem b) hg i
  rw [e,hp] at j
  exact ⟨s,hs,rel_cancel hc j⟩

theorem cut_natural [PhaseLaws] [UnaryLaws] {n : ℕ} (hn : 0 < n)
    (hx : Runs w.x v.x n) (hy : Runs w.y v.y n) (hz : Runs w.z v.z n)
    (u : DeckMod) (M : Set R) (k : ℕ) :
    ∃ b, Finsupp.single u k ≤ b ∧ v.cut M (Finsupp.single (n • u) k) ⊆ w.cut M b := by
  obtain ⟨b,hb,bt,_,hc,e⟩ := split_bill n hn u k
  refine ⟨b,hb,cut_runs (by positivity) hx hy hz ?_ hc ?_ M⟩
  · rw [bt,total_single]; push_cast; rfl
  · ext
    simp [pull,e]

end OAI.NumberTheory.Langlands.BlochKato.TP.Refine
