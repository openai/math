module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Arc.ConstructibleTypes

/-!
# Transferring Laurent behavior
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic AG Set Filter _root_.Topology

variable {X : Type} [Var X] [QForm X]
variable {D : Type} [TopologicalSpace D] [Plots D]

variable {Y : Type} [Var Y] [QForm Y]

lemma Law.eqZero {α} {l : Filter α} {f : α → Y} {y} (h : Law l f y)
    {g : Y → ℂ} (hg : QMorphAt g y) (z : g y = 0) :
    ∀ᶠ a in l, g (f a) = 0 := by
  let s := {y | QMorphAt g y}
  have : Fact (ZLC s) := ⟨zo_qmorphAt.zlc⟩
  have : Fact (Defined s) := ⟨defined_qmorphAt⟩
  have q := qmorph_restrict (s:=s) (fun _ hy => hy)
  have e := (h _ (q.morph.zo_nz.zk.compl.image morph_val)
    (q.defined_nz.compl.image qmorph_val)).mpr ⟨⟨y,hg⟩,not_not.mpr z,rfl⟩
  filter_upwards [e] with _ he
  obtain ⟨u,hu,eq⟩ := he
  rw [← eq]
  exact not_not.mp hu

/-- All functions regular at a center have Laurent behavior. -/
structure LaurentControl (u : D → X) (x : X) (g : D × ℂ → Y) (y : Y) : Prop where
  law : Law (rim u x) g y
  read (h : Y → ℂ) : QMorphAt h y → LeadingFamily u x (h ∘ g)

lemma Law.map {α} {l : Filter α} {f : α → X} {x} (h : Law l f x)
    {g : X → Y} (hg : QMorph g) : Law l (g ∘ f) (g x) :=
  fun _ k d => h _ (k.preimage hg.morph) (d.preimage hg)

lemma glaze {u : D → X} {x} [CManifold D] [NeBot (rim u x)] (hx : Wide x)
    {ι : Type} [Finite ι] {f : D × ℂ → ι → ℂ} (hf : ∀ i, RegularSeries u (fun z => f z i))
    {g : D × ℂ → Y} {r : Set ((ι → ℂ) × Y)}
    (k : ZK r) (d : Defined r) (uniq : ∀ a, {y | (a,y) ∈ r}.Subsingleton)
    (e : ∀ᶠ z in rim u x, (f z,g z) ∈ r) :
    ∃ y, LaurentControl u x g y := by
  have poly p := (RegularSeries.eval hf p).leadingFamily hx
  obtain ⟨a,y,b,le⟩ := jointLaw (fun p => (poly p).dichotomy) k d uniq e
  have w : Law (rim u x) g y := b.map qmorph_snd
  refine ⟨_,w,fun h t => ?_⟩
  by_cases z : h y = 0
  · exact .inl (w.eqZero t z)
  have hy : h y ∈ fld y := mem_fld_iff.mpr (fun σ hσ => by
    rw [← qconj_complex,t.qconj_apply,hσ])
  rw [fld_vec a] at le
  obtain ⟨p,q,eq⟩ := (IntermediateField.mem_adjoin_range_iff ..).mp (le hy)
  have ne : MvPolynomial.aeval a q ≠ 0 := fun n => z (by rw [eq,n,div_zero])
  have m r := (QMorph.aeval qmorph_fst.apply r).qmorphAt (a,y)
  have tr := b.eqZero (((m p).div (m q) ne).sub (t.comp_qmorph qmorph_snd)) (sub_eq_zero.mpr eq.symm)
  exact ((poly p).div (poly q)).congr (tr.mono fun _ h => sub_eq_zero.mp h)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
