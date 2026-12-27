module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Finale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Shuffle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.RuleMaker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Regulator
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Workshop
import OAI.NumberTheory.BirchSwinnertonDyer.Polarization

/-!
# The rank-one test site
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor BSDSpec.P8.VII
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

open Law BSDSpec.P8.Law GS GS.Var

variable {A : AV ℚ} {p q : Nat.Primes}

lemma gram {W : BiLine A.spec A.spec} (hw : Stripe W) :
    ∃ s : GramPol A, s.P.spec = W := by
  obtain ⟨P,rfl⟩ := Biext.spec_surjective W
  obtain ⟨d,L,z,a,c⟩ := hw.principal
  obtain ⟨M,m⟩ := L.exists_models
  exact ⟨⟨P,P.spec_isDuality.mp d,M,m.ample.mp a,m.symmetric.mp z,
    (m.induced P (𝟙 _)).mp c⟩,rfl⟩

lemma gram_symm (s : GramPol A) :
    s.P.IsAdjoint s.P.flip (𝟙 _) (𝟙 _) := by
  rw [Biext.isAdjoint_iff]
  change s.P.line.cl = swapCls _ _ s.P.line.cl
  rw [s.cross, swap_cross]

structure Site (A : AV ℚ) (p : Nat.Primes) : Prop where
  odd : Odd p.val
  scalar : Scalar A p
  tame : A.ComponentUnit p.val
  sha : NoP A.Sha p

namespace Site

variable (h : Site A p)
include h

lemma negative (s : GramPol A) :
    ∃ P : Biext A.toGS A.toGS, P.linear = -s.P.linear ∧ Ground P p := by
  obtain ⟨P,e⟩ := Biext.linear_surjective A A (-s.P.linear)
  refine ⟨P,e,h.odd,?_,?_,h.tame,h.sha,h.scalar⟩
  · rw [P.isDuality_iff,e]
    exact ⟨-inv s.P.linear, by simp⟩
  · have g := gram_symm s
    rw [Biext.isAdjoint_id_iff,Biext.linear_flip] at g ⊢
    rw [e,AV.tHom_neg,← g]

lemma contest (s : GramPol A) (dim : 0 < A.dim) (rk : A.rank = 1)
    {y : A.pts ℚ} (hy : Leader y) :
    Nonempty (Contest A p (Modn.mk p.val y)) := by
  obtain ⟨P,e,g⟩ := h.negative s
  obtain ⟨t,r⟩ := g.rules
  refine ⟨⟨P,g,dim,rk,?_,t,r⟩⟩
  intro van
  have : Nontrivial (A.ShortMW p.val) := Module.nontrivial_of_finrank_pos
    (by rw [g.rank, rk]; decide)
  obtain ⟨x,hx⟩ := exists_ne (0 : A.ShortMW p.val)
  obtain ⟨x,rfl⟩ := Modn.mk_surjective _ x
  obtain ⟨n,rfl⟩ : x ∈ AddSubgroup.zmultiples y := hy.symm ▸ AddSubgroup.mem_top _
  exact hx (by rw [map_zsmul,van,smul_zero])

omit h in
private lemma morph (M : BiLine A.spec A.spec) (R P : Biext A.toGS A.toGS)
    (e : P.linear = -R.linear) (m : ℤ)
    (a : Nonempty (M.Morphism R.spec (𝟙 _) (-m • 𝟙 _))) :
    Nonempty (M.Morphism P.spec (𝟙 _) (m • 𝟙 _)) := by
  obtain ⟨M,rfl⟩ := Biext.spec_surjective M
  have b : Nonempty (M.Morphism R (𝟙 _) (-m • 𝟙 _)) := a.map Biext.Morphism.ofSpec
  suffices Nonempty (M.Morphism P (𝟙 _) (m • 𝟙 _)) from this.map Biext.Morphism.spec
  rw [Biext.morphism_id_left_iff,Biext.isAdjoint_iff_linear] at b ⊢
  simpa [e] using b

omit h in
private lemma basis {y : A.pts ℚ} (hy : Leader y) (rk : A.rank = 1) :
    BasisModTorsion (fun _ : Fin 1 => y) := by
  let v : Fin 1 → Grid A := fun _ => project y
  have li : LinearIndependent ℤ v := linearIndependent_unique_iff.mpr (hy.ne rk)
  have sp : ⊤ ≤ Submodule.span ℤ (range v) := by
    intro x _
    obtain ⟨n,rfl⟩ := hy.spans x
    exact Submodule.smul_mem _ n (Submodule.subset_span ⟨0,rfl⟩)
  exact ⟨Module.Basis.mk li sp, fun _ => Module.Basis.mk_apply ..⟩

lemma readout (J : Points ℚ) (F : Type) [Field F] [NumberField F]
    (I : Nat.Primes → ℕ)
    (req : ∀ q ∈ arena J F p, q ∈ eligible A.spec p ∧ (¬ p.val ∣ I q ↔ Minimal A.spec p q)) :
    Readout J F p A.spec I := by
  intro W y m hw hy hm
  obtain ⟨s,rfl⟩ := gram hw
  have z := (liftWorkshop _ hw.av).2 s.P.spec 1 (fun _ => y) (-m)
  constructor
  · intro kill
    have k := (A.spec_killsComponents_iff m).mp kill
    obtain ⟨C,c,n,e⟩ := z.1 ((Biext.spec_symmetric ..).mpr (gram_symm s))
      ((A.spec_killsComponents_iff _).mpr (k.of_dvd (dvd_neg.mpr dvd_rfl)))
    exact ⟨C,c,n,fun q hq => e q (req q hq).1.1⟩
  intro C hc
  constructor
  · intro l hl
    simpa [hw.height y hy] using z.2 C hc l hl 0 0
  · obtain ⟨P,e,g⟩ := h.negative s
    intro q hq hg
    obtain ⟨eqv,a⟩ := req q hq
    exact (g.pass _ (basis (A := A) hy hw.rank) _ hm _
      ⟨hc.1, morph _ _ _ e _ hc.2⟩ q eqv hg).trans a.symm

end Site

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
