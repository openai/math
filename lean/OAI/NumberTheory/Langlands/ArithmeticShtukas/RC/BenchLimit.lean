module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Bench
public import OAI.NumberTheory.Langlands.AbelPi
public import OAI.NumberTheory.Langlands.FullSub.ModuleFullSub
public import OAI.NumberTheory.Langlands.LawEnvelope
public import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Ultralimit of admissible benches

Rather than form the whole ultraproduct and then prove admissibility,
we take a law limit followed by PP envelope.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.BenchLimit

open scoped Ac
open Law Filter Topology

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  {ι : Type} (b : ι → Bench K)

abbrev prod := Ac.pi (fun i => (b i).H)

def action : ActionA (prod b) K where
  obj X x := Ac.piObj (fun i => (b i).S (X i) x)
  map f g := Ac.piMor fun i => (b i).S.map (f.coord i) g
  map_aid _ _ := Mor.pi_ext fun i => (b i).S.map_aid ..
  map_seq _ _ _ _ := Mor.pi_ext fun i => (b i).S.map_seq ..
  add_map _ _ _ := Mor.pi_ext fun i => (b i).S.add_map ..
  map_add _ _ _ := Mor.pi_ext fun i => (b i).S.map_add ..
  assoc _ _ _ := Ac.piIso fun i => (b i).S.assoc ..
  unit _ := Ac.piIso fun i => (b i).S.unit ..
  assoc_nat _ _ _ := Mor.pi_ext fun i => (b i).S.assoc_nat ..
  unit_nat _ := Mor.pi_ext fun i => (b i).S.unit_nat ..

def bounded : FullSub (prod b) where
  mem X := ∃ C : ℝ, ∀ i, len _ (X i) ≤ C
  zero := ⟨0, fun _ => (Length.zero _).le⟩
  add := by
    rintro X Y ⟨c,h⟩ ⟨d,k⟩
    exact ⟨c+d, fun i => ((len _).bip (X i) (Y i)).le.trans (add_le_add (h i) (k i))⟩

abbrev shape := (bounded b).cat

def S : ActionA (shape b) K :=
  (bounded b).action (action b) (by
    rintro X ⟨c,h⟩ x
    exact ⟨c * len K x, fun i => ((b i).meas.len_mul (X i) x).le.trans
      (mul_le_mul_of_nonneg_right (h i) ((len _).nonneg _))⟩)

theorem coherent : (S b).Coherent := by
  exact ⟨fun _ _ _ _ => Mor.pi_ext fun i => (b i).coherent.pentagon ..,
    fun _ _ => Mor.pi_ext fun i => (b i).coherent.triangle ..⟩

def eval (i) : (S b).ModFun (b i).S where
  toAF := (bounded b).incl.seq (Ac.eval _ i)
  move _ _ := IsoA.refl _
  natural _ _ := (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  unit _ := Mor.aid_seq _
  assoc _ _ _ := by
    erw [IsoA.refl_hom, IsoA.refl_hom, IsoA.refl_hom,
      Mor.aid_seq, Mor.seq_aid, BiAF.map_aid, Mor.aid_seq]
    try rfl


private theorem rank_limit (U : Ultrafilter ι) {X Y : shape b} (f : Mor X Y) :
    ∃ r, Tendsto (fun i => (len _).rk ((eval b i).map f)) U (𝓝 r) := by
  obtain ⟨c,h⟩ := X.2
  obtain ⟨r,-,k⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc (a := 0) (b := c)) (U.map fun i => (len _).rk ((eval b i).map f))
    (by
      rw [le_principal_iff]
      change ∀ᶠ i in (U : Filter ι), (len _).rk ((eval b i).map f) ∈ Set.Icc 0 c
      exact .of_forall fun i => ⟨(len _).rk_nonneg _, ((len _).rk_le_src _).trans (h i)⟩)
  exact ⟨r,k⟩

variable [TensorMeasured K] {A : Ac.{0}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
  [EnvelopeAPI] [Calc]

/-- Exact limit envelope. -/
theorem limit (U : Ultrafilter ι)
    {j : TFun A K} (hj : j.ArrowCofinal) (ha : ∀ i, Admits j (b i)) :
    ∃ (c : Bench K), Admits j c ∧ ∃ F : (S b).ModFun c.S,
      ∀ {X Y} (f : Mor X Y),
        Tendsto (fun i => (len _).rk ((eval b i).map f)) U
          (𝓝 ((len _).rk (F.map f))) := by
  let T := (S b).restrict j
  let L (i : ι) := ((b i).S.restrict j).law.pull (eval b i).toAF
  have h i : Compatible T (L i) :=
    (ActionA.IsRealizable.compatible (ha i)).modFun ((eval b i).restrict j)
  have rk i {X Y} (f : Mor X Y) : (L i).rk f = (len _).rk ((eval b i).map f) :=
    ActionA.law_rk _ _
  have ha' (t : Test (shape b) A) : ∃ r, Tendsto (fun i => L i t) U (𝓝 r) := by
    simp_rw [(h _).balanced t, rk]
    exact rank_limit b U _
  choose l hl using ha'
  have hlim : Compatible T l :=
    (isClosed_compatible T).mem_of_tendsto (tendsto_pi_nhds.mpr hl) (.of_forall h)
  obtain ⟨D, _, _, S', F, e, m, g⟩ := hlim.envelopeRestrict hj
  refine ⟨⟨D,S',g (coherent b),m⟩,e.realizable,F,?_⟩
  intro X Y f
  have he : (len D).rk (F.map f) = TLaw.rk l f := e.rk f
  change Tendsto _ _ (𝓝 ((len D).rk (F.map f)))
  simp_rw [← rk,he]
  exact hl _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.BenchLimit
