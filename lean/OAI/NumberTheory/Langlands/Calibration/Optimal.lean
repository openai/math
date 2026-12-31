module

public import OAI.NumberTheory.Langlands.Calibration.Defs
public import OAI.NumberTheory.Langlands.Obs
public import OAI.NumberTheory.Langlands.ActionA.Measured
public import OAI.NumberTheory.Langlands.Law.Joint
public import OAI.NumberTheory.Langlands.ActionA.Internal
import OAI.NumberTheory.Langlands.Length.LengthBasic


/-!
# The PP optimum on a triangulated categorical shape

For cohomological arrows, the kernel bound can be checked on incoming
ranks. Similarly for cokernels with outgoing ranks.
-/

public section

namespace OAI.NumberTheory.Langlands.Calibration

open scoped Ac
open ActionA Law _root_.CategoryTheory

variable {C : TriCat.{0}} {A D : Ac.{0}} [Tensor A] [Abel D] [Measured D]
  {T : ActionA D A}

theorem cohom_pull_iff (T : ActionA D A) (F : AF C.ac D) :
    Cohomological (T.law.pull F) ↔ F.Cohom := by
  simp only [Cohomological, TLaw.pull_rk, TLaw.pull_mass, law_rk, law_mass]
  constructor
  · intro h _ _ _ f g t
    apply (len_faithful D).exact_of_rk_add _ (h t)
    rw [← F.map_seq]
    have : C.packMor f ≫ₐ C.packMor g = 0 := congrArg C.packMor t.comp
    rw [this, F.map_zero]
  · intro h _ _ _ f g t
    exact (len D).rk_add (h t)

-- Numerical identity for pulling back a range.
private theorem rk_desc (F : AF C.ac D) {X Y Z W : C.ac}
    (f : Mor X Y) (g : Mor Z Y) (k : Mor Y W)
    (zero : g ≫ₐ k = 0) (ex : ExactA (F.map g) (F.map k)) :
    (len D).rk (F.map (f ≫ₐ k)) + (len D).rk (F.map g) =
      (len D).rk (F.map (bip.desc f g)) := by
  have le : (F.map g).range ≤ (F.map (bip.desc f g)).range := by
    have := Mor.range_seq_le (F.map bip.inr) (F.map (bip.desc f g))
    rwa [← F.map_seq, bip.inr_desc] at this
  have ker : (F.map g).range = (F.map k).ker := ex.range
  rw [← (len D).rk_seq_add (F.map (bip.desc f g)) (F.map k), ← ker,
    inf_eq_right.mpr le, ← Length.rk, add_left_inj, ← F.map_seq]
  apply le_antisymm
  · have := (len D).rk_seq_le_right (F.map bip.inl) (F.map (bip.desc f g ≫ₐ k))
    rwa [← F.map_seq, bip.inl_desc_seq] at this
  · rw [show bip.desc f g ≫ₐ k = bip.fst ≫ₐ f ≫ₐ k by apply bip.ext_out <;> simp [zero]]
    rw [F.map_seq]
    exact (len D).rk_seq_le_right ..

section
variable {F : AF C.ac D} {X Y Z W : C.ac}

/-- Every PP condition is a kernel across the two cohomological functors. -/
theorem ppLen_out (co : F.Cohom) (T : ActionA D A) (f : Mor X Y) (g : Mor Z Y)
    (k : Mor Y W) (t : C.tri g.untri k.untri) :
    (T.law.pull F).ppLen f g = len D (F X) - (len D).rk (F.map (f ≫ₐ k)) := by
  have z : g ≫ₐ k = 0 := congrArg C.packMor t.comp
  rw [TLaw.ppLen, TLaw.pull_mass, TLaw.pull_rk, TLaw.pull_rk, law_mass, law_rk, law_rk,
    ← rk_desc F f g k z (co t)]
  ring

/-- And a range. -/
theorem ppLen_in (co : F.Cohom) (T : ActionA D A) (f : Mor X Y) (g : Mor Z Y)
    (k : Mor Y W) (t : C.tri g.untri k.untri)
    {U} (l : Mor U X) (u : C.tri l.untri (f ≫ₐ k).untri) :
    (T.law.pull F).ppLen f g = (len D).rk (F.map l) := by
  have e : ExactA (F.map l) (F.map (f ≫ₐ k)) := co u
  rw [ppLen_out co T f g k t, ← (len D).rk_add e, add_sub_cancel_right]

end

variable [Abel A] [Measured A] {S : ActionA C.ac A} {F G : ModFun S T}

/-- Nullity estimate in terms of PP bounds. -/
def Optimal (t : ModTrans F G) : Prop :=
  ∀ X r, KernelBound S (T.law.pull F) (T.law.pull G) X r →
    (len D).sb (t.app X).ker ≤ r

theorem Optimal.kernel_le {t : ModTrans F G}
    (h : Optimal t) (hf : F.toAF.Cohom) (hg : G.toAF.Cohom)
    {X r}
    (test : ∀ (a : A), 0 < len A a → ∀ {U} (f : Mor U (S X a)),
      (len D).rk (F.map f) ≤ (len D).rk (G.map f) + r * len A a) :
    (len D).sb (t.app X).ker ≤ r := by
  apply h
  intro a ha Y Z f g
  obtain ⟨_, k, t⟩ := C.cone g.untri
  obtain ⟨_, l, u⟩ := C.fiber (f ≫ₐ C.packMor k).untri
  rw [ppLen_in hf T f g (C.packMor k) t (C.packMor l) u,
    ppLen_in hg T f g (C.packMor k) t (C.packMor l) u]
  exact test a ha _

theorem Optimal.cokernel_le {t : ModTrans F G}
    (h : Optimal t) (m : T.IsMeasured)
    (hf : F.toAF.Cohom) (hg : G.toAF.Cohom)
    {X r}
    (test : ∀ (a : A), 0 < len A a → ∀ {U} (f : Mor (S X a) U),
      (len D).rk (G.map f) ≤ (len D).rk (F.map f) + r * len A a) :
    len D (t.app X).range.quot ≤ r := by
  suffices (len D).sb (t.app X).ker ≤ len D (F X) - len D (G X) + r by
    have e := (len D).sb_add_quot (t.app X).range
    rw [← Length.rk] at e
    linarith [(len D).ker_add_rk (t.app X)]
  apply h
  intro a ha Y Z f g
  obtain ⟨_, k, t⟩ := C.cone g.untri
  rw [ppLen_out hf T f g (C.packMor k) t, ppLen_out hg T f g (C.packMor k) t,
    ← (len D).iso (F.move X a), ← (len D).iso (G.move X a), m.len_mul, m.len_mul]
  linarith [test a ha (f ≫ₐ C.packMor k)]

end OAI.NumberTheory.Langlands.Calibration

namespace OAI.NumberTheory.Langlands.Calibration

open ActionA Law

variable {C : TriCat.{0}} {A D E : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Abel D] [Measured D] [Abel E] [Measured E]
  {S : ActionA C.ac A} {T : ActionA D A} {U : ActionA E A}

theorem exists_optimal [EnvelopeAPI] (join : JoinPrinciple A)
    (r : T.IsRealizable) (s : U.IsRealizable)
    (F : ModFun S T) (G : ModFun S U) :
    ∃ (H : Ac.{0}) (_ : Abel H) (_ : Measured H) (V : ActionA H A)
      (i : ModFun T V) (j : ModFun U V) (t : ModTrans (F.seq i) (G.seq j)),
      V.IsRealizable ∧
      (T.Coherent → U.Coherent → V.Coherent) ∧
      i.toAF.Scales 1 ∧ j.toAF.Scales 1 ∧ Optimal t := by
  obtain ⟨H, _, _, V, i, j, t, h, co, a, b, k⟩ := joint join r s F G
  refine ⟨H, _, _, V, i, j, t, h, co, a, b, fun X l hyp => (k X l).mpr ?_⟩
  rw [← ModFun.scales_pull a, ← ModFun.scales_pull b]
  exact hyp

theorem Probe.model [EnvelopeAPI] {w} (probe : Probe S w) :
    ∃ (H : Ac.{0}) (_ : Abel H) (_ : Measured H) (V : ActionA H A)
      (i : ModFun S V),
      V.IsRealizable ∧ (S.Coherent → V.Coherent) ∧
      i.toAF.Cohom ∧ ∀ X, len H (i.toAF.sample X) = w X := by
  obtain ⟨_, wit⟩ := probe.exists_witness
  obtain ⟨H, _, _, V, i, env, c⟩ := wit.compatible.envelope
  refine ⟨H, _, _, V, i, env.realizable, c, ?_, fun X => (env.mass _).trans (wit.mass X)⟩
  rw [← cohom_pull_iff V, env.pull]
  exact wit.cohom

end OAI.NumberTheory.Langlands.Calibration
