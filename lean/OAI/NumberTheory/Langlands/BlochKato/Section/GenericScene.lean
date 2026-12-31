module

public import OAI.NumberTheory.Langlands.SquareHeat
public import OAI.NumberTheory.Langlands.BlochKato.Section.External
public import OAI.NumberTheory.Langlands.BlochKato.Section.Gates
public import OAI.NumberTheory.Langlands.BlochKato.Section.Symmetry

/-!
# Nominal and gate structure on generic sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Combinatorics.Langlands

open ArithmeticIntersections.Packet Mark

variable {D : DivSys} {F : Fam D} [Scene F]

namespace Fam

instance : MulAction Sym F.Generic where
  smul g := (F.ren g).generic
  one_smul x := by
    change (F.ren 1).generic x = _
    rw [map_one, FamSym.generic_one]
  mul_smul g h x := by
    change (F.ren (g*h)).generic x = _
    rw [map_mul, FamSym.generic_mul]
    rfl

instance : RankAction Sym F.Generic where
  mono g := (F.ren g).generic.monotone
  rk_smul g := (F.ren g).rk_generic

theorem smul_eq_generic_ren (g : Sym) (x : F.Generic) :
    g • x = (F.ren g).generic x := rfl

@[simp] theorem sym_gen (g : Sym) (x) : g • F.gen x = F.gen (g • x) :=
  (F.ren g).generic_gen x

@[simp] theorem sym_rep (g : Sym) (x) : g • F.rep x = F.rep (g • x) :=
  (F.ren g).rep x

instance : MulAction Sym F.Model where
  smul g := (F.ren g).model
  one_smul x := by
    change (F.ren 1).model x = _
    rw [map_one, FamSym.model_one]
  mul_smul g h x := by
    change (F.ren (g*h)).model x = _
    rw [map_mul, FamSym.model_mul]
    rfl

theorem smul_eq_model_ren (g : Sym) (x : F.Model) :
    g • x = (F.ren g).model x := rfl

@[simp] theorem val_sym (g : Sym) (x : F.Model) : (g • x).val = g • x.val := rfl

@[simp] theorem sym_free (g : Sym) : g • F.free = F.free := (F.ren g).model_free

variable [Gates F]

instance : MulAction Circuit F.Generic where
  smul g := (F.gate g).generic
  one_smul x := by
    change (F.gate 1).generic x = _
    rw [map_one, FamSym.generic_one]
  mul_smul g h x := by
    change (F.gate (g*h)).generic x = _
    rw [map_mul, FamSym.generic_mul]
    rfl

instance : RankAction Circuit F.Generic where
  mono g := (F.gate g).generic.monotone
  rk_smul g := (F.gate g).rk_generic

theorem smul_eq_generic_gate (g : Circuit) (x : F.Generic) :
    g • x = (F.gate g).generic x := rfl

@[simp] theorem circuit_gen (g : Circuit) (x) : g • F.gen x = F.gen (g • x) :=
  (F.gate g).generic_gen x

@[simp] theorem circuit_rep (g : Circuit) (x) : g • F.rep x = F.rep (g • x) :=
  (F.gate g).rep x

instance : MulAction Circuit F.Model where
  smul g := (F.gate g).model
  one_smul x := by
    change (F.gate 1).model x = _
    rw [map_one, FamSym.model_one]
  mul_smul g h x := by
    change (F.gate (g*h)).model x = _
    rw [map_mul, FamSym.model_mul]
    rfl

theorem smul_eq_model_gate (g : Circuit) (x : F.Model) :
    g • x = (F.gate g).model x := rfl

@[simp] theorem val_circuit (g : Circuit) (x : F.Model) : (g • x).val = g • x.val := rfl

@[simp] theorem circuit_free (g : Circuit) : g • F.free = F.free := (F.gate g).model_free

instance : Compatible F.Generic where
  conj g c d h := by
    have cg := (RankAction.isometry F.Generic g).continuous
    have cc := (RankAction.isometry F.Generic c).continuous
    have cd := (RankAction.isometry F.Generic d).continuous
    intro x
    exact F.dense_gen.induction_on x (isClosed_eq (cg.comp cc) (cd.comp cg))
      (fun y => by simp [Compatible.conj g c d h])
  rename s hs hm g hg c h := by
    have cg := (RankAction.isometry F.Generic g).continuous
    have cc := (RankAction.isometry F.Generic c).continuous
    intro x
    exact F.dense_gen.induction_on x (isClosed_eq cg cc)
      (fun y => by simp [Compatible.rename s hs hm g hg c h])

instance : Compatible F.Model where
  conj g c d h _ := Model.ext (Compatible.conj g c d h _)
  rename s hs hm g hg c h _ := Model.ext (Compatible.rename s hs hm g hg c h _)

omit [Gates F] in
theorem Localized.model (h : F.Localized) (M : F.Model) : Supported M := by
  obtain ⟨s,hs,hm⟩ := h M.val
  exact ⟨s,hs,fun g hg => Model.ext (hm g hg)⟩

theorem Localized.nominal_model (h : F.Localized) : Nominal F.Model := by
  intro M
  obtain ⟨s,hs,hm,hc⟩ := h.nominal M.val
  exact ⟨s,hs,fun g hg => Model.ext (hm g hg),fun c hc' => Model.ext (hc c hc')⟩

open _root_.Filter _root_.Topology

omit [Gates F] in
private theorem localSeq (h : F.Localized) (x : F.Generic) :
    ∃ s, Local s ∧ ∃ f : ℕ → F, (∀ n, Supports s (f n)) ∧
      Tendsto (F.gen ∘ f) atTop (𝓝 x) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (F.dense_gen x)
  choose f hf using hu
  choose s hs hm using fun n => h (f n)
  exact ⟨_, Local.iUnion_countable hs, f, fun n => (hm n).mono (Set.subset_iUnion _ _),
    by simpa [show F.gen ∘ f = u from funext hf]⟩

omit [Gates F] in
private theorem suppLim {s : Set Wire} {f : ℕ → F} {x : F.Generic}
    (hf : ∀ n, Supports s (f n)) (ht : Tendsto (F.gen ∘ f) atTop (𝓝 x)) :
    Supports s x := by
  intro g hg
  exact tendsto_nhds_unique ((RankAction.isometry F.Generic g).continuous.continuousAt.tendsto.comp ht)
    (ht.congr fun n => by simp [hf n g hg])

omit [Gates F] in
theorem Localized.generic (h : F.Localized) (x : F.Generic) : Supported x := by
  obtain ⟨s,hs,f,hf,ht⟩ := localSeq h x
  exact ⟨s,hs,suppLim hf ht⟩

theorem Localized.nominal_generic (h : F.Localized) : Nominal F.Generic := by
  intro x
  obtain ⟨s,hs,f,hf,ht⟩ := localSeq h x
  refine ⟨s,hs,suppLim hf ht,fun c hc => ?_⟩
  have hfix n := (holds_of_supports F _ hs (hf n)).2 c hc
  exact tendsto_nhds_unique ((RankAction.isometry F.Generic c).continuous.continuousAt.tendsto.comp ht)
    (ht.congr fun n => by simp [hfix])

end Fam

namespace External

variable {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E]
variable (e : External F E)

/-- No generic loss on external coefficients. -/
def Exact : Prop := ∀ x, rk (F.gen (e.inc x)) = rk x

def rankHom (h : e.Exact) : RankHom E F.Generic where
  toFun x := F.gen (e.inc x)
  map_top' := by simp
  map_bot' := by simp
  map_sup' _ _ := by simp
  map_inf' _ _ := by simp
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' _ := by rw [h, one_mul]

variable (h : e.Exact)

@[simp] theorem rankHom_scale : (e.rankHom h).scale = 1 := rfl
theorem rankHom_apply (x) : e.rankHom h x = F.gen (e.inc x) := rfl

theorem actual_rankHom (x) : F.Actual (e.rankHom h x) := F.actual_gen _

theorem rankHom_sym (g : Sym) (x) : e.rankHom h (g • x) = g • e.rankHom h x := by
  simp [rankHom_apply, e.inc_smul]

variable [Gates F] [MulAction Circuit E]
variable (hc : ∀ (c : Circuit) x, e.inc (c • x) = c • e.inc x)
include hc

theorem rankHom_circuit (c : Circuit) (x) :
    e.rankHom h (c • x) = c • e.rankHom h x := by
  simp [rankHom_apply, hc]

theorem heat_map [RankAction Sym E] [RankAction Circuit E] [CutOK E]
    {H : Heat E} (hH : H.Law) :
    (H.map (e.rankHom h)).Law :=
  hH.map _ (e.rankHom_sym h) (e.rankHom_circuit h hc)

end External

end OAI.NumberTheory.Langlands.BlochKato.Section
