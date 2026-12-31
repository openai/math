module

public import OAI.NumberTheory.Langlands.AF.Frame
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.MorMetric

noncomputable section

/-!
# Transporting subobjects in frames
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C : Ac} {D : Ac} [Abel C] [Abel D] (F : AF C D)
  {X Y : C} {X' Y' : D}
  (i : IsoA (F X) X') (j : IsoA (F Y) Y')

def atSub (S : Sb X) : Sb X' := i.hom.push (F.sub S)

@[simp] theorem atSub_refl (S : Sb X) :
    F.atSub (.refl _) S = F.sub S :=
  Mor.aid_push _

theorem atSub_trans (e : IsoA X' Y') (S : Sb X) :
    F.atSub (i.trans e) S = e.hom.push (F.atSub i S) :=
  Mor.seq_push ..

@[simp] theorem atSub_bot : F.atSub i ⊥ = ⊥ := by simp [atSub]

@[simp] theorem atSub_top : F.atSub i ⊤ = ⊤ := by
  simp [atSub,i.hom_epic.range]

variable {F}

theorem Faithful.atSub_le_iff (h : F.Faithful) (S T : Sb X) :
    F.atSub i S ≤ F.atSub i T ↔ S ≤ T :=
  i.hom_monic.push_le_push.trans h.sub_le_sub

theorem Faithful.atSub_injective (h : F.Faithful) : Function.Injective (F.atSub i) :=
  i.sub.injective.comp h.sub_injective

namespace Exact

variable (h : F.Exact) (i : IsoA (F X) X') (j : IsoA (F Y) Y')
include h

theorem atSub_sup (S T : Sb X) :
    F.atSub i (S ⊔ T) = F.atSub i S ⊔ F.atSub i T := by
  simp only [atSub, h.sub_sup, Mor.push_sup]

theorem atSub_inf (S T : Sb X) :
    F.atSub i (S ⊓ T) = F.atSub i S ⊓ F.atSub i T := by
  simp only [atSub, h.sub_inf, i.hom_monic.push_inf]

theorem atSub_push (f : Mor X Y) (S : Sb X) :
    F.atSub j (f.push S) = (F.atMor i j f).push (F.atSub i S) := by
  rw [atSub, atSub, h.sub_push, ← Mor.seq_push, ← Mor.seq_push,
    ← ((F.atMor_eq_iff i j).mp (Eq.refl (F.atMor i j f)))]

theorem atSub_pull (f : Mor X Y) (T : Sb Y) :
    F.atSub i (f.pull T) = (F.atMor i j f).pull (F.atSub j T) := by
  rw [atSub, atSub, h.sub_pull, i.push_eq_pull, j.push_eq_pull,
    ← Mor.seq_pull, ← Mor.seq_pull]
  simp [atMor]

theorem atSub_range (f : Mor X Y) :
    F.atSub j f.range = (F.atMor i j f).range := by
  simpa using h.atSub_push i j f ⊤

theorem atSub_ker (f : Mor X Y) :
    F.atSub i f.ker = (F.atMor i j f).ker := by
  simpa using h.atSub_pull i j f ⊥

theorem atSub_prod (S : Sb X) (T : Sb Y) :
    F.atSub (F.bipFrame i j) (S.prod T) = (F.atSub i S).prod (F.atSub j T) := by
  rw [Sb.prod, h.atSub_inf, h.atSub_pull _ i, h.atSub_pull _ j, atMor_fst, atMor_snd]
  rfl

theorem atSub_graph (f : Mor X Y) :
    F.atSub (F.bipFrame i j) f.graph = (F.atMor i j f).graph := by
  rw [← bip.range_graph, h.atSub_range i, atMor_lift, atMor_aid, bip.range_graph]

end Exact
end OAI.NumberTheory.Langlands.AF

end

/-!
## Effect on graphs
-/

public section

namespace OAI.NumberTheory.Langlands.AF

variable {C : Ac} {D : Ac} [Abel C] [Abel D] {F : AF C D}
  {X Y : C} {X' Y' : D}

theorem Exact.isGraph_atSub_iff (h : F.Exact) (hf : F.Faithful)
    (i : IsoA (F X) X') (j : IsoA (F Y) Y') (S : Sb (bip X Y)) :
    (F.atSub (F.bipFrame i j) S).IsGraph ↔ S.IsGraph := by
  rw [Sb.isGraph_iff, Sb.isGraph_iff]
  symm
  rw [← (hf.atSub_injective i).eq_iff,
    ← (hf.atSub_injective (F.bipFrame i j)).eq_iff,
    h.atSub_push (F.bipFrame i j), h.atSub_inf, h.atSub_ker _ i, atMor_fst,
    atSub_top, atSub_bot]

end OAI.NumberTheory.Langlands.AF
