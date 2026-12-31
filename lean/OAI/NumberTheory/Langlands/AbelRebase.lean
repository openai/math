module

public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
public import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Transport of subobjects to identified images
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D E : Ac} [Abel C] [Abel D] [Abel E]
  (F : AF C D) {X Y : C} {X' Y' : D}

/-- Transport U through the functor, then through an iso. -/
def rebase (e : IsoA (F X) X') (U : Sb X) : Sb X' := e.hom.push (F.sub U)

variable (e : IsoA (F X) X')

theorem rebase_bot : F.rebase e ⊥ = ⊥ := by simp [rebase]

theorem rebase_top : F.rebase e ⊤ = ⊤ := by
  rw [rebase, sub_top, Mor.push_top, e.hom_epic.range]

theorem rebase_mono : Monotone (F.rebase e) :=
  e.hom.push_mono.comp F.sub_mono

theorem rebase_refl (U : Sb X) : F.rebase (.refl _) U = F.sub U :=
  Mor.aid_push _

theorem rebase_trans (f : IsoA X' Y') (U : Sb X) :
    F.rebase (e.trans f) U = f.hom.push (F.rebase e U) :=
  Mor.seq_push ..

variable {F}

theorem Faithful.rebase_le (h : F.Faithful) {U V : Sb X} :
    F.rebase e U ≤ F.rebase e V ↔ U ≤ V :=
  e.hom_monic.push_le_push.trans h.sub_le_sub

namespace Exact

theorem rebase_sup (h : F.Exact) (U V : Sb X) :
    F.rebase e (U ⊔ V) = F.rebase e U ⊔ F.rebase e V := by
  simp only [rebase, h.sub_sup, Mor.push_sup]

theorem rebase_inf (h : F.Exact) (U V : Sb X) :
    F.rebase e (U ⊓ V) = F.rebase e U ⊓ F.rebase e V := by
  simp only [rebase, h.sub_inf, e.hom_monic.push_inf]

theorem rebase_seq (h : F.Exact) (G : AF D E) {X'' : E} (e' : IsoA (G X') X'') (U : Sb X) :
    (F.seq G).rebase ((G.iso e).trans e') U = G.rebase e' (F.rebase e U) := by
  rw [rebase_trans, rebase, rebase, rebase, G.sub_push_of_monic e.hom_monic, h.seq_sub]
  rfl

variable {e} {e' : IsoA (F Y) Y'} {f : Mor X Y} {g : Mor X' Y'}

theorem rebase_push (h : F.Exact)
    (sq : F.map f ≫ₐ e'.hom = e.hom ≫ₐ g) (U : Sb X) :
    F.rebase e' (f.push U) = g.push (F.rebase e U) := by
  rw [rebase, rebase, h.sub_push, ← Mor.seq_push, sq, Mor.seq_push]

theorem rebase_pull (h : F.Exact)
    (sq : F.map f ≫ₐ e'.hom = e.hom ≫ₐ g) (V : Sb Y) :
    F.rebase e (f.pull V) = g.pull (F.rebase e' V) := by
  apply e.hom_epic.pull_injective
  rw [rebase, rebase, h.sub_pull, e.hom_monic.pull_push, ← Mor.seq_pull,
    ← sq, Mor.seq_pull, e'.hom_monic.pull_push]

theorem rebase_range (h : F.Exact)
    (sq : F.map f ≫ₐ e'.hom = e.hom ≫ₐ g) :
    F.rebase e' f.range = g.range := by
  rw [← Mor.push_top, h.rebase_push sq, rebase_top, Mor.push_top]

theorem rebase_ker (h : F.Exact)
    (sq : F.map f ≫ₐ e'.hom = e.hom ≫ₐ g) :
    F.rebase e f.ker = g.ker := by
  rw [← Mor.pull_bot, h.rebase_pull sq, rebase_bot, Mor.pull_bot]

end Exact

variable {e} {F' : AF C D} {e' : IsoA (F' X) Y'} {f : Mor X' Y'}

theorem sends_rebase (p : AT F F')
    (sq : p.app X ≫ₐ e'.hom = e.hom ≫ₐ f) (U : Sb X) :
    f.Sends (F.rebase e U) (F'.rebase e' U) := by
  rw [Mor.sends_iff_push, rebase, rebase, ← Mor.seq_push, ← sq, Mor.seq_push]
  exact e'.hom.push_mono (Mor.sends_iff_push.mp (p.sends_sub U))

theorem push_rebase (p : AT F F')
    (sq : p.app X ≫ₐ e'.hom = e.hom ≫ₐ f) (he : ∀ Z, (p.app Z).Epic) (U : Sb X) :
    f.push (F.rebase e U) = F'.rebase e' U := by
  rw [rebase, rebase, ← Mor.seq_push, ← sq, Mor.seq_push, p.push_sub U (he _)]

namespace Scales

variable [Measured C] [Measured D] {r : ℝ} (e)

include e in
theorem rebase_len (h : F.Scales r) : len D X' = r * len C X :=
  ((len D).iso e).symm.trans (h.len_mul _)

theorem rebase_sb (h : F.Scales r) (U : Sb X) :
    (len D).sb (F.rebase e U) = r * (len C).sb U :=
  ((len D).sb_push_monic e.hom_monic _).trans (h.sb_mul _)

end Scales

end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.AT

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {F G : AF C D} (p : AT F G) {X : C}

theorem push_sub_eq (U : Sb X) :
    (p.app X).push (F.sub U) = (G.map U.incl).push (p.app U.obj).range := by
  rw [AF.sub, ← Mor.range_seq, p.natural, Mor.range_seq]

variable {M : Type*} [AddCommMonoid M] [PartialOrder M]

theorem sb_push_sub (ℓ : Length D M) (h : G.Exact) (U : Sb X) :
    ℓ.sb ((p.app X).push (F.sub U)) = ℓ.rk (p.app U.obj) := by
  rw [p.push_sub_eq, ℓ.sb_push_monic (h.map_monic U.incl_monic)]
  rfl

theorem sb_push_rebase (ℓ : Length D M) (h : G.Exact)
    {Y Z : D} {e : IsoA (F X) Y} {e' : IsoA (G X) Z} {f : Mor Y Z}
    (sq : p.app X ≫ₐ e'.hom = e.hom ≫ₐ f) (U : Sb X) :
    ℓ.sb (f.push (F.rebase e U)) = ℓ.rk (p.app U.obj) := by
  rw [AF.rebase, ← Mor.seq_push, ← sq, Mor.seq_push,
    ℓ.sb_push_monic e'.hom_monic, p.sb_push_sub ℓ h]

variable (e : AT F F)

/-- Length projected onto a summand of an exact functor. -/
def projLength (ℓ : Length D M) (h : F.Exact)
    (he : ∀ X, (e.app X).Idem) : Length C M where
  toFun X := ℓ.rk (e.app X)
  zero := by
    have hz : aid (F 0) = 0 := F.map_isZero (IsZeroA.zero _)
    rw [← Mor.aid_seq (e.app 0), hz, Mor.zero_seq, Length.rk_zero]
  nonneg _ := ℓ.rk_nonneg _
  add {X Y Z f g} s := by
    have t := h s
    rw [← ℓ.rk_seq_add _ (F.map g), ← e.natural g, ℓ.rk_epic_seq t.epic,
      ← t.exact.range, ← h.sub_range f, inf_comm,
      ← (he Y).push_eq (e.sends_sub f.range), h.sub_range, ← Mor.range_seq,
      ← Length.rk, e.natural f, ℓ.rk_seq_monic _ t.monic, add_comm]

variable (ℓ : Length D M) (h : F.Exact) (he : ∀ X, (e.app X).Idem)

theorem projLength_apply (X) : e.projLength ℓ h he X = ℓ.rk (e.app X) := rfl

theorem projLength_sb (U : Sb X) :
    (e.projLength ℓ h he).sb U = ℓ.sb ((e.app X).push (F.sub U)) :=
  (e.sb_push_sub ℓ h U).symm

theorem projLength_rk {Y} (f : Mor X Y) :
    (e.projLength ℓ h he).rk f = ℓ.rk (F.map f ≫ₐ e.app Y) := by
  rw [Length.rk, projLength_sb, h.sub_range, ← Mor.range_seq]; rfl

theorem projLength_sb_rebase {Y Z : D} {a : IsoA (F X) Y} {b : IsoA (F X) Z} {f : Mor Y Z}
    (sq : e.app X ≫ₐ b.hom = a.hom ≫ₐ f) (U : Sb X) :
    (e.projLength ℓ h he).sb U = ℓ.sb (f.push (F.rebase a U)) :=
  (e.sb_push_rebase ℓ h sq U).symm

end OAI.NumberTheory.Langlands.AT
