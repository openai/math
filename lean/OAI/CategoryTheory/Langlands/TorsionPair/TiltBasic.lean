module

public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Torsion pairs

Standard orthogonality, closure under extensions, functoriality.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

/-- A torsion pair; `high` is the torsion class, `low` the torsion-free class. -/
structure TorsionPair (C : Ac) [Abel C] where
  high : C → Prop
  low : C → Prop
  orth {X Y : C} : high X → low Y → ∀ f : Mor X Y, f = 0
  high_iso {X Y : C} (e : IsoA X Y) : high X → high Y
  low_iso {X Y : C} (e : IsoA X Y) : low X → low Y
  part (X : C) : Sb X
  part_high (X : C) : high (part X).obj
  part_low (X : C) : low (part X).quot

namespace TorsionPair

variable {C : Ac} [Abel C] (s : TorsionPair C) {X Y Z : C}

theorem high_iff : s.high X ↔ ∀ Y, s.low Y → ∀ f : Mor X Y, f = 0 := by
  refine ⟨fun h _ => s.orth h, fun h => ?_⟩
  have e := (s.part X).short.exact.epic_iff.mpr (h _ (s.part_low X) _)
  exact s.high_iso ((s.part X).incl_monic.isIso e).iso (s.part_high X)

theorem low_iff : s.low Y ↔ ∀ X, s.high X → ∀ f : Mor X Y, f = 0 := by
  refine ⟨fun h _ hx => s.orth hx h, fun h => ?_⟩
  have m := (s.part Y).short.exact.monic_iff.mpr (h _ (s.part_high Y) _)
  exact s.low_iso (m.isIso (s.part Y).proj_epic).iso.symm (s.part_low Y)

theorem isIso_incl (h : s.high X) : (s.part X).incl.IsIso :=
  (s.part X).incl_monic.isIso <|
    (s.part X).short.exact.epic_iff.mpr (s.orth h (s.part_low X) _)

theorem high_zero : s.high 0 :=
  s.high_iff.mpr fun _ _ f => (IsZeroA.zero C).eq_from f

theorem low_zero : s.low 0 :=
  s.low_iff.mpr fun _ _ f => (IsZeroA.zero C).eq_to f

theorem high_epi {f : Mor X Y} (hf : f.Epic) (h : s.high X) : s.high Y := by
  refine s.high_iff.mpr fun _ h' g => hf.cancel.mp ?_
  rw [Mor.seq_zero]
  exact s.orth h h' _

theorem low_mono {f : Mor X Y} (hf : f.Monic) (h : s.low Y) : s.low X := by
  refine s.low_iff.mpr fun _ h' g => hf.cancel.mp ?_
  rw [Mor.zero_seq]
  exact s.orth h' h _

theorem high_extension {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g)
    (hX : s.high X) (hZ : s.high Z) : s.high Y := by
  refine s.high_iff.mpr fun _ h' p => ?_
  rw [← h.exact.seq_desc h.epic p (s.orth hX h' _),
    s.orth hZ h' (h.exact.desc _ _ _), Mor.seq_zero]

theorem low_extension {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g)
    (hX : s.low X) (hZ : s.low Z) : s.low Y := by
  refine s.low_iff.mpr fun _ h' p => ?_
  rw [← h.exact.lift_seq h.monic p (s.orth h' hZ _),
    s.orth h' hX (h.exact.lift _ _ _), Mor.zero_seq]

theorem range_le_part (f : Mor X Y) (h : s.high X) : f.range ≤ s.part Y := by
  have := s.orth h (s.part_low Y) (f ≫ₐ (s.part Y).proj)
  simpa using Mor.range_le_ker_iff.mpr this

theorem part_le_ker (f : Mor X Y) (h : s.low Y) : s.part X ≤ f.ker := by
  have := s.orth (s.part_high X) h ((s.part X).incl ≫ₐ f)
  simpa using Mor.range_le_ker_iff.mpr this

theorem eq_part {S : Sb X} (h : s.high S.obj) (h' : s.low S.quot) : S = s.part X :=
  le_antisymm (by simpa using s.range_le_part S.incl h)
    (by simpa using s.part_le_ker S.proj h')

def sub : FullSub C where
  mem := s.high
  zero := s.high_zero
  add := s.high_extension (bip.short_inl ..)

abbrev High := s.sub.cat

abbrev inc : AF s.High C := s.sub.incl

def positive : AF C C where
  obj X := (s.part X).obj
  map f := (s.part _).lift ((s.part _).incl ≫ₐ f) (s.range_le_part _ (s.part_high _))
  map_aid X := (s.part X).incl_monic.cancel.mp (by simp)
  map_seq {X Y Z} f g := (s.part Z).incl_monic.cancel.mp (by
    rw [Sb.lift_incl, Mor.seq_assoc, Sb.lift_incl, ← Mor.seq_assoc, ← Mor.seq_assoc,
      Sb.lift_incl])
  map_add {X Y} f g := (s.part Y).incl_monic.cancel.mp (by
    simp [Mor.seq_add, Mor.add_seq])

def pos : AF C s.High :=
  s.sub.lift s.positive s.part_high

/-- Counit; inclusion of the high part. -/
def into (X : C) : Mor (s.inc (s.pos X)) X := (s.part X).incl

theorem into_monic : (s.into X).Monic := (s.part X).incl_monic

theorem nat (f : Mor X Y) :
    s.inc.map (s.pos.map f) ≫ₐ s.into Y = s.into X ≫ₐ f :=
  Sb.lift_incl ..

def lift {W : s.High} (f : Mor (s.inc W) X) : Mor W (s.pos X) :=
  s.sub.liftMor ((s.part X).lift f (s.range_le_part f W.2))

@[simp] theorem lift_into {W : s.High} (f : Mor (s.inc W) X) :
    s.inc.map (s.lift f) ≫ₐ s.into X = f := Sb.lift_incl ..

def round (W : s.High) : IsoA (s.pos (s.inc W)) W :=
  s.sub.liftIso (s.isIso_incl W.2).iso

theorem nat_round {V W : s.High} (f : Mor V W) :
    s.pos.map (s.inc.map f) ≫ₐ (s.round W).hom = (s.round V).hom ≫ₐ f :=
  s.nat (s.inc.map f)

end TorsionPair
end OAI.CategoryTheory.Langlands
