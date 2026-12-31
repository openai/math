module

public import OAI.NumberTheory.Langlands.BF
public import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Bound on a bounded arrow

`BF.Bound f t` says that the map multiplied by a uniformizer of
depth t is integral. This also makes sense for negative t.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace BF

variable {C : Ac} [Abel C] [Tau C]
variable {A B : FB C}
variable {D : FB C} {s t : ℝ}

def Bound (f : Mor (bd C A) (bd C B)) (t : ℝ) : Prop :=
  ∃ u, (bd C).map u = f ≫ₐ (tauIso t _).hom

theorem exists_bound (f : Mor (bd C A) (bd C B)) : ∃ t, Bound f t := by
  obtain ⟨t, u, h⟩ := bounded f
  exact ⟨t, u, BF.ext fun x => by simp [h]⟩

theorem bound_bd (u : Mor A B) : Bound ((bd C).map u) 0 := ⟨u, by simp⟩

theorem bound_aid (A : FB C) : Bound (aid (bd C A)) 0 := bound_bd (aid A)

theorem bound_zero (A B : FB C) (t : ℝ) :
    Bound (0 : Mor (bd C A) (bd C B)) t :=
  ⟨0, by simp⟩

variable {f g : Mor (bd C A) (bd C B)}

def Bound.lift (hf : Bound f t) : Mor A B := hf.choose

theorem Bound.bd_lift (hf : Bound f t) :
    (bd C).map hf.lift = f ≫ₐ (tauIso t _).hom := hf.choose_spec

theorem Bound.lift_eq (hf : Bound f t) (u : Mor A B) :
    hf.lift = u ↔ (bd C).map u = f ≫ₐ (tauIso t _).hom := by
  rw [← hf.bd_lift, bd_faithful.eq_iff, eq_comm]

theorem Bound.recover (hf : Bound f t) :
    (bd C).map hf.lift ≫ₐ (tauIso t _).inv = f := by rw [hf.bd_lift]; simp

theorem Bound.mono (hf : Bound f s) (h : s ≤ t) : Bound f t := by
  refine ⟨hf.lift ≫ₐ tau (t-s) B, ?_⟩
  rw [AF.map_seq, bd_tau, hf.bd_lift, Mor.seq_assoc,
    ← tauIso_hom (sub_nonneg.mpr h), ← IsoA.trans_hom, ← tauIso_add, add_sub_cancel]

theorem exists_bound_ge (f : Mor (bd C A) (bd C B)) (t : ℝ) :
    ∃ s ≥ t, Bound f s :=
  (exists_bound f).elim fun s h => ⟨max s t, le_max_right .., h.mono (le_max_left ..)⟩

theorem Bound.seq {g : Mor (bd C B) (bd C D)}
    (hf : Bound f s) (hg : Bound g t) : Bound (f ≫ₐ g) (s+t) :=
  ⟨hf.lift ≫ₐ hg.lift, by
    rw [AF.map_seq, hf.bd_lift, hg.bd_lift, Mor.seq_assoc, raₐ% (tauIso_nat s g),
      tauIso_add, IsoA.trans_hom, Mor.seq_assoc]⟩

theorem Bound.add (hf : Bound f t) (hg : Bound g t) : Bound (f + g) t :=
  ⟨hf.lift + hg.lift, by rw [AF.map_add, hf.bd_lift, hg.bd_lift, Mor.add_seq]⟩

theorem Bound.neg (hf : Bound f t) : Bound (-f) t :=
  ⟨-hf.lift, by rw [AF.map_neg, hf.bd_lift, Mor.neg_seq]⟩

/-- A bounded arrow carries one lattice into another. -/
def Sends (f : Mor (bd C A) (bd C B)) (L : BL A) (M : BL B) : Prop :=
  ∀ x ∈ L, run f x ∈ M

open BL

theorem bound_iff (f : Mor (bd C A) (bd C B)) (t : ℝ) :
    Bound f t ↔ Sends f (base A) ((base B).move t) := by
  have e : Sends (f ≫ₐ (tauIso t _).hom) (base A) (base B) ↔
      Sends f (base A) ((base B).move t) := by simp [Sends, mem_move]
  rw [← e]
  constructor
  · rintro ⟨u, h⟩
    rw [← h]
    exact fun _ hx => BL.map_base u hx
  · intro h
    obtain ⟨u, hu⟩ := (bounded _).integral h
    exact ⟨u, BF.ext hu⟩

end BF
end OAI.NumberTheory.Langlands
