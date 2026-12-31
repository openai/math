module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Desk
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Splitting and handles on the desk
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

section
variable {C : Ac} [Abel C] {X Y : C} {f : Mor X Y} {g : Mor Y X}

theorem split_monic (e : f ≫ₐ g = aid X) : f.Monic :=
  Mor.Monic.of_seq (g := g) (by rw [e]; exact (IsoA.refl _).hom_monic)

theorem split_epic (e : f ≫ₐ g = aid X) : g.Epic :=
  Mor.Epic.of_seq (f := f) (by rw [e]; exact (IsoA.refl _).hom_epic)
end

namespace Desk

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}

theorem rank_eq (t : Tie G H) (X : K) : H.rank X = G.rank X :=
  (Porthole.Spec.rank_eq t.res X).symm

theorem iso (P : Desk t) [H.Sound] (h : G.rank X = G.rank Y) :
    Nonempty (IsoA (P.ob X) (P.ob Y)) := by
  have : len H.C (H.F X) = len H.C (H.F Y) := by
    rw [H.len_eq, H.len_eq, rank_eq t, rank_eq t, h]
  exact (Stock.Sound.rich this).map P.ho.iso

theorem embed (P : Desk t) [H.Sound] (h : G.rank X ≤ G.rank Y) :
    ∃ f : P.arr X Y, f.SplitMono := by
  obtain ⟨Z, hz⟩ := Stock.Sound.avail (W := H) _ (sub_nonneg.mpr h)
  have : len H.C (bip (H.F X) (H.F Z)) = len H.C (H.F Y) := by
    rw [Length.bip, H.len_eq, H.len_eq, H.len_eq, hz, rank_eq t, rank_eq t, add_sub_cancel]
  obtain ⟨e⟩ := Stock.Sound.rich this
  refine ⟨P.ho.map (bip.inl ≫ₐ e.hom), P.ho.map (e.inv ≫ₐ bip.fst), ?_⟩
  rw [← P.ho.map_seq, Mor.seq_assoc, ← Mor.seq_assoc e.hom, e.hom_inv,
    Mor.aid_seq, bip.inl_fst, P.ho.map_aid]

namespace Column

variable {p : Sb (G.F X)} (c : P.Column p)

theorem split_ink : P.ink.map c.e ≫ₐ P.ink.map c.b = aid _ := by
  rw [← P.ink.map_seq, c.split, P.ink.map_aid]

theorem len_range [G.Sound] : (len G.C).sb p = G.rank c.R :=
  (congrArg (len G.C).sb c.range.symm).trans
    (((len G.C).rk_monic (split_monic c.split_ink)).trans (G.len_eq _))

theorem project (f : P.arr Y X) (hf : (P.ink.map f).range ≤ p) :
    f ≫ₐ c.b ≫ₐ c.e = f := by
  apply P.inj
  obtain ⟨g, eg⟩ := (split_monic c.split_ink).exists_lift (P.ink.map f) (by rw [c.range]; exact hf)
  rw [P.ink.map_seq, P.ink.map_seq, ← eg, Mor.seq_assoc,
    ← Mor.seq_assoc (P.ink.map c.e), c.split_ink, Mor.aid_seq]

end Column

namespace Row

variable {p : Sb (G.F X)} (r : P.Row p)

theorem split_ink : P.ink.map r.c ≫ₐ P.ink.map r.d = aid _ := by
  rw [← P.ink.map_seq, r.split, P.ink.map_aid]

theorem len_ker [G.Sound] : (len G.C).sb p + G.rank r.U = G.rank X := by
  have e := (len G.C).ker_add_rk (P.ink.map r.d)
  rwa [r.ker, Length.rk_epic _ (split_epic r.split_ink), G.len_eq, G.len_eq] at e

theorem project (f : P.arr X Y) (hf : p ≤ (P.ink.map f).ker) :
    r.d ≫ₐ r.c ≫ₐ f = f := by
  apply P.inj
  obtain ⟨g, eg⟩ := (split_epic r.split_ink).exists_desc (P.ink.map f) (by rw [r.ker]; exact hf)
  rw [P.ink.map_seq, P.ink.map_seq, ← eg, ← Mor.seq_assoc (P.ink.map r.c),
    r.split_ink, Mor.aid_seq]

end Row

theorem wl (P : Desk t) (Z : K) (f : P.arr X Y) :
    P.ink.map (P.A.wl Z f) = G.A.wl Z (P.ink.map f) := by
  rw [Active.wl, Active.wl, P.ink.map_seq, P.ink.map_seq,
    P.wr, P.ink.map_map, P.ink.map_map]

theorem supports (P : Desk t) (r : S.Region) (f : P.arr X Y) :
    P.stored.Supports r f ↔ G.stored.Supports r (P.ink.map f) := by
  constructor
  · intro h m n e
    rw [← P.move, ← P.move, h e]
  · intro h m n e
    apply P.inj
    rw [P.move, P.move, h e]

theorem exists_handle (P : Desk t) (r : S.Region) (hr : S.Tiny r) :
    ∃ E, G.rank E = 1 ∧ ∃ f : P.arr E E, P.stored.IsHandle r f := by
  obtain ⟨E, e, f, hf⟩ := P.handles r hr
  rw [rank_eq t] at e
  rw [← P.horiz] at hf
  refine ⟨E, e, P.ho.map f, (P.supports ..).mpr hf.supports, ?_, ?_⟩
  · apply P.inj
    rw [P.ink.map_seq, hf.invol, P.ink.map_aid]
  · intro X Y f
    rw [P.supports, P.ink.map_seq, P.ink.map_seq, P.wl, P.wr, P.wl]
    exact hf.release _

end Desk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
