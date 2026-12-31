module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Temperature
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Star
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Tenant push and competition
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open Palet

theorem reads_jet
    {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] {G : Palet N C}
    {Y Y' F P : N} {x : Spigot Y} {p : Mor P (Y ⊗ₒ F)}
    (f : Mor Y Y') (h : G.Reads F p x) :
    G.Reads F (p ≫ₐ f ▷ₐ F) (jet x f) := by
  obtain ⟨w,hw,D,hD,i,j,e⟩ := h
  refine ⟨w,hw,D,hD,i,j,?_⟩
  change (x.val ≫ₐ f ▷ₐ _) ≫ₐ Y' ◁ₐ j.hom ≫ₐ _ = _
  calc
    _ = (x.val ≫ₐ Y ◁ₐ j.hom ≫ₐ (tAssoc ..).inv) ≫ₐ (f ▷ₐ F) ▷ₐ (w.carrier ⊗ₒ D) := by strings
    _ = _ := by rw [e, wr_seq]; simp only [Mor.seq_assoc]; rfl


variable {g : Gear} {Y Y' F : g.N} {x : Spigot Y}
  {L : Shelf g.c} {T : g.c.Cut (Y ⊗ₒ F)}

theorem tenant_jet (f : Mor Y Y') (h : Tenant L F T x) :
    Tenant L F (g.c.map (f ▷ₐ F) T) (jet x f) := by
  obtain ⟨D,P,hD,p,-,hp,k⟩ := h.voucher
  refine ⟨L.map _ h.sal, h.rank, D,P,hD,p ≫ₐ (f ▷ₐ F) ▷ₐ D, .inl trivial, ?_, ?_⟩
  · rw [Palet.map_seq, hp, map_wr]
  · convert reads_jet f k using 1
    strings

theorem star_tenant [SemiRotorKit.{0,0}] (s : Stock L) (h : Tenant L F T x) :
    g.g.Star F T x := by
  obtain ⟨D,P,hD,p,-,hp,k⟩ := h.voucher
  have r : g.c.rank (F ⊗ₒ D) = 1 := by rw [g.c.isRank.tensor, h.rank, hD, mul_one]
  have b := Gadget.star_of_rotor s.ranks (s.ready.floats r) k
  rw [Palet.map_seq, hp] at b
  exact Gadget.Star.drop hD (s.ready.floats h.rank) b


theorem reads_battery
    {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] {G : Palet N C}
    {Y F F' P : N} {x : Spigot Y} {p : Mor P (Y ⊗ₒ F)}
    (i : IsoA F F') (h : G.Reads F p x) :
    G.Reads F' (p ≫ₐ Y ◁ₐ i.hom) x := by
  obtain ⟨w,hw,D,hD,k,j,e⟩ := h
  refine ⟨w,hw,D,hD,k,j.trans ((tRight _).iso i),?_⟩
  change _ ≫ₐ Y ◁ₐ (j.hom ≫ₐ i.hom ▷ₐ (w.carrier ⊗ₒ D)) ≫ₐ _ = _
  calc
    _ = (x.val ≫ₐ Y ◁ₐ j.hom ≫ₐ (tAssoc ..).inv) ≫ₐ
          (Y ◁ₐ i.hom) ▷ₐ (w.carrier ⊗ₒ D) := by strings
    _ = _ := by rw [e, wr_seq]; simp only [Mor.seq_assoc]

theorem tenant_reads {P : g.N} (hF : g.c.rank F = 1)
    {p : Mor P (Y ⊗ₒ F)} (h : g.c.Reads F p x) :
    Tenant L F (g.c.map p ⊤) x := by
  refine ⟨L.map _ (L.top _), hF, tUnit _, P, g.c.unit_rank,
    p ≫ₐ (tRUnit _).inv, .inl trivial, ?_, ?_⟩
  · rw [Palet.map_seq]
    conv_lhs => rw [← (g.c.runit (g.c.map p ⊤)).eq]
    rw [← Palet.map_seq, IsoA.hom_inv, map_aid]
  · convert reads_battery (tRUnit F).symm h using 1
    simp; strings

theorem tenant_drop {D : g.N} (hD : g.c.rank D = 1)
    (sal : L.sal T) (h : Tenant L (F ⊗ₒ D) (g.c.swell T D) x) :
    Tenant L F T x := by
  obtain ⟨E,P,hE,p,-,hp,k⟩ := h.voucher
  have r := h.rank
  rw [g.c.isRank.tensor, hD, mul_one] at r
  refine ⟨sal, r, D ⊗ₒ E, P, ?_,
    p ≫ₐ (tAssoc ..).inv ▷ₐ E ≫ₐ (tAssoc ..).hom, .inl trivial, ?_, ?_⟩
  · rw [g.c.isRank.tensor,hD,hE,mul_one]
  · rw [Palet.map_seq, hp, Palet.map_seq, map_wr, swell, ← Palet.map_seq,
        IsoA.hom_inv, map_aid]
    exact g.c.assoc T D E
  · convert reads_battery (tAssoc ..) k using 1
    strings

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
