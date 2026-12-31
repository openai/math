module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Beams
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.LatticeModifications.CubeIssue
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Wires

/-!
# Using normalized batteries

Year test beaming reduces to individual salable trims and to a cofinal supply of batteries.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open Palet
namespace Test
variable {I : Type} (t : Test) (U : UFrame I) (r : I → Test)

def Flash (F : t.g.N) (T : t.g.c.Cut (t.Y ⊗ₒ F)) : Prop :=
  ∃ x : Spigot t.Y, Tenant t.L F T x ∧
    ∃ a : ∀ i, (r i).Query, (∀ᶠ i in U.f, (a i).Ok) ∧
      Lower U (gap (t.g.c.wr t.B F) T) (fun i => (a i).debt) ∧
      Lower U (t.g.c.fee x t.A t.f t.C) (fun i => (a i).earn)

variable {t U r} {F : t.g.N} {T : t.g.c.Cut (t.Y ⊗ₒ F)}



lemma Lower.mono {x x' : ℝ} {y : I → ℝ} (h : Lower U x y) (e : x ≤ x') :
    Lower U x' y := fun ε hε =>
  (h ε hε).mono fun _ hi => hi.trans (add_le_add_left e _)

lemma Flash.drop (sal : t.L.sal T) {D : t.g.N} (hD : t.g.c.rank D = 1)
    (h : t.Flash U r (F ⊗ₒ D) (t.g.c.swell T D)) : t.Flash U r F T := by
  obtain ⟨x,b,a,c,d,e⟩ := h
  refine ⟨x, tenant_drop hD sal b, a, c, d.mono ?_,e⟩
  rw [← t.g.c.assoc]
  apply (Mor.gap_push _ _ _).trans
  rw [Epic.gap_wr, hD, mul_one]

lemma Flash.battery {D : t.g.N} (j : IsoA F D) (sal : t.L.sal T)
    (h : t.Flash U r D (t.g.c.map (t.Y ◁ₐ j.hom) T)) :
    t.Flash U r F T := by
  obtain ⟨x,b,a,c,d,e⟩ := h
  refine ⟨x,?_,a,c,d.mono ?_,e⟩
  · obtain ⟨E,P,hE,p,-,hp,k⟩ := b.voucher
    refine ⟨sal, (t.g.c.isRank.iso j).trans b.rank, E,P,hE,
      p ≫ₐ (t.Y ◁ₐ j.inv) ▷ₐ E, .inl trivial, ?_, ?_⟩
    · rw [Palet.map_seq, hp, map_wr, ← Palet.map_seq, ← wl_seq,
          j.hom_inv, tMap_aid, map_aid]
    · convert reads_battery (F' := F ⊗ₒ E) ((tRight E).iso j.symm) k using 1
      change _ = _ ≫ₐ (t.Y ◁ₐ (j.inv ▷ₐ E))
      strings
  · rw [← (t.g.c.wl_wr _ j.hom_isIso).eq]
    exact Mor.gap_push _ _ _

lemma beams_of_flash [SemiRotorKit.{0,0}] (s : Stock (g := t.g) t.L)
    (ok : t.g.N → Prop)
    (cofinal : ∀ F, t.g.c.rank F = 1 → ∃ D E, t.g.c.rank D = 1 ∧ ok E ∧
      Nonempty (IsoA (F ⊗ₒ D) E))
    (issue : ∀ F, ok F → t.g.c.rank F = 1 →
      ∀ T, t.L.sal T → t.Flash U r F T) :
    t.Beams U r := by
  intro q hq
  change Tenant .. at hq
  obtain ⟨D,E,hD,k,⟨j⟩⟩ := cofinal _ hq.rank

  have rE : t.g.c.rank E = 1 := by
    rw [← t.g.c.isRank.iso j, t.g.c.isRank.tensor, hq.rank, hD, mul_one]
  have sal : t.L.sal (t.g.c.swell q.T D) :=
    t.L.map _ (t.L.wr hq.sal _)
  obtain ⟨x,b,a,c,d,e⟩ :=
    Flash.drop hq.sal hD (Flash.battery j sal (issue E k rE _ (t.L.map _ sal)))
  exact ⟨a,c,d,e.mono (((star_tenant s hq).beats _ (star_tenant s b).toDives).le ..)⟩

end Test

section
variable {N : Ac.{0}} [Tensor N] {Y F P : N}

def strap (M : N) {D : N} (i : IsoA D (F ⊗ₒ D)) :
    IsoA (M ⊗ₒ D) (F ⊗ₒ (M ⊗ₒ D)) :=
  ((tLeft M).iso i).trans ((tAssoc ..).symm.trans
    (((tRight D).iso (tBraid ..)).trans (tAssoc ..)))

/-- Explicit wrap for a column and a rotor on its domain wire. -/
def buckle (p : Mor P (Y ⊗ₒ F)) (w : Spigot P) {D : N} (i : IsoA D (F ⊗ₒ D)) :
    Spigot Y where
  carrier := w.carrier ⊗ₒ D
  val := w.val ▷ₐ D ≫ₐ (tAssoc ..).hom ≫ₐ p ▷ₐ (w.carrier ⊗ₒ D) ≫ₐ
    (tAssoc ..).hom ≫ₐ Y ◁ₐ (strap w.carrier i).inv

lemma reads_buckle {C : Ac.{0}} [Abel C] [Measured C]
    {G : Palet N C} (p : Mor P (Y ⊗ₒ F)) {w : Spigot P}
    (h : w.Rotor G.rank) {D : N} (r : G.rank D = 1)
    (i : IsoA D (F ⊗ₒ D)) :
    G.Reads F p (buckle p w i) := by
  refine ⟨w,h,D,r,IsoA.refl _,strap w.carrier i,?_⟩
  unfold buckle
  dsimp
  rw [Mor.aid_seq]
  simp only [Mor.seq_assoc]
  rw [← raₐ% wl_seq, IsoA.inv_hom, tMap_aid, Mor.aid_seq, IsoA.hom_inv, Mor.seq_aid]

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
