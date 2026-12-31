module

public import OAI.NumberTheory.Langlands.DiagonalStage
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Horizontal matrices, and horizontal isomorphisms for equally ranked wires. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
open scoped Ac
open Filter Topology Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S}
variable {C : Ac.{0}} [Abel C] [Measured C] {H : AF K C}
  {b : s.Floor H} {A : Active H} {D : Stored S A} (ok : b.Laws D)


variable {X Y Z : s.D.N}

/-- A matrix is horizontal if realized via the floor on a row. -/
def Level (b : s.Floor H) (f : s.D.W.Mat X Y) : Prop :=
  ∃ u, b.hmat X Y u = f

/-- Comparability of horizontal objects. -/
def Splits (C : Ac.{0}) [Abel C] [Measured C] : Prop :=
  ∀ ⦃V W : C⦄, len C V ≤ len C W →
    ∃ (i : Mor V W) (p : Mor W V), i ≫ₐ p = aid V

theorem Splits.pseudo (h : Splits C) (V W : C) :
    ∃ (f : Mor V W) (g : Mor W V), f ≫ₐ g ≫ₐ f = f ∧
      (len C).rk f = min (len C V) (len C W) := by
  rcases le_total (len C V) (len C W) with l|l
  · obtain ⟨f, g, t⟩ := h l
    have m : (f ≫ₐ g).Monic := t.symm ▸ (IsoA.refl V).hom_monic
    exact ⟨f, g, by rw [← Mor.seq_assoc, t]; simp, by rw [(len C).rk_monic m.of_seq, min_eq_left l]⟩
  · obtain ⟨g, f, t⟩ := h l
    have p : (g ≫ₐ f).Epic := t.symm ▸ (IsoA.refl W).hom_epic
    exact ⟨f, g, by simp [t], by rw [(len C).rk_epic p.of_seq, min_eq_right l]⟩

include ok

theorem Level.seq {f : s.D.W.Mat X Y} {g : s.D.W.Mat Y Z}
    (h : Level b f) (k : Level b g) : Level b (f ≫ₐ g) := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := k
  exact ⟨_, ok.seq X Y Z u v⟩

theorem level_wire (f : Mor X Y) : Level b (s.D.W.wire.map f) :=
  ⟨_, ok.wire f⟩

theorem Level.wr {f : s.D.W.Mat X Y} (h : Level b f) (Z : s.D.N) :
    Level b (s.D.R.active.wr f Z) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨_, ok.whisker X Y u Z⟩

theorem Level.wl {f : s.D.W.Mat X Y} (h : Level b f) (Z : s.D.N) :
    Level b (s.D.R.active.wl Z f) :=
  Level.seq ok (level_wire ok _) (Level.seq ok (Level.wr ok h Z) (level_wire ok _))

theorem Level.move {f : s.D.W.Mat X Y} (h : Level b f) (m : s.D.S.Move) :
    Level b (s.D.R.stored.move m f) := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨n, rfl⟩ := s.U.cls_surjective m
  exact ⟨_, ok.move X Y u n⟩

theorem row_mass (X : s.D.N) :
    Tendsto (fun i => len C (H (s.atAngle i X))) s.U.f (𝓝 (s.D.W.rank X)) := by
  have l := ok.rk X X (fun i => H.map ((s.atAngle i).map (aid X))) 1
  rw [ok.wire] at l
  simpa [Wires.crk, Length.rk_aid, s.D.W.len_eval] using l

/-- Fill isomorphisms by horizontal rows; both directions lift. -/
theorem level_iso (cmp : Splits C) (e : s.D.W.rank X = s.D.W.rank Y) :
    ∃ u : IsoA (s.D.W.wire X) (s.D.W.wire Y), Level b u.hom ∧ Level b u.inv := by
  choose f g r k using fun i => cmp.pseudo (H (s.atAngle i X)) (H (s.atAngle i Y))
  let u := b.hmat X Y f
  let v := b.hmat Y X g
  have p : u ≫ₐ v ≫ₐ u = u := by
    unfold u v
    rw [← ok.seq, ← ok.seq, funext r]
  have both (t : ℝ) :
      (s.D.W.coeff u t).Monic ∧ (s.D.W.coeff u t).Epic := by
    have eq : s.D.W.crk t u = max t 0 * s.D.W.rank Y := by
      apply tendsto_nhds_unique (ok.rk X Y f t)
      simp_rw [k]
      simpa [e] using ((row_mass ok X).min (row_mass ok Y)).const_mul (max t 0)
    rw [(len_faithful _).monic_iff, (len_faithful _).epic_iff, s.D.W.len_eval, s.D.W.len_eval, e]
    exact ⟨eq, eq⟩
  refine ⟨⟨u, v, ?_, ?_⟩, ⟨f, rfl⟩, ⟨g, rfl⟩⟩
  · refine s.D.W.coeff_ext fun t => (both t).1.cancel.mp ?_
    rw [← s.D.W.coeff_seq, Mor.seq_assoc, p]
    simp
  · refine s.D.W.coeff_ext fun t => (both t).2.cancel.mp ?_
    rw [← s.D.W.coeff_seq, p]
    simp

theorem level_iso_bank (cmp : Splits C) (e : s.D.W.rank X = s.D.W.rank Y)
    {R : s.D.S.Region} (bank : s.D.S.Bank R) :
    ∃ u : IsoA (s.D.W.wire X) (s.D.W.wire Y), Level b u.hom ∧ Level b u.inv ∧
      s.D.R.stored.Supports R u.hom := by
  obtain ⟨m, k⟩ := bank
  obtain ⟨u, h, h'⟩ := level_iso ok cmp e
  exact ⟨s.D.R.stored.moveIso m u, h.move ok m, h'.move ok m, (s.D.R.stored.supports_move m _).mono k⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
