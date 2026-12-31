module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Crossing

/-!
# Pencil signatures as signals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
namespace Shuttle

open ED
open scoped Ac

open ArithmeticIntersections Torsion Code

variable {C : Ac.{0}} {A A' B B' X Y : C}
  {a : P → Mor A A'} {b : P → Mor B B'}
  {F : P → Mor X X} {G : P → Mor Y Y}

/-- Read signatures using both a source anchor and a target anchor. -/
def Signal (a : P → Mor A A') (u : Mor A X) (F : P → Mor X X) : Prop :=
  (a 0).IsIso ∧ ∃ w, a 0 ≫ₐ w = u ∧ ∀ t, a t ≫ₐ w = u ≫ₐ F t

lemma Signal.pull {v} (h : Signal b v F)
    {i : Mor A B} {j : Mor A' B'}
    (he : ∀ t, a t ≫ₐ j = i ≫ₐ b t)
    (h0 : (b 0).IsIso → (a 0).IsIso) :
    Signal a (i ≫ₐ v) F := by
  obtain ⟨hb, w, e, f⟩ := h
  refine ⟨h0 hb, j ≫ₐ w, ?_, fun t => ?_⟩
  · rw [← Mor.seq_assoc, he, Mor.seq_assoc, e]
  · rw [← Mor.seq_assoc, he, Mor.seq_assoc, f, Mor.seq_assoc]

lemma Signal.iso {v} (h : Signal b v F) {i : IsoA A B} {j : IsoA A' B'}
    (he : ∀ t, Fits i j (a t) (b t)) : Signal a (i.hom ≫ₐ v) F :=
  h.pull (fun t => (he t).eq) fun h0 => by
    have k := (i.hom_isIso.seq h0).seq j.inv_isIso
    rw [← (he 0).eq] at k
    simpa using k

lemma Signal.tensor [Tensor C] {u v} (h : Signal a u F) (k : Signal b v G) :
    Signal (fun t => a t ⊗ₐ b t) (u ⊗ₐ v) (fun t => F t ⊗ₐ G t) := by
  obtain ⟨ha, w, e, f⟩ := h
  obtain ⟨hb, z, d, g⟩ := k
  refine ⟨(ha.iso.tensor hb.iso).hom_isIso, w ⊗ₐ z, ?_, fun t => ?_⟩
  · rw [← tMap_seq, e, d]
  · rw [← tMap_seq, f, g, tMap_seq]

section
variable [Tensor C] {T : Arith} {g : TFun T.G C} {D D' E E' : T.B}

lemma still (v : Mor (fiber g D) X) :
    Signal (fun _ => (fiber g).map (aid D)) v (fun _ => aid X) := by
  simp only [AF.map_aid]
  exact ⟨(IsoA.refl _).hom_isIso, v, by simp, by simp⟩

lemma Signal.pair {d : P → Mor D D'} {e : P → Mor E E'} {u v}
    (h : Signal (fun t => (fiber g).map (d t)) u F)
    (k : Signal (fun t => (fiber g).map (e t)) v G) :
    Signal (fun t => (fiber g).map (d t ⊗ₐ e t)) (pairAnchor g u v) (fun t => F t ⊗ₐ G t) := by
  refine (h.tensor k).iso (i := (g.mul _ _).symm) (j := (g.mul _ _).symm)
    fun t => Fits.symm ?_
  change Fits _ _ _ (g.map (T.gen.map (d t ⊗ₐ e t)))
  have m : T.gen.map (d t ⊗ₐ e t) = T.gen.map (d t) ⊗ₐ T.gen.map (e t) :=
    Arith.Bundle.map_tensor D E D' E' _ _
  rw [m]
  exact g.mul_nat _ _

end

variable [Division] [TorsionData] [Phases] {d : Type} [Fintype d]

abbrev tune (Z : Diagram d C) (p : d → P) (t : P) :=
  Z.act 0 (0 + Width.sq p) (thetaAlong p t)

lemma needle_iff {Z : Diagram d C} {p u} :
    Needle Z u p F ↔ Signal (tune Z p) u F := by
  constructor
  · rintro ⟨h, e⟩
    refine ⟨h, h.iso.inv ≫ₐ u, h.iso.hom_inv_seq _, fun t => ?_⟩
    rw [← e, ratio, dite_eq_left h, Mor.seq_assoc]
  · rintro ⟨h, w, rfl, e⟩
    refine ⟨h, fun t => ?_⟩
    rw [← e, ratio, dite_eq_left h, Mor.seq_assoc]
    change _ ≫ₐ h.iso.inv ≫ₐ h.iso.hom ≫ₐ w = _
    rw [h.iso.inv_hom_seq]

variable [Tensor C] {T : Arith} {g : TFun T.G C}

lemma right {Z : Diagram d T.B} {F : d → P → Mor X X} {u}
    (h : Beacon (Z.post (fiber g)) u F)
    {Q : T.B} (v : Mor (fiber g Q) Y) :
    Beacon ((Z.post (tRight Q)).post (fiber g)) (pairAnchor g u v) (rightAmp Y F) := by
  classical
  intro i
  have a := needle_iff.mp (h i)
  apply needle_iff.mpr
  exact Signal.pair (d := tune Z (Pi.single i 1)) a (still v)

end Shuttle
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
