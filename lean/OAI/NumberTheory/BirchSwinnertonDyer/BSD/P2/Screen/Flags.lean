module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-! Flags on the last ultralimit. The verification at a cap is
adapted from the old `Sample`. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2.Screen
open SharedCat

attribute [local instance 2000] Preorder.smallCategory

@[expose] public noncomputable section

variable {ι κ : Type} {u : Factorial} {P : ι → Pencil} {a : ι → ℚ}
    (s : Screen u P a)

def label (D p : Pole) (i : ι) (x : (P i).Point) (t : ℝ) :
    Subobject ((s.spool D).obj p) :=
  ((s.tab D).jet i x t).pull (s.port D p)

def level (p : Pole) (i : ι) (x : (P i).Point) (t : ℝ) :
    Subobject (s.wire.obj p) :=
  s.last.cut _ (fun z => s.label z.2 p i x t)

private theorem flags [Finite κ] (g : κ ↪ ι) (D : Pole) :
    ∃ j : (s.spool D).Jets (P ∘ g), Wire.JetsCompat j ∧
      (∀ p ≤ D, (s.spool D).Displays (P ∘ g) p (j p) u (a ∘ g) 1) ∧
      ∀ p i x t, (j p i x).level t = s.label D p (g i) x t := by
  let tab := (s.tab D).restrict g
  have law (p : Pole) :
      Law (reference u (P ∘ g) (a ∘ g) (D.width - ((D-p)⁺).width))
        (s.room D p) (tab.raw ((D-p)⁺)) :=
    (s.valid D g).law (posPart_nonneg _)
  let k (p : Pole) : Set.Iic (s.room D p) ≃o Subobject ((s.spool D).obj p) :=
    (Subobject.subInterval _).symm
  let f (p) (m) := ((law p).scores m).map _ (Score.IsMap.of_orderIso (k p))
  have pk (p) (S : Set.Iic (s.room D p)) :
      (k p S).push (s.port D p) = S := congrArg Subtype.val ((k p).symm_apply_apply S)
  have eq (p m t) :
      ((f p m).level t).push (s.port D p) = tab.raw ((D-p)⁺) m t :=
    (pk p _).trans ((law p).level m t)
  refine ⟨fun p i x => f p (.jet i x), ?_, ?_, ?_⟩
  · intro p q h i x t
    apply Subobject.push_injective (s.port D p)
    have e : (s.spool D).incl h ≫ s.port D q = s.port D p := s.inclusion_arrow D h
    have c : (imageSubobject ((s.spool D).incl h)).push (s.port D q) = s.room D p :=
      s.port_cut D h
    rw [eq, ← e, Subobject.push_comp, Subobject.push_pull, Subobject.push_inf, eq, c,
      Table.raw, Table.raw, inf_left_comm]
    have le : s.room D p ≤ tab.cut (D-q)⁺ := s.room_mono D h
    rw [inf_eq_left.mpr le]
    rfl
  · intro p hp
    have nn := sub_nonneg.mpr hp
    have hw := (s.lengths D).mono hp
    have hf : (s.spool D).mark (P ∘ g) p (fun i x => f p (.jet i x)) = f p := by
      funext m
      cases m with
      | jet => rfl
      | pin d =>
        refine Score.ext fun t => Subobject.push_injective (s.port D p) ?_
        rw [eq, Wire.mark, Table.raw]
        split
        next h =>
          have add := add_nonneg nn (smul_nonneg (posPart_nonneg t) h.2.le)
          rw [hw.depth_level h.2, s.port_cut, room, posPart_eq_self.mpr nn,
            show D - (p - t⁺ • d) = D - p + t⁺ • d by abel, posPart_eq_self.mpr add]
          rfl
        next =>
          by_cases ht : t ≤ 0
          · simpa [ht] using! s.port_cut D (le_refl p)
          · simp [ht]
    intro e t
    rw [hf, one_mul]
    unfold f
    rw [← Term.map_eval _ _ _ _ (map_inf (k p)) (map_sup (k p)), Score.level_map,
      ← size_push_of_mono (s.port D p), pk, ← size_Iic, (law p).size_eval]
    simp [posPart_eq_self.mpr nn]

  · intro p i x t
    apply Subobject.push_injective (s.port D p)
    rw [eq,label,Subobject.push_pull,port,Subobject.image_arrow]
    exact inf_comm ..

private theorem select [Finite κ] (g : κ ↪ ι) :
    ∃ j : s.wire.Jets (P ∘ g), Wire.JetsCompat j ∧
      (∀ p, s.wire.Displays (P ∘ g) p (j p) u (a ∘ g) 1) ∧
      ∀ p i x t, (j p i x).level t = s.level p (g i) x t := by
  choose j c d e using s.flags g
  obtain ⟨j',c',d',e'⟩ := Wire.exists_jets_ultra _ s.bounded (fun z => j z.2)
    s.below (fun z => c z.2) (fun p => (eventually_cap p).mono (fun i => d i.2 p))
  refine ⟨j',c',d',fun p i x t => (e' p i x t).trans ?_⟩
  simp only [e]
  rfl

private def one (i : ι) : Unit ↪ ι := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim ..⟩

theorem reach :
    ∃ j : s.wire.Jets P, Wire.JetsCompat j ∧
      (∀ p i x t, (j p i x).level t = s.level p i x t) ∧
      ∀ {κ : Type} [Finite κ] (f : κ ↪ ι) p,
        s.wire.Displays (P ∘ f) p (fun i => j p (f i)) u (a ∘ f) 1 := by
  choose j c _ e using fun i => s.select (one i)
  refine ⟨fun p i => j i p (), fun h i => c i h (), fun p i => e i p (), ?_⟩
  intro κ _ f p
  obtain ⟨k,-,d,eq⟩ := s.select f
  have : k p = fun i => j (f i) p () :=
    funext fun i => funext fun x => Score.ext fun t => (eq p i x t).trans (e _ _ _ _ _).symm
  exact this ▸ d p

end
end BSD.P2.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
