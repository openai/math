module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Enlarge

/-!
# Removing a spectator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

namespace Cast

open Category Ramp

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I J : Type} {W : C} {e : I ↪ J} {k : J}

theorem Spare.exit (h : Spare e k) (s : J → Seg) (n : ℤ) :
    ∃ y, ∃ (l : Dance C (screen s) y),
      Pad e passive (screen (s ∘ e)) y ∧ Lone k (read (s k) n) l := by
  obtain ⟨y, p⟩ := Pad.nonempty e passive (screen (s ∘ e))
  obtain ⟨l, q⟩ := exists_solo (screen s) y k (read (C := C) (s k) n)
    rfl (p.away k h.fresh)
    (fun j ne ↦ by obtain ⟨i, rfl⟩ := h.exhaust j ne; exact (p.at_e i).symm)
  exact ⟨y, l, p, q⟩

namespace Enlarge

variable [Fintype I] [Fintype J]
variable {F : Show W I} {G : Show W J} (E : Enlarge e F G)

theorem read_into {s : I → Seg} {j : I → ℤ} {y : J → Act} {g : Dance C y (lull J)}
    (p : Pad e passive (screen s) y) (h : Copies e (reads s j) g) :
    E.go p ≫ G.fire g ≫ G.iso.inv = F.read s j := by
  rw [← assoc, ← E.fire p (Pad.lull _) h, assoc, E.home', Show.read]

theorem read_onto (surj : Function.Surjective e) (s : J → Seg) (j : J → ℤ)
    (p : Pad e passive (screen (s ∘ e)) (screen s)) :
    E.go p ≫ G.read s j = F.read (s ∘ e) (j ∘ e) :=
  E.read_into p ⟨fun _ ↦ .refl _, fun _ h ↦ (h (surj _)).elim⟩

theorem exit_read (h : Spare e k) {s : J → Seg} {y : J → Act} {l : Dance C (screen s) y}
    (p : Pad e passive (screen (s ∘ e)) y)
    (back : G.obj y ⟶ F.obj (screen (s ∘ e))) (back_go : back ≫ E.go p = 𝟙 _)
    (j : J → ℤ) (q : Lone k (read (s k) (j k)) l) :
    G.fire l ≫ back ≫ F.read (s ∘ e) (j ∘ e) = G.read s j := by
  obtain ⟨g, c⟩ := Copies.nonempty p (Pad.lull _) (reads (C := C) _ (j ∘ e))
  rw [← E.read_into p c, ← assoc back, back_go, id_comp, ← assoc, G.fire_comp, Show.read]
  congr 2
  funext i
  change l i ≫ g i = read (s i) (j i)
  by_cases hi : i = k
  · subst i
    simp [q.here.eqn, (c.away k h.fresh).eqn]
  obtain ⟨r, rfl⟩ := h.exhaust i hi
  simp [(q.away _ hi).eqn, (c.at_e r).eqn]
  rfl

end Enlarge
end Cast
end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
