module
public import OAI.NumberTheory.BSD.C02.Boreal.Climate
public import OAI.NumberTheory.HeckeWeil.G.Embed

/-!
# Pulling back temperatures to subspaces
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil G Ent

variable {s : Ent.Scale} {F : Frame} {r : Recode (frame s) F}
variable {W V : Web F}

lemma shot_emb (e : Emb W V) {Q : F} {A B : Reg s}
    (g : Gate (A ×ₑ B) (A ×ₑ B)) (x : W (Q ▣ r A)) (y : W (r B)) :
    shot r g (e x) (e y) = shot r g x y := by
  simp only [shot, ← e.ten, ← e.act, e.dist]

variable {D E : Set ℝ}

lemma IsTemps.pull {L : Temps r W} {L' : Temps r V}
    (h : IsTemps L' E) (e : Emb W V)
    (hz : 0 ∈ D) (hs : D ⊆ E)
    (eq : ∀ A t, t ∈ D → e (L A t) = L' A t) :
    IsTemps L D where
  zero A := by rw [← e.eq_iff, e.zero, eq _ _ hz, h.zero]
  center A _ ht := by rw [← e.center, eq _ _ ht]; exact h.center _ (hs ht)
  speed A _ _ ht hu := by rw [← e.dist, eq _ _ ht, eq _ _ hu, h.speed _ (hs ht) (hs hu)]
  act g _ ht := by rw [← e.eq_iff, e.act, eq _ _ ht, eq _ _ ht, h.act _ (hs ht)]
  ten A B _ ht := by
    rw [← e.eq_iff]
    rw [e.act, e.ten, eq _ _ ht, eq _ _ ht, eq _ _ ht, h.ten _ _ (hs ht)]
  control f _ _ ht hu le := by
    rw [← e.eq_iff]
    simp only [e.act, e.ten, eq _ _ ht, eq _ _ hu]
    exact h.control f (hs ht) (hs hu) le
  ea x f p _ ht := by
    simpa only [← eq _ _ ht, shot_emb] using h.ea (e x) f p (hs ht)

variable {P : Type} {ν : P → ℝ} {S : Stage ν}

/-- Temperatures restricted to nonnegative arguments.
Values (even outside the domain) agree by definition. -/
abbrev Climate.nonneg (c : Climate s S Set.univ) : Climate s S (Set.Ici 0) where
  r := c.r
  line := c.line
  isTemps := c.isTemps.pull (.refl _) Set.self_mem_Ici (Set.subset_univ _) (by intros; rfl)
  loc_isTemps v :=
    (c.loc_isTemps v).pull (.refl _) Set.self_mem_Ici (Set.subset_univ _) (by intros; rfl)
  free A _ _ := c.free A (Set.mem_univ _)

end OAI.NumberTheory.BSD.C02
