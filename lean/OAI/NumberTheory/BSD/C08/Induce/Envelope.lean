module

public import OAI.NumberTheory.BSD.C04.Slot.Defs

/-!
# Envelopes of increasing families on a radix row

For a family of generic cuts on slots, growing along every prime, we may
pull the cuts back along radix arrows and take a limit. Doing this with just
one prime suffices, assuming the arrows are generic isos and commute.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Function OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.BDiag

variable {A : AC} {pr : Set Nat.Primes} (T : RadDiag A pr)
variable (U : ∀ w, (T.obj w).Cut)

structure Growing : Prop where
  exists_prime : Nonempty pr
  law : T.RadLaw
  bij (p : pr) {a b : ℝ} (h : a ≤ b) : Bijective (T.rad p h).fiber
  grows (p : pr) {a b : ℝ} (h : a ≤ b) : (T.rad p h).fiber.map (U a) ≤ U b

@[expose] def earlier (p : pr) (a b : ℝ) : (T.obj a).Cut :=
  if h : a ≤ b then (T.rad p h).fiber.comap (U b) else ⊥

def envelope (w : ℝ) : (T.obj w).Cut :=
  ⨆ (p : pr) (b : ℝ), T.earlier U p w b

theorem earlier_of_le (p : pr) {a b : ℝ} (h : a ≤ b) :
    T.earlier U p a b = (T.rad p h).fiber.comap (U b) := dite_eq_left h

theorem earlier_le (p : pr) (a b : ℝ) : T.earlier U p a b ≤ T.envelope U a :=
  le_iSup₂_of_le p b le_rfl

namespace Growing

variable {T U} (g : T.Growing U)

private def hull (T : RadDiag A pr) (U : ∀ w, (T.obj w).Cut)
    (p : pr) (a : ℝ) : (T.obj a).Cut :=
  ⨆ b : ℝ, T.earlier U p a b

include g

theorem earlier_mono (p : pr) (a : ℝ) : Monotone (T.earlier U p a) := by
  intro b c h
  by_cases e : a ≤ b
  · rw [T.earlier_of_le U p e, T.earlier_of_le U p (e.trans h),
      ← g.law.rad_comp p e h, AC.Bundle.Hom.comp_fiber, Obj.Hom.comp_comap]
    exact (T.rad p e).fiber.comap_mono ((Obj.Hom.gc _ _ _).mp (g.grows p h))
  · rw [earlier, dite_eq_right e]; exact bot_le

theorem map_earlier (p : pr) {a b : ℝ} (h : a ≤ b) :
    (T.rad p h).fiber.map (T.earlier U p a b) = U b := by
  rw [T.earlier_of_le U p h]
  exact Obj.Hom.map_comap_of_surjective (g.bij p h).2 _

theorem len_earlier (p : pr) {a b : ℝ} (h : a ≤ b) :
    len (T.earlier U p a b) = len (U b) := by
  rw [← Obj.Hom.len_map_of_injective (g.bij p h).1, g.map_earlier p h]

private theorem tendsto_len_aux (p : pr) (a : ℝ) :
    Tendsto (fun b => len (U b)) atTop (𝓝 (len (hull T U p a))) := by
  apply ((continuous_len.tendsto _).comp (tendsto_atTop_iSup (g.earlier_mono p a))).congr'
  filter_upwards [eventually_ge_atTop a] with b hb using g.len_earlier p hb

private theorem le_hull (p : pr) (a : ℝ) : U a ≤ hull T U p a :=
  le_iSup_of_le a <| by
    rw [T.earlier_of_le U p le_rfl, ← Obj.Hom.gc]
    exact g.grows p le_rfl

private theorem rad_hull (p q : pr) {a b : ℝ} (h : a ≤ b) :
    (T.rad q h).fiber.map (hull T U p a) = hull T U p b := by
  apply eq_of_len_eq
  · unfold hull
    rw [Obj.Hom.map_iSup]
    refine iSup_le fun c => ?_
    by_cases e : a ≤ c
    · have k : b ≤ b + c - a := by linarith
      have l : c ≤ b + c - a := by linarith
      refine le_iSup_of_le (b + c - a) ?_
      rw [T.earlier_of_le U p k, ← Obj.Hom.gc, ← Obj.Hom.comp_map,
        ← AC.Bundle.Hom.comp_fiber,
        g.law.rad_comm q p h k e l (by ring),
        AC.Bundle.Hom.comp_fiber, Obj.Hom.comp_map, g.map_earlier p e]
      exact g.grows q l
    · rw [earlier, dite_eq_right e, Obj.Hom.map_bot]
      exact bot_le
  · rw [Obj.Hom.len_map_of_injective (g.bij q h).1]
    exact tendsto_nhds_unique (g.tendsto_len_aux p a) (g.tendsto_len_aux p b)

private theorem eq_hull (p : pr) (a : ℝ) : T.envelope U a = hull T U p a := by
  refine le_antisymm ?_ (iSup_le <| T.earlier_le U p a)
  refine iSup₂_le fun q b => ?_
  by_cases h : a ≤ b
  · rw [T.earlier_of_le U q h, ← Obj.Hom.comap_map_of_injective (g.bij q h).1 (hull ..),
      g.rad_hull p q h]
    exact Obj.Hom.comap_mono _ (g.le_hull p b)
  · rw [earlier, dite_eq_right h]; exact bot_le

theorem rad (p : pr) {a b : ℝ} (h : a ≤ b) :
    (T.rad p h).fiber.map (T.envelope U a) = T.envelope U b := by
  rw [g.eq_hull p, g.eq_hull p]
  exact g.rad_hull p p h

theorem le_envelope (a : ℝ) : U a ≤ T.envelope U a := by
  obtain ⟨p⟩ := g.exists_prime
  rw [g.eq_hull p]
  exact g.le_hull p a

theorem tendsto_earlier (p : pr) (a : ℝ) :
    Tendsto (T.earlier U p a) atTop (𝓝 (T.envelope U a)) := by
  rw [g.eq_hull p]
  exact tendsto_atTop_iSup (g.earlier_mono p a)

theorem tendsto_len (a : ℝ) :
    Tendsto (fun b => len (U b)) atTop (𝓝 (len (T.envelope U a))) := by
  obtain ⟨p⟩ := g.exists_prime
  rw [g.eq_hull p]
  exact g.tendsto_len_aux p a

variable {S : RadDiag A pr} {V : ∀ w, (S.obj w).Cut}
variable (g' : S.Growing V) (f : ∀ w, (T.obj w).Cut → (S.obj w).Cut)
  (r : ∀ p : pr, ∀ {a b : ℝ} (h : a ≤ b) (x),
    (S.rad p h).fiber.map (f a x) = f b ((T.rad p h).fiber.map x))
include g' f r

theorem earlier_natural (p : pr) {a b : ℝ} (h : a ≤ b) :
    f a (T.earlier U p a b) = (S.rad p h).fiber.comap (f b (U b)) := by
  rw [← g.map_earlier p h, ← r]
  exact (Obj.Hom.comap_map_of_injective (g'.bij p h).1 _).symm

theorem natural_le (he : ∀ b, f b (U b) ≤ V b) (a : ℝ) (c : Continuous (f a)) :
    f a (T.envelope U a) ≤ S.envelope V a := by
  obtain ⟨p⟩ := g.exists_prime
  apply le_of_tendsto_of_tendsto ((c.tendsto _).comp (g.tendsto_earlier p a))
    (g'.tendsto_earlier p a)
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [Function.comp_apply, g.earlier_natural g' f r p hb, S.earlier_of_le V p hb]
  exact Obj.Hom.comap_mono _ (he b)

theorem natural (he : ∀ b, f b (U b) = V b) (a : ℝ) (c : Continuous (f a)) :
    f a (T.envelope U a) = S.envelope V a := by
  obtain ⟨p⟩ := g.exists_prime
  apply tendsto_nhds_unique_of_eventuallyEq ((c.tendsto _).comp (g.tendsto_earlier p a))
    (g'.tendsto_earlier p a)
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [Function.comp_apply, g.earlier_natural g' f r p hb, S.earlier_of_le V p hb, he b]

omit f r

variable (F : ∀ w, T.obj w ⟶ᵦ S.obj w)
  (hF : ∀ p : pr, ∀ {a b : ℝ} (h : a ≤ b),
    F b ∘ᵦ T.rad p h = S.rad p h ∘ᵦ F a)
include hF

theorem natural_map_le (he : ∀ b, (F b).fiber.map (U b) ≤ V b) (a : ℝ) :
    (F a).fiber.map (T.envelope U a) ≤ S.envelope V a :=
  g.natural_le g' _ (fun p _ _ h x => by
    rw [← Obj.Hom.comp_map, ← Obj.Hom.comp_map,
      ← AC.Bundle.Hom.comp_fiber, ← AC.Bundle.Hom.comp_fiber, hF p h])
    he a (F a).fiber.continuous_map

theorem natural_map (he : ∀ b, (F b).fiber.map (U b) = V b) (a : ℝ) :
    (F a).fiber.map (T.envelope U a) = S.envelope V a :=
  g.natural g' _ (fun p _ _ h x => by
    rw [← Obj.Hom.comp_map, ← Obj.Hom.comp_map,
      ← AC.Bundle.Hom.comp_fiber, ← AC.Bundle.Hom.comp_fiber, hF p h])
    he a (F a).fiber.continuous_map

end Growing

theorem envelope_mono : Monotone T.envelope := by
  intro U V h a
  exact iSup₂_mono fun p b => by
    unfold earlier
    split
    · exact Obj.Hom.comap_mono _ (h b)
    · exact le_rfl

end OAI.NumberTheory.BSD.BDiag
