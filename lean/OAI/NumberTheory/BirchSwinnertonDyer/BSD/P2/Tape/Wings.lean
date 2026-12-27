module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Dome
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteImpl

/-!
# Common complement for two place conditions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable (T : Tape A) [T.Base] {P Q R : Pole} {m w : ℝ}

/-- Place and evaluation together just meet total width; the evaluation
is injective on a wing (a neutral presenting the place part). -/
lemma mono_wing [Neutral X] (h : P.Drop m w) (r : 0 ≤ R) (e : R.width = m)
    (a : P ⊓ R = 0)
    (i : X ⟶ T.obj w) (mh : mass X = m)
    (hi : pushCut i ⊤ = T.cut w P)
    (f : T.obj w ⟶ Y) (hf : pullCut f ⊥ = T.cut w R) : Mono (i ≫ f) := by
  have l : T.cut w P ⊓ T.cut w R = ⊥ := by
    rw [← T.cut_sup w h.nonneg r]
    apply T.cut_eq_bot (show 0 ≤ P ⊔ R from h.nonneg.trans le_sup_left)
    rw [← zero_add (P ⊔ R), ← a, inf_add_sup, Pole.width_add, e]
    linarith only [h.eq]
  have k : pullCut (i ≫ f) ⊥ = ⊥ := by
    have z := size_pushCut (i ≫ f) ⊤
    rw [pushCut_comp, hi, size_pushCut, hf, l, size_bot,
      T.size_cut _ h.nonneg, sub_eq_iff_eq_add.mpr h.eq,
      posPart_of_nonneg (mh ▸ mass_nonneg X), size_cut_top, mh, top_inf_eq] at z
    symm
    apply eq_of_le_of_size_eq bot_le
    rw [size_bot]
    linarith only [z]
  rw [pullCut, Subobject.pull_bot, Subobject.kernel_eq_bot_iff, mono_generic_iff] at k
  exact k

private lemma proj_iso (r : 0 ≤ R) (hr : R.IsPin) (e : R.width = m)
    [Neutral X] (h : P.Drop m w) (a : P ⊓ R = 0)
    (i : X ⟶ T.obj w) (mh : mass X = m)
    (hi : pushCut i ⊤ = T.cut w P) :
    IsIso (i ≫ faceπ (T.cut w R)) := by
  have c := T.clear_cut_pin w r hr
  have : Neutral (face (T.cut w R)) := c.quot
  have := T.mono_wing h r e a i mh hi _ c.rational.pull_faceπ_bot
  exact isIso_of_mono_of_deg_le _ (by
    rw [T.mass_face_cut_of_le r (e.le.trans h.le), e, mh]) (by rw [deg_eq_zero, deg_eq_zero])

private lemma apart (p : 0 ≤ P) {q : Place ℚ} (hq : q ∉ P.baseSupport) (hm : 0 ≤ m) :
    P ⊓ (m • Pole.atBase q) = 0 := by
  refine le_antisymm ?_ (le_inf p (smul_nonneg hm (Pole.atBase_nonneg _)))
  rintro (x|y)
  · by_cases h : x.base = q
    · apply inf_le_of_left_le
      by_contra! g
      exact hq (h ▸ Pole.mem_baseSupport g.ne')
    · apply inf_le_of_right_le
      simp [Pole.atBase_inl, h]
  · apply inf_le_of_right_le
    simp

/-- Identify two wings with the same little neutral via a common
complement, here a pin at a third prime. -/
lemma wings (h : P.Drop m w) (k : Q.Drop m w) (hm : 0 ≤ m) :
    ∃ i j : T.obj m ⟶ T.obj w, pushCut i ⊤ = T.cut w P ∧ pushCut j ⊤ = T.cut w Q := by
  have hi : Function.Injective (fun q : Nat.Primes => Place.finite (ratPlace q)) :=
    fun _ _ e => Place.finite.inj e
  obtain ⟨q, hq⟩ := ((P.finite_baseSupport.union Q.finite_baseSupport).preimage
    hi.injOn).exists_notMem
  let R := m • Pole.atBase (.finite q)
  have r : 0 ≤ R := smul_nonneg hm (Pole.atBase_nonneg _)
  have hr : R.IsPin := (Pole.isPin_atBase _).smul _
  have e : R.width = m := by simp [R]
  obtain ⟨p, hp⟩ := exists_ne q
  have := T.proj_iso r hr e (Pole.radix_drop p h.le)
    (Pole.disjoint_smul_atBase (sub_nonneg.mpr h.le) hm (fun h => hp (Place.finite.inj h)))
    _ ((T.mass_obj m).trans (posPart_of_nonneg hm)) (T.push_radix_top p h.le)
  let ι := asIso (T.radix p m w ≫ faceπ (T.cut w R))
  have wing (U : Pole) (hu : U.Drop m w) (a : U ⊓ R = 0) :
      ∃ i : T.obj m ⟶ T.obj w, pushCut i ⊤ = T.cut w U := by
    let f := (sat (T.cut w U)).arrow
    have c := T.clear_cut_pin w hu.nonneg hu.isPin
    have := c.neutral
    have eq : pushCut f ⊤ = T.cut w U := by
      rw [pushCut_top, imageSubobject_mono, Subobject.mk_arrow, c.rational.liftCut_sat]
    have := T.proj_iso r hr e hu a f (by
      rw [← size_liftCut, c.rational.liftCut_sat, T.size_cut _ hu.nonneg,
        sub_eq_iff_eq_add.mpr hu.eq, posPart_of_nonneg hm]) eq
    let i := ι ≪≫ (asIso (f ≫ faceπ (T.cut w R))).symm
    exact ⟨i.hom ≫ f, by rw [pushCut_comp, pushCut_top_of_epi, eq]⟩
  obtain ⟨i, hi⟩ := wing P h (apart h.nonneg (fun g => hq (.inl g)) hm)
  obtain ⟨j, hj⟩ := wing Q k (apart k.nonneg (fun g => hq (.inr g)) hm)
  exact ⟨i,j,hi,hj⟩

variable [Shifts A] {v : Place F} {s : ℝ}

lemma cost_wind (hs : 0 ≤ s) (y : TimeAxis) :
    (wind A F v s y).cost = y.R * (F.mass v * s) := by
  rw [wind, Shift.cost_apply _ (mul_nonneg y.R_pos.le hs), A.weight_shiftAt, Level.mass_smul]
  ring

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
