module

public import OAI.NumberTheory.Langlands.BlochKato.Tone.Chime.AddTone
public import OAI.NumberTheory.Langlands.BlochKato.EngineSplit
public import OAI.NumberTheory.Langlands.BlochKato.ShellCaps
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.EN.Grade

/-!
# Thermal grading

For a translation-invariant nonnegative tone the induced ultrametric
on the quotient of any flag admits an isometric section. In the
resulting coordinates the tone is split. We show that after heating
the quotient, one has a splitting formula in the *original* section
coordinates too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Tone

open Lab EN _root_.Filter

variable {A L Q : ALab finiteKit} {t : Tone L.lab}

/-- Valid bright tones are indeed nonnegative ultrametrics. -/
theorem Bright.chime (h : Bright L t) (ht : Good t) : Chime L t where
  nonneg := h.nonneg
  self := ht.self
  trans := h.add
  symm x y := by
    rcases ht with ⟨ι, _, K, p, s, rfl⟩
    by_cases h : x = y
    · rw [h]
    apply le_antisymm
    · exact (ofParts_le _ _ h).mpr fun i hi => le_ofParts _ _ (Ne.symm hi)
    · exact (ofParts_le _ _ (Ne.symm h)).mpr fun i hi => le_ofParts _ _ (Ne.symm hi)
  tri x y z := by
    by_cases e : x = z
    · rw [e, ht.self]
      exact le_max_of_le_left (h.nonneg ..)
    rcases ht with ⟨ι, _, K, p, s, rfl⟩
    refine (ofParts_le _ _ e).mpr fun i hi => ?_
    rcases eq_or_ne (p.get i x) (p.get i y) with he | he
    · exact le_max_of_le_right (le_ofParts _ _ (ne_of_eq_of_ne he.symm hi))

    · exact le_max_of_le_left (le_ofParts _ _ he)

/-- Restrict the tone to the kernel of a flag. -/
def ker (t : Tone L.lab) (f : ALab.Flag A L Q) : Tone A.lab :=
  pull f.i t

/-- Quotient tone, taking the minimum among lifts. -/
def quot (t : Tone L.lab) (f : ALab.Flag A L Q) : Tone Q.lab :=
  fun q r => ⨅ z : {z : L // f.p z = q-r}, t z 0

namespace Chime

variable (h : Chime L t) (f : ALab.Flag A L Q)
include h

theorem ker_chime : Chime A (ker t f) := h.pull f.i.addHom

theorem quot_le (x y : L) : quot t f (f.p x) (f.p y) ≤ t x y := by
  rw [← h.trans_zero x y]
  exact ciInf_le (f := fun z : {z : L // f.p z = f.p x - f.p y} => t z 0)
    (Set.finite_range _).bddBelow ⟨x-y, map_sub ..⟩

theorem lift_eq (q : Q) (y : L) :
    ∃ x, f.p x = q ∧ quot t f q (f.p y) = t x y := by
  have : Nonempty {z : L // f.p z = q - f.p y} := by
    obtain ⟨z,hz⟩ := f.surjective (q - f.p y)
    exact ⟨z,hz⟩
  obtain ⟨⟨z,hz⟩, e⟩ := (Set.range_nonempty
    (fun z : {z : L // f.p z = q - f.p y} => t z 0)).csInf_mem (Set.finite_range _)
  refine ⟨z+y, by rw [map_add, hz, sub_add_cancel], ?_⟩
  rw [← h.trans_zero, add_sub_cancel_right]
  exact e.symm

theorem quot_chime : Chime Q (quot t f) := by
  have hn : 0 ≤ quot t f := by
    intro q r
    obtain ⟨y,rfl⟩ := f.surjective r
    obtain ⟨x,_,e⟩ := h.lift_eq f q y
    exact (h.nonneg x y).trans e.ge
  have hs q r : quot t f q r ≤ quot t f r q := by
    obtain ⟨x,rfl⟩ := f.surjective q
    obtain ⟨y,rfl,e⟩ := h.lift_eq f r x
    rw [e, h.symm]
    exact h.quot_le f x y
  exact {
    nonneg := hn
    symm := fun q r => (hs q r).antisymm (hs r q)
    self q := by
      obtain ⟨x,rfl⟩ := f.surjective q
      exact le_antisymm ((h.quot_le f x x).trans (h.self _).le) (hn _ _)
    trans q r u := by exact congrArg (fun v => ⨅ z : {z : L // f.p z = v}, t z 0) (by simp)
    tri q r s := by
      obtain ⟨z,rfl⟩ := f.surjective s
      obtain ⟨y,rfl,e⟩ := h.lift_eq f r z
      obtain ⟨x,rfl,d⟩ := h.lift_eq f q y
      rw [e,d]
      exact (h.quot_le f x z).trans (h.tri x y z)
  }

/-- Ultrametric section. Extend one point at a time, via a nearest point. -/
theorem section_quot : ∃ u : Q → L, (∀ q, f.p (u q) = q) ∧
    ∀ q r, t (u q) (u r) = quot t f q r := by
  classical
  have hq := h.quot_chime f

  suffices ∀ s : Finset Q, ∃ u : Q → L, (∀ q, f.p (u q) = q) ∧
      ∀ q ∈ s, ∀ r ∈ s, t (u q) (u r) ≤ quot t f q r by
    let ff := Fintype.ofFinite Q
    obtain ⟨u,hu,e⟩ := this Finset.univ
    refine ⟨u,hu,fun q r => le_antisymm (e q (by simp) r (by simp)) ?_⟩
    simpa only [hu] using h.quot_le f (u q) (u r)
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨f.σ, f.sec, by simp⟩
  | @insert q s hs ih =>
    obtain ⟨u,hu,e⟩ := ih
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact ⟨u,hu, by simp [h.self, hq.self]⟩
    obtain ⟨r,hr,m⟩ := Finset.exists_min_image s (quot t f q) ne
    obtain ⟨x,hx,d⟩ := h.lift_eq f q (u r)
    rw [hu] at d
    have aux p (hp : p ∈ s) : t x (u p) ≤ quot t f q p := by
      apply (h.tri x (u r) (u p)).trans
      rw [← d]
      have low := m p hp
      have mid := hq.tri r q p
      rw [hq.symm r q, max_eq_right low] at mid
      exact max_le low ((e r hr p hp).trans mid)
    refine ⟨fun p => if p = q then x else u p, fun p => ?_, fun p hp r hr => ?_⟩ <;> beta_reduce
    · split
      · subst p; exact hx
      · exact hu _

    · simp only [Finset.mem_insert] at hp hr
      split <;> split
      · subst p; subst r; rw [h.self, hq.self]
      · subst p; exact aux r (hr.resolve_left ‹_›)
      · subst r; rw [h.symm, hq.symm]; exact aux p (hp.resolve_left ‹_›)
      · exact e p (hp.resolve_left ‹_›) r (hr.resolve_left ‹_›)

theorem split_tone (he : ∀ q r, t (f.σ q) (f.σ r) = quot t f q r) :
    Tone.pull f.coord.symm t = (quot t f).product (ker t f) := by
  funext ⟨q,a⟩ ⟨r,b⟩
  unfold Tone.pull product
  simp only [f.coord_symm_apply]
  split
  · subst r
    rw [add_comm _ (f.i a), add_comm _ (f.i b), h.trans]
    rfl
  split
  · subst b
    rw [h.trans, he]
  let x := f.σ q + f.i a
  let y := f.σ r + f.i b
  let z := f.σ r + f.i a
  have e₁ : t x z = quot t f q r := (h.trans ..).trans (he q r)
  have e₂ : t z y = ker t f a b := by
    unfold z y; rw [add_comm _ (f.i a), add_comm _ (f.i b), h.trans]; rfl
  have low : t x z ≤ t x y := by
    rw [e₁]
    simpa [x,y,f.p_i,f.sec] using h.quot_le f x y
  rw [← e₁, ← e₂]
  exact le_antisymm (h.tri x z y)
    (max_le low ((h.tri z x y).trans (max_le ((h.symm z x).le.trans low) le_rfl)))

open Classical in
/-- Intrinsic description of the product in the heated coordinates. -/
theorem pull_hot {s : ℝ} (hs : ∀ x y, t x y ≤ s) (x y) :
    Tone.pull f.coord (((quot t f).shift s).product (ker t f)) x y =
      (if f.p x = f.p y then t x y else quot t f (f.p x) (f.p y) + s) := by
  classical
  obtain ⟨⟨q,a⟩,rfl⟩ := f.coord.symm.surjective x
  obtain ⟨⟨r,b⟩,rfl⟩ := f.coord.symm.surjective y
  unfold Tone.pull
  rw [Gate.apply_symm_apply, Gate.apply_symm_apply]
  simp only [product, shift, f.coord_symm_apply, map_add, f.sec, f.p_i, add_zero]
  split
  · subst r
    rw [add_comm _ (f.i a), add_comm _ (f.i b), h.trans]
    rfl
  split
  · rfl
  · exact max_eq_left ((hs ..).trans (le_add_of_nonneg_left ((h.quot_chime f).nonneg q r)))

variable (G : Geo finiteKit)

/-- Exact splitting after heating a quotient. -/
theorem heat_flag {s : ℝ} (hs : ∀ x y, t x y ≤ s) :
    heat (.fst ..) (push f.coord (state G t)) s =
      warm (state G (quot t f)) s ⊗ₑ state G (ker t f) := by
  have hs0 := (h.nonneg (0 : L) (0 : L)).trans (hs ..)
  obtain ⟨u, hu, e⟩ := h.section_quot f
  let g := f.withSection ⟨u,trivial⟩ hu
  have hspl : push g.coord (state G t) = state G (quot t g) ⊗ₑ state G (ker t g) := by
    rw [← state_product G (h.quot_chime g).good (h.ker_chime g).good,
      ← h.split_tone g e, state_pull _ _ h.good]
    rfl
  rw [← push_heat _ f.piece _ (fun _ _ => Iff.rfl)]
  apply push_injective f.coord.symm
  rw [push_symm_push]
  have hp (d : ALab.Flag A L Q) :
      push d.coord.symm (warm (state G (quot t d)) s ⊗ₑ state G (ker t d)) =
      state G (Tone.pull d.coord (((quot t d).shift s).product (ker t d))) := by
    have hq := (h.quot_chime d).good
    have hk := (h.ker_chime d).good
    rw [state_pull _ _ ((hq.shift s).product hk), state_product _ (hq.shift s) hk,
      state_shift _ hq]
  have hh : Tone.pull f.coord (((quot t f).shift s).product (ker t f)) =
      Tone.pull g.coord (((quot t g).shift s).product (ker t g)) := by
    funext x y
    exact (h.pull_hot f hs x y).trans (h.pull_hot g hs x y).symm

  rw [hp, hh, ← hp]
  apply push_injective g.coord
  rw [push_push_symm, push_heat _ _ (.fst ..), hspl, heat_fst _ _ hs0]
  intro x y
  change (f.coord x).1 = (f.coord y).1 ↔ (g.coord x).1 = (g.coord y).1
  simp only [ALab.Flag.coord_fst]; rfl

theorem eventually_heat_flag : ∀ᶠ s in atTop,
    heat (.fst ..) (push f.coord (state G t)) s =
      warm (state G (quot t f)) s ⊗ₑ state G (ker t f) := by
  have : ∀ᶠ s in atTop, ∀ x y, t x y ≤ s :=
    eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_ge_atTop _
  exact this.mono fun _ => h.heat_flag f G

theorem grade_flag :
    grade (push f.coord (state G t)) = (state G (quot t f), state G (ker t f)) := by
  obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop 0).and (h.eventually_heat_flag f G)).exists
  exact grade_eq_of_heat _ _ _ hs hs'

end Chime

namespace Veil

variable {u : Tone (Q.lab.prod A.lab)}

theorem quot_zero (h : Veil Q A u) (hu : u.Good) :
    quot u (.split Q A) = 0 := by
  funext q r
  let f := ALab.Flag.split Q A
  have ht := h.toBright.chime hu
  have hq := ht.quot_chime f
  obtain ⟨a,ha⟩ := h.cold (q-r)
  change quot u f q r = 0
  rw [← hq.trans_zero]
  exact le_antisymm ((ht.quot_le f (q-r,a) (0,0)).trans ha.le) (hq.nonneg _ _)

/-- Heat a masked tone along the register projected onto by its cold kernel. -/
theorem heat_veil (G : Geo finiteKit) (h : Veil Q A u) (hu : u.Good) :
    ∀ᶠ s in atTop, heat (.fst ..) (state G u) s =
      warm (0 : State G Q.lab) s ⊗ₑ state G (ker u (.split Q A)) := by
  filter_upwards [(h.toBright.chime hu).eventually_heat_flag (.split Q A) G] with s hs
  rw [h.quot_zero hu, state_zero, ALab.Flag.split_coord, push_refl] at hs
  exact hs

theorem of_smul {s : ℝ} (hs : 0 < s) (h : Veil Q A (s • u)) : Veil Q A u where
  nonneg x y := nonneg_of_mul_nonneg_right (h.nonneg x y) hs
  add x y z := mul_left_cancel₀ hs.ne' (h.add x y z)
  cold x := (h.cold x).imp fun _ e => (mul_eq_zero.mp e).resolve_left hs.ne'

end Veil


namespace Chime

variable {u : Tone A.lab} (h : Chime L t) (k : Chime A u)
include h

include k in
theorem product_apply_max (x y : L.lab.prod A.lab) :
    product t u x y = max (t x.1 y.1) (u x.2 y.2) := by
  unfold product
  split
  · rename_i e; rw [e, h.self]; exact (max_eq_right (k.nonneg ..)).symm
  split
  · rename_i e; rw [e, k.self]; exact (max_eq_left (h.nonneg ..)).symm
  · rfl

variable (G : Geo finiteKit)

include k in
/-- Thermal states emit along any nonexpanding reading. -/
theorem emit (g : Map L.lab A.lab) (hle : ∀ x y, u (g x) (g y) ≤ t x y) :
    Emit A g (state G t) (state G u) := by
  let e := shear A g
  have eq : Tone.pull e (product t u) = product t u := by
    funext ⟨x,a⟩ ⟨y,b⟩
    unfold Tone.pull e
    rw [shear_apply, shear_apply, h.product_apply_max k, h.product_apply_max k]
    let p : A := a + g x
    let q : A := b + g x
    let r : A := b + g y
    have pq : u p q = u a b := k.trans a b (g x)
    have qr : u q r ≤ t x y := by
      unfold q r
      rw [add_comm b, add_comm b, k.trans]
      exact hle _ _
    change max (t x y) (u p r) = max (t x y) (u a b)
    rw [← pq]

    exact le_antisymm
      (max_le (le_max_left ..) ((k.tri p q r).trans
        (max_le (le_max_right ..) (le_max_of_le_left qr))))
      (max_le (le_max_left ..) ((k.tri p r q).trans
        (max_le (le_max_right ..) (le_max_of_le_left ((k.symm r q).le.trans qr)))))
  change push e _ = _
  rw [← state_product G h.good k.good]
  apply push_injective e.symm
  rw [push_symm_push, ← state_pull G e (h.good.product k.good), eq]

theorem low {s : ℝ} (hs : 0 ≤ s) (hle : ∀ x y, x ≠ y → s ≤ t x y) :
    Low L (.id _) (state G t) s := by
  rw [Low, ← state_full]
  apply h.emit (.full hs) G
  intro x y
  unfold Tone.full
  split
  · exact h.nonneg ..
  · exact hle x y ‹_›

theorem high {s : ℝ} (hs : ∀ x y, t x y ≤ s) :
    High (.reg L) (state G t) s := by
  have hs0 : 0 ≤ s := (h.nonneg (0:L) (0:L)).trans (hs ..)
  change Emits L (anchor G _ s) _
  rw [← state_full]
  apply (full hs0).emit h G
  intro x y
  unfold Tone.full
  split
  · subst y; exact (h.self _).le
  · exact hs ..

theorem emitsPos : EmitsPos L (state G t) := by
  obtain ⟨s,hs⟩ := (eventually_all.mpr fun x => eventually_all.mpr fun y =>
    eventually_ge_atTop (t x y)).exists
  have ht := h.low G le_rfl (fun x y _ => h.nonneg x y)

  exact {
    emits := h.emit h G _ fun _ _ => le_rfl
    capped := ⟨0, s, (h.nonneg (0:L) (0:L)).trans (hs ..), ht, h.high G hs⟩
    nonneg := by rw [← anchor_zero G L.lab]; exact ht
  }

end Chime

end OAI.NumberTheory.Langlands.BlochKato.Tone
