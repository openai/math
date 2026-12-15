module

public import OAI.NumberTheory.Beal.JetBounds.Descent
public import OAI.NumberTheory.Beal.Cone.Geometry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

/-- Probe with bounded length above floor zero. -/
@[ext]
structure BProbe {ι : Type} {u : Ultrafilter ι} (L : Series u)
    (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  raw : Probe L I X
  floor : Probe.tap 0 ≤ raw
  bd : ∃ r : ℝ, raw.len ≤ Asymptotic.const u r

namespace BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {I J K : Sector} {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {P Q R : BProbe L I X} {F G : BProbe L I Y}
variable {W : World L} {x : W.Val X} {y : W.Val Y}
variable {κ : Type*} {s : Finset κ}

/-! ## Lattice -/

theorem raw_injective : Function.Injective (raw : BProbe L I X → _) :=
  fun _ _ => BProbe.ext

instance : PartialOrder (BProbe L I X) := PartialOrder.lift _ raw_injective

theorem raw_le : P.raw ≤ Q.raw ↔ P ≤ Q := .rfl

theorem raw_mono : Monotone (raw : BProbe L I X → _) :=
  fun _ _ => id

theorem le_iff :
    P ≤ Q ↔ ∀ (W : World L) (x : W.Val X), W.Has Q.raw x → W.Has P.raw x := Probe.le_iff

instance : OrderBot (BProbe L I X) where
  bot := ⟨Probe.tap 0, le_rfl, 0, by simp⟩
  bot_le := floor

@[simp] theorem raw_bot : (⊥ : BProbe L I X).raw = Probe.tap 0 := rfl

theorem bd_of_le {q : Probe L I X} (h : q ≤ P.raw) :
    ∃ r : ℝ, q.len ≤ Asymptotic.const u r :=
  let ⟨r, hr⟩ := P.bd
  ⟨r, (Probe.len_mono h).trans hr⟩

instance : Min (BProbe L I X) where
  min P Q :=
    ⟨P.raw ⊓ Q.raw, le_inf P.floor Q.floor, bd_of_le (P := P) inf_le_left⟩

theorem len_nonneg (P : BProbe L I X) : 0 ≤ P.raw.len := by
  simpa only [Probe.len_tap_zero] using Probe.len_mono P.floor

instance : Max (BProbe L I X) where
  max P Q := ⟨P.raw ⊔ Q.raw, P.floor.trans le_sup_left, by
    obtain ⟨a, ha⟩ := P.bd
    obtain ⟨b, hb⟩ := Q.bd
    refine ⟨a+b, ?_⟩
    apply (le_add_of_nonneg_right (len_nonneg (P ⊓ Q))).trans
    change _ + (P.raw ⊓ Q.raw).len ≤ _
    rw [Probe.len_sup_add_len_inf, map_add]
    exact add_le_add ha hb⟩

instance : Lattice (BProbe L I X) :=
  raw_injective.lattice _ raw_le .rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem raw_sup (P Q : BProbe L I X) : (P ⊔ Q).raw = P.raw ⊔ Q.raw := rfl

@[simp] theorem raw_inf (P Q : BProbe L I X) : (P ⊓ Q).raw = P.raw ⊓ Q.raw := rfl

theorem raw_finset_sup (hne : s.Nonempty) (p : κ → BProbe L I X) :
    (s.sup p).raw = s.sup' hne (fun i => (p i).raw) := by
  rw [← Finset.sup'_eq_sup hne]
  exact map_finset_sup' (⟨raw, raw_sup⟩ : SupHom _ _) hne p

theorem through_sup {α β : Type*} [SemilatticeSup α] [OrderBot α]
    [SemilatticeSup β] [OrderBot β]
    (f : α → β) (h : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (hb : f ⊥ = ⊥)
    (s : Finset κ) (p : κ → α) :
    f (s.sup p) = s.sup (fun i => f (p i)) :=
  map_finset_sup (⟨⟨f, h⟩, hb⟩ : SupBotHom α β) s p

/-! ## Capacity -/

/-- Convert real capacity (normalized by sector mass) to probe length. -/
def scale (u : Ultrafilter ι) (I : Sector) : ℝ →ₗ[ℝ] Asymptotic u :=
  (Asymptotic.const u).comp (I.mass • LinearMap.id)

theorem scale_apply (r : ℝ) : scale u I r = Asymptotic.const u (I.mass * r) := rfl

theorem scale_strictMono : StrictMono (scale u I) :=
  fun _ _ h => Asymptotic.const_strictMono (mul_lt_mul_of_pos_left h I.mass_pos)

theorem scale_inj (u : Ultrafilter ι) (I : Sector) : Function.Injective (scale u I) :=
  scale_strictMono.injective

theorem scale_le (u : Ultrafilter ι) (I : Sector) {r s : ℝ} :
    scale u I r ≤ scale u I s ↔ r ≤ s :=
  scale_strictMono.le_iff_le

/-- Real length, normalized by sector mass. -/
def cap (P : BProbe L I X) : ℝ := Asymptotic.st P.raw.len / I.mass

@[simp] theorem scale_cap (P : BProbe L I X) : scale u I P.cap = P.raw.len := by
  obtain ⟨_, hb⟩ := P.bd
  rw [cap, scale_apply, mul_div_cancel₀ _ I.mass_pos.ne']
  exact Asymptotic.const_st_of_nonneg P.len_nonneg hb

theorem len_raw (P : BProbe L I X) :
    P.raw.len = Asymptotic.const u (I.mass * P.cap) :=
  (scale_cap P).symm

@[simp] theorem cap_bot : (⊥ : BProbe L I X).cap = 0 := by simp [cap]

theorem cap_mono (h : P ≤ Q) : P.cap ≤ Q.cap := by
  rw [← scale_le u I, scale_cap, scale_cap]
  exact Probe.len_mono h

theorem cap_nonneg (P : BProbe L I X) : 0 ≤ P.cap := by
  rw [← cap_bot (L := L) (I := I) (X := X)]
  exact cap_mono bot_le

/-- Capacity squeeze. -/
theorem eq_of_cap_le (h : P ≤ Q) (hc : Q.cap ≤ P.cap) : P = Q := by
  rw [← scale_le u I, scale_cap, scale_cap] at hc
  exact raw_injective (Probe.eq_of_len_le h hc)

@[simp] theorem cap_le_zero : P.cap ≤ 0 ↔ P = ⊥ :=
  ⟨fun h => (eq_of_cap_le bot_le (by simpa)).symm, by rintro rfl; simp⟩

@[simp] theorem cap_eq_zero : P.cap = 0 ↔ P = ⊥ := by
  rw [← cap_le_zero, le_antisymm_iff, and_iff_left P.cap_nonneg]

theorem cap_modular (P Q : BProbe L I X) :
    (P ⊔ Q).cap + (P ⊓ Q).cap = P.cap + Q.cap := by
  apply scale_inj u I
  simp only [map_add, scale_cap, raw_sup, raw_inf, Probe.len_sup_add_len_inf]

theorem cap_sup_le (P Q : BProbe L I X) : (P ⊔ Q).cap ≤ P.cap + Q.cap := by
  rw [← cap_modular]
  exact le_add_of_nonneg_right (cap_nonneg _)

theorem cap_finset_sup_le (s : Finset κ) (p : κ → BProbe L I X) :
    (s.sup p).cap ≤ ∑ i ∈ s, (p i).cap := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (cap_sup_le ..).trans (by gcongr)

/-- Real defect: price for adding `P` given `Q`. -/
def defect (P Q : BProbe L I X) : ℝ := (P ⊔ Q).cap - Q.cap

@[simp] theorem scale_defect (P Q : BProbe L I X) :
    scale u I (P.defect Q) = P.raw.defect Q.raw := by
  rw [defect, map_sub, scale_cap, scale_cap, raw_sup, Probe.defect]

theorem defect_raw (P Q : BProbe L I X) :
    P.raw.defect Q.raw = Asymptotic.const u (I.mass * P.defect Q) :=
  (scale_defect P Q).symm

theorem defect_of_ge (h : Q ≤ P) : P.defect Q = P.cap - Q.cap := by
  rw [defect, sup_eq_left.mpr h]

theorem defect_inf (P Q : BProbe L I X) :
    P.defect Q = P.cap - (P ⊓ Q).cap := by
  rw [defect, sub_eq_sub_iff_add_eq_add, cap_modular]

theorem cap_sub_le_defect (P Q : BProbe L I X) :
    P.cap - Q.cap ≤ P.defect Q :=
  sub_le_sub_right (cap_mono le_sup_left) _

theorem defect_le_cap (P Q : BProbe L I X) : P.defect Q ≤ P.cap := by
  rw [defect_inf]
  exact sub_le_self _ (cap_nonneg _)

@[simp] theorem defect_bot (P : BProbe L I X) : P.defect ⊥ = P.cap := by simp [defect]

theorem defect_triangle (P Q R : BProbe L I X) :
    P.defect R ≤ P.defect Q + Q.defect R := by
  rw [← scale_le u I, map_add, scale_defect, scale_defect, scale_defect]
  exact Probe.defect_triangle ..

theorem defect_mono {P' Q' : BProbe L I X} (hp : P ≤ P') (hq : Q' ≤ Q) :
    P.defect Q ≤ P'.defect Q' := by
  rw [← scale_le u I, scale_defect, scale_defect]
  exact Probe.defect_mono hp hq

theorem defect_sup_right (P Q R : BProbe L I X) :
    (P ⊔ R).defect (Q ⊔ R) ≤ P.defect Q := by
  rw [← scale_le u I, scale_defect, scale_defect]
  exact Probe.defect_sup_right ..

theorem defect_sup {P Q P' Q' : BProbe L I X} :
    (P ⊔ P').defect (Q ⊔ Q') ≤ P.defect Q + P'.defect Q' := by
  refine (defect_triangle _ (Q ⊔ P') _).trans (add_le_add (defect_sup_right ..) ?_)
  rw [sup_comm, sup_comm Q Q']
  exact defect_sup_right ..

theorem defect_finset_sup (s : Finset κ) (p q : κ → BProbe L I X) :
    (s.sup p).defect (s.sup q) ≤ ∑ i ∈ s, (p i).defect (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert, Finset.sup_insert]
    exact defect_sup.trans (by gcongr)

/-! ## Pull -/

section Pull
variable (f : ∀ i, X i →+ Y i)

theorem len_pull (F : BProbe L I Y) :
    (F.raw.pull 0 f).len ≤ F.raw.len := by
  simpa only [Probe.cap_zero] using Probe.cap_pull_le f F.raw F.floor

def pull (F : BProbe L I Y) (f : ∀ i, X i →+ Y i) : BProbe L I X :=
  ⟨F.raw.pull 0 f, Probe.tap_le_pull ..,
    let ⟨r, h⟩ := F.bd; ⟨r, (len_pull f F).trans h⟩⟩

theorem raw_pull (F : BProbe L I Y) : (F.pull f).raw = F.raw.pull 0 f := rfl

@[simp] theorem pull_bot : (⊥ : BProbe L I Y).pull f = ⊥ :=
  raw_injective (Probe.pull_tap ..)

theorem pull_sup (F G : BProbe L I Y) :
    (F ⊔ G).pull f = F.pull f ⊔ G.pull f :=
  raw_injective (Probe.pull_sup ..)

theorem pull_mono (h : F ≤ G) : F.pull f ≤ G.pull f :=
  Probe.pull_mono f h

theorem pull_finset_sup (s : Finset κ) (p : κ → BProbe L I Y) :
    (s.sup p).pull f = s.sup (fun i => (p i).pull f) :=
  through_sup (fun F => pull F f) (pull_sup f) (pull_bot f) s p

theorem defect_pull_le (F G : BProbe L I Y) :
    (F.pull f).defect (G.pull f) ≤ F.defect G := by
  rw [← scale_le u I, scale_defect, scale_defect]
  exact Probe.defect_pull_le ..

theorem cap_pull_le (F : BProbe L I Y) : (F.pull f).cap ≤ F.cap := by
  simpa only [pull_bot, defect_bot] using defect_pull_le f F ⊥

theorem cap_pull (F : BProbe L I Y)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull f).cap = F.cap := by
  apply scale_inj u I
  rw [scale_cap, scale_cap, raw_pull]
  simpa only [Probe.cap_zero] using Probe.cap_pull_of_surjective f F.raw F.floor hf

theorem pull_le_iff (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull f ≤ G.pull f ↔ F ≤ G :=
  Probe.pull_le_iff_of_surjective f G.floor hf

theorem pull_inj (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull f = G.pull f ↔ F = G := by
  rw [le_antisymm_iff, pull_le_iff f hf, pull_le_iff f hf, ← le_antisymm_iff]

theorem pull_loss_mono (h : F ≤ G) :
    F.cap - (F.pull f).cap ≤ G.cap - (G.pull f).cap := by
  rw [sub_le_sub_iff, add_comm, ← sub_le_sub_iff,
    ← defect_of_ge h, ← defect_of_ge (pull_mono f h)]
  exact defect_pull_le ..

theorem cap_pull_sub (h : F ≤ G) (hs : (G.pull f).cap = G.cap) :
    (F.pull f).cap = F.cap :=
  le_antisymm (cap_pull_le ..)
    (sub_nonpos.mp (by simpa only [hs, sub_self] using pull_loss_mono f h))

variable {f}

theorem has_pull :
    W.Has (F.pull f).raw x ↔
      W.Has (Probe.tap 0 : Probe L I X) x ∧
      W.Has F.raw (fun i w => f i (x i w)) := World.has_pull

end Pull

theorem eq_semantic
    (h : ∀ (W : World L) (x : W.Val X), W.Has (Probe.tap 0 : Probe L I X) x →
      (W.Has P.raw x ↔ W.Has Q.raw x)) : P = Q :=
  le_antisymm
    (le_iff.mpr fun W x hx => (h W x (hx.mono Q.floor)).mpr hx)
    (le_iff.mpr fun W x hx => (h W x (hx.mono P.floor)).mp hx)

/-- Tap image (also for non-homogeneous maps). -/
theorem tap_map {a : Plane}
    (hx : W.Has (Probe.tap a : Probe L I X) x) (f : ∀ i, X i → Y i) :
    W.Has (Probe.tap a : Probe L I Y) (fun i w => f i (x i w)) :=
  World.has_tap.mpr ⟨hx.typed.map f, (World.has_tap.mp hx).2.map f⟩

@[simp] theorem pull_id (P : BProbe L I X) :
    P.pull (fun i => .id (X i)) = P := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, and_iff_right hx]
  rfl

theorem pull_pull (F : BProbe L I Z) (f : ∀ i, Y i →+ Z i)
    (g : ∀ i, X i →+ Y i) :
    (F.pull f).pull g = F.pull (fun i => (f i).comp (g i)) := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, has_pull, has_pull,
    and_iff_right (tap_map hx (fun i => g i))]
  rfl

theorem pull_congr (F : BProbe L I Y) {f g : ∀ i, X i →+ Y i}
    (h : ∀ᶠ i in u, ∀ x, f i x = g i x) :
    F.pull f = F.pull g := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, has_pull, and_iff_right hx, and_iff_right hx]
  exact ⟨fun hf => hf.congr (h.mono fun _ hi => funext fun _ => hi _),
    fun hg => hg.congr (h.mono fun _ hi => funext fun _ => (hi _).symm)⟩

theorem pull_zero (F : BProbe L I Y) :
    F.pull (0 : ∀ i, X i →+ Y i) = ⊥ :=
  le_bot_iff.mp (le_iff.mpr fun _ _ hx => has_pull.mpr ⟨hx, World.has_zero⟩)

theorem pull_add_le (F : BProbe L I Y) (f g : ∀ i, X i →+ Y i) :
    F.pull (f + g) ≤ F.pull f ⊔ F.pull g := by
  refine le_iff.mpr fun W x hx => ?_
  rw [raw_sup, World.has_sup, has_pull, has_pull] at hx
  exact has_pull.mpr ⟨hx.1.1, hx.1.2.add hx.2.2⟩

/-! ## Ceilings -/

/-- A ceiling, i.e. vertical tap upper bound. -/
def Ceil (P : BProbe L I X) (t : ℝ) : Prop := P.raw ≤ Probe.tap (up t)

variable {t t' : ℝ}

theorem Ceil.mono (h : P.Ceil t) (ht : t ≤ t') : P.Ceil t' :=
  h.trans (Probe.tap_mono fun _ _ => by simpa)

theorem Ceil.of_le (h : Q.Ceil t) (hp : P ≤ Q) : P.Ceil t :=
  (raw_mono hp).trans h

theorem ceil_bot (ht : 0 ≤ t) : (⊥ : BProbe L I X).Ceil t :=
  Probe.tap_mono fun _ _ => by simpa

theorem Ceil.sup (h : P.Ceil t) (h' : Q.Ceil t) : (P ⊔ Q).Ceil t :=
  sup_le h h'

theorem ceil_finset_sup {p : κ → BProbe L I X} (ht : 0 ≤ t)
    (h : ∀ i ∈ s, (p i).Ceil t) : (s.sup p).Ceil t := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa only [Finset.sup_empty] using (ceil_bot (L := L) (I := I) (X := X) ht)
  rw [Ceil, raw_finset_sup hne]
  exact (Finset.sup'_le_iff hne _).mpr h

theorem Ceil.pull (h : F.Ceil t) (ht : 0 ≤ t) (f : ∀ i, X i →+ Y i) :
    (F.pull f).Ceil t :=
  Probe.le_iff.mpr fun _ _ hx =>
    has_pull.mpr ⟨hx.mono (Probe.tap_mono fun _ _ => by simpa), (tap_map hx _).mono h⟩

section Tap

variable {A : Type} [Finite A] [AddCommGroup A]

theorem len_up (t : ℝ) :
    (Probe.tap (up t) : Probe L I (fun _ => A)).len =
      scale u I (t * Real.log (Nat.card A)) := by
  rw [Probe.len_tap, Asymptotic.mk_const, Sector.dot_up, mul_assoc, scale_apply]

/-- Vertical tap (negative heights clipped at zero) on constant alphabet. -/
def tap (t : ℝ) : BProbe L I (fun _ => A) :=
  ⟨Probe.tap (up (max t 0)), Probe.tap_mono fun _ _ => by simp,
    by rw [len_up, scale_apply]; exact ⟨_, le_rfl⟩⟩

theorem tap_mono (h : t ≤ t') : (tap t : BProbe L I (fun _ => A)) ≤ tap t' :=
  Probe.tap_mono fun _ _ => by simpa using (max_le_max h (le_refl 0))

theorem raw_tap (h : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => A)).raw = Probe.tap (up t) :=
  congrArg (Probe.tap ∘ up) (max_eq_left h)

theorem le_tap {P : BProbe L I (fun _ => A)} (h : 0 ≤ t) :
    P ≤ tap t ↔ P.Ceil t := by rw [← raw_le, raw_tap h, Ceil]

theorem ceil_tap (h : 0 ≤ t) : (tap t : BProbe L I (fun _ => A)).Ceil t :=
  (le_tap h).mp le_rfl

@[simp] theorem tap_zero : (tap 0 : BProbe L I (fun _ => A)) = ⊥ :=
  raw_injective (by rw [raw_tap le_rfl, up_zero, raw_bot])

theorem cap_tap (h : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => A)).cap = t * Real.log (Nat.card A) := by
  apply scale_inj u I
  rw [scale_cap, raw_tap h, len_up]

end Tap

/-! ## Cooling down to the floor -/

theorem raw_cool_le (P : BProbe L I X) (h : 0 ≤ t) :
    P.raw.shift (-up t) ⊔ Probe.tap 0 ≤ P.raw := by
  refine sup_le ?_ P.floor
  nth_rw 2 [← P.raw.shift_zero]
  exact Probe.shift_mono _ fun _ _ => by simpa

def cool (P : BProbe L I X) (t : ℝ) : BProbe L I X :=
  ⟨P.raw.shift (-up (max t 0)) ⊔ Probe.tap 0, le_sup_right,
    bd_of_le (raw_cool_le P (le_max_right _ _))⟩

theorem cool_le (P : BProbe L I X) (t : ℝ) : P.cool t ≤ P :=
  raw_cool_le P (le_max_right _ _)

theorem raw_cool (P : BProbe L I X) (h : 0 ≤ t) :
    (P.cool t).raw = P.raw.shift (-up t) ⊔ Probe.tap 0 := by
  simp only [cool, max_eq_left h]

@[simp] theorem cool_bot (t : ℝ) : (⊥ : BProbe L I X).cool t = ⊥ :=
  le_bot_iff.mp (cool_le _ _)

theorem cool_sup (P Q : BProbe L I X) (t : ℝ) :
    (P ⊔ Q).cool t = P.cool t ⊔ Q.cool t := by
  apply raw_injective
  simp only [cool, raw_sup, Probe.shift_sup]
  rw [sup_sup_sup_comm _ (Probe.tap 0), sup_idem]

theorem cool_finset_sup (s : Finset κ) (p : κ → BProbe L I X) (t : ℝ) :
    (s.sup p).cool t = s.sup (fun i => (p i).cool t) :=
  through_sup (fun P => cool P t) (fun _ _ => cool_sup ..) (cool_bot _) s p

theorem cool_pull (F : BProbe L I Y) (f : ∀ i, X i →+ Y i) (t : ℝ) :
    (F.pull f).cool t = (F.cool t).pull f := by
  apply raw_injective
  simp only [cool, raw_pull, Probe.pull_sup, Probe.shift_pull, zero_add, Probe.pull_tap]
  rw [← Probe.pull_raise, sup_eq_left.mpr (Probe.tap_le_pull ..)]
  intro r _
  simp

theorem shift_cool (P : BProbe L I X) (h : 0 ≤ t) :
    (P.cool t).raw.shift (up t) = P.raw ⊔ Probe.tap (up t) := by
  rw [raw_cool P h, Probe.shift_sup, Probe.shift_shift, neg_add_cancel, Probe.shift_zero,
    Probe.shift_tap, zero_add]

theorem defect_up (P : BProbe L I X) (h : 0 ≤ t) :
    P.raw.defect (Probe.tap (up t)) = scale u I (P.cool t).cap := by
  rw [Probe.defect, ← shift_cool P h, Probe.len_shift, add_sub_cancel_right, scale_cap]

end BProbe

end OAI.NumberTheory.Beal.ProbeCalculus
