module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Glue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Balance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-! # Mixed priors on a primary tape

A place precondition slides the width (scalar rebasing). In particular
the degree formula, the max rule and complementary splitting hold
for mixed priors.

For the matrix argument later, also note that this scalar rebasing
commutes with matrices, and adds on pure pin cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}

variable {p q : Pole} {u v : ℝ}

/-- A pure pin effective at the working level. -/
structure Pin (F : Level) (p : Pole) : Prop where
  nn : 0 ≤ p
  val : p.Valid F

namespace Pin

lemma width (h : Pin F p) : 0 ≤ p.width := Pole.width_nonneg h.nn

lemma zero : Pin F 0 := ⟨le_rfl,.zero⟩

lemma add (h : Pin F p) (k : Pin F q) : Pin F (p+q) := ⟨add_nonneg h.nn k.nn, h.val.add k.val⟩

lemma sup (h : Pin F p) (k : Pin F q) : Pin F (p⊔q) := ⟨h.nn.trans le_sup_left, h.val.sup k.val⟩

lemma pin (hp : 0 ≤ p) (hl : p.AtLevel F) : Pin F p.pin :=
  ⟨Pole.pin_nonneg hp, by simp, hl.pin⟩

end Pin

def scalar (F : Level) (c : Coords σ) (p : Pole) : Mat c c :=
  fun n ↦ balance F (p.width • Pole.H - p) (σ.k n) • 1

lemma scalar_inj (F : Level) (c : Coords σ) (p) : Inj σ (scalar F c p) := by
  refine Eventually.of_forall fun n x y e ↦ ?_
  simpa [scalar, Matrix.smul_mulVec, smul_right_inj (balance_ne_zero _ _ _)] using e

namespace Pin

variable (hp : Pin F p)
include hp

private lemma balance_ok :
    Balance (p.width • Pole.H - p) F (balance F (p.width • Pole.H - p)) :=
  balance_spec ((valH _).sub hp.val) (by simp)

lemma mat_scalar (c : Coords σ) :
    MatBound σ F (p.width • Pole.H - p) (scalar F c p) := by
  apply Bound.of_range (hp.balance_ok.scalarBound σ)
  refine Eventually.of_forall ?_
  rintro n ⟨i,j⟩
  by_cases h : i = j
  · right
    exact ⟨(), by simp [scalar, h]⟩
  · left
    simp [scalar, h]

lemma allowed (c : Coords σ) : Allowed σ F p.width (scalar F c p) := by
  have le := sub_le_self (p.width • Pole.H) hp.nn
  refine ⟨(hp.mat_scalar c).mono le, Eventually.of_forall (fun n i j ↦ ?_)⟩
  simp only [scalar, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split
  · rw [mul_one]; exact hp.balance_ok.integral le _
  · rw [mul_zero]; exact isIntegral_zero

lemma at_gap (c : Coords σ) (e : v-u = p.width) :
    Allowed σ F (v-u) (scalar F c p) := e.symm ▸ hp.allowed c

end Pin

variable (c : Coords σ)

lemma size_wirePin (u : ℝ) (hp : Pin F p) :
    size (wirePin F c u p) = cap F c * (u - p.width)⁺ := by
  have := roomIncl_mono (c := c) ((valH u).sub hp.val) (valH _) (sub_le_self _ hp.nn)
  rw [wirePin, size_imageSubobject, rk_of_mono, len_room]
  simp

lemma wirePin_zero (F : Level) (u : ℝ) : wirePin F c u 0 = ⊤ := by
  apply size_eq_size_top.mp
  simp [size_wirePin c u Pin.zero, len_wire]

lemma push_wirePin_le {c d : Coords σ} (hp : Pin F p) (hq : Pin F q)
    {M : Mat c d} (hM : MatBound σ F (v • Pole.H - u • Pole.H) M)
    (hM' : MatBound σ F ((v • Pole.H - q) - (u • Pole.H - p)) M) :
    (wirePin F c u p).push (feed F u v M) ≤ wirePin F d v q := by
  have hp' := (valH u).sub hp.val
  have hq' := (valH v).sub hq.val
  have h : roomIncl c F (u • Pole.H - p) _ ≫ feed F u v M =
      roomMap c d F _ (v • Pole.H - q) M ≫ roomIncl d F _ _ := by
    apply room_ext hp'
    intro I x hx
    have lp := sub_le_self (u • Pole.H) hp.nn
    rw [feed, CountCat.app_comp, CountCat.app_comp, roomIncl_read hp' (valH _) lp hx,
      roomMap_read (valH _) (valH _) hM (hx.mono lp), roomMap_read hp' hq' hM' hx,
      roomIncl_read hq' (valH _) (sub_le_self _ hq.nn) (hM'.run hx)]
  rw [wirePin, ← image_comp,h,image_comp]
  exact push_le_image ..

lemma push_scalar_wirePin (hp : Pin F p) (hq : Pin F q) (e : v-u = p.width) :
    (wirePin F c u q).push (feed F u v (scalar F c p)) = wirePin F c v (p+q) := by
  have h := hp.at_gap c e
  apply eq_of_le_of_size_eq (push_wirePin_le hq (hp.add hq) h.mb ?_)
  · have := mono_feed h (scalar_inj ..)
    rw [size_push_of_mono, size_wirePin _ _ hq, size_wirePin _ _ (hp.add hq),
      Pole.width_add, ← sub_sub, ← e, sub_sub_cancel]
  · rw [show v • Pole.H - (p+q) - (u • Pole.H - q) = p.width • Pole.H - p from by
      rw [← e, sub_smul]; abel]
    exact hp.mat_scalar _

lemma image_feed_scalar (hp : Pin F p) (e : v-u = p.width) :
    imageSubobject (feed F u v (scalar F c p)) = wirePin F c v p := by
  simpa only [wirePin_zero, push_top, add_zero] using push_scalar_wirePin c hp .zero e

lemma scalar_comm {d : Coords σ} (hp : Pin F p) {u' v' : ℝ}
    (eu : u'-u = p.width) (ev : v'-v = p.width)
    {M : Mat c d} (hM : Allowed σ F (v-u) M) :
    feed F u u' (scalar F c p) ≫ feed F u' v' M =
    feed F u v M ≫ feed F v v' (scalar F d p) := by
  rw [feed_comp (hp.at_gap c eu) (hM.mono (by linarith)), feed_comp hM (hp.at_gap d ev)]
  simp [scalar, Matrix.mul_smul, Matrix.smul_mul]

namespace World

variable (w : World σ F)

lemma size_pin (c : Coords σ) (u) (hp : Pin F p) :
    size (w.pin c u p) = cap F c * (u - p.width)⁺ :=
  (w.lenPres.size_fmap _).trans (size_wirePin _ _ hp)

lemma pin_zero (c : Coords σ) (u) :
    w.pin c u 0 = ⊤ := by simp [pin,wirePin_zero]

variable (c : Coords σ)

/-- Scalar rebasing across a pin of width `v-u`. -/
def slide (u v : ℝ) (p : Pole) : w.tape c u ⟶ w.tape c v :=
  w.through u v (scalar F c p)

lemma mono_slide (hp : Pin F p) (e : v-u = p.width) : Mono (w.slide c u v p) :=
  w.mono_through (hp.at_gap _ e) (scalar_inj ..)

lemma image_slide (hp : Pin F p) (e : v-u = p.width) :
    imageSubobject (w.slide c u v p) = w.pin c v p := by
  rw [slide,through, ← fmap_image, image_feed_scalar _ hp e, pin]

lemma push_slide_pin (hp : Pin F p) (hq : Pin F q) (e : v-u = p.width) :
    (w.pin c u q).push (w.slide c u v p) = w.pin c v (p+q) := by
  rw [slide, through, pin, ← fmap_push, push_scalar_wirePin c hp hq e, pin]

lemma cut_pin (u) (hp : p.IsPin) :
    w.cut c u p = w.pin c u p := by
  rw [cut, hp.pin_eq, hp.anchor_eq, anchor_zero, inf_top_eq]

lemma cut_anchor (u) (hp : p.IsAnchor) :
    w.cut c u p = w.anchor c u p := by
  rw [cut, hp.pin_eq, hp.anchor_eq, pin_zero, top_inf_eq]

lemma cut_zero (u) : w.cut c u 0 = ⊤ := by
  simp [cut, pin_zero, anchor_zero]

variable [w.Good]

lemma cut_dye (hu : 0 ≤ u) (B : FreqBox) {t : Tint} (ht : t.Good F) :
    w.cut c u (B.pole t) = w.dye c u B t := by
  rw [cut_anchor _ _ _ (B.isAnchor_pole t), w.anchor_pole c hu ht]

lemma slide_anchor (hu : 0 ≤ u) (hp : 0 ≤ p) (hl : p.AtLevel F)
    (e : v-u = p.pin.width) :
    (w.anchor c u p.anchor).push (w.slide c u v p.pin) = w.cut c v p := by
  have h := Pin.pin hp hl
  have he : u ≤ v := sub_nonneg.mp (e.symm ▸ h.width)
  have : (w.anchor c v p.anchor).pull (w.slide c u v p.pin) = w.anchor c u p.anchor :=
    w.pull_anchor hu he (h.at_gap _ e) (scalar_inj ..) _
  rw [← this, push_pull, image_slide _ _ h e, cut]

omit [w.Good] in
lemma cut_bot_pin (hp : 0 ≤ p) (hl : p.AtLevel F) (h : u ≤ p.pin.width) :
    w.cut c u p = ⊥ := by
  have : w.pin c u p.pin = ⊥ := by
    rw [← size_eq_zero, w.size_pin c u (Pin.pin hp hl),
      posPart_eq_zero.mpr (sub_nonpos.mpr h),mul_zero]
  rw [cut,this,bot_inf_eq]

lemma size_cut (u : ℝ) (hp : 0 ≤ p) (hl : p.AtLevel F) :
    size (w.cut c u p) = cap F c * (u - p.width)⁺ := by
  obtain hu|hu := le_total u p.pin.width
  · have := hu.trans (Pole.width_le_width (Pole.pin_le hp))
    rw [w.cut_bot_pin c hp hl hu,size_bot,posPart_eq_zero.mpr (sub_nonpos.mpr this),mul_zero]
  have e := sub_sub_cancel u p.pin.width
  have := w.mono_slide c (Pin.pin hp hl) e

  have h := sub_nonneg.mpr hu
  rw [← w.slide_anchor c h hp hl e, size_push_of_mono,
    w.size_anchor c h (Pole.anchor_nonneg hp) (by simp) hl.anchor, sub_sub,
    ← Pole.width_add, Pole.pin_add_anchor]

lemma cut_bot (hp : 0 ≤ p) (hl : p.AtLevel F) (h : u ≤ p.width) :
    w.cut c u p = ⊥ := by
  rw [← size_eq_zero, w.size_cut c _ hp hl, posPart_eq_zero.mpr (sub_nonpos.mpr h),mul_zero]

end World

lemma wirePin_sup (hp : Pin F p) (hq : Pin F q) :
    wirePin F c u (p ⊔ q) = wirePin F c u p ⊓ wirePin F c u q := by
  change roomCut c F _ (u • Pole.H - (p ⊔ q)) = _
  rw [sub_sup]
  exact (roomCut_inf (valH _) ((valH _).sub hp.val) ((valH _).sub hq.val)
    (sub_le_self _ hp.nn) (sub_le_self _ hq.nn)).symm

namespace World

variable (w : World σ F) (c : Coords σ)

lemma pin_sup (hp : Pin F p) (hq : Pin F q) :
    w.pin c u (p ⊔ q) = w.pin c u p ⊓ w.pin c u q := by
  simp only [pin, wirePin_sup _ hp hq, fmap_inf]

lemma cut_sup [w.Good] (hu : 0 ≤ u) (hp : 0 ≤ p) (hl : p.AtLevel F)
    (hq : 0 ≤ q) (hk : q.AtLevel F) :
    w.cut c u (p ⊔ q) = w.cut c u p ⊓ w.cut c u q := by
  simp only [cut, Pole.pin_sup, Pole.anchor_sup]
  rw [w.pin_sup c (Pin.pin hp hl) (Pin.pin hq hk),
    w.anchor_sup c hu (Pole.anchor_nonneg hp) hl.anchor (Pole.anchor_nonneg hq) hk.anchor]
  ac_rfl

lemma cut_anti [w.Good] (hu : 0 ≤ u) (hp : 0 ≤ p) (hl : p.AtLevel F)
    (hk : q.AtLevel F) (h : p ≤ q) : w.cut c u q ≤ w.cut c u p := by
  have e := w.cut_sup c hu hp hl (hp.trans h) hk
  rw [sup_eq_right.mpr h] at e
  exact e.le.trans inf_le_left

end World

lemma Pin.fresh (F : Level) {d : Pole} (hd : 0 ≤ d) (hu : 0 ≤ u) :
    ∃ q, Pin F q ∧ q.width = u ∧ q ⊔ d = q+d := by
  let : Infinite (Place ℚ) :=
    Infinite.of_injective (fun q : Nat.Primes => Place.finite (ratPlace q))
      (fun _ _ h ↦ Place.finite.inj h)
  obtain ⟨v,hv⟩ := d.finite_baseSupport.exists_notMem
  let q := u • Pole.atBase v
  have hq : 0 ≤ q := smul_nonneg hu (Pole.atBase_nonneg v)
  refine ⟨q, ⟨hq, Pole.Valid.smul ⟨Pole.isPin_atBase _,Pole.atLevel_atBase _ _⟩ _⟩, by simp [q], ?_⟩
  have apart (x) : q x = 0 ∨ d x = 0 := by
    cases x with
    | inl v' =>
      by_cases h : v'.base = v
      · right; by_contra hn; exact hv (h ▸ Pole.mem_baseSupport hn)
      · left; simp [q,Pole.atBase_inl,h]
    | inr => simp [q]
  ext x
  change max (q x) (d x) = q x + d x
  obtain e|e := apart x
  · rw [e,zero_add]; exact max_eq_right (hd x)
  · rw [e,add_zero]; exact max_eq_left (hq x)

namespace World

variable (w : World σ F) [w.Good] (c : Coords σ)

lemma isCompl_cut (hp : 0 ≤ p) (hl : p.AtLevel F) (hq : 0 ≤ q) (hk : q.AtLevel F)
    (he : q.width = u - p.width) (hd : q ⊔ p = q + p) :
    IsCompl (w.cut c u p) (w.cut c u q) := by
  have pl := Pole.width_nonneg hp
  have ql := Pole.width_nonneg hq
  have hu : 0 ≤ u := by linarith
  have h : w.cut c u p ⊓ w.cut c u q = ⊥ := by
    rw [inf_comm, ← w.cut_sup c hu hq hk hp hl, hd]
    exact w.cut_bot c (add_nonneg hq hp) (hk.add hl) (by rw [Pole.width_add]; linarith)
  refine ⟨disjoint_iff.mpr h, codisjoint_iff.mpr (eq_of_le_of_size_eq le_top ?_)⟩
  rw [size_top, ← zero_add (size _), ← size_bot (X := Subobject (w.tape c u)), ← h,
    size_inf_add_size_sup, w.size_cut c u hp hl, w.size_cut c u hq hk, len_tape,
    posPart_of_nonneg hu, ← he, posPart_of_nonneg ql, posPart_of_nonneg (show 0 ≤ u-q.width by linarith),
    ← mul_add, add_sub_cancel]

lemma comp_cut (u) (hp : 0 ≤ p) (hl : p.AtLevel F) :
    IsComplemented (w.cut c u p) := by
  rcases le_total u p.width with h | h
  · rw [w.cut_bot c hp hl h]
    exact ⟨_, isCompl_bot_top⟩
  obtain ⟨q,hq,he,hd⟩ := Pin.fresh F hp (sub_nonneg.mpr h)
  exact ⟨_,w.isCompl_cut c hp hl hq.nn hq.val.2 he hd⟩

lemma comp_dye (hu : 0 ≤ u) (B : FreqBox) {t : Tint} (ht : t.Good F) :
    IsComplemented (w.dye c u B t) := by
  rw [← w.cut_dye c hu B ht]
  have hp := B.pole_nonneg t
  have hl := B.atLevel_pole ht
  rcases le_or_gt u (B.pole t).width with h | h
  · rw [w.cut_bot c hp hl h]
    exact ⟨_, isCompl_bot_top⟩
  let C := FreqBox.ofLen B.y _ _ (by norm_num) le_rfl
    (div_pos (sub_pos.mpr h) (by norm_num : (0 : ℝ) < 0.54))
  have hq := C.pole_nonneg .all
  have ht' : Tint.all.Good F := trivial
  refine ⟨_, w.isCompl_cut c hp hl hq (C.atLevel_pole ht') ?_ ?_⟩
  · rw [FreqBox.width_pole, FreqBox.μ]
    unfold C
    rw [FreqBox.ofLen_h, FreqBox.ofLen_len, div_mul_cancel₀ _ (by norm_num)]
    simp [Tint.deg]
  ext (v|z)
  · simp
  · change max (C.pole _ _) (B.pole _ _) = _ + _
    by_cases hx : z.t ∈ B.band
    · have hz : z.t ∉ C.band := fun hz ↦ hx.2.not_ge hz.1
      rw [FreqBox.pole_inr, _root_.ite_eq_right (fun h ↦ hz h.1), zero_add]
      exact max_eq_right (hp _)
    · rw [FreqBox.pole_inr B, _root_.ite_eq_right (fun h ↦ hx h.1), add_zero]
      exact max_eq_left (hq _)

end World
end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
