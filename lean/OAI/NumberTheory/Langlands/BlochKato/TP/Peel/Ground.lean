module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Fork

/-!
# AV Peel: stable placement nets

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Filter

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

@[simp] lemma ink_width (f) : Pole.width (ink K f) = f := coin_width

@[simp] lemma ink_nonneg (f) : 0 ≤ ink K f ↔ 0 ≤ f := coin_nonneg_iff

namespace Stamp

variable {a b : Pole K} {f g : ℝ}

lemma zero : Stamp (0 : Pole K) 0 := fun _ _ => rfl

lemma add (ha : Stamp a f) (hb : Stamp b g) : Stamp (a+b) (f+g) :=
  fun _ hx => congrArg₂ _ (ha _ hx) (hb _ hx)

lemma neg (ha : Stamp a f) : Stamp (-a) (-f) :=
  fun _ hx => congrArg Neg.neg (ha _ hx)

lemma sub (ha : Stamp a f) (hb : Stamp b g) : Stamp (a-b) (f-g) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

lemma ink (f) : Stamp (Peel.ink K f) f := by
  intro x hx
  change (coin K sky f).1 x = _
  simp [coin, hx]

lemma foreign {q} (hq : q ≠ sky) (f) : Stamp (coin K q f) 0 := by
  intro x hx
  simp [coin, hx, Ne.symm hq]

lemma ofOff (ha : Off sky a) : Stamp a 0 := ha.vanishes

lemma join (ha : Stamp a f) (hb : Stamp b f) : Stamp (a ⊔ b) f := by
  intro x hx
  change max (a.1 x) (b.1 x) = _
  rw [ha _ hx, hb _ hx, max_self]

lemma step (ha : Stamp a f) (hb : Stamp b f) (h : a ≤ b) : Off sky (b-a) := by
  have h0 := hb.sub ha
  rw [sub_self] at h0
  exact Off.of (sub_nonneg.mpr h) h0

end Stamp

namespace Shore

variable {s : Shore K} {t v w : ℕ →₀ Pole K} {f g i : ℝ} {a : Pole K}

@[simp] lemma film_x : s.film.x a = Finsupp.single s.x a := rfl

@[simp] lemma film_y : s.film.y a = Finsupp.single s.y a := rfl

@[simp] lemma film_w : s.film.w = s.X := rfl

lemma cut_nonneg (s : Shore K) {a} (ha : 0 ≤ a) : 0 ≤ s.film.cut a := by
  simp only [Film.cut, film_x, film_y]
  exact add_nonneg (Finsupp.single_nonneg.mpr (ha _)) (Finsupp.single_nonneg.mpr (ha _))

lemma origin (s : Shore K) : s.Placed 0 0 s.d :=
  ⟨0, 0, Stamp.zero, Stamp.zero, by simp⟩

lemma exactFee (s : Shore K) (f g) : s.Placed f g (s.atFee f g) :=
  ⟨_, _, Stamp.ink _, Stamp.ink _, rfl⟩

lemma Placed.add_x (h : s.Placed f g t) (ha : Stamp a i) :
    s.Placed (f+i) g (t + Finsupp.single s.x a) := by
  obtain ⟨b, c, hb, hc, rfl⟩ := h
  exact ⟨_, _, hb.add ha, hc, by rw [Finsupp.single_add]; abel⟩

lemma Placed.add_y (h : s.Placed f g t) (ha : Stamp a i) :
    s.Placed f (g+i) (t + Finsupp.single s.y a) := by
  obtain ⟨b, c, hb, hc, rfl⟩ := h
  exact ⟨_, _, hb, hc.add ha, by rw [Finsupp.single_add, add_assoc]⟩

lemma Placed.sub_x (h : s.Placed f g t) (ha : Stamp a i) :
    s.Placed (f-i) g (t - Finsupp.single s.x a) := by
  simpa [sub_eq_add_neg] using h.add_x ha.neg

lemma Placed.sub_y (h : s.Placed f g t) (ha : Stamp a i) :
    s.Placed f (g-i) (t - Finsupp.single s.y a) := by
  simpa [sub_eq_add_neg] using h.add_y ha.neg

/-- Further away widening. -/
def Later (s : Shore K) (t v : ℕ →₀ Pole K) : Prop :=
  ∃ a, Away sky a ∧ v = t + s.film.cut a

lemma Later.refl : s.Later t t := ⟨0, Away.zero, by simp⟩

lemma Later.trans (h : s.Later t v) (k : s.Later v w) : s.Later t w := by
  obtain ⟨_, ha, rfl⟩ := h
  obtain ⟨_, hb, rfl⟩ := k
  exact ⟨_, ha.add hb, by rw [add_assoc, Film.cut_add]⟩

lemma Later.le (h : s.Later t v) : t ≤ v := by
  obtain ⟨_, ha, rfl⟩ := h
  exact le_add_of_nonneg_right (s.cut_nonneg ha.nonneg)

lemma Placed.later (h : s.Placed f g t) (k : s.Later t v) : s.Placed f g v := by
  obtain ⟨a, ha, rfl⟩ := k
  simpa [Film.cut, ← add_assoc] using
    (h.add_x (Stamp.ofOff (ha.off false))).add_y (Stamp.ofOff (ha.off true))

lemma Placed.jointLater (h : s.Placed f g t) (k : s.Placed f g v) :
    ∃ w, s.Later t w ∧ s.Later v w := by
  have step {a b p q : Pole K} (hx : Off sky (p-a)) (hy : Off sky (q-b)) :
      s.Later (s.d + Finsupp.single s.x a + Finsupp.single s.y b)
        (s.d + Finsupp.single s.x p + Finsupp.single s.y q) := by
    refine ⟨(fun e => cond e (q-b) (p-a)), ?_, ?_⟩
    · rintro (_|_) <;> [exact hx; exact hy]
    simp only [Film.cut, film_x, film_y, Bool.cond_false, Bool.cond_true, Finsupp.single_sub]
    abel
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨p, q, hp, hq, rfl⟩ := k
  have hx := ha.join hp
  have hy := hb.join hq
  exact ⟨_, step (ha.step hx le_sup_left) (hb.step hy le_sup_left),
    step (hp.step hx le_sup_right) (hq.step hy le_sup_right)⟩

/-- Go cofinally out among placed boxes. -/
def net (s : Shore K) (f g : ℝ) : Filter (ℕ →₀ Pole K) where
  sets := { P | ∃ t, s.Placed f g t ∧ ∀ ⦃v⦄, s.Later t v → v ∈ P }
  univ_sets := ⟨_, s.exactFee f g, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨_, ht, h⟩ k
    exact ⟨_, ht, fun _ i => k (h i)⟩
  inter_sets := by
    rintro _ _ ⟨_, ht, h⟩ ⟨_, hv, k⟩
    obtain ⟨_, a, b⟩ := ht.jointLater hv
    exact ⟨_, ht.later a, fun _ i => ⟨h (a.trans i), k (b.trans i)⟩⟩

instance : (s.net f g).NeBot := by
  constructor
  intro hb
  have e : ∅ ∈ s.net f g := by simp [hb]
  obtain ⟨_, _, h⟩ := e
  exact h Later.refl

lemma eventually_placed : ∀ᶠ v in s.net f g, s.Placed f g v :=
  ⟨_, s.exactFee f g, fun _ => (s.exactFee f g).later⟩

lemma Placed.eventually_later (h : s.Placed f g t) : ∀ᶠ v in s.net f g, s.Later t v :=
  ⟨_, h, fun _ => id⟩

lemma Placed.eventually_le (h : s.Placed f g t) : ∀ᶠ v in s.net f g, t ≤ v :=
  h.eventually_later.mono fun _ => Later.le

private lemma tendsto_shift {f' g'} (d) (h : ∀ ⦃t⦄, s.Placed f' g' t → s.Placed f g (t-d)) :
    Tendsto (fun t => t+d) (s.net f g) (s.net f' g') := by
  rintro P ⟨t, ht, k⟩
  refine ⟨_, h ht, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  change t - d + s.film.cut a + d ∈ P
  exact k ⟨_, ha, by rw [add_right_comm, sub_add_cancel]⟩

lemma tendsto_add_x (ha : Stamp a i) :
    Tendsto (fun t => t + Finsupp.single s.x a) (s.net f g) (s.net (f+i) g) :=
  tendsto_shift _ fun _ h => by simpa using h.sub_x ha

lemma tendsto_add_y (ha : Stamp a i) :
    Tendsto (fun t => t + Finsupp.single s.y a) (s.net f g) (s.net f (g+i)) :=
  tendsto_shift _ fun _ h => by simpa using h.sub_y ha

lemma tendsto_sub_x (ha : Stamp a i) :
    Tendsto (fun t => t - Finsupp.single s.x a) (s.net f g) (s.net (f-i) g) := by
  simpa [sub_eq_add_neg] using tendsto_add_x (s := s) (f := f) (g := g) ha.neg

lemma tendsto_sub_y (ha : Stamp a i) :
    Tendsto (fun t => t - Finsupp.single s.y a) (s.net f g) (s.net f (g-i)) := by
  simpa [sub_eq_add_neg] using tendsto_add_y (s := s) (f := f) (g := g) ha.neg

private lemma drift_iff {H} (h : s.film.Grows H) {z : s.A} :
    z ∈ s.film.drift sky H (s.atFee f g) ↔ ∀ᶠ t in s.net f g, z ∈ H t := by
  constructor
  · intro hz
    obtain ⟨a, ha, hz⟩ := h.drift_mem hz
    refine ⟨_, (s.exactFee f g).later (show s.Later _ (s.atFee f g + s.film.cut a) from ⟨_, ha, rfl⟩),
      ?_⟩
    rintro _ ⟨_, hb, rfl⟩
    exact h hb.nonneg _ hz
  · intro hz
    obtain ⟨_, ⟨_, ha, rfl⟩, hz⟩ := ((s.exactFee f g).eventually_later.and hz).exists
    exact Film.le_drift_cut ha hz

end Shore
end

namespace Shore

variable {s : Shore K} {f g h : ℝ} {t : ℕ →₀ Pole K} {F : Profile K} {z : s.A}
  {R : Rates K} (l : s.film.Lit R)
include l

lemma mem_W : z ∈ s.W f g ↔ ∀ᶠ t in s.net f g, z ∈ s.X t :=
  drift_iff l.grows_w

lemma mem_Z (e : Gentle F) :
    z ∈ s.Z f g F ↔ ∀ᶠ t in s.net f g, z ∈ s.film.z F t :=
  drift_iff (l.grows_z e)

lemma Placed.leW (ht : s.Placed f g t) : s.X t ≤ s.W f g := by
  intro z hz
  refine (mem_W l).mpr ⟨_, ht, ?_⟩
  rintro _ ⟨_, ha, rfl⟩
  exact l.grow ha.nonneg _ hz

lemma Placed.leZ (ht : s.Placed f g t) (e : Gentle F) : s.film.z F t ≤ s.Z f g F := by
  intro z hz
  refine (mem_Z l e).mpr ⟨_, ht, ?_⟩
  rintro _ ⟨_, ha, rfl⟩
  exact l.z_grow e ha.nonneg _ hz

lemma Placed.leJ (ht : s.Placed f 0 t) (e : Gentle F) (h) :
    s.film.marked F (ink K (f+h)) t ≤ s.J f h F :=
  sup_le_sup (ht.leZ l e) (by simpa using (ht.sub_x (Stamp.ink (f+h))).leW l)

lemma mem_J (e : Gentle F) :
    z ∈ s.J f h F ↔ ∀ᶠ t in s.net f 0, z ∈ s.film.marked F (ink K (f+h)) t := by
  constructor
  · intro hz
    obtain ⟨_, hu, _, hv, rfl⟩ := Submodule.mem_sup.mp hz
    rw [← show f - (f+h) = -h by abel] at hv
    filter_upwards [(mem_Z l e).mp hu,
      (tendsto_sub_x (Stamp.ink (f+h))).eventually ((mem_W l).mp hv)] with t ht gt
    exact Submodule.add_mem_sup ht gt
  · intro hz
    obtain ⟨_, ht, hz⟩ := (eventually_placed.and hz).exists
    exact ht.leJ l e h hz

lemma eventually_wide (r : ℝ) : ∀ᶠ t in s.net f g, s.film.Wide r t := by
  obtain ⟨a, ha, wide⟩ := l.widen_away sky (s.atFee f g) r
  have hw : s.Placed f g (s.atFee f g + s.film.cut a) :=
    (s.exactFee f g).later ⟨_, ha, rfl⟩
  refine ⟨_, hw, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  rw [show s.film.cut b = _ + _ from rfl, ← add_assoc]
  apply l.widen_y (hb.nonneg _)
  rw [add_sub_cancel_right]
  apply l.widen_x (hb.nonneg _)
  rwa [add_sub_cancel_right]

end Shore

namespace Coupon

open TimeGroup

variable {A B F G : Profile K} {f : ℝ}

lemma trimShield {p : Pin} (h : Shield A B p) (a : F ≤ A) (b : G ≤ B) : Shield F G p := by
  intro x
  obtain ⟨U, w, c⟩ := h x
  exact ⟨U, w, fun y z hz hy hyz =>
    (mul_le_mul_of_nonneg_left (max_le_max (a _) (b _)) (scale_pos y).le).trans <|
      c _ _ hz (hy.trans_le (a _)) (hyz.trans_le (b _))⟩

lemma widen (h : Coupon A B f) {f'} (le : f ≤ f') : Coupon A B f' :=
  { left := h.left
    right := h.right
    dry := h.dry
    nonneg := h.nonneg.trans le
    exists_postage := by
      obtain ⟨_, q, t, w⟩ := h.exists_postage
      exact ⟨_, q, fun x e => (t x e).trans le, w⟩ }

lemma postmark (h : Coupon A B f) :
    ∃ p : Pin, 0 ≤ p ∧ Stamp (Pole.pin K p) f ∧
      Shield ((16 : ℝ≥0) • A.dual) ((16 : ℝ≥0) • B.dual) p := by
  obtain ⟨p, q, t, w⟩ := h.exists_postage
  refine ⟨p ⊔ f • Pin.base sky, q.trans le_sup_left, ?_, w.increase le_sup_left⟩
  intro x hx
  simp [hx, t x hx]

lemma trim (h : Coupon A B f) (e : Gentle F) (g : Gentle G) (a : F ≤ A) (b : G ≤ B) :
    Coupon F G f := by
  refine ⟨e, g, le_antisymm ((inf_le_inf a b).trans h.dry.le) zero_le, h.nonneg, ?_⟩
  obtain ⟨_, q, t, w⟩ := h.exists_postage
  refine ⟨_, q, t, trimShield w ?_ ?_⟩
  · have c : F.dual ≤ A.dual := by simpa using a
    intro z
    rw [Profile.smul_apply, Profile.smul_apply]
    exact mul_le_mul_of_nonneg_left (c z) (by positivity)
  · have c : G.dual ≤ B.dual := by simpa using b
    intro z
    rw [Profile.smul_apply, Profile.smul_apply]
    exact mul_le_mul_of_nonneg_left (c z) (by positivity)

lemma guard (h : Coupon A B f) (R : Rates K) :
    ∃ (p : Pole K) (r : ℝ), 0 ≤ p ∧ Stamp p f ∧
      R.catalog.PulseGuard (A, 0) (B, 0) (0, Pi.single false p) r := by
  obtain ⟨p, q, t, w⟩ := h.postmark
  have b : Pixel.PairBill A.dual B.dual p := by
    apply trimShield w <;> {
      intro z
      rw [Profile.smul_apply, Profile.smul_apply]
      exact mul_le_mul_of_nonneg_right (by norm_num) (Profile.nonneg_apply ..)
    }
  have hd : Pixel.Dry A.dual B.dual := by
    intro z hz h'z
    have m : 0 < (A.dual ⊓ B.dual) z := lt_min hz h'z
    simp [← Profile.dual_inf, h.dry] at m
  obtain ⟨r, u⟩ := b.web Gentle.zero h.left.dual h.right.dual hd q R
  exact ⟨_, r, (Pole.pin_nonneg p).mpr q, t, by simpa using Rates.pulse_flip u⟩

end Coupon

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
