module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Row
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling.Radius

/-!
# Full disks for a lane: geometry, shift and tails
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

open Local Filling

variable {p : Nat.Primes} {r : Radius p}
variable {H H' X : C} {A : Slot p H} {A' : Slot p H'}

abbrev Bin (p : Nat.Primes) := Gel p × ℕ

def dep (i : Bin p) : ℝ := i.1.η * i.2

lemma dep_nonneg (i : Bin p) : 0 ≤ dep i := mul_nonneg i.1.η_pos.le (by positivity)

/-- We work at two rates, just inside the decay bound,
and also allow interpolation between them. -/
def fast (r : Radius p) : ℝ := ((p : ℕ) ^ r.q : ℝ)⁻¹

def slow (r : Radius p) : ℝ := 0.998 * fast r

def Pace (r : Radius p) (u : ℝ) : Prop := slow r ≤ u ∧ u ≤ fast r

lemma fast_pos (r : Radius p) : 0 < fast r := by unfold fast; have := p.2.pos; positivity

lemma slow_pos (r : Radius p) : 0 < slow r := mul_pos (by norm_num) (fast_pos _)

lemma slow_lt (r : Radius p) : slow r < fast r := by unfold slow; linarith [fast_pos r]

lemma pace_fast (r : Radius p) : Pace r (fast r) := ⟨(slow_lt r).le, le_rfl⟩

lemma pace_slow (r : Radius p) : Pace r (slow r) := ⟨le_rfl, (slow_lt r).le⟩

lemma Pace.pos {u} (h : Pace r u) : 0 < u := (slow_pos r).trans_le h.1

lemma fast_le (r : Radius p) : fast r ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast p.2.one_lt.le))

lemma fast_Q (r : Radius p) : fast r * r.Q = p := by
  have : ((p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  rw [Radius.Q, fast, Nat.cast_pow, pow_succ, ← mul_assoc, inv_mul_cancel₀
    (pow_ne_zero _ this), one_mul]

lemma Pace.margin {u} (h : Pace r u) (i : Gel p) :
    1.001 ≤ u * i.η * r.Q :=
  calc
    _ ≤ 0.998 * 1.004 := by norm_num
    _ ≤ 0.998 * ((p : ℕ) * i.η) := by gcongr; exact i.le_mul_η
    _ = slow r * i.η * r.Q := by rw [slow, ← fast_Q r]; ring
    _ ≤ _ := by have := i.η_pos; gcongr; exact h.1

def wt (u : ℝ) (i : Bin p) : ℤ := ⌊u * dep i⌋

lemma wt_nonneg {u} (hu : 0 ≤ u) (i : Bin p) : 0 ≤ wt u i :=
  Int.floor_nonneg.mpr (mul_nonneg hu (dep_nonneg _))

lemma wt_mono {u v} (h : u ≤ v) : wt (p := p) u ≤ wt v :=
  fun _ => Int.floor_mono (mul_le_mul_of_nonneg_right h (dep_nonneg _))

lemma wt_mono_dep {u} (hu : 0 ≤ u) {i j : Bin p} (h : dep i ≤ dep j) :
    wt u i ≤ wt u j :=
  Int.floor_mono (mul_le_mul_of_nonneg_left h hu)

def aft (p : Nat.Primes) (d : ℝ) : Set (Bin p) := {i | d ≤ dep i}

lemma aft_anti {a b} (h : a ≤ b) : aft p b ⊆ aft p a := fun _ hi => h.trans hi

@[simp] lemma aft_zero (p) : aft p 0 = Set.univ := Set.eq_univ_of_forall fun _ => dep_nonneg _

lemma cropped
    {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {H X : C} {A : Slot p H}
    (F : A.Film) {r D : ℝ} {f : X ⟶ (A.U r 0 : C)}
    (h : imageSubobject (f ≫ (A.U r 0).arrow) ≤ A.U r D) (i : Gel p) (n : ℕ)
    (d : 1.01 * i.η * (n + 1) ≤ D) : f ≫ F.π r i n = 0 := by
  have hd : 0 ≤ D := le_trans (by have := i.η_pos; positivity) d
  rw [image_le_iff] at h
  have e : (A.U r D).factorThru _ h ≫ ofLE _ _ (A.anti r hd) = f := by
    rw [← cancel_mono (A.U r 0).arrow, assoc, ofLE_arrow, factorThru_arrow]
  rw [← e, assoc, F.crop hd _ _ ((min_le_left ..).trans d), comp_zero]

structure Stock (r : Radius p) (A : Slot p H) where
  film : A.Film

namespace Stock

abbrev Roll (A : Slot p H) (c : ℝ) : C := A.U c 0

variable (S : Stock r A)

/-- Split off a copy of each coefficient object inside U. -/
lemma split
    {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {r : Radius p} {H : C} {A : Slot p H} (S : Stock r A)
    (c : ℝ) (i : Gel p) : ∃ f, f ≫ S.film.π c i 0 = 𝟙 _ := by
  classical
  let row (b : Bin p) : S.film.K c i ⟶ S.film.K c b.1 :=
    if h : i = b.1 then eqToHom (by rw [h]) else 0
  refine ⟨Fan.IsLimit.lift (S.film.limit c) row,
    (Fan.IsLimit.fac (S.film.limit c) row (i, 0)).trans ?_⟩
  simp [row]

lemma complete_roll
    {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {H : C}
    (A : Slot p H) (c : ℝ) : Adic.Complete p.val (Roll A c) :=
  A.complete.of_coker_sep (A.U c 0).arrow (A.quot_complete c 0).separated

/-- Keep the ambient behind this package: we use only the
universal property plus the coefficient description. -/
structure Ambient (S : Stock r A) (c : ℝ) where
  Y : C
  zip : Roll A c ⟶ Y
  hull : Frac.Hull (some (p : ℕ)) zip

opaque ambient (S : Stock r A) (c : ℝ) : Ambient S c := ⟨_, _, Frac.hull_ι ..⟩

def box (c : ℝ) : Carton p (Bin p) (Roll A c) where
  K i := S.film.K c i.1
  tf i := by
    obtain ⟨f, h⟩ := S.split c i.1
    have := mono_of_mono_fac h
    exact (A.tf.of_mono (A.U c 0).arrow).of_mono f
  complete i := by
    obtain ⟨f, h⟩ := S.split c i.1
    have := mono_of_mono_fac h
    have := epi_of_epi_fac h
    exact (complete_roll A c).of_epi ((complete_roll A c).separated.of_mono f) (S.film.π c i.1 0)
  π i := S.film.π c i.1 i.2
  isLimit := S.film.limit c
  cap := wt (fast r)
  nonneg i := wt_nonneg (fast_pos _).le i
  Y := (S.ambient c).Y
  zip := (S.ambient c).zip
  hull := (S.ambient c).hull

lemma cap_eq (c) : (S.box c).cap = wt (fast r) := rfl

lemma fits (c) {u} (h : Pace r u) : (S.box c).Fits (wt u) :=
  ⟨0, fun i => by simpa [cap_eq] using wt_mono h.2 i⟩

/-- Tails. -/
abbrev tail (c D : ℝ) := (S.box c).span (aft p D)

abbrev barrel (c u D : ℝ) := (S.box c).piece (wt u) (aft p D)

lemma tail_anti (c) : Antitone (S.tail c) :=
  fun _ _ h => (S.box c).span_mono (aft_anti h)

lemma barrel_anti (c u) : Antitone (S.barrel c u) :=
  fun _ _ h => (S.box c).piece_set _ (aft_anti h)

@[simp] lemma tail_zero (c) : S.tail c 0 = ⊤ := by simp [tail]
lemma barrel_zero (c u) : S.barrel c u 0 = (S.box c).shelf (wt u) := by simp [barrel]

lemma meet_tail (c) : ⨅ D, S.tail c D = ⊥ := by
  rw [← le_bot_iff, ← (S.box c).span_empty]
  exact (S.box c).le_span.mpr fun i _ =>
    (S.box c).le_span.mp (iInf_le (S.tail c) (dep i + 1)) i
      (not_le.mpr (lt_add_one (dep i)))

lemma safe (c D) : (S.box c).Safe (aft p D)ᶜ :=
  ⟨⌊fast r * D⌋, fun _ hi =>
    Int.floor_mono (mul_le_mul_of_nonneg_left (le_of_not_ge hi) (fast_pos _).le)⟩

variable {S} {S' : Stock r A'} {c d : ℝ}

lemma ext_at_tail {f g : (S.box c).Y ⟶ (S'.box d).Y}
    (ht : ∀ D, MapsTo (f - g) (S.tail c D) (S'.tail d D))
    (h : (S.box c).lay ≫ f = (S.box c).lay ≫ g) : f = g := by
  refine (S.box c).tail_ext (S'.box d).invp h _ (S'.meet_tail d) fun D => ?_
  refine ⟨_, S.safe c D, ?_⟩
  rw [compl_compl]
  exact (ht D).mono_left ((S.box c).piece_le_span ..)

/-- Forward shift on the unweighted product. -/
def x (A : Slot p H) (c : ℝ) (n : ℕ) : Roll A c ⟶ Roll A c :=
  (A.maps_x n c 0).restrict

@[reassoc (attr := simp)] lemma x_arrow
    {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {H : C}
    (A : Slot p H) (c n) :
    x A c n ≫ (A.U c 0).arrow = (A.U c 0).arrow ≫ A.x n := MapsTo.restrict_arrow _

lemma x_zero (A : Slot p H) (c) : x A c 0 = 𝟙 _ := by
  rw [← cancel_mono (A.U c 0).arrow]
  simp

lemma x_add (A : Slot p H) (c m n) : x A c (m + n) = x A c m ≫ x A c n := by
  rw [← cancel_mono (A.U c 0).arrow]
  simp [Slot.x_add]

variable (S)

lemma shift
    {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {r : Radius p} {H : C} {A : Slot p H} (S : Stock r A)
    (c) (n : ℕ) (i : Gel p) (m : ℕ) :
    x A c n ≫ S.film.π c i m =
      if n ≤ m then S.film.π c i (m - n) else 0 := S.film.shift c i n m

/-- Back shift. -/
def rewind (c : ℝ) (n : ℕ) : Roll A c ⟶ Roll A c :=
  Fan.IsLimit.lift (S.film.limit c) (fun b => S.film.π c b.1 (b.2 + n))

@[reassoc (attr := simp)] lemma rewind_π
    {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {r : Radius p} {H : C} {A : Slot p H} (S : Stock r A)
    (c) (n : ℕ) (i : Gel p) (m : ℕ) :
    S.rewind c n ≫ S.film.π c i m = S.film.π c i (m + n) :=
  Fan.IsLimit.fac (S.film.limit c) (fun b => S.film.π c b.1 (b.2 + n)) (i, m)

lemma film_ext
    {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {r : Radius p} {H X : C} {A : Slot p H} (S : Stock r A) {c : ℝ}
    {f g : X ⟶ Roll A c}
    (h : ∀ i m, f ≫ S.film.π c i m = g ≫ S.film.π c i m) : f = g :=
  Fan.IsLimit.hom_ext (S.film.limit c) _ _ fun b => h b.1 b.2

lemma x_rewind (c n) : x A c n ≫ S.rewind c n = 𝟙 _ :=
  S.film_ext fun i m => by simp [shift]

lemma image_x (c n) : imageSubobject (x A c n) = (S.box c).rest {b | n ≤ b.2} := by
  let s : Set (Bin p) := {b | n ≤ b.2}
  refine le_antisymm ((S.box c).image_le_rest.mpr ?_) ?_
  · intro b h
    change ¬ n ≤ b.2 at h
    change x A c n ≫ S.film.π c b.1 b.2 = 0
    rw [shift, _root_.ite_eq_right h]
  · have eq : S.rewind c n ≫ x A c n = (S.box c).blade s := by
      apply (S.box c).π_ext
      rintro ⟨i, m⟩
      by_cases h : n ≤ m
      · rw [(S.box c).blade_in (show (i, m) ∈ s from h)]
        change _ ≫ S.film.π c i m = S.film.π c i m
        rw [assoc, shift, _root_.ite_eq_left h, rewind_π, Nat.sub_add_cancel h]
      · rw [(S.box c).blade_out (show (i, m) ∉ s from h)]
        change _ ≫ S.film.π c i m = 0
        rw [assoc, shift, _root_.ite_eq_right h, comp_zero]
    rw [← Carton.range_blade, ← eq]
    exact imageSubobject_comp_le ..

lemma rest_off (c) (s : Set (Bin p)) {i m} (h : (i, m) ∉ s) :
    MapsTo (S.film.π c i m) ((S.box c).rest s) ⊥ := by
  rw [MapsTo, le_bot_iff, push_eq_bot_iff, le_kernel_iff]
  exact (S.box c).image_le_rest.mp (by rw [imageSubobject_mono, mk_arrow]) _ h

def trail (n : ℕ) (j : Bin p) : Set (Bin p) := {i | dep i + j.1.η * n ≤ dep j}

lemma trail_dep {i j : Bin p} {n} (h : i ∈ trail n j) : dep i ≤ dep j :=
  le_trans (le_add_of_nonneg_right (mul_nonneg j.1.η_pos.le (Nat.cast_nonneg (α := ℝ) n))) h

lemma exists_wheel (c n) :
    ∃ F, (S.box c).Stamped (S.box c) (trail n) (x A c n) F := by
  apply Carton.Stencil.extend (d := 0)
  · rintro ⟨i, m⟩
    change MapsTo (x A c n ≫ S.film.π c i m) _ ⊥
    rw [shift]
    split
    · rename_i h
      apply S.rest_off
      simp [trail, dep, Nat.cast_sub h, mul_sub]
    · exact MapsTo.zero ..
  · rw [cap_eq]
    exact fun j i h => (wt_mono_dep (fast_pos _).le (trail_dep h)).trans (by simp)

def wheel (c n) := (S.exists_wheel c n).choose

lemma wheel_spec (c n) : (S.box c).Stamped (S.box c) (trail n) (x A c n) (S.wheel c n) :=
  (S.exists_wheel c n).choose_spec

@[reassoc] lemma lay_wheel (c n) :
    (S.box c).lay ≫ S.wheel c n = x A c n ≫ (S.box c).lay := (S.wheel_spec c n).agree

lemma wheel_tail (c n D) : MapsTo (S.wheel c n) (S.tail c D) (S.tail c D) :=
  (S.wheel_spec ..).support (fun _ _ hi h => le_trans hi (trail_dep h))

lemma wheel_zero (c) : S.wheel c 0 = 𝟙 _ :=
  ext_at_tail (fun D => (S.wheel_tail ..).sub (.id _)) (by rw [lay_wheel, x_zero]; simp)

lemma wheel_add (c m n) : S.wheel c (m + n) = S.wheel c m ≫ S.wheel c n :=
  ext_at_tail (fun D => (S.wheel_tail ..).sub ((S.wheel_tail ..).comp (S.wheel_tail ..)))
    (by simp [lay_wheel, lay_wheel_assoc, x_add])

lemma wheel_gain (c) {u} (hu : 0 ≤ u) {n : ℕ} {d : ℤ}
    (cost : ∀ i : Gel p, (d : ℝ) ≤ u * i.η * n) (D) :
    MapsTo (S.wheel c n) (S.barrel c u D) (scale p d (S.barrel c u D)) := by
  refine (S.wheel_spec ..).gain (fun _ _ hi h => le_trans hi (trail_dep h)) ?_
  intro j i _ h
  change dep i + j.1.η * n ≤ dep j at h
  rw [le_sub_iff_add_le, wt, wt, ← Int.floor_add_intCast]
  exact Int.floor_mono ((add_le_add le_rfl (cost j.1)).trans
    (by rw [mul_assoc, ← mul_add]; gcongr))

/-- Silence in an entire phase cell. -/
def mute (c : ℝ) (i : Gel p) := (S.box c).rest {b | b.1 ≠ i}

lemma image_le_mute {i} {f : X ⟶ Roll A c} :
    imageSubobject f ≤ S.mute c i ↔ ∀ n, f ≫ S.film.π c i n = 0 := by
  rw [mute, Carton.image_le_rest]
  constructor
  · exact fun h n => h (i, n) (by simp)
  · rintro h ⟨j, n⟩ e
    simp only [_root_.Set.mem_ofPred_eq, ne_eq, not_not] at e
    subst j
    exact h n

def inc (A : Slot p H) (h : c ≤ d) : Roll A c ⟶ Roll A d :=
  ofLE _ _ (A.mono h 0)

@[reassoc (attr := simp)] lemma inc_arrow
    {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {H : C} {c d : ℝ}
    (A : Slot p H) (h : c ≤ d) :
    inc A h ≫ (A.U d 0).arrow = (A.U c 0).arrow := ofLE_arrow _

lemma x_inc (A : Slot p H) (h : c ≤ d) (n) :
    x A c n ≫ inc A h = inc A h ≫ x A d n := by
  rw [← cancel_mono (A.U d 0).arrow]
  simp

lemma mute_eq_pull (h : c ≤ d) (i) :
    S.mute c i = (S.mute d i).pull (inc A h) := by
  apply eq_of_forall_le_iff
  intro T
  rw [← mk_arrow T, ← imageSubobject_mono, ← push_le_iff_le_pull, ← image_comp,
    S.image_le_mute, S.image_le_mute]
  exact ⟨S.film.tune (by simp), S.film.tune (by simp)⟩

lemma inc_mute (h : c ≤ d) (i) : MapsTo (inc A h) (S.mute c i) (S.mute d i) :=
  push_le_iff_le_pull.mpr (S.mute_eq_pull h i).le

lemma x_mute (c n i) : MapsTo (x A c n) (S.mute c i) (S.mute c i) := by
  refine S.image_le_mute.mpr fun k => ?_
  rw [assoc, shift]
  split
  · exact S.image_le_mute.mp (by rw [imageSubobject_mono, mk_arrow]) _
  · rw [comp_zero]

/-- Extend phase-respecting convolutions, with depth support. -/
lemma convolution (f : Roll A c ⟶ Roll A d)
    (comm : ∀ n, x A c n ≫ f = f ≫ x A d n)
    (cells : ∀ i, MapsTo f (S.mute c i) (S.mute d i)) :
    ∃ F, (S.box c).Stamped (S.box d) (trail 0) f F := by
  apply Carton.Stencil.extend (d := 0)
  · rintro ⟨i, m⟩
    have e : (S.box c).rest (trail 0 (i, m))ᶜ ≤ S.mute c i ⊔ imageSubobject (x A c (m + 1)) := by
      rw [mute, S.image_x, ← Carton.rest_union]
      apply Carton.rest_mono
      rintro ⟨j, n⟩ h
      by_cases eq : j = i
      · right
        subst j
        have : (m : ℝ) < n := by simpa [trail, dep, i.η_pos] using h
        exact Nat.succ_le_of_lt (by exact_mod_cast this)
      · left; exact eq
    apply (push_mono _ e).trans
    rw [push_sup]
    apply sup_le
    · exact (cells i).comp (S.rest_off d _ (i := i) (m := m) (by simp))
    · rw [← image_comp, le_bot_iff, image_eq_bot_iff, ← assoc, comm, assoc]
      change f ≫ x A d (m + 1) ≫ S.film.π d i m = 0
      rw [shift, _root_.ite_eq_right (by omega), comp_zero]
  · rw [cap_eq, cap_eq]
    exact fun j i h => (wt_mono_dep (fast_pos _).le (trail_dep h)).trans (by simp)

lemma stamp_tail {f : Roll A c ⟶ Roll A d} {F}
    (h : (S.box c).Stamped (S.box d) (trail 0) f F) (D) :
    MapsTo F (S.tail c D) (S.tail d D) :=
  h.support (fun _ _ hi h => le_trans hi (trail_dep h))

lemma stamp_barrel {f : Roll A c ⟶ Roll A d} {F}
    (h : (S.box c).Stamped (S.box d) (trail 0) f F) {u} (hu : 0 ≤ u) (D) :
    MapsTo F (S.barrel c u D) (S.barrel d u D) :=
  le_inf (h.cost (fun _ _ _ h => wt_mono_dep hu (trail_dep h)))
    ((S.stamp_tail h D).mono_left ((S.box _).piece_le_span ..))

/-- Transition on full disks. -/
def pour (h : c ≤ d) := (S.convolution _ (x_inc A h) (S.inc_mute h)).choose

lemma pour_stamp (h : c ≤ d) :
    (S.box c).Stamped (S.box d) (trail 0) (inc A h) (S.pour h) :=
  (S.convolution _ (x_inc A h) (S.inc_mute h)).choose_spec

lemma pour_tail (h : c ≤ d) (D) :
    MapsTo (S.pour h) (S.tail c D) (S.tail d D) :=
  S.stamp_tail (S.pour_stamp h) D

@[reassoc] lemma lay_pour (h : c ≤ d) :
    (S.box c).lay ≫ S.pour h = inc A h ≫ (S.box d).lay :=
  (S.pour_stamp h).agree

lemma inc_refl (A : Slot p H) (c) : inc A (le_refl c) = 𝟙 _ := by
  rw [← cancel_mono (A.U c 0).arrow]
  simp

@[reassoc] lemma inc_comp (A : Slot p H) {e} (h : c ≤ d) (k : d ≤ e) :
    inc A h ≫ inc A k = inc A (h.trans k) := by
  rw [← cancel_mono (A.U e 0).arrow]
  simp

lemma pour_refl (c) : S.pour (le_refl c) = 𝟙 _ :=
  ext_at_tail (fun D => (S.pour_tail ..).sub (.id _)) (by rw [lay_pour, inc_refl]; simp)

@[reassoc] lemma pour_comp {e} (h : c ≤ d) (k : d ≤ e) :
    S.pour h ≫ S.pour k = S.pour (h.trans k) :=
  ext_at_tail (fun D => ((S.pour_tail ..).comp (S.pour_tail ..)).sub (S.pour_tail ..))
    (by rw [lay_pour_assoc, lay_pour, lay_pour, inc_comp_assoc])

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
