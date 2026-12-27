module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Transit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Plan

/-!
# Expansion on the disk
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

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

namespace Stock

variable (S : Stock r A) (T : Stock r A') {c d e : ℝ}

def path (e : ℝ) (j : Bin p) := {i : Bin p | 1000 * dep i + e ≤ dep j}

/-- Convert actual-depth expansion to series-depth expansion. -/
lemma Gush.stencil {f : H ⟶ H'} (h : Gush A A' c d e f) :
    (S.box c).Stencil (T.box d) (path e) h.compact.restrict := by
  intro j
  let R := (S.box c).rest (path e j)ᶜ
  let D := max 0 ((dep j - e) / 1000)
  have hD : 0 ≤ D := le_max_left ..
  have lower : imageSubobject (R.arrow ≫ (A.U c 0).arrow) ≤ A.U c (0.99 * D) := by
    rw [image_le_iff]
    apply S.film.zoom
    intro i n hw
    refine (S.box c).image_le_rest.mp (show imageSubobject R.arrow ≤ R by
      rw [imageSubobject_mono, mk_arrow]) (i, n) ?_
    intro b
    have h' : dep j < 1000 * dep (i, n) + e := lt_of_not_ge b
    exact hw.not_ge (max_le (dep_nonneg (i, n)) (by change _ ≤ dep (i, n); linarith))
  have upper : imageSubobject ((R.arrow ≫ h.compact.restrict) ≫ (A'.U d 0).arrow) ≤
      A'.U d (1200 * (0.99 * D) + 2 + e) := by
    rw [assoc, MapsTo.restrict_arrow, ← assoc, image_comp]
    exact (h.expands _ (by positivity)).mono_left lower
  rw [MapsTo, le_bot_iff, push_eq_bot_iff, le_kernel_iff, ← assoc]
  refine cropped T.film upper j.1 j.2 ?_
  have q : (dep j - e) / 1000 ≤ D := le_max_right ..
  unfold dep at q
  linarith [h.small, j.1.η_le]

lemma path_aft {i j : Bin p} {D} (h : i ∈ path e j) (hi : i ∈ aft p D) :
    j ∈ aft p (1000 * D + e) :=
  le_trans (add_le_add (mul_le_mul_of_nonneg_left (show D ≤ dep i from hi) (by norm_num)) le_rfl) h

lemma path_gain {u} (hu : Pace r u) {D} {k : ℤ}
    (g : (k : ℝ) ≤ fast r * D - |e|)
    {i j : Bin p} (h : i ∈ path e j) (hi : i ∈ aft p D) :
    wt u i ≤ wt u j - k := by
  change 1000 * dep i + e ≤ dep j at h
  have v : -|e| ≤ u * e := by
    rw [neg_le]
    apply le_trans (neg_le_abs _)
    rw [abs_mul, abs_of_pos hu.pos]
    exact mul_le_of_le_one_left (abs_nonneg _) (hu.2.trans (fast_le _))
  rw [le_sub_iff_add_le, wt, wt, ← Int.floor_add_intCast]
  have f : fast r ≤ 999 * u := by
    have := hu.1
    unfold slow at this
    linarith [fast_pos r]
  apply Int.floor_mono
  linarith [mul_le_mul_of_nonneg_left h hu.pos.le, mul_le_mul_of_nonneg_right f (dep_nonneg i),
    mul_le_mul_of_nonneg_left (show D ≤ dep i from hi) (fast_pos r).le]

/-- Disk-side bound on the transported perturbation. -/
structure Shower (c d e fee : ℝ) (F : (S.box c).Y ⟶ (T.box d).Y) : Prop where
  tail (D) : MapsTo F (S.tail c D) (T.tail d (1000 * D + e))
  gain {u} (hu : Pace r u) (D) (k : ℤ)
      (g : (k : ℝ) ≤ fast r * D - fee) :
    MapsTo F (S.barrel c u D) (scale p k (T.barrel d u (1000 * D + e)))

lemma Gush.extend {f} (h : Gush A A' c d e f) :
    ∃ F, (S.box c).lay ≫ F = h.compact.restrict ≫ (T.box d).lay ∧
      S.Shower T c d e |e| F := by
  let k := ⌊-|e|⌋
  obtain ⟨F, W⟩ := (h.stencil S T).extend (d := -k) (by
    rw [cap_eq, cap_eq]
    intro j i hi
    rw [← sub_eq_add_neg]
    exact path_gain (D := 0) (pace_fast _) (by simpa using Int.floor_le (-|e|)) hi (dep_nonneg i))
  refine ⟨F, W.agree, fun _ => W.support (fun _ _ hi h => path_aft h hi), ?_⟩
  intro u hu D k g
  exact W.gain (fun _ _ hi h => path_aft h hi) (fun _ _ hi h => path_gain hu g h hi)

end Stock

open Filter

/-- Continuity condition used on maps out of full disks. -/
def Streams {α β : Type*} [Preorder α] {X Y : C} (f : X ⟶ Y)
    (L : α → Subobject X) (M : β → Subobject Y) : Prop :=
  ∀ b, ∀ᶠ a in atTop, MapsTo f (L a) (M b)

namespace Streams

omit [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C] in section

lemma zero
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {α β : Type*} [Preorder α] {X Y : C}
    (L : α → Subobject X) (M : β → Subobject Y) : Streams 0 L M :=
  fun _ => Eventually.of_forall fun _ => MapsTo.zero ..

lemma add
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {α β : Type*} [Preorder α] {X Y : C} {f g : X ⟶ Y}
    {L : α → Subobject X} {M : β → Subobject Y}
    (h : Streams f L M) (g' : Streams g L M) : Streams (f + g) L M :=
  fun b => (h b).mp ((g' b).mono fun _ hg hf => hf.add hg)

lemma sub
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {α β : Type*} [Preorder α] {X Y : C} {f g : X ⟶ Y}
    {L : α → Subobject X} {M : β → Subobject Y}
    (h : Streams f L M) (g' : Streams g L M) : Streams (f - g) L M :=
  fun b => (h b).mp ((g' b).mono fun _ hg hf => hf.sub hg)

lemma of_preserves
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {α : Type*} [Preorder α] {X Y : C} {f : X ⟶ Y} {L : α → Subobject X}
    {M : α → Subobject Y}
    (l : Antitone L) (h : ∀ a, MapsTo f (L a) (M a)) :
    Streams f L M :=
  fun a => (eventually_ge_atTop a).mono fun _ e => (h a).mono_left (l e)

lemma comp
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {α β γ : Type*} [Preorder α] {X Y Z : C} {f : X ⟶ Y}
    {L : α → Subobject X} {M : β → Subobject Y} {N : γ → Subobject Z}
    [Preorder β] [NeBot (atTop : Filter β)] {g : Y ⟶ Z}
    (h : Streams f L M) (g' : Streams g M N) : Streams (f ≫ g) L N := by
  intro c
  obtain ⟨b, hb⟩ := (g' c).exists
  exact (h b).mono fun _ hf => hf.comp hb

end

lemma id {α : Type*} [Preorder α] {X : C} {L : α → Subobject X} (l : Antitone L) : Streams (𝟙 _) L L :=
  of_preserves l (fun _ => MapsTo.id _)

end Streams

namespace Stock

variable (S : Stock r A) (T : Stock r A') {c d e : ℝ}

abbrev nozzle (c : ℝ) := S.barrel c (fast r)

lemma nozzle_anti (c) : Antitone (S.nozzle c) := S.barrel_anti ..

lemma nozzle_sep (c) : ⨅ D, S.nozzle c D = ⊥ := by
  rw [← le_bot_iff, ← S.meet_tail c]
  exact iInf_mono fun _ => Carton.piece_le_span ..

lemma stream_ext {β : Type*} {M : β → Subobject X}
    (hx : IsIso ((p : ℕ) • 𝟙 X)) (sep : ⨅ b, M b = ⊥) {f g : (S.box c).Y ⟶ X}
    (hf : Streams f (S.nozzle c) M) (hg : Streams g (S.nozzle c) M)
    (e : (S.box c).lay ≫ f = (S.box c).lay ≫ g) :
    f = g := by
  refine (S.box c).tail_ext hx e _ sep fun b => ?_
  obtain ⟨D, h⟩ := (hf.sub hg b).exists
  exact ⟨_, S.safe c D, by rw [compl_compl]; exact h⟩

lemma pour_stream (h : c ≤ d) : Streams (S.pour h) (S.nozzle c) (S.nozzle d) :=
  .of_preserves (S.nozzle_anti _) (S.stamp_barrel (S.pour_stamp h) (fast_pos _).le)

section
variable {S T}

lemma Shower.stream {fee F} (h : S.Shower T c d e fee F) :
    Streams F (S.nozzle c) (T.nozzle d) := by
  intro b
  filter_upwards [eventually_ge_atTop ((b - e) / 1000), eventually_ge_atTop (fee / fast r)]
    with D h₁ h₂
  have := h.gain (pace_fast r) D 0 (by simpa using (div_le_iff₀' (fast_pos r)).mp h₂)
  rw [scale_zero] at this
  exact this.mono_right (T.nozzle_anti _ (by linarith))

lemma Shower.carry {fee j F} (h : S.Shower T c (r.high j) e fee F) :
    S.Shower T c r.cut e (fee + A'.height * j) (F ≫ (T.ferry j).hom) where
  tail _ := (h.tail _).comp (T.ferry_tail ..)
  gain hu D k g := by
    let z : ℤ := ↑(A'.height * j : ℕ)
    rw [show k = (k + z) + -z by ring]
    refine gain_comp (T.box _).invp (h.gain hu _ _ ?_) (T.ferry_barrel j hu _)
    unfold z
    push_cast
    linarith

lemma stream_ferry {β : Type*} {M : β → Subobject X}
    (hx : IsIso ((p : ℕ) • 𝟙 X)) (sep : ⨅ b, M b = ⊥)
    {j : ℕ} {f : S.Y ⟶ X} {g : (S.box (r.high j)).Y ⟶ X}
    (hf : Streams f (S.nozzle r.cut) M) (hg : Streams g (S.nozzle (r.high j)) M)
    (h : (S.box r.cut).lay ≫ f =
          inc A (r.high_mono (Nat.zero_le j)) ≫ (S.box _).lay ≫ g) :
    S.draw j ≫ f = (S.box _).lay ≫ g := by
  have eq : f = (S.ferry j).inv ≫ g := by
    rw [ferry_inv]
    exact S.stream_ext hx sep hf ((S.pour_stream _).comp hg)
      (by rw [lay_pour_assoc, h])
  rw [eq, draw, assoc, Iso.hom_inv_id_assoc]

end

lemma Gush.share (j : ℕ) {f}
    (h : ∀ i, Gush A A' (r.high i) (r.high (i + j)) e f) :
    ∃ F, S.Shower T r.cut r.cut e (|e| + A'.height * j) F ∧
      ∀ i, S.draw i ≫ F = (h i).compact.restrict ≫ T.draw (i + j) := by
  have ex i :
      ∃ F, S.Shower T (r.high i) r.cut e (|e| + A'.height * (i + j : ℕ)) F ∧
        (S.box _).lay ≫ F = (h i).compact.restrict ≫ T.draw (i + j) := by
    obtain ⟨f, h, g⟩ := (h i).extend S T
    exact ⟨_, g.carry, by rw [← assoc, h, assoc, draw]⟩
  obtain ⟨F₀, h₀, e₀⟩ := ex 0
  refine ⟨F₀, by simpa using h₀, fun i => ?_⟩
  obtain ⟨F₁, h₁, e₁⟩ := ex i
  rw [← e₁]
  refine stream_ferry (T.box _).invp (T.nozzle_sep _) h₀.stream h₁.stream ?_
  have le : 0 + j ≤ i + j := by omega
  have sq : (h 0).compact.restrict ≫ inc A' (r.high_mono le) =
      inc A (r.high_mono (Nat.zero_le i)) ≫ (h i).compact.restrict := by
    rw [← cancel_mono (A'.U (r.high (i + j)) 0).arrow]
    simp
  rw [e₀, e₁, ← T.inc_draw le, ← assoc, sq, assoc]

/-! ## Residue extension -/

/-- Decay along every lane, even on products. -/
def Drops (r : Radius p) (M : Subobject X) (fee : ℕ) (f : Roll A c ⟶ X) : Prop :=
  ∀ (n : ℕ) (k : ℤ), (k : ℝ) ≤ fast r * n - fee →
    imageSubobject (x A c n ≫ f) ≤ scale p k M

/-- A common lower slope. -/
def thin (r : Radius p) := 0.003 * fast r

lemma thin_pos (r : Radius p) : 0 < thin r := mul_pos (by norm_num) (fast_pos _)

/-- Disk estimate for residue. -/
def Drips (M : Subobject X) (fee : ℕ) (f : (S.box c).Y ⟶ X) : Prop :=
  ∀ D (k : ℤ), (k : ℝ) ≤ thin r * D - fee - 1 →
    MapsTo f (S.nozzle c D) (scale p k M)

variable {M : Subobject X} {fee : ℕ}

lemma Drips.stream {S : Stock r A} {f : (S.box c).Y ⟶ X}
    (h : S.Drips M fee f) :
    Streams f (S.nozzle c) (fun n : ℤ => scale p n M) := by
  intro k
  filter_upwards [eventually_ge_atTop (((k : ℝ) + fee + 1) / thin r)] with D hD
  exact h D k (by rw [le_sub_iff_add_le, le_sub_iff_add_le]; linarith [(div_le_iff₀' (thin_pos r)).mp hD])

lemma Drops.extend (hx : IsIso ((p : ℕ) • 𝟙 X)) (cp : Adic.Complete (p : ℕ) (M : C))
    {f : Roll A c ⟶ X} (h : Drops r M fee f) :
    ∃ F, (S.box c).lay ≫ F = f ∧ S.Drips M fee F := by
  let g (n : ℕ) := ⌊0.003 * (n : ℝ) - fee⌋
  have mg : Monotone g := fun _ _ h => Int.floor_mono (by gcongr)
  have cg (k : ℤ) : ∃ i, k ≤ g i := by
    obtain ⟨i, hi⟩ := exists_nat_ge (((k : ℝ) + fee) / 0.003)
    exact ⟨i, Int.le_floor.mpr (le_sub_iff_add_le.mpr ((div_le_iff₀' (by norm_num)).mp hi))⟩
  have decay (n) : MapsTo f ((S.box c).rest ((S.box c).attic n)) (scale p (n + g n) M) := by
    let k : ℕ := ⌈1.003 * n / fast r⌉₊
    have hk : 1.003 * (n : ℝ) ≤ fast r * k := (div_le_iff₀' (fast_pos _)).mp (Nat.le_ceil _)
    have step := h k (n + g n) (by push_cast; dsimp [g]; linarith [Int.floor_le (0.003 * (n : ℝ) - fee)])
    rw [image_comp, S.image_x] at step
    refine (push_mono _ ((S.box c).rest_mono ?_)).trans step
    rintro ⟨i, m⟩ hi
    have hh : (n : ℝ) ≤ fast r * (i.η * m) := by simpa [dep] using Int.le_floor.mp hi
    exact Nat.ceil_le.mpr ((div_le_iff₀' (fast_pos _)).mpr (by
      have H : 1.003 * i.η ≤ 1 := by linarith [i.η_le]
      change _ ≤ fast r * m
      linarith [mul_le_mul_of_nonneg_right H (mul_nonneg (fast_pos r).le (Nat.cast_nonneg m))]))
  obtain ⟨F, e, z⟩ := (S.box c).prolong hx M cp g mg cg f decay
  refine ⟨F, e, fun D k hk => ?_⟩
  let n := ⌊fast r * D⌋₊
  have lower : fast r * D < n + (1 : ℝ) := Nat.lt_floor_add_one _
  have kk : k ≤ g n := Int.le_floor.mpr (by unfold thin at hk; linarith)
  refine (z n).mono (Carton.piece_set _ _ ?_) (scale_anti _ kk _)
  intro i hi
  have z1 := dep_nonneg i
  apply Int.le_floor.mpr
  push_cast
  exact (Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (show D ≤ dep i from hi) (fast_pos r).le))).trans
    (Nat.floor_le (mul_nonneg (fast_pos _).le z1))

lemma Drops.share (hx : IsIso ((p : ℕ) • 𝟙 X)) (cp : Adic.Complete (p : ℕ) (M : C))
    (fees : ℕ → ℕ) (f : ∀ i, stage r A i ⟶ X)
    (h : ∀ i, Drops r M (fees i) (f i))
    (com : ∀ i, f 0 = inc A (r.high_mono (Nat.zero_le i)) ≫ f i) :
    ∃ F : S.Y ⟶ X, S.Drips M (fees 0) F ∧ ∀ i, S.draw i ≫ F = f i := by
  obtain ⟨F, e, z⟩ := (h 0).extend S hx cp
  refine ⟨F, z, fun i => ?_⟩
  obtain ⟨G, w, y⟩ := (h i).extend S hx cp
  rw [← w]
  exact stream_ferry hx (meet_bot cp.separated (g := fun i => i) (fun _ => ⟨_, le_rfl⟩))
    z.stream y.stream (by rw [e, w, ← com])

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
