module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Primitives
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Parts.Run

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

open Exec Set Metric Filter

variable {d : ℕ}

namespace Parts

/-! ## Quadrupling scale

We give the formulas for q. Use flipped zoom for p.
-/

/-- Levels for quadrupling: gain a factor `M²` in total. -/
def depth (C n : ℕ) := 12*C*n

lemma depth_eq (C n : ℕ) : (4:ℝ)^depth C n = radix C n ^ 2 := by
  rw [depth, radix_eq, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul]
  congr 1
  ring

def jump : Zoom → ℝ
  | .uniform => 1
  | .q => 4
  | .p => 4⁻¹

def pitch (M : ℝ) (j : ℕ) (z : Zoom) := jump z ^ j * M⁻¹

lemma jump_flip (z) : jump z.flip = (jump z)⁻¹ := by
  cases z <;> simp [jump, Zoom.flip]

lemma jump_mem (z) : jump z ∈ fixed := by
  cases z <;> simp [jump, fixed]

lemma jump_pos (z) : 0 < jump z := by
  cases z <;> norm_num [jump]

lemma pitch_zero (M z) : pitch M 0 z = M⁻¹ := by
  rw [pitch, pow_zero, one_mul]

lemma pitch_succ (M j z) : pitch M (j+1) z = jump z * pitch M j z := by
  rw [pitch, pow_succ', mul_assoc]; rfl

section
variable {M : ℝ} (hm : 0 < M)
include hm

lemma pitch_pos (j z) : 0 < pitch M j z :=
  mul_pos (pow_pos (jump_pos _) _) (inv_pos.mpr hm)

lemma pitch_end {j : ℕ} (hj : (4:ℝ)^j = M^2) (z) : pitch M j z = z.factor M := by
  cases z
  · simp [pitch, jump, Zoom.factor]
  · rw [pitch, jump, Zoom.factor, hj]
    field_simp
  · rw [pitch, jump, Zoom.factor, inv_pow, hj]
    field_simp

lemma pitch_bound {j : ℕ} (hj : (4:ℝ)^j ≤ M^2) (z) : |pitch M j z| ≤ M := by
  have h : jump z ≤ 4 := by cases z <;> norm_num [jump]
  rw [abs_of_pos (pitch_pos hm ..), pitch, mul_inv_le_iff₀ hm, ← sq]
  exact (pow_le_pow_left₀ (jump_pos _).le h j).trans hj
end

lemma pitch_room {M : ℝ} (hm : 1 ≤ M) {j : ℕ} (hj : (4:ℝ)^j ≤ M^2)
    {K : Set (Rn d)} (hK : Door.Neighborhood K) {z : Zoom} {x}
    (hx : (if z = .q then M • x else x) ∈ K) :
    pitch M j z • x ∈ K := by
  have hp := zero_lt_one.trans_le hm
  have hv := (pitch_pos hp j z).le
  split at hx
  · have h := (le_abs_self _).trans (pitch_bound hp hj z)
    rw [← div_mul_cancel₀ (pitch M j z) hp.ne', mul_smul]
    exact hK.smul ⟨div_nonneg hv hp.le, (div_le_one hp).mpr h⟩ hx
  · rename_i ne
    have h : jump z ≤ 1 := by
      cases z
      · exact le_rfl
      · contradiction
      · norm_num [jump]
    exact hK.smul ⟨hv, (mul_le_of_le_one_left (inv_nonneg.mpr hp.le)
      (pow_le_one₀ (jump_pos _).le h)).trans (inv_le_one_of_one_le₀ hm)⟩ hx

/-! ## Stations along the way -/

def span (p : Problem d) := 2*p.q.radius + 1

variable {s : Stock d} {a : Stand s.req}

lemma M_large (s : Stock d) : 1 ≤ s.cfg.M :=
  one_le_pow₀ (by rw [resolution, Nat.cast_pow]; exact one_le_pow₀ (by norm_num))

lemma M_pos (s : Stock d) : 0 < s.cfg.M := zero_lt_one.trans_le (M_large s)

lemma M_sq (s : Stock d) : s.cfg.M ≤ s.cfg.M ^ 2 := le_self_pow₀ (M_large s) (by decide)

abbrev Station (s : Stock d) := s.cfg.Port → Aut d

variable (hub : a.Key → PC d)

abbrev pole (i : s.cfg.Port) := hub (a.target i)

/-- If we are at such a station, we can do a local macro
(using the cost and room here). -/
structure Local (f : Station s) : Prop where
  cost (i) : IsAffineBound s.cfg.M (f i)
  room (i) : MapsTo (f i) (i.val.band s.cfg.M false) (ball (pole hub i) (span s.req))

def foot : Station s := fun i => scaled (pole hub i) s.cfg.M⁻¹

/-- Station after recentering and `j` quadrupling operations on the ports. -/
def rung (j : ℕ) : Station s := fun i =>
  (Equiv.addRight (-i.val.center false)).trans
    ((stretch (pitch s.cfg.M j i.val.mode) (pitch s.cfg.M j i.val.mode.flip)).trans
      (Equiv.addLeft (pole hub i)))

abbrev top : Station s := rung hub (depth s.C s.n)

lemma foot_eq (i x) : foot hub i x = pole hub i + s.cfg.M⁻¹ • x :=
  scaled_apply _ (inv_ne_zero (M_pos s).ne') x

lemma rung_eq (j i x) :
    rung hub j i x = pole hub i +
      stretch (pitch s.cfg.M j i.val.mode) (pitch s.cfg.M j i.val.mode.flip)
        (x - i.val.center false) := by
  rw [sub_eq_add_neg]; rfl

lemma rung_zero (i x) :
    rung hub 0 i x = pole hub i + s.cfg.M⁻¹ • (x - i.val.center false) := by
  have h := inv_ne_zero (M_pos s).ne'
  rw [rung_eq, pitch_zero, pitch_zero, stretch_apply h h]
  rfl

lemma rung_local (hp : s.req.Valid) {j} (hj : j ≤ depth s.C s.n) : Local hub (rung hub j) := by
  have hm : (4:ℝ)^j ≤ s.cfg.M^2 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj).trans_eq (depth_eq ..)
  have ne z := (pitch_pos (M_pos s) j z).ne'
  constructor
  · intro i
    have h := pitch_bound (M_pos s) hm
    exact ((IsAffineBound.addRight _).trans ((stretchBound (ne _) (ne _)).trans
      (.addLeft _))).mono (by rw [one_mul, mul_one]; exact max_le (h _) (h _))
  · intro i x hx
    rw [rung_eq, mem_ball, dist_eq_norm_sub, add_sub_cancel_left, stretch_apply (ne _) (ne _)]
    have door := hp.door _ i.property
    have box {y} (hy : y ∈ i.val.box false) : ‖y‖ ≤ s.req.q.radius :=
      mem_closedBall_zero_iff.mp (hp.room ⟨_, i.property, _, hy⟩)
    have bound {y} (hy : i.val.center false + y ∈ i.val.box false) : ‖y‖ < span s.req := by
      rw [← add_sub_cancel_left (i.val.center false) y]
      exact ((norm_sub_le ..).trans (add_le_add (box hy)
        (box (interior_subset (door.center_mem _))))).trans_lt (by
          rw [span, two_mul]; exact lt_add_one _)
    apply bound
    rw [Door.box_add]
    have flip (z : Zoom) : z.flip = .q ↔ z = .p := by cases z <;> decide
    exact ⟨pitch_room (M_large _) hm door.spanQ hx.1,
      pitch_room (M_large _) hm door.spanP (by simpa only [flip] using hx.2)⟩

lemma top_local (hp : s.req.Valid) : Local hub (top hub) := rung_local hub hp le_rfl

lemma foot_local (hp : s.req.Valid) : Local hub (foot hub) := by
  have hm : |s.cfg.M⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_pos (M_pos s)]
    exact inv_le_one_of_one_le₀ (M_large _)
  constructor
  · intro i
    exact (IsAffineBound.scaled _ (inv_ne_zero (M_pos s).ne')).mono (hm.trans (M_large _))
  · intro i x hx
    rw [foot_eq, mem_ball, dist_eq_norm_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hv := (hp.door _ i.property).band_box (M_large _) _ hx
    have h := mem_closedBall_zero_iff.mp (hp.room ⟨_, i.property, _, hv⟩)
    exact ((mul_le_of_le_one_left (norm_nonneg _) hm).trans h).trans_lt (by
      rw [span]; linarith only [hp.pos])

/-! ## Internal motion -/

/-- Reaching one station from another, using only internal motions
and with a length allowance. Idle the work hub. -/
def Reach (k : ℕ) (f g : Station s) : Prop :=
  ∃ ts : List s.Tok, ts.length ≤ k ∧ (∀ t ∈ ts, s.safe true (hub a.work) t) ∧
    ∀ i, s.send i ts (f i) (g i)

def Connect (k : ℕ) (f g : Station s) : Prop :=
  Reach hub k f g ∧ Reach hub k g f

variable {hub}

lemma Reach.append {k l f g h}
    (hk : Reach hub k f g) (hl : Reach hub l g h) : Reach hub (k+l) f h := by
  obtain ⟨u, hu, su, mu⟩ := hk
  obtain ⟨v, hv, sv, mv⟩ := hl
  exact ⟨u ++ v, by rw [List.length_append]; exact Nat.add_le_add hu hv,
    List.forall_mem_append.mpr ⟨su, sv⟩, fun i => Steps.append (mu i) (mv i)⟩

lemma Connect.trans {k l f g h}
    (hk : Connect hub k f g) (hl : Connect hub l g h) : Connect hub (k+l) f h :=
  ⟨hk.1.append hl.1, by rw [Nat.add_comm]; exact hl.2.append hk.2⟩

variable (hub)

/-- Prepared macro, acting locally by `g i` at the hub for port `i`. -/
def Command (A : ℕ) (g : Station s) : Prop :=
  ∃ ts : List s.Tok, ts.length ≤ A ∧ (∀ t ∈ ts, s.safe true (hub a.work) t) ∧
    ∀ i, Does s (span s.req) A ts (pole hub i) (g i)

variable {hub} {A : ℕ}

lemma Command.reach {u} (hu : Command hub A u)
    (hA : (A:ℝ) ≤ s.cfg.M) {f g} (hf : Local hub f)
    (act : ∀ i x, u i (f i x - pole hub i) = g i x - pole hub i) :
    Reach hub A f g := by
  obtain ⟨ts, len, safe, does⟩ := hu
  refine ⟨ts, len, safe, fun i => ?_⟩
  have h := Steps.motion_pre (does i) (hf.cost i) (hf.room i)
  have e : (f i).trans (hereAt (pole hub i) (u i)) = g i := by
    ext x : 1
    rw [Equiv.trans_apply, hereAt_apply, act, add_sub_cancel]
  rw [e] at h
  exact h.motion_mono (by rw [sq]; exact mul_le_mul_of_nonneg_left hA (M_pos _).le)

lemma connect (hA : (A:ℝ) ≤ s.cfg.M) {f g} (hf : Local hub f) (hg : Local hub g)
    {u v} (hu : Command hub A u) (hv : Command hub A v)
    (inv : ∀ i x, v i (u i x) = x)
    (act : ∀ i x, u i (f i x - pole hub i) = g i x - pole hub i) :
    Connect hub A f g :=
  ⟨hu.reach hA hf act, hv.reach hA hg (fun _ _ => by rw [← act, inv])⟩

def keys (a : Stand s.req) : s.cfg.Port ↪ a.Key :=
  ⟨a.target, fun _ _ h => Option.some.inj (Option.some.inj (a.spot.injective h))⟩

lemma keys_clear (a : Stand s.req) : true = true → a.work ∉ range (keys a) := by
  rintro _ ⟨i, e⟩
  cases a.spot.injective e

variable {R W : ℝ}

section
variable (desk : Desk hub (span s.req) R W A) (hp : s.req.Valid) (hA : (A:ℝ) ≤ s.cfg.M)
include desk hp hA

lemma start : Connect hub A (foot hub) (rung hub 0) := by
  have : Nonempty s.cfg.Port := hp.nonempty.to_subtype
  let u (b : Bool) (i : s.cfg.Port) := Word.translate (bias b s.C s.n i.val)
  have cmd (b) : Command hub A (fun i => (u b i).equiv) := by
    obtain ⟨ts, len, safe, does⟩ := desk.run (keys a) (keys_clear a)
      (recenter b) (fun _ _ => stamp_translate _ _)
    exact ⟨ts, len, safe, fun i => (does i).2⟩
  apply connect hA (foot_local hub hp) (rung_local hub hp (Nat.zero_le _))
    (cmd false) (cmd true)
  · simp only [u, Word.coe_equiv, Word.act_translate]
    exact fun _ _ => neg_add_cancel_right ..
  · intro i x
    simp only [u, Word.coe_equiv, Word.act_translate, foot_eq, rung_zero, add_sub_cancel_left,
      smul_sub]
    exact (sub_eq_add_neg ..).symm

lemma step {j} (hj : j < depth s.C s.n) :
    Connect hub A (rung hub j) (rung hub (j+1)) := by
  have : Nonempty s.cfg.Port := hp.nonempty.to_subtype
  have nz z := (jump_pos z).ne'
  have ni z := inv_ne_zero (nz z)
  have cmd (f : s.cfg.Port → Zoom) :
      Command hub A (fun i => stretch (jump (f i)) (jump (f i))⁻¹) :=
    desk.compress (keys a) (keys_clear a) (fun _ => jump_mem _) (fun _ => nz _)
  apply connect hA (rung_local hub hp hj.le) (rung_local hub hp hj)
    (cmd (fun i => i.val.mode)) (cmd (fun i => i.val.mode.flip))
  · intro i x
    rw [stretch_comp (nz _) (ni _) (nz _) (ni _), jump_flip,
      inv_mul_cancel₀ (nz _), inv_inv, mul_inv_cancel₀ (nz _),
      stretch_apply one_ne_zero one_ne_zero, one_smul, one_smul]
  · intro i x
    have ne z := (pitch_pos (M_pos s) j z).ne'
    rw [rung_eq, rung_eq, add_sub_cancel_left, add_sub_cancel_left,
      stretch_comp (nz _) (ni _) (ne _) (ne _), pitch_succ, pitch_succ, jump_flip]

def time (A C n : ℕ) := (depth C n + 1)*A

theorem climb : Connect hub (time A s.C s.n) (foot hub) (top hub) := by
  suffices ∀ j ≤ depth s.C s.n, Connect hub ((j+1)*A) (foot hub) (rung hub j) from this _ le_rfl
  intro j hj
  induction j with
  | zero => simpa using start desk hp hA
  | succ j ih =>
    rw [Nat.add_mul, one_mul]
    exact (ih (Nat.le_of_succ_le hj)).trans (step desk hp hA hj)
end

/-! ## External motion -/

/-- Like `Reach` but for external slots. Each token supplies
the prescribed slot (possibly enlarged). -/
def Escort (hub : a.Key → PC d) (l : List (Slot d)) (f g : Station s) : Prop :=
  ∃ ts, s.gathers ts l ∧ (∀ t ∈ ts, s.idle (hub a.work) t) ∧
    ∀ i, s.send i ts (f i) (g i)

lemma Escort.append {l r f g h}
    (hl : Escort hub l f g) (hr : Escort hub r g h) : Escort hub (l ++ r) f h := by
  obtain ⟨u, hu, iu, mu⟩ := hl
  obtain ⟨v, hv, iv, mv⟩ := hr
  exact ⟨u ++ v, List.rel_append hu hv, List.forall_mem_append.mpr ⟨iu, iv⟩,
    fun i => Steps.append (mu i) (mv i)⟩

lemma escort_one {t} (ne : t ≠ s.air) {S} (hs : S ⊆ s.slot t) (hi : s.idle (hub a.work) t)
    {f g : Station s} (move : ∀ i, s.send i [t] (f i) (g i)) :
    Escort hub [S] f g :=
  ⟨[t], List.Forall₂.cons ⟨ne, hs⟩ .nil, fun _ h => List.mem_singleton.mp h ▸ hi, move⟩

lemma Enables.send {t K u} (h : Enables (s.slot t) K u)
    {f} (hf : IsAffineBound s.cfg.M f) {i : s.cfg.Port}
    (hm : MapsTo f (i.val.band s.cfg.M false) K)
    {g} (he : f.trans u = g) :
    s.send i [t] f g :=
  he ▸ Steps.single ⟨hf.mono (M_sq s), Stock.fits.pre (f := .refl _) h hm⟩

lemma span_disk {p : Problem d} (hp : p.Valid) : 1 ≤ span p :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) hp.pos.le)

lemma hold (hp : s.req.Valid) (dW : span s.req ≤ W)
    (ext : Offers s (outside hub W)) {l} (hl : l ⊆ s.req.q.slots) :
    Escort hub l (top hub) (top hub) := by
  induction l with
  | nil => exact ⟨[], List.Forall₂.nil, by simp, fun _ => Steps.nil _⟩
  | cons S l ih =>
    obtain ⟨hS, hl⟩ := List.cons_subset.mp hl
    obtain ⟨t, ne, hs, idle⟩ := ext ⟨S, hS⟩
    have small k := (idle k).mono (ball_subset_ball dW)
    have work := (small a.work).mono (ball_subset_ball (span_disk hp))
    have loc := top_local hub hp
    exact (escort_one ne hs work (fun i =>
      (small (a.target i)).send (loc.cost i) (loc.room i) rfl)).append (ih hl)

lemma top_eq (i) (b) (x y)
    (h : y - i.val.center b = x - i.val.center false) :
    top hub i x + (i.val.center b - pole hub i) = i.val.model s.cfg.M b y := by
  have e : (4:ℝ)^depth s.C s.n = s.cfg.M ^ 2 := depth_eq ..
  rw [top, rung_eq, pitch_end (M_pos s) e, pitch_end (M_pos s) e, ← h]
  let v := stretch (i.val.mode.factor s.cfg.M) (i.val.mode.flip.factor s.cfg.M)
    (y - i.val.center b)
  exact (show pole hub i + v + (i.val.center b - pole hub i) = v + i.val.center b by abel)

section
variable (hp : s.req.Valid) (dW : span s.req ≤ W)
    (ext : Offers s (outside hub W))
    (cross : Offers s (bridge s.C hp hub))
include hp dW ext cross

lemma exit :
    Escort hub s.req.q.left (top hub) (fun i => i.val.model s.cfg.M false) := by
  have rest : s.req.q.left.dropLast ⊆ s.req.q.slots := fun _ hx =>
    List.mem_append_left _ (List.mem_append_left _ (List.dropLast_subset _ hx))
  rw [← List.dropLast_append_getLast hp.left]
  apply (hold hp dW ext rest).append
  obtain ⟨t, ne, hs, idle, m⟩ := cross false
  refine escort_one ne hs idle fun i => ?_
  have e (x) := top_eq (hub := hub) i false x x rfl
  refine Enables.send (m i) ((top_local hub hp).cost i) ?_ (Equiv.ext e)
  intro x hx
  exact ⟨x, hx, (e x).symm⟩

lemma enter :
    Escort hub s.req.q.right
      (fun i => i.val.ghost.G.trans (i.val.model s.cfg.M true)) (top hub) := by
  have rest : s.req.q.right.tail ⊆ s.req.q.slots := fun _ hx =>
    List.mem_append_right _ (List.tail_subset _ hx)
  rw [← List.cons_head_tail hp.right]
  obtain ⟨t, ne, hs, idle, m⟩ := cross true
  refine (escort_one ne hs idle (fun i => ?_)).append (hold hp dW ext rest)
  let δ := i.val.center true - pole hub i
  have e : (top hub i).trans (.addRight δ) = i.val.ghost.G.trans (i.val.model s.cfg.M true) :=
    Equiv.ext fun x => top_eq i true x _ (i.val.ghost_offset x)
  have cost := ((top_local hub hp).cost i).trans (.addRight δ)
  rw [e, mul_one] at cost
  apply Enables.send (m i) cost
  · intro x hx
    exact ⟨_, (i.val.ghost_band ..).mpr hx, rfl⟩
  · rw [← e]
    exact Equiv.ext fun x => add_neg_cancel_right _ δ

end

/-! ## Final assembly -/

/-- Upper bound on time for the gap, excluding the gate slot. -/
def duration (q : Request d) (A C n : ℕ) :=
  (time A C n + q.left.length) + (q.right.length + time A C n)

lemma short (q : Request d) (A C : ℕ) :
    ∀ᶠ n in atTop, duration q A C n ≤ resolution n := by
  filter_upwards [linear_bound (q.left.length + q.right.length + 2*A) (24*C*A)] with n hn
  rw [duration, time, depth]
  exact (le_of_eq (by ring)).trans (hn.trans (Nat.pow_le_pow_left (by decide) n))

theorem gap (hp : s.req.Valid)
    (desk : Desk hub (span s.req) R W A)
    (hA : (A:ℝ) ≤ s.cfg.M)
    (limit : duration s.req.q A s.C s.n ≤ resolution s.n)
    (ext : Offers s (outside hub W))
    (cross : Offers s (bridge s.C hp hub))
    (air : s.req.q.air ⊆ s.slot s.air) (idle : s.idle (hub a.work) s.air) :
    ∃ g : Gap s, g.Valid (foot hub) ∧
      ∀ t ∈ g.send ++ [s.air] ++ g.recv, s.idle (hub a.work) t := by
  have dW := desk.sizes.room.trans desk.sizes.vault
  obtain ⟨⟨u, ku, hu, mu⟩, v, kv, hv, mv⟩ := climb desk hp hA
  obtain ⟨l, hl, il, ml⟩ := exit hp dW ext cross
  obtain ⟨r, hr, ir, mr⟩ := enter hp dW ext cross
  refine ⟨⟨u, l, r, v⟩, ⟨air, hl, hr, fun _ h => (hu _ h).1, fun _ h => (hv _ h).1, ?_,
    fun i => Steps.append (mu i) (ml i), fun i => Steps.append (mr i) (mv i)⟩, ?_⟩
  · simp only [Gap.send, Gap.recv, List.length_append]
    exact (Nat.add_le_add (Nat.add_le_add ku (List.Forall₂.length_eq hl).le)
      (Nat.add_le_add (List.Forall₂.length_eq hr).le kv)).trans limit
  · simp only [Gap.send, Gap.recv, List.forall_mem_append]
    exact ⟨⟨⟨fun _ h => (hu _ h).2 rfl, il⟩,
      fun _ h => List.mem_singleton.mp h ▸ idle⟩, ir, fun _ h => (hv _ h).2 rfl⟩

/-- The catalogue requested of the stockpile. -/
def catalog {p : Problem d} (C : ℕ) (hp : p.Valid) {a : Stand p} (hub : a.Key → PC d) (R W : ℝ) :=
  Sum.elim (hop hub) (Sum.elim (gear C hub R) (Sum.elim (outside hub W) (bridge C hp hub)))

theorem mount (hp : s.req.Valid) (sizes : Sizes d (span s.req) R W A)
    (park : Park s.req hub W)
    (hue : Usable s.req s.C s.n) (hA : (A:ℝ) ≤ s.cfg.M)
    (limit : duration s.req.q A s.C s.n ≤ resolution s.n)
    (offers : Offers s (catalog s.C hp hub R W))
    (gate : s.req.q.air ⊆ s.slot s.air ∧ Enables (s.slot s.air) (ball (hub a.work) 1) (.refl _)) :
    Mounted s a A hub := by
  have desk : Desk hub (span s.req) R W A :=
    ⟨sizes, hue, fun x => offers (.inr (.inl x))⟩
  have hops : Offers s (hop hub) := fun x => offers (.inl x)
  refine ⟨park.dyad, ?_, desk.rest, ?_, desk.diag, desk.stroke,
    gap hp desk hA limit (fun x => offers (.inr (.inr (.inl x))))
      (fun x => offers (.inr (.inr (.inr x)))) gate.1 gate.2⟩
  · have sub k : ball (hub k) 1 ⊆ closedBall (hub k) W :=
      (ball_subset_ball park.large).trans ball_subset_closedBall
    exact fun {k l} h => (park.disjoint h).mono (sub k) (sub l)
  · intro quiet r r' π g
    obtain ⟨t, ne, h⟩ := hops (quiet, r, r', π)
    exact ⟨t, ⟨⟨ne, (h g).1⟩, (h g).2.1⟩, (h g).2.2⟩

end Parts

open Parts

/-- A slot alphabet supporting the primitive operations. -/
public theorem primitives : Primitives := by
  intro d C hd hC p hp a ha
  have := ha.finite
  have := slots_finite p
  have := (finite_palette C hp).to_subtype
  have hc : 0 < C := by omega
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨R, W, A, sizes⟩ := size d (span_disk hp)
  have dW := sizes.room.trans sizes.vault
  obtain ⟨hub, park⟩ := park hp i a.Key (sizes.disk.trans dW)
  obtain ⟨S, hS, air⟩ := gate hp ha park
  have cat : ∀ x, Obtainable p (catalog C hp hub R W x) := by
    rintro (x | x | x | b)
    · exact hop_ok hp ha park i x
    · exact gear_ok hp ha i hc sizes.toShelters park x
    · exact outside_ok hp ha park x
    · exact bridge_ok hp park hc dW b
  obtain ⟨T, B, r, ht, hr, stock⟩ := stockpile C hp cat hS
  refine ⟨_, T, B, A, r, inferInstance, ht, hr, fun lanes => ?_⟩
  filter_upwards [stock lanes, usable hp hc,
    (tendsto_radix hc).eventually (eventually_ge_atTop (A:ℝ)), short p.q A C]
    with n hn hue hA limit
  obtain ⟨slot, valid, model, offers, eq⟩ := hn
  exact ⟨slot, none, valid, model, hub,
    mount hp sizes park hue hA limit offers (by rwa [eq])⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit
