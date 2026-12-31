module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Digit
import OAI.MathematicalPhysics.NewtonianGravity.Three.CJ.Instructions
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.Runs.RawQRuns

/-!
# Ordinary edits (§CJ)

Component corresponding to the rest of the ordinary gate case of "One gate on the grid".
We follow the manuscript for the tag method and central correction,
specializing to Toffoli. A tag contains the target bit (determining
which way to displace, in case of an edit) and the number of failed
controls. A further temporary bit suffices to accumulate the central
correction one digit at a time. In terms of tags the edit simply
transposes 0 and 1, so by relabeling we can finish by running collection
in reverse.

Tags (0 through 11) are stored by translations. We prove that we can

* perform operations controlled by a tag via a finite table;
* transfer a tag and permute its values (involution);
* add a bit from any axis (with weight) to a tag.

We only need duplicate copies of the tag during a transfer.

For sharing the bit-flip lemmas we import `Instructions`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Job

open NC

variable {d : ℕ} {M : Device d}

section

variable {j : Job M}

/-! ## Traces between frames

We express a map as `K * H⁻¹`. Think frame `H` to frame `K`.
-/

def offsets (j : Job M) : Set (Phase d) := {z | ∀ a, j.Offset (z a)}

def region (j : Job M) (H : Lift d ℂ) : Set (Phase d) :=
  H.f '' j.offsets

def Relay (j : Job M) (w : Word d) (H K : Lift d ℂ) : Prop :=
  j.Has (j.region H) w (K * H⁻¹)

theorem image_region (j : Job M) (H K : Lift d ℂ) :
    (K * H⁻¹).f '' j.region H = j.region K := by
  rw [region, region, Set.image_image]
  change (K * H⁻¹ * H).f '' _ = _
  rw [inv_mul_cancel_right]

namespace Relay

variable {w v : Word d} {H K L : Lift d ℂ}

theorem intro (h : j.Has (j.region H) w L) (he : L * H = K) :
    j.Relay w H K := by
  rw [Relay, ← he, mul_inv_cancel_right]
  exact h

theorem refl : j.Relay [] H H :=
  intro Trace.nil (one_mul H)

theorem trans (h : j.Relay w H K) (h' : j.Relay v K L) :
    j.Relay (w ++ v) H L := by
  refine intro (Trace.append (N := L * K⁻¹) h ?_) ?_
  · rw [image_region]
    exact h'
  · rw [mul_assoc, inv_mul_cancel_right, inv_mul_cancel_right]

theorem inv (h : j.Relay w H K) :
    j.Relay (undo w) K H := by
  have hi := Trace.inv h
  rw [image_region, mul_inv_rev, inv_inv] at hi
  exact hi

/-- Perform a phase change using a temporary frame. -/
theorem around (h : j.Relay w H K)
    {t : ℂ} (h' : j.Has (j.region K) v (Lift.central t)) :
    j.Has (j.region H) (w ++ v ++ undo w) (Lift.central t) := by
  refine Trace.around h ?_ ?_ (Lift.central_commute _ _).symm
  · rwa [image_region]
  · rwa [Lift.f_central, Equiv.Perm.coe_one, Set.image_id]

end Relay

/-! ## Cell frames -/

def middle (j : Job M) (u : Label d j.width) : Phase d :=
  Pairs.castVec Complex.ofRealHom (center j.b u)

theorem middle_apply (j : Job M) (u : Label d j.width) (a) :
    j.middle u a = mid j.b (u a) := rfl

def base (j : Job M) (u : Label d j.width) : Lift d ℂ :=
  Lift.translate (j.middle u)

variable {u : Label d j.width}

theorem in_base (a : Axis d) {z} (hz : z ∈ j.region (j.base u)) :
    j.Inside (u a) (z a) := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact (hx a).inside (u a)

theorem into_base (h : j.Ready) {z}
    (hd : ∀ a, Interior (gap M.k j.n) j.b (u a) (z a)) :
    j.tube z ⊆ j.region (j.base u) := by
  intro z' hz
  refine ⟨z' - j.middle u, fun a => ?_, sub_add_cancel z' _⟩
  exact tube_inside h hz (hd a)

theorem Relay.delivers (h : j.Ready) {u' : Label d j.width} {w}
    (hw : j.Relay w (j.base u) (j.base u')) {z}
    (hd : ∀ a, Interior (gap M.k j.n) j.b (u a) (z a)) :
    j.Delivers z w (move j.b u u') := by
  refine ⟨?_, _, Trace.subset hw (into_base h hd), Lift.realPart_eq ?_⟩
  · intro z' hz
    have hp := zero_le_one.trans M.one_le
    apply le_trans ((pi_norm_le_iff_of_nonneg hp).mpr
      (fun a => (in_base a (into_base h hd hz)).bound))
    est [hp, h.span, h.capacity, j.A_le]
  · exact (Lift.Rel.translate _ _).mul (Lift.Rel.translate _ _).inv

def slot (M : Device d) (i : ℕ) : RawQ := 4 * M.scale * (i : RawQ)

theorem slot_add (M : Device d) (i k) :
    val (slot M (i + k)) = val (slot M i) + val (slot M k) := by
  simp [slot, mul_add]

def tagged (j : Job M) (u : Label d j.width) (a : Axis d) (i : ℕ) : Lift d ℂ :=
  act a .lin (val (slot M i)) * j.base u

theorem tagged_zero (j : Job M) (u : Label d j.width) (a) :
    j.tagged u a 0 = j.base u := by
  simp [tagged, slot]

variable {a c : Axis d} {i : ℕ}

theorem slot_bound (M : Device d) (hi : i < 12) : |val (slot M i)| ≤ 48 * M.S := by
  have hi' : (i : ℝ) ≤ 12 := by exact_mod_cast hi.le
  simp only [slot, val_mul, val_ofNat, Device.val_scale, val_nat]
  est [M.one_le, hi', Nat.cast_nonneg (α := ℝ) i]

theorem slot_le (h : j.Ready) (hi : i < 12) : |val (slot M i)| ≤ j.Q := by
  est [slot_bound M hi, M.one_le, h.span]

variable {z : Phase d}

theorem tagged_region (hz : z ∈ j.region (j.tagged u a i)) :
    z ∈ (act a .lin (val (slot M i))).f '' j.region (j.base u) := by
  rw [region, Set.image_image]
  exact hz

theorem tagged_inside (hz : z ∈ j.region (j.tagged u a i)) (e : a.pair ≠ c.pair) :
    j.Inside (u c) (z c) := by
  obtain ⟨x, hx, rfl⟩ := tagged_region hz
  rw [act_off_pair _ _ _ e]
  exact in_base c hx

private theorem inside_window (hx : j.Inside (u c) (z c))
    (hy : j.Inside (u (mate c)) (z (mate c))) :
    Window c z M.S (j.η / 2) :=
  ⟨hx.bound, hy.bound, hx.im.trans j.thin_width, hy.im.trans j.thin_width⟩

theorem tagged_guard (h : j.Ready) (hz : z ∈ j.region (j.tagged u a i)) (hi : i < 12) :
    Window a z j.Q (j.η / 2) := by
  obtain ⟨x, hx, rfl⟩ := tagged_region hz
  exact (inside_window (in_base a hx) (in_base (mate a) hx)).shift
    (by est [slot_bound M hi, M.one_le, h.span])

theorem tagged_target (h : j.Ready) (hz : z ∈ j.region (j.tagged u a i))
    (e : a.pair ≠ c.pair) : Window c z j.Q (j.η / 2) :=
  (inside_window (tagged_inside hz e) (tagged_inside hz (other e))).mono
    (by est [h.span, M.one_le]) le_rfl

/-! ## Table lookup from a tag -/

/-- Threshold between slot `k` and the slot before it. -/
def cut (M : Device d) (k : ℕ) : RawQ := slot M k - 2 * M.scale

theorem cut_bound (h : j.Ready) {k} (hk : k < 12) : |val (cut M k)| ≤ j.A := by
  rw [cut, val_sub, val_mul, val_ofNat, Device.val_scale]
  est [slot_bound M hk, M.one_le, h.span, h.QA]

theorem cut_side (hz : z ∈ j.region (j.tagged u a i)) (k : ℕ) :
    Side ((z a).re - val (cut M k)) j.g (decide (k ≤ i)) := by
  obtain ⟨x, hx, rfl⟩ := tagged_region hz
  rw [lin_at, Complex.add_re, Complex.ofReal_re, cut, Side]
  simp only [slot, val_sub, val_mul, val_ofNat, Device.val_scale, val_nat,
    decide_eq_true_eq]
  have hb := (Complex.abs_re_le_norm _).trans (in_base a hx).bound
  split
  next hk =>
    have hk' : (k : ℝ) ≤ i := Nat.cast_le.mpr hk
    est [hb, hk', M.one_le, j.g_le]
  next hk =>
    have hk' : (i : ℝ) + 1 ≤ k := by exact_mod_cast (show i + 1 ≤ k by omega)
    est [hb, hk', M.one_le, j.g_le]

def stair (j : Job M) (a c : Axis d) (f : Flavor) (v : ℕ → RawQ) : ℕ → Word d
  | 0 => []
  | k + 1 => j.stair a c f v k ++ j.test a c f (cut M k) 0 (v (k + 1) - v k)

/-- Control a shift (`.lin`) or phase change (`.ct`) by a tag. -/
def table (j : Job M) (a c : Axis d) (f : Flavor) (v : ℕ → RawQ) : Word d :=
  j.stair a c f (fun | 0 => 0 | k + 1 => v k) 12

theorem stair_trace (h : j.Ready) (e : a.pair ≠ c.pair)
    {f : Flavor} (hf : f ≠ .quad)
    (u : Label d j.width) (hi : i < 12)
    (v : ℕ → RawQ) (hv : ∀ k, k ≤ 12 → |val (v k)| ≤ j.Q) (h0 : v 0 = 0)
    (m : ℕ) (hm : m ≤ 12) :
    j.Has (j.region (j.tagged u a i)) (j.stair a c f v m)
      (act c f (val (v (min m (i + 1))))) := by
  have hl (x) : f.limit x = x := ite_eq_right hf
  induction m with
  | zero =>
    rw [stair, Nat.zero_min, h0, val_zero, act_zero]
    exact Trace.nil
  | succ k ih =>
    have hk : k ≤ 12 := (Nat.le_succ k).trans hm
    let b := decide (k ≤ i)
    have hacc : val (v (min (k + 1) (i + 1))) =
        val (if b then v (k + 1) - v k else 0) + val (v (min k (i + 1))) := by
      simp only [b, decide_eq_true_eq]
      split
      · rw [min_eq_left (by omega), min_eq_left (by omega), val_sub, sub_add_cancel]
      · rw [min_eq_right (by omega), min_eq_right (by omega), val_zero, zero_add]
    rw [stair, hacc, act_add]
    refine (ih hk).append (test_trace h e (cut_bound h hm) ?_ ?_ b ?_)
    · rw [hl, val_zero, abs_zero]
      est [h.one, h.QA]
    · rw [hl, val_sub]
      est [hv k hk, hv _ hm, h.one, h.capacity]
    · rintro _ ⟨z, hz, rfl⟩
      rw [act_off_pair _ _ _ e.symm]
      refine ⟨((tagged_guard h hz hi).off e.symm).mono h.QA (half_le_self j.η_pos.le),
        ((tagged_target h hz e).after ?_).mono (by est [h.one, h.capacity]) (by est),
        cut_side hz k⟩
      rw [hl]
      exact hv _ ((min_le_left ..).trans hk)

theorem table_trace (h : j.Ready) (e : a.pair ≠ c.pair)
    {f : Flavor} (hf : f ≠ .quad)
    (u : Label d j.width) (hi : i < 12)
    (v : ℕ → RawQ) (hv : ∀ k, k < 12 → |val (v k)| ≤ j.Q) :
    j.Has (j.region (j.tagged u a i)) (j.table a c f v) (act c f (val (v i))) := by
  let w : ℕ → RawQ := fun | 0 => 0 | k + 1 => v k
  have hw (k) (hk : k ≤ 12) : |val (w k)| ≤ j.Q := by
    cases k with
    | zero => simpa [w] using zero_le_one.trans h.one
    | succ k => exact hv k hk
  have ht := stair_trace h e hf u hi w hw rfl 12 le_rfl
  rw [min_eq_right hi] at ht
  exact ht

/-! ## Transferring tags -/

def copyTag (j : Job M) (a c : Axis d) (p : ℕ → ℕ) : Word d :=
  j.table a c .lin (fun k => slot M (p k))

/-- Transfer along a (self-inverse) permutation `p`. -/
def transfer (j : Job M) (a c : Axis d) (p : ℕ → ℕ) : Word d :=
  j.copyTag a c p ++ undo (j.copyTag c a p)

theorem copyTag_relay (h : j.Ready) (e : a.pair ≠ c.pair)
    (u : Label d j.width) (hi : i < 12)
    (p : ℕ → ℕ) (hp : ∀ k, k < 12 → p k < 12) :
    j.Relay (j.copyTag a c p) (j.tagged u a i)
      (act c .lin (val (slot M (p i))) * j.tagged u a i) :=
  Relay.intro (table_trace h e (by decide) u hi (fun k => slot M (p k))
    (fun k hk => slot_le h (hp k hk))) rfl

theorem transfer_relay (h : j.Ready) (e : a.pair ≠ c.pair)
    (u : Label d j.width) (hi : i < 12)
    (p : ℕ → ℕ) (hp : ∀ k, k < 12 → p k < 12) (hpi : Function.Involutive p) :
    j.Relay (j.transfer a c p) (j.tagged u a i) (j.tagged u c (p i)) := by
  refine (copyTag_relay h e u hi p hp).trans (Relay.inv ?_)
  have h2 := copyTag_relay h e.symm u (hp i hi) p hp
  rw [hpi, tagged, (act_comm e).left_comm] at h2
  exact h2

theorem transfer_id (h : j.Ready) (e : a.pair ≠ c.pair)
    (u : Label d j.width) (hi : i < 12) :
    j.Relay (j.transfer a c id) (j.tagged u a i) (j.tagged u c i) :=
  transfer_relay h e u hi id (fun _ hi => hi) (fun _ => rfl)

def swap01 (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then 0 else i

theorem swap01_bound (i) (hi : i < 12) : swap01 i < 12 := by
  unfold swap01
  split
  · decide
  · split
    · decide
    · exact hi

theorem swap01_invol : Function.Involutive swap01 := by
  rintro (_ | _ | i)
  · rfl
  · rfl
  · rfl

def relabel (j : Job M) (a c : Axis d) : Word d :=
  j.transfer a c swap01 ++ j.transfer c a id

theorem relabel_relay (h : j.Ready) (e : a.pair ≠ c.pair)
    (u : Label d j.width) (hi : i < 12) :
    j.Relay (j.relabel a c) (j.tagged u a i) (j.tagged u a (swap01 i)) :=
  (transfer_relay h e u hi swap01 swap01_bound swap01_invol).trans
    (transfer_id h e.symm u (swap01_bound _ hi))

/-! ## Tagging bits -/

def increment (j : Job M) (t : Wire d) (c : Axis d) (r s : ℕ) : Word d :=
  j.read t c .lin (slot M r) (slot M s)

variable {t : Wire d}

theorem increment_relay (h : j.Ready) (ht : t.2 < j.width)
    (e : t.1.pair ≠ c.pair)
    (u : Label d j.width) (hi : i < 12)
    {r s : ℕ} (hr : r < 12) (hs : s < 12) :
    j.Relay (j.increment t c r s)
      (j.tagged u c i) (j.tagged u c (i + if bit u t then s else r)) := by
  refine Relay.intro (read_trace h ht e (slot_le h hr) (slot_le h hs) u ?_) ?_
  · intro z hz
    exact ⟨(tagged_inside hz e.symm).cell (tagged_inside hz (other e.symm)),
      tagged_guard h hz hi⟩
  · rw [tagged, tagged, slot_add, add_comm (val _), act_add, mul_assoc]
    split <;> rfl

/-- Add two to the tag on axis `c` for a failed control.
Axis `a` is available to temporarily hold the tag. -/
def failure (j : Job M) (a c : Axis d) (p : Option (Wire d)) : Word d :=
  (p.map fun s =>
    if s.1.pair = c.pair then
      j.transfer c a id ++ j.increment s a 2 0 ++ j.transfer a c id
    else j.increment s c 2 0).getD []

def cost (b : Bool) : ℕ := if b then 0 else 2

variable {p q : Option (Wire d)}

theorem cost_le (b) : cost b ≤ 2 := by cases b <;> decide

theorem failure_relay (h : j.Ready) (e : t.1.pair ≠ c.pair)
    (u : Label d j.width) (hp : Control j.width t p)
    (hi : i + 2 < 12) :
    j.Relay (j.failure t.1 c p) (j.tagged u c i)
      (j.tagged u c (i + cost (p.elim true (bit u)))) := by
  have hi' : i < 12 := by omega
  cases p with
  | none => exact Relay.refl
  | some s =>
    have hs := (hp s rfl).2
    simp only [failure, Option.elim_some, Option.map_some, Option.getD_some]
    split
    next hsc =>
      have hsa := ne_of_eq_of_ne hsc e.symm
      exact ((transfer_id h e.symm u hi').trans
        (increment_relay h hs hsa u hi' (by decide) (by decide))).trans
        (transfer_id h e u (lt_of_le_of_lt (Nat.add_le_add_left (cost_le _) _) hi))
    next hsc =>
      exact increment_relay h hs hsc u hi' (by decide) (by decide)

def mark {w} (u : Label d w) (t : Wire d) (p q : Option (Wire d)) : ℕ :=
  cost (p.elim true (bit u)) + cost (q.elim true (bit u)) +
    if bit u t then 1 else 0

theorem mark_lt {w} (u : Label d w) (t p q) : mark u t p q < 6 := by
  unfold mark
  have := Nat.add_le_add (cost_le (p.elim true (bit u))) (cost_le (q.elim true (bit u)))
  split <;> omega

/-- Tag the number of failed controls (0, 1, or 2) and the target bit. -/
def collect (j : Job M) (t : Wire d) (p q : Option (Wire d)) (c : Axis d) : Word d :=
  j.failure t.1 c p ++ j.failure t.1 c q ++ j.increment t c 0 1

theorem collect_relay (h : j.Ready) (ht : t.2 < j.width) (e : t.1.pair ≠ c.pair)
    (u : Label d j.width) (hp : Control j.width t p) (hq : Control j.width t q) :
    j.Relay (j.collect t p q c) (j.base u)
      (j.tagged u c (mark u t p q)) := by
  have h1 := failure_relay h e u hp (i := 0) (by decide)
  rw [tagged_zero, zero_add] at h1
  have := cost_le (p.elim true (bit u))
  have := cost_le (q.elim true (bit u))
  exact (h1.trans (failure_relay h e u hq (by omega))).trans
    (increment_relay h ht e u (by omega) (by decide) (by decide))

end

/-! ## Centers and displacements -/

/-- Summand in the signed expansion of a cell center. -/
def weight (j : Job M) (i : ℕ) (b : Bool) : RawQ :=
  (if showBit j.width i b then 1 else -1) *
    (2 ^ (min i j.width) / 2) * (1 / 2 ^ j.b)

theorem weight_val (j : Job M) (i b) :
    val (j.weight i b) = polarity (showBit j.width i b) *
      (2 ^ (min i j.width) / 2) * mesh j.b := by
  unfold weight polarity mesh
  split <;> simp

theorem weight_bound (j : Job M) (i b) :
    |val (j.weight i b)| ≤ M.S / 2 := by
  rw [weight_val, ← j.unit_width]
  have he : (2 : ℝ) ^ (min i j.width) ≤ 2 ^ j.width :=
    pow_le_pow_right₀ (by norm_num) (min_le_right ..)
  have h0 : 0 ≤ M.unit j.width := by rw [unit_width, mesh]; positivity
  have hx := mul_le_mul_of_nonneg_left he h0
  rw [M.unit_mul] at hx
  rw [abs_mul, abs_mul, abs_polarity, abs_of_nonneg (by positivity), abs_of_nonneg h0]
  est [hx]

theorem expansion (j : Job M) (u : Label d j.width) (a) :
    mid j.b (u a) = ∑ i ∈ Finset.range j.width, val (j.weight i (bit u (a, i))) := by
  rw [← j.point_width, Device.point, digits, Finset.sum_mul, unit_width]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [weight_val, min_eq_left (Finset.mem_range.mp hi).le]
  rfl

/-- Displacement on the target axis, by tag. -/
def delta (j : Job M) (t : Wire d) (k : ℕ) : RawQ :=
  if k = 0 then j.weight t.2 true - j.weight t.2 false
  else if k = 1 then j.weight t.2 false - j.weight t.2 true
  else 0

theorem delta_bound (j : Job M) (t k) : |val (j.delta t k)| ≤ M.S := by
  have hx := j.weight_bound t.2 true
  have hy := j.weight_bound t.2 false
  unfold delta
  split
  · rw [val_sub]; est [hx, hy]
  split
  · rw [val_sub]; est [hx, hy]
  · rw [val_zero, abs_zero]
    exact zero_le_one.trans M.one_le

variable {j : Job M} {t : Wire d}

section
variable (u : Label d j.width) (p q : Option (Wire d))

theorem tof_bit (s : Wire d) (hs : s.2 < j.width) :
    bit (tof u t p q) s =
      (bit u s ^^ ((p.elim true (bit u) && q.elim true (bit u)) && decide (s = t))) :=
  CJ.bit_toggle _ _ _ hs

theorem tof_mark (ht : t.2 < j.width)
    (hp : Control j.width t p) (hq : Control j.width t q) :
    mark (tof u t p q) t p q = swap01 (mark u t p q) := by
  have inv (w) (hw : Control j.width t w) :
      w.elim true (bit (tof u t p q)) = w.elim true (bit u) := by
    cases w with
    | none => rfl
    | some s =>
      obtain ⟨h1, h2⟩ := hw s rfl
      rw [Option.elim_some, Option.elim_some, tof_bit _ _ _ s h2, decide_eq_false h1,
        Bool.and_false, Bool.xor_false]
  rw [mark, inv p hp, inv q hq, tof_bit _ _ _ t ht, mark, decide_eq_true rfl]
  cases p.elim true (bit u) <;> cases q.elim true (bit u) <;> cases bit u t <;> rfl

theorem target_diff (ht : t.2 < j.width) :
    val (j.weight t.2 (bit (tof u t p q) t)) - val (j.weight t.2 (bit u t)) =
      val (j.delta t (mark u t p q)) := by
  rw [tof_bit _ _ _ t ht, mark, decide_eq_true rfl]
  cases p.elim true (bit u) <;> cases q.elim true (bit u) <;> cases bit u t <;>
    simp [delta, cost]

theorem middle_tof (ht : t.2 < j.width) :
    along t.1 (val (j.delta t (mark u t p q))) + j.middle u =
      j.middle (tof u t p q) := by
  apply (eq_sub_iff_add_eq).mp
  funext a
  rw [Pi.sub_apply, middle_apply, middle_apply, ← Complex.ofReal_sub,
    expansion, expansion, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem t.2 (Finset.mem_range.mpr ht)]
  · by_cases ha : a = t.1
    · rw [along, ha, Pi.single_eq_same, Prod.mk.eta, target_diff u p q ht]
    · have he : (a, t.2) ≠ t := ne_of_apply_ne Prod.fst ha
      rw [along, Pi.single_eq_of_ne ha, tof_bit _ _ _ (a, t.2) ht, decide_eq_false he,
        Bool.and_false, Bool.xor_false, sub_self, Complex.ofReal_zero]
  · intro i hi hne
    have he : (a, i) ≠ t := ne_of_apply_ne Prod.snd hne
    rw [tof_bit _ _ _ _ (Finset.mem_range.mp hi), decide_eq_false he,
      Bool.and_false, Bool.xor_false, sub_self]

end

/-! ## Central correction

By the lift law for translations we must add
`-bracket(displacement,center)/2`.
The orientation convention on `act` accounts for the sign.
-/

def fee (j : Job M) (u : Label d j.width) (t : Wire d) (k : ℕ) : ℝ :=
  -(val (j.delta t k)) / 2 * mid j.b (u (mate t.1))

theorem fee_eq (u : Label d j.width) (t k) :
    orientation t.1 * ↑(j.fee u t k) =
      -((1 / 2 : ℚ) • Pairs.bracket (along t.1 (val (j.delta t k))) (j.middle u)) := by
  rw [along_eq, map_smul, LinearMap.smul_apply, Pairs.bracket_vec_left, middle_apply,
    fee, smul_eq_mul, Rat.smul_def]
  push_cast
  ring

theorem edit_base (u : Label d j.width) (p q) (ht : t.2 < j.width) :
    act t.1 .lin (val (j.delta t (mark u t p q))) *
      act t.1 .ct (j.fee u t (mark u t p q)) * j.base u =
        j.base (tof u t p q) := by
  rw [act_lin, act_ct, ← (Lift.central_commute ..).eq, mul_assoc, base,
    Lift.translate_mul, middle_tof u p q ht, ← mul_assoc, ← Lift.central_add,
    fee_eq, neg_add_cancel, Lift.central_zero, one_mul]
  rfl

/-- Phase correction table at one bit. The bit is stored on top of
the edit tag (worth 6). -/
def menu (j : Job M) (t : Wire d) (i : ℕ) (k : ℕ) : RawQ :=
  -(j.delta t (if k < 6 then k else k - 6)) / 2 *
    j.weight i (decide (6 ≤ k))

theorem menu_bound (h : j.Ready) (t i k) : |val (j.menu t i k)| ≤ j.Q := by
  rw [menu, val_mul, val_div, val_neg, val_ofNat]
  est [j.delta_bound t (if k < 6 then k else k - 6), j.weight_bound i (decide (6 ≤ k)),
    h.room, M.one_le]

def fine (j : Job M) (t : Wire d) (c : Axis d) (i : ℕ) : Word d :=
  let w := j.increment (mate t.1, i) c 0 6
  w ++ j.table c t.1 .ct (j.menu t i) ++ undo w

def correct (j : Job M) (t : Wire d) (c : Axis d) : Word d :=
  (List.range j.width).flatMap (j.fine t c)

theorem menu_val (j : Job M) (t i) {k} (hk : k < 6) (b : Bool) :
    val (j.menu t i (k + if b then 6 else 0)) =
      -(val (j.delta t k)) / 2 * val (j.weight i b) := by
  rw [menu, val_mul, val_div, val_neg, val_ofNat]
  cases b <;> simp [hk, Nat.not_le.mpr hk]

variable {c : Axis d} {k : ℕ}

theorem fine_trace (h : j.Ready) (e : t.1.pair ≠ c.pair)
    (u : Label d j.width) (hk : k < 6)
    {i} (hi : i < j.width) :
    j.Has (j.region (j.tagged u c k)) (j.fine t c i)
      (act t.1 .ct (-(val (j.delta t k)) / 2 * val (j.weight i (bit u (mate t.1, i))))) := by
  rw [← menu_val _ _ _ hk, act_ct]
  have hr := increment_relay h (t := (mate t.1, i)) hi (across e)
    u (i := k) (by omega) (r := 0) (s := 6) (by decide) (by decide)
  refine hr.around ?_
  rw [← act_ct]
  exact table_trace h e.symm (by decide) u (by split <;> omega) _ (fun k _ => menu_bound h t i k)

theorem accumulate {D : Set (Phase d)} (a : Axis d) (w : ℕ → Word d)
    (f : ℕ → ℝ) (n : ℕ) (h : ∀ i, i < n → j.Has D (w i) (act a .ct (f i))) :
    j.Has D ((List.range n).flatMap w)
      (act a .ct (∑ i ∈ Finset.range n, f i)) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, act_zero]; exact Trace.nil
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Finset.sum_range_succ,
      add_comm, act_add]
    apply (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).append
    rw [ct_f, Equiv.Perm.coe_one, Set.image_id]
    exact h n (Nat.lt_succ_self n)

theorem correct_trace (h : j.Ready) (e : t.1.pair ≠ c.pair)
    (u : Label d j.width) (hk : k < 6) :
    j.Has (j.region (j.tagged u c k)) (j.correct t c)
      (act t.1 .ct (j.fee u t k)) := by
  rw [correct, fee, j.expansion u, Finset.mul_sum]
  exact accumulate _ _ _ _ (fun _ => fine_trace h e u hk)

/-! ## The edit -/

def edit (j : Job M) (t : Wire d) (c : Axis d) : Word d :=
  j.correct t c ++ j.table c t.1 .lin (j.delta t)

theorem edit_relay (h : j.Ready) (e : t.1.pair ≠ c.pair)
    (u : Label d j.width) (p q) (ht : t.2 < j.width) :
    j.Relay (j.edit t c) (j.tagged u c (mark u t p q))
      (j.tagged (tof u t p q) c (mark u t p q)) := by
  have hm := mark_lt u t p q
  have hd := table_trace h e.symm (f := .lin) (by decide) u
    (LT.lt.trans hm (by decide)) (j.delta t) (fun k _ =>
      (j.delta_bound t k).trans (by est [h.span, M.one_le]))
  have hv := (correct_trace h e u hm).trans hd (by rw [ct_f]; exact fun _ hx => hx)
  apply Relay.intro hv
  rw [tagged, ((act_comm e).mul_left (act_comm e)).left_comm, edit_base u p q ht]
  rfl

def spare (M : Device d) (a : Axis d) : Axis d :=
  haveI : d.AtLeastTwo := ⟨M.pairs⟩
  .inl (exists_ne a.pair).choose

theorem spare_ne (M : Device d) (a : Axis d) :
    a.pair ≠ (spare M a).pair := by
  have : d.AtLeastTwo := ⟨M.pairs⟩
  exact (exists_ne a.pair).choose_spec.symm

/-- Ordinary bit gate. -/
def gate (j : Job M) (t : Wire d) (p q : Option (Wire d)) : Word d :=
  let c := spare M t.1
  let w := j.collect t p q c
  w ++ j.edit t c ++ j.relabel c t.1 ++ undo w

theorem gate_delivers (h : j.Ready) (ht : t.2 < j.width)
    {p q} (hp : Control j.width t p) (hq : Control j.width t q)
    {z} {u : Label d j.width}
    (hd : ∀ a, Interior (gap M.k j.n) j.b (u a) (z a)) :
    j.Delivers z (j.gate t p q) (move j.b u (tof u t p q)) := by
  have e := spare_ne M t.1
  have h1 := collect_relay h ht e u hp hq
  have h2 := edit_relay h e u p q ht
  have h3 := relabel_relay h e.symm (tof u t p q) ((mark_lt u t p q).trans (by decide))
  have h4 := collect_relay h ht e (tof u t p q) hp hq
  rw [tof_mark u p q ht hp hq] at h4
  exact Relay.delivers h (((h1.trans h2).trans h3).trans h4.inv) hd

/-! ## Computability -/

variable {α : Type} {C : Ctx α} {j : α → Job M}
  {a c : α → Axis d}
  (hj : Runs .nc C (fun x => (j x).n)) (pn : C.Poly (fun x => (j x).n))
  (ha : Runs .nc C a) (hc : Runs .nc C c)

include hj pn ha hc

theorem stair_nc {f : Flavor} {v : α → ℕ → RawQ}
    (hv : ∀ k, Runs .nc C (fun x => v x k)) (m : ℕ) :
    Runs .nc C (fun x => (j x).stair (a x) (c x) f (v x) m) := by
  induction m with
  | zero => simp only [stair]; nc
  | succ k ih =>
    simp only [stair]
    nc

@[local nc]
theorem table_nc {f : Flavor} {v : α → ℕ → RawQ}
    (hv : ∀ k, Runs .nc C (fun x => v x k)) :
    Runs .nc C (fun x => (j x).table (a x) (c x) f (v x)) := by
  unfold table
  refine stair_nc hj pn ha hc ?_ 12
  rintro (_ | k)
  · exact Runs.const 0
  · exact hv k

@[local nc]
theorem transfer_nc (s : ℕ → ℕ) :
    Runs .nc C (fun x => (j x).transfer (a x) (c x) s) := by
  unfold transfer copyTag
  nc

@[local nc]
theorem relabel_nc :
    Runs .nc C (fun x => (j x).relabel (a x) (c x)) := by
  unfold relabel
  nc

variable (hb : Runs .nc C (fun x => (j x).b)) (pb : C.Poly (fun x => (j x).b))
  {t : α → Wire d} {p q : α → Option (Wire d)}
include hb pb

omit ha in
@[local nc]
theorem increment_nc (ht : Runs .nc C t) (r s : ℕ) :
    Runs .nc C (fun x => (j x).increment (t x) (c x) r s) := by
  unfold increment
  nc

@[local nc]
theorem failure_nc (hp : Runs .nc C p) :
    Runs .nc C (fun x => (j x).failure (a x) (c x) (p x)) := by
  unfold failure
  have pair_nc {β : Type} {D : Ctx β} {x : β → Axis d} (hx : Runs .nc D x) := hx.finite Axis.pair
  nc

omit ha
@[local nc]
theorem collect_nc (ht : Runs .nc C t) (hp : Runs .nc C p) (hq : Runs .nc C q) :
    Runs .nc C (fun x => (j x).collect (t x) (p x) (q x) (c x)) := by
  unfold collect
  nc

omit hc hj pn in
@[local nc]
theorem weight_nc {i : α → ℕ} {s : α → Bool}
    (hi : Runs .nc C i) (hs : Runs .nc C s) :
    Runs .nc C (fun x => (j x).weight (i x) (s x)) := by
  have hw : C.Poly (fun x => (j x).width) := by nc
  have : C.Poly (fun x => min (i x) (j x).width) :=
    hw.mono (Filter.Eventually.of_forall (fun _ => min_le_right ..))
  unfold weight showBit
  nc

@[local nc]
theorem fine_nc (ht : Runs .nc C t)
    {i : α → ℕ} (hi : Runs .nc C i) :
    Runs .nc C (fun x => (j x).fine (t x) (c x) (i x)) := by
  unfold fine menu delta
  nc

@[local nc]
theorem edit_nc (ht : Runs .nc C t) :
    Runs .nc C (fun x => (j x).edit (t x) (c x)) := by
  unfold edit correct delta
  nc

omit hc in
@[nc]
theorem gate_nc (ht : Runs .nc C t)
    (hp : Runs .nc C p) (hq : Runs .nc C q) :
    Runs .nc C (fun x => (j x).gate (t x) (p x) (q x)) := by
  have h : Runs .nc C (fun x => spare M (t x).1) := ht.fst.finite _
  unfold gate
  nc

end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Job
