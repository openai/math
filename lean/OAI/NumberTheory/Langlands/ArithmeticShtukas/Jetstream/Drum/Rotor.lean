module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Drum.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pulse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Crosswind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Gimbal.Beacon
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Worn
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-!
# Pulse earnings criterion in plain rooms

One representative is enough.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Drum

open LatticeModifications PIT Supply Cube Filter Coat
open scoped Ac

variable {I D ι : Type} {M : Machine I} {n : ℕ} {i : I}
variable (o : Office M D) (p : Paper M.R)
variable {H : I → Heart}
variable (w : ∀ i, Film (o.lamp i).eye (p.ink i).toMedium (H i))

open scoped Topology

variable {Y : I → Tokens} (g : Pulse M Y)

def pressure (i : I) (d : D) (A : Tokens) :=
  gap (face o p w i (o.duo.hi d) A) (face o p w i (o.duo.lo d) A)

def flux (i : I) (b c : D) (A B : Tokens) {r : Grade}
    (u : over p i r) (e : deg A + r = deg B) :=
  gap (((w i).sp (tap u e)).push (face o p w i (o.duo.hi b) A))
    (face o p w i (o.duo.lo c) B)

def Spans (i : I) (b c : D) (A B : Tokens) (err : ℝ) :=
  ∃ (e : deg A + deg (Y i) = deg B)
    (u : over p i (deg (Y i))),
    (p.coat i).Rep (Pulse.car g i (o.mask i)) u ∧
    (p.ink i).ok u.arr ∧
    max (pressure o p w i b A) (pressure o p w i c B) ≤
      err + flux o p w i b c A B u e


private theorem ends (v : Vtx 1) : v = ⊥ ∨ v = ⊤ := by
  cases h : v 0
  · exact .inl (funext fun j => Subsingleton.elim (0:Fin 1) j ▸ h)
  · exact .inr (funext fun j => Subsingleton.elim (0:Fin 1) j ▸ h)

private theorem pulse_leg (m : M.Mask i) (r : Grade) :
    leg (Pulse.motion g i) r m ⊥ ⊤ Arena.one_edge =
      (Pulse.car g i m).regrade (by simp [seat, Pulse.motion]) := by
  unfold leg Hop.walk Pulse.motion
  simp

private lemma pulse_ok (legal : (p.ink i).Legal (Pulse.car g i (o.mask i))) :
    (gimbal o p w).Ok (Pulse.motion g i) := by
  rw [ok_iff]
  intro r v w d
  have h := d.level
  rcases ends v with rfl|rfl <;> rcases ends w with rfl|rfl <;>
    simp [level] at h
  rw [pulse_leg]
  exact legal.regrade _

private lemma dl {C : Ac} [Abel C] [Measured C] {X : C} (P Q : Sb X) :
    len _ (P.defect Q) = gap P Q := Arena.defect_length _ _ _


section

variable (fit : (o.lamp i).eye.Fitted) (rich : (o.lamp i).eye.Rich)
include fit rich

private lemma width_at (d : D) {A : Tokens} {r : Grade} (e : deg A = r) :
    gap (cut o p w (o.duo.hi d) (pin i r))
        (cut o p w (o.duo.lo d) (pin i r)) =
      pressure o p w i d A := by
  subst r
  exact gap_face o p w fit rich ..

private lemma flux_at {A B : Tokens} {u : over p i (deg (Y i))}
    (eu : (p.coat i).Rep (Pulse.car g i (o.mask i)) u)
    (ok : (p.ink i).ok u.arr)
    (e : deg A + deg (Y i) = deg B)
    {b c : D} {x y : Grade} (ex : deg A = x) (ey : deg B = y)
    {t} (acts : Takes o p w (x:=pin i x) (y:=pin i y)
      ((Pulse.car g i (o.mask i)).regrade
        (show deg (Y i) = y - x by rw [← ex,← ey,← e]; abel)) t) :
    gap (t.push (cut o p w (o.duo.hi b) (pin i x)))
        (cut o p w (o.duo.lo c) (pin i y)) =
      flux o p w i b c A B u e := by
  subst x y
  exact gap_tap o p w fit rich _ e acts eu ok ..


private theorem panel_bound (r : Grade) (d : Vtx 1 → D) (k : ℕ)
    {A B : Tokens} {err : ℝ}
    (ea : deg A = r + (Pulse.motion g i).gain ⊥)
    (eb : deg B = r + (Pulse.motion g i).gain ⊤)
    (legal : (gimbal o p w).Ok (Pulse.motion g i))
    (h : Spans o p w g i (d ⊥) (d ⊤) A B err) :
    ((gimbal o p w).panel (Pulse.motion g i) r d).cost (len _) k ≤ |err| := by
  obtain ⟨e,u,eu,ok,h⟩ := h
  apply Arena.single_cost _ _ _ (abs_nonneg _)
  intro v
  rw [Arena.flow, dl, dl]
  have acts := (gimbal o p w).choose_flies legal r ⊥ ⊤ Arena.one_edge
  change Takes o p w (leg _ _ _ _ _ Arena.one_edge) _ at acts
  rw [pulse_leg] at acts
  apply le_trans _ (add_le_add (le_abs_self err)
    (flux_at o p w g fit rich eu ok e ea eb acts).ge)
  rcases ends v with rfl|rfl
  · exact (width_at o p w fit rich (d ⊥) ea).le.trans ((le_max_left ..).trans h)
  · exact (width_at o p w fit rich (d ⊤) eb).le.trans ((le_max_right ..).trans h)

end

variable [AddCommGroup D]

/-- Endpoint coupon. A and B are the input and output words, respectively;
at least one lift has to kill both possible shortages within the error. -/
def Fires (s : Station I) (factor : I → ℝ)
    (h : Heading D ι) (fee : Entry I D) :=
  ∀ x b,
    h.live x b → h.live (x+fee.width) (b+fee.yaw) →
    ∀ A B m, Mark s x A m → s.Open A → Mark s (x+fee.width) B m → s.Open B →
      (∀ᶠ i in s.U.f, deg (A i) + deg (Y i) = deg (B i)) →
      ∃ err : I → ℝ,
        Tendsto (fun i => factor i * err i / s.unit m i) s.U.f (𝓝 0) ∧
        ∀ᶠ i in s.U.f, Spans o p w g i b (b+fee.yaw) (A i) (B i) (err i)

variable {o p w g} {s : Station I} {factor : I → ℝ} {h : Heading D ι} {fee : Entry I D}

theorem Fires.earns
    (hF : Fires o p w g s factor h fee)
    (legal : ∀ᶠ i in s.U.f, (p.ink i).Legal (Pulse.car g i (o.mask i)))
    (nn : ∀ i, 0 ≤ factor i)
    (fit : ∀ i, (o.lamp i).eye.Fitted)
    (rich : ∀ i, (o.lamp i).eye.Rich)
    (valid : h.Valid s.F) :
    ((gimbal o p w).dose factor).Earns s h fee (Pulse.motion g) := by
  intro _ x b live k
  have ok := legal.mono (fun _ => pulse_ok o p w g)
  refine ⟨ok, ?_⟩
  intro r m A d

  have mark (v) : Mark s (x + level v • fee.width) (A v) m :=
    Payroll.Worn.mark ⟨d.foot v, d.open_ v⟩ (valid.bright (live v)).1
  have e : ∀ᶠ i in s.U.f, deg (A ⊥ i) + deg (Y i) = deg (A ⊤ i) := by
    filter_upwards [d.anchored] with i e
    rw [e, e]
    simp [Pulse.motion]
  obtain ⟨err,t,coupon⟩ := hF x b (by simpa [level] using live ⊥) (by simpa [level] using live ⊤)
    _ _ m (by simpa [level] using mark ⊥) (d.open_ ⊥)
    (by simpa [level] using mark ⊤) (d.open_ ⊤) e
  have t' : Gimbal.Tiny s factor m (fun i => |err i|) := by
    simpa only [Gimbal.Tiny, abs_zero, abs_div, abs_mul, abs_of_nonneg (nn _),
      abs_of_pos (s.unit_pos m _)] using t.abs
  apply t'.smaller nn (fun _ => Arena.cost_nonneg ..)
  filter_upwards [coupon,d.anchored,ok] with i ci ai oi
  apply panel_bound _ _ _ _ (fit i) (rich i) _ _ _ (ai ⊥) (ai ⊤) oi
  simpa [level]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Drum
