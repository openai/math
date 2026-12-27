module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Foundation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WordFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ordinary

/-!
# Getting through a step at a sensor

Realization of the guard data and critical acyclicity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open P2 P4 SharedCat QSlot _root_.CategoryTheory CategoryTheory LegTwist
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {ℓ : Nat.Primes}
  (S : Sense R ℓ Bool)
variable {i j : Bool}

def xyRay (ℓ : Nat.Primes) : Grade →+o STw ℓ Bool := (STw.ofTT ℓ).comp plain

local notation "ρ" => xyRay ℓ

variable (ℓ) in
lemma pin_val (i : Bool) (p : Cut Pole) :
    (STw.ordPin ℓ i p).val = ρ (Twist.unary i p.val) :=
  (STw.ofTT_unary ..).symm

variable (ℓ) in
lemma edge_val (i j : Bool) (s : Cut Seam) :
    (edgeCut i j s).val = ρ (Twist.pair i j s.val) :=
  (STw.ofTT_pair ..).symm

lemma width_xy (d : Grade) : (ρ d).twist.width = d.width := by
  funext i
  change mass (ordinary (RefinedPole ℓ) (d.pole i)) + _ = _
  rw [RefinesPole.mass_ordinary]
  rfl

def Quiet (i : Bool) (x : Wrd Bool) : Prop :=
  ∀ k, x.margin k i = 0

lemma quiet_one (i) : Quiet i 1 := by intro k; simp

lemma Quiet.acyclic {x : Wrd Bool} (h : Quiet i x)
    {d : Grade} (k : Silent i d) :
    ((RΓ (S.X x)).obj (ρ d)).Acyclic := by
  have k' : Silent i (ρ d).twist :=
    ⟨by rw [width_xy]; exact k.width, k.null⟩
  exact k'.acyclic (S.frame x 0) (by simp [h _]) (by simp [h _])

lemma contact_clean (x : Wrd Bool) {a b : Cut (SBase ℓ Bool)}
    (h : Contact a b) :
    Regular (S.X x) [plainCut a,plainCut b] :=
  (S.isPMat x).toIsSheaf.regular ((S.sliceFrame x).sliced.clean_contact h)

lemma contact_pin (x : Wrd Bool) (ne : i ≠ j) (p q : Cut Pole) :
    Regular (S.X x) [STw.ordPin ℓ i p, STw.ordPin ℓ j q] := by
  rw [Sense.ordPin_base,Sense.ordPin_base]
  exact contact_clean S x (.unary ne ..)

lemma contact_edge (x : Wrd Bool) (ne : i ≠ j) (s : Cut Seam) (p : Cut Pole) :
    Regular (S.X x) [edgeCut i j s, STw.ordPin ℓ i p] := by
  rw [Sense.ordPin_base]
  exact contact_clean S x (.seam ne ..)

lemma hinged (x : Wrd Bool) (ne : i ≠ j) {s : Cut Seam} {p q : Cut Pole}
    (h : costPin s.val p.val q.val) :
    Hinged (S.X x) (edgeCut i j s) (STw.ordPin ℓ i p) (STw.ordPin ℓ j q) := by
  refine ⟨contact_edge S x ne _ _,?_⟩
  rw [Sense.ordPin_base,Sense.ordPin_base]
  exact S.killed_rule (.costPin ne ((PreservesSite.ordinary _).costPin h)) x

lemma hinged_rev (x : Wrd Bool) (ne : i ≠ j) {s : Cut Seam} {p q : Cut Pole}
    (h : costPin (rev s.val) p.val q.val) :
    Hinged (S.X x) (edgeCut i j s) (STw.ordPin ℓ j p) (STw.ordPin ℓ i q) := by
  rw [← edgeCut_rev]
  exact hinged S x ne.symm h

lemma iso_pin (x : Wrd Bool) (i : Bool) {p q : Cut Pole}
    (ha : apart p.val q.val)
    {ps} (h : S.Killed ps (STw.ordPin ℓ i p)) :
    ∀ d, IsIso (inc (S.slot x ps) (STw.ordPin ℓ i q) d) :=
  S.iso_inc_of_acyclic x (S.acyclic_ordPin_pair x i ha) h

lemma free_div (x : Wrd Bool) (i : Bool) {p q : Cut Pole}
    (ha : apart p.val q.val) :
    Division (S.slot x [STw.ordPin ℓ i p]) (STw.ordPin ℓ i q) 0 :=
  .of_unit (iso_pin S x i ha (fun _ => killed _ (by simp)))

lemma flip_ne (j : Bool) : j ≠ (!j) := by cases j <;> decide

variable {f : Bill i j} {p : Halt i} {q : Halt j} {T : Primary}

namespace Halt.Good

def clock (h : p.Good) : Cut Pole := ⟨_, h.guardPole⟩

variable (ℓ) in
/-- Watching at the active guard. -/
abbrev guardK (h : p.Good) := STw.ordPin ℓ i h.clock

end Halt.Good

namespace Bill.Good

def pin (h : f.Good T p q) : Cut Pole := ⟨_, h.pin_nn⟩
def seam (h : f.Good T p q) : Cut Seam := ⟨_, h.seam_nn⟩
def long (h : f.Good T p q) (hq : q.Good) : Cut Pole := ⟨_, h.longPole hq⟩

lemma clock_le (h : f.Good T p q) (hq : q.Good) : hq.clock ≤ h.long hq :=
  le_add_of_nonneg_right h.lossPole

section
variable (ℓ)

abbrev longK (h : f.Good T p q) (hq : q.Good) :=
  STw.ordPin ℓ j (h.long hq)

def stampK (h : f.Good T p q) : Cut (STw ℓ Bool) :=
  ⟨ρ f.stamp, map_nonneg _ h.stamp⟩

end

variable (h : f.Good T p q)

lemma straightK (e : i = j) :
    h.stampK ℓ = STw.ordPin ℓ (!j) h.pin := by
  refine Subtype.ext ?_
  rw [pin_val]
  simp [stampK, Bill.stamp,e,Bill.pinCut,pin]

lemma switchK (e : i ≠ j) :
    h.stampK ℓ = edgeCut j (!j) h.seam := by
  refine Subtype.ext ?_
  rw [edge_val]
  simp [stampK, Bill.stamp,e,Bill.seamCut,seam]

lemma contact (x : Wrd Bool) (r : Cut Pole) :
    Regular (S.X x) [STw.ordPin ℓ j r,h.stampK ℓ] := by
  by_cases e : i = j
  · rw [h.straightK e]
    exact contact_pin S x (flip_ne j) _ _
  · rw [h.switchK e]
    exact (contact_edge S x (flip_ne j) _ _).subperm (List.Perm.swap ..).subperm

lemma guard_kill (hp : p.Good) (hq : q.Good) :
    S.Killed [h.longK ℓ hq, h.stampK ℓ] (hp.guardK ℓ) := by
  intro x
  by_cases e : i = j
  · cases e
    exact (killed _ List.mem_cons_self).mono
      ((STw.ordPin ℓ i).monotone' (h.long_le rfl : h.long hq ≤ hp.clock))
  · rw [h.switchK e]
    cases Bill.flip_of_ne e
    exact (hinged S x (flip_ne j) (s := h.seam) (p := h.long hq) (q := hp.clock)
      (h.switch e).timeGuard).symm.kill

lemma guard_res (hp : p.Good) (hq : q.Good) :
    S.Restr [hp.guardK ℓ] [h.longK ℓ hq, h.stampK ℓ] := by
  intro x r hr
  rcases List.mem_singleton.mp hr with rfl
  exact h.guard_kill S hp hq x

lemma division (x : Wrd Bool) :
    Division (S.slot x [h.stampK ℓ]) (ρ f.den) (ρ f.charge) := by
  let t : Cut Pole := ⟨_,h.feePole⟩
  have H := hinged_rev S x (flip_ne j) (s := h.seam) (p := h.pin) (q := t) h.guard
  by_cases e : i = j
  · have g := H.division.add
      (free_div S x (!j) (q := ⟨_,(h.straight e).free_nn⟩) (h.straight e).free_apart)
    rw [edge_val,pin_val,pin_val,add_zero] at g
    rw [h.straightK e,Bill.den,ite_eq_left e,map_add]
    exact g
  · have g := H.symm.division
    rw [pin_val,pin_val] at g
    rw [h.switchK e,Bill.den,ite_eq_right e]
    exact g

lemma division_pad (hp : p.Good) (hq : q.Good) (x : Wrd Bool) :
    Division (S.slot x [h.stampK ℓ]) (ρ (f.paddedDen p)) (ρ (f.paddedCharge q)) := by
  by_cases e : i = j
  · rw [Bill.paddedDen,h.same_extra e,Bill.paddedCharge,map_add,map_add]
    exact (h.division S x).add (.self (map_nonneg _ hq.extra))
  · have g := (hinged_rev S x (flip_ne j) (s := h.seam)
      (p := ⟨_, add_nonneg h.pin_nn hp.pad_nn⟩)
      (q := ⟨_, h.totalPole hq⟩)
      (h.switch e).paddedGuard).symm.division
    rw [pin_val,pin_val] at g
    rw [h.switchK e,f.paddedDen_switch p e,f.paddedCharge_eq]
    exact g

lemma berth_silent {d : Grade} {x : Wrd Bool} (hx : Quiet (!j) x)
    (k : Silent (!j) (d - f.stamp)) :
    Berth (S.X x) [h.stampK ℓ] (ρ d) := by
  apply berth (S.reg _ _)
  have g := hx.acyclic S k
  rw [map_sub] at g
  exact g

lemma lift_contact (r : Cut Pole) :
    Mono ((Γmap (res _ _ _ (restrict_head (S.X 1) (STw.ordPin ℓ j r)
      (h.stampK ℓ)))).app (ρ q.padded)) := by
  have hx := quiet_one (!j)
  refine mono_to_contact (h.contact S _ _) ?_ ?_
  · have g := hx.acyclic S h.silent_padded
    rw [map_sub] at g; exact g
  · have g := hx.acyclic S (h.silent_padded.sub_unary r.val)
    rw [map_sub,map_sub] at g
    rw [pin_val]; exact g

lemma apart_clock (t : ℝ) (b : Backdrop) : apart (t • Pole.H) b.pole := by
  intro x
  rw [Pole.smul_apply,Pole.H,Pole.atBase_apply]
  split
  · right
    rename_i hx
    obtain ⟨y,(hy : y.base = .infinite ()),rfl⟩ := hx
    rw [Backdrop.pole,Pole.uniform_inl,hy,b.finite]
  · simp

lemma shelter (hp : p.Good) (hq : q.Good) :
    ∃ d e g, Shelter (S.X 1) (h.stampK ℓ) (hq.guardK ℓ)
      (h.longK ℓ hq) d e g (ρ q.padded) (ρ (f.tally p q)) := by
  let r : Cut Pole := ⟨_, h.lossPole⟩
  let s : Cut Pole := ⟨_, add_nonneg h.cash_nn hq.pad_nn⟩
  have v := h.division_pad S hp hq 1
  refine ⟨⟨_,v.nonneg⟩, STw.ordPin ℓ j s, STw.ordPin ℓ j r,
    ?_, ?_, ?_, h.lift_contact S _, ?_, h.contact S 1 _⟩
  · exact (map_add ρ q.padded (f.paddedDen p)).symm
  · exact (map_add _ hq.clock r).symm
  · have rs : r.val + s.val = f.totalPole q := by
      dsimp [r,s,Bill.totalPole,Bill.feePole]
      abel
    rw [pin_val,pin_val,← map_add,← Twist.unary_add,rs,← f.paddedCharge_eq]
    exact v.slides
  · have ha : apart (h.long hq).val s.val := by
      change apart (_ • Pole.H + _ • Pole.H) (f.cash.pole + q.pad.pole)
      rw [← add_smul, ← Scenic.plus_pole]
      exact apart_clock _ _
    exact S.reg_of_acyclic 1 (S.acyclic_ordPin_pair 1 j ha) (fun _ => killed _ List.mem_cons_self)

variable {A : Obj S.P}

lemma can_hop (hp : p.Good) (hq : q.Good)
    (x : Sect A (S.X 1) (ρ p.padded)) :
    ∃ y : Sect A (S.X 1) (ρ q.padded),
      Hops [h.stampK ℓ] (ρ (f.tally p q)) x y := by
  have d := h.division_pad S hp hq 1
  refine Trip.can_hop (p := ⟨_,d.nonneg⟩) x ?_ ?_ d.slides
    (h.berth_silent S (quiet_one _) h.silent_padded)
  · exact (map_add ρ q.padded (f.paddedDen p)).symm
  · rw [← map_add]
    exact (ρ).monotone' h.paid₀

lemma can_sail (hp : p.Good) (hq : q.Good)
    {u v : Wrd Bool} (hv : Quiet (!j) v)
    (w : Sat (S.slot u [h.stampK ℓ]) (S.slot v [h.stampK ℓ]) (ρ f.ticket))
    (x : Sect A (S.X u) (ρ p.d)) :
    ∃ y : Sect A (S.X v) (ρ q.d), Sails w (ρ (f.tally p q)) x y := by
  have funded : ρ p.d + ρ f.ticket + ρ f.charge ≤ ρ (f.report q) := by
    rw [← map_add,← map_add]
    exact (ρ).monotone' h.funded
  have d := h.division S v
  obtain ⟨y,hy⟩ := Trip.can_sail (p := ⟨_,d.nonneg⟩) x w (map_add ρ q.d f.den).symm funded
    d.slides (h.berth_silent S hv h.silent)
  exact ⟨y, hy.mono ((ρ).monotone' (f.le_tally hp hq))⟩

end Bill.Good
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
