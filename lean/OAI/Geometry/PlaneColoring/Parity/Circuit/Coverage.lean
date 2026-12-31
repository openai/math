module

public import OAI.Geometry.PlaneColoring.Parity.Circuit.WithMate

/-!
# Realization: bridge and zoom

The final layer uses the moving second phase to zoom in on a change of
letter, carrying back the record on each tip.

Completes the coverage proof: the FiniteModel target from Schema implies the
`Tests` interface.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Parity.Circuit

open FiniteModel Words Fan Fan.Schema
open Filter Set _root_.Topology

variable {H : Cover} {s : Stage} {m : Model H s}
variable {x : ℂ} {p q : Shot} {t u : Bool} {k : J} {c : C}

/-! ### Finding a zoom -/

/-- Rotation to get from a point nearby (on this side) into the gap. -/
def turn (t : Bool) : Hex := if t then 0 else 1

/-- Monitor bits of the chosen word at the parity opposite t. -/
def Keeps (p : Shot) (t : Bool) (w : Word) : Prop :=
  ∀ k : Hex, parity k ≠ t → p.w t k ⊆ w k

/-- Second shot q (after undoing rotation) exits the condition, and
does so close enough that clusters and records ensure persistence. -/
def Zoom (H : Cover) (x : ℂ) (p q : Shot) (t : Bool) : Prop :=
  ∃ r : Shot, q = r.rot (turn t) ∧
    (∀ w ∈ (H.plot x).cl r.α false, Keeps p t w) ∧ ¬ Keeps p t (r.w true) ∧
    (∀ u, (H.plot x).cl r.α u ⊆ (H.plot x).cl p.α t) ∧
    (∀ k, record H (tip x r.α k) ≤ record H (tip x p.α k))

lemma turn_gap (α : ℝ) (t : Bool) :
    ∀ᶠ θ in germ α t, α < θ + (turn t).val ∧ θ + (turn t).val < α + 1 := by
  cases t
  · refine (nhdsLT_basis α).eventually_iff.mpr ⟨α-1,by linarith,?_⟩
    rintro θ ⟨h₁,h₂⟩
    rw [show (turn false).val = 1 by decide,Nat.cast_one]
    constructor <;> linarith
  · refine (nhdsGT_basis α).eventually_iff.mpr ⟨α+1,lt_add_one _,?_⟩
    intro θ h
    rwa [show (turn true).val = 0 by decide,Nat.cast_zero,add_zero]

lemma exists_zoom (hp : Valid H x p) (hne : odd k ≠ t)
    (h₁ : has (p.w t) k c) (h₂ : ¬ ∀ w ∈ (H.plot x).cl p.α t, has w k c) :
    ∃ q, Valid H x q ∧ gap p q ∧ Zoom H x p q t := by
  push Not at h₂
  obtain ⟨v,hv,hn⟩ := h₂
  have bad : ¬ Keeps p t v := fun h => hn (h (hex k) (by rwa [parity_hex]) h₁)
  obtain ⟨r,hr,⟨hg,hsub,hrec⟩,hl,hf⟩ :=
    exit_near (Keeps p t) (hp t) hv (fun _ _ => subset_rfl) bad
      ((turn_gap p.α t).and (((H.plot x).eventually_cl_subset p.α t).and
        (eventually_tip_le H x p.α t)))
  exact ⟨_,hr.rot (turn t),hg,r,rfl,hl,hf,hsub,hrec⟩

/-! ### Consequences of a zoom -/

lemma aligned_lt (t) (hk : k < 6) : aligned t k < 6 := by revert k t; decide
lemma aligned_add (t) (hk : k < 6) : hex (aligned t k) + turn t = hex k := by revert k t; decide

lemma Zoom.left (hz : Zoom H x p q t) (hk : k < 6) (hne : odd k ≠ t)
    (h : has (p.w t) k c) :
    ∀ w ∈ (H.plot x).cl q.α false, has w (aligned t k) c := by
  obtain ⟨r,rfl,hl,_⟩ := hz
  intro w
  obtain ⟨w,rfl⟩ := (rho (turn t)).surjective w
  rw [Shot.rot]
  dsimp only
  rw [Cover.cl_add_hex,has,rho_apply,aligned_add t hk]
  exact fun hw => hl w hw (hex k) (by rwa [parity_hex]) h

lemma Zoom.right (hz : Zoom H x p q t) :
    ∃ z : J × C, (z.1 < 6 ∧ odd z.1 ≠ t ∧ z.2 < 6) ∧
      has (p.w t) z.1 z.2 ∧ ¬ has (q.w true) (aligned t z.1) z.2 := by
  obtain ⟨r,rfl,_,hn,_⟩ := hz
  unfold Keeps at hn
  push Not at hn
  obtain ⟨k,hk,hn⟩ := hn
  obtain ⟨c,hc,hc'⟩ := Finset.not_subset.mp hn
  refine ⟨(idx k,codeC c),?_⟩
  simp only [odd_idx,has,color_codeC,Shot.rot,rho_apply,aligned_add _ (idx_lt k),hex_idx]
  exact ⟨⟨idx_lt _,hk,codeC_lt _⟩,hc,hc'⟩

lemma Zoom.words (hz : Zoom H x p q t) (hk : k < 6) {a : Palette} :
    (∃ w ∈ (H.plot x).cl q.α u, w (hex (aligned t k)) = a) →
      ∃ w ∈ (H.plot x).cl p.α t, w (hex k) = a := by
  obtain ⟨r,rfl,_,_,hsub,_⟩ := hz
  rintro ⟨w,hw,e⟩
  obtain ⟨w,rfl⟩ := (rho (turn t)).surjective w
  simp only [Shot.rot,Cover.cl_add_hex] at hw
  rw [rho_apply,aligned_add t hk] at e
  exact ⟨w,hsub _ hw,e⟩

lemma Zoom.tips (hz : Zoom H x p q t) (hk : k < 6) :
    record H (tip x q.α (hex (aligned t k))) ≤ record H (tip x p.α (hex k)) := by
  obtain ⟨r,rfl,_,_,_,h⟩ := hz
  simp only [Shot.rot,tip_rot,aligned_add t hk]
  exact h _

lemma zoomRecords (sc : Scene m) (hr : s.In 5 8) (he : extra s.lot)
    (hk : k < 6) {i} (hz : Zoom H m.base (pic m i 0) (pic m i 1) t) :
    seenRecord m i (rim (aligned t k) 1) ≤ seenRecord m i (rim k 0) := by
  rw [seenRecord,seenRecord,point_rim m i (aligned_lt t hk) (sc.extraPhase hr he).1,
    point_rim m i hk (first_lt m)]
  exact hz.tips hk

/-! ### Bridging a gap -/

lemma bridge (hp : Valid H x p) (P : Word → Prop)
    (h₁ : P (p.w true)) (h₂ : ¬ P (rho 1 (p.w false))) :
    ∃ q, Valid H x q ∧ gap p q ∧
      (∀ w ∈ (H.plot x).cl q.α false, P w) ∧ ¬ P (q.w true) := by
  obtain ⟨q,hq,hl,hr,h⟩ := exit_shot P (lt_add_one p.α) (hp true)
    ((H.cl_add_one ..).mpr (hp false)) h₁ h₂
  exact ⟨q,hq,⟨hl,hr⟩,h⟩

lemma has_rho (w : Word) (hk : k < 6) : has (rho 1 w) k c ↔ has w (up k) c := by
  rw [has,has,rho_apply,hex_up hk]

lemma want {a b : s.Slot → Prop} (h : ∀ i, a i → ∃ j, b j) : s.Want a b := by
  obtain ⟨i⟩ := s.has
  by_cases hi : a i
  · obtain ⟨j,hj⟩ := h i hi
    exact ⟨j,fun _ => hj⟩
  · exact ⟨i,fun ha => (hi ha).elim⟩

/-! ### Interpretation -/

section
variable [H.Good]

def sensors (m : Model H s) : Sensors s where
  toWithMate := withMate m
  zoom i := Zoom H m.base (pic m i 0) (pic m i 1)

lemma rules (sc : Scene m) : Rules (sensors m) := by
  constructor
  case prev => exact withMateRules sc
  all_goals simp only [sensors,withMate,atFlip,staticView,observeA,observeH,observeY,
    observeB,wordsAt]

  case bridge_out =>
    intro k c hr he hk
    apply want
    rintro i ⟨h₁,h₂⟩
    obtain ⟨q,hq,hg,h⟩ := bridge (valid_pic m i 0) (fun w => has w k c) h₁
      (mt (has_rho _ hk).mp h₂)
    obtain ⟨j,_,rfl⟩ := (sc.extraPhase hr he).2 i q hq hg
    exact ⟨j,h⟩
  case bridge_in =>
    intro k c hr he hk
    apply want
    rintro i ⟨h₁,h₂⟩
    obtain ⟨q,hq,hg,hl,hn⟩ := bridge (valid_pic m i 0) (fun w => ¬ has w k c) h₁
      (not_not.mpr ((has_rho _ hk).mpr h₂))
    obtain ⟨j,_,rfl⟩ := (sc.extraPhase hr he).2 i q hq hg
    refine ⟨j,?_,not_not.mp hn⟩
    rintro ⟨w,hw,h⟩
    exact hl w hw h

  case zoom_goal =>
    rintro t k c hr he ⟨_,hne⟩
    apply want
    rintro i ⟨h₁,h₂⟩
    obtain ⟨q,hq,hg,hz⟩ := exists_zoom (valid_pic m i 0) hne h₁ h₂
    obtain ⟨j,e,rfl⟩ := (sc.extraPhase hr he).2 i q hq hg
    rw [← e] at hz
    exact ⟨j,hz⟩
  case zoom_left => exact fun _ _ _ _ _ hk _ hz => hz.left hk.1 hk.2
  case zoom_right => exact fun _ _ _ _ hz => hz.right
  case zoom_B => exact fun _ _ _ _ _ _ hk _ hz => hz.words hk
  case zoom_M => exact fun _ _ _ hr he hk _ hz => monoM (zoomRecords sc hr he hk hz)
  case zoom_E => exact fun _ _ _ hr he hk _ hz => monoE (zoomRecords sc hr he hk hz)
  case zoom_G => exact fun _ _ _ hr he hk hp _ hz => persistG (zoomRecords sc hr he hk hz) hp

end

/-- Certificate obligation (the theorem target compiled via FiniteModel). -/
def Certificate : Prop :=
  ∀ {s : Stage} (x : Sensors s), Rules x → Query x

lemma Certificate.impossible (cert : Certificate) : Impossible := by
  intro r hr H _ s m hl hi sc
  obtain ⟨i⟩ := s.has
  exact cert _ (rules sc) r hr trivial hl hi i

theorem Certificate.tests (cert : Certificate) : Tests :=
  cert.impossible.tests

end OAI.Geometry.PlaneColoring.Parity.Circuit
