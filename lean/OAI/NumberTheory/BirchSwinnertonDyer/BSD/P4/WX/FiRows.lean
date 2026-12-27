module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step.FiStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiRear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.WardTrace

/-!
# A common denominator and probe matrix; application to transport of rows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log

open scoped ObjLinear
open Module
variable {C : Context} {W U : WX C} {p : Nat.Primes}
variable {ps : List (Cut W.T)} {x : W.I} {c : ℝ} {V : Primary}

namespace Rear

abbrev back (r : W.Rear) (ps) := W.shelf ps r.word
abbrev front (r : W.Rear) (ps) (V x c) := W.shelf ps (r.voice V x c)

abbrev stencil (r : W.Rear) (x : W.I) (c : ℝ) (u : V.obj.ι → Brume p) (i : W.α) :
    Matrix (r.word i).ι (r.voice V x c i).ι (Brume p) :=
  (W.voice V x c i).takeVec (r.bg i) u

lemma stencil_pair (r : W.Rear) (u : V.obj.ι → Brume p) (i) (j k) :
    r.stencil x c u i j (r.pair V x c i k) = if j = k.2 then u k.1 else 0 :=
  WW.takeVec_apply ..

end Rear

namespace Ward

variable (h : W.Ward ps x c) (r : W.Rear)

include h in
lemma back : (r.back ps).Solid := h.orderly r.valid

include h in
lemma front (V) : (r.front ps V x c).Solid :=
  h.orderly (r.voice_ok _ _ _ h.toHolster.light)

include h in
lemma sound_at (t : W.Probe) : t.sense.Moored (t.cuts W.dial ps) x := by
  obtain ⟨_,_,a⟩ := h.chamber
  exact a.moored t


abbrev sound (u : V.obj.ι → Brume p) : Tray.Tip (r.front ps V x c) (r.back ps) p :=
  fun i n => (probe% W p i n).sense.waft (.ins (.plus V) x c) (r.bg i)
    (by simp) (h.sound_at _) u

lemma tints_sound (u : V.obj.ι → Brume p) (i n) :
    (probe% W p i n).sense.Tints x (h.sound r u i n) (r.stencil x c u i) :=
  (probe% W p i n).sense.tints_waft ..

abbrev Sound (l : Dual ℚ_[p] (V.dR p)) (d : ℕ) (u : V.obj.ι → Brume p) : Prop :=
  (h.front r V).TraceF (h.back r) (d • (h.jetRear r V p).row l) (h.sound r u)

private lemma of_rep {a τ} (k : W.Chamber ps x a c τ)
    {l : Dual ℚ_[p] (V.dR p)} {d : ℕ} {u}
    (e : Vapor.RepRow V a c τ c (d • l) u) :
    h.Sound r l d u := by
  have eq : (h.jetRear r V p).row (d • l) = d • (h.jetRear r V p).row l :=
    map_nsmul (h.jetRear r V p).rowLinear d l
  unfold Sound
  rw [← eq]
  exact k.trace_rowRear r V p u _ e


variable {rs : List (Cut U.T)}

lemma common_sound {y} (k : U.Ward rs y c) (s : U.Rear)
    (l : Dual ℚ_[p] (V.dR p)) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ u, h.Sound r l d u ∧ k.Sound s l d u := by
  obtain ⟨a,τ,h',k'⟩ := h.common k
  obtain ⟨n,_,e⟩ := (Vapor.eventually_repRow V a c τ c l).exists
  exact ⟨p.val^n,pow_ne_zero _ p.prop.ne_zero,_,h.of_rep r h' e,k.of_rep s k' e⟩

end Ward

namespace Step
variable (s : W.Step U) {rs : List (Cut U.T)}
variable (m : (ps.map s.tm.cut).Perm rs)

section
variable {z w : W.α → Wrd W.I}
variable (hz : (W.shelf ps z).Solid) (hw : (W.shelf ps w).Solid)
variable (hz' : (U.shelf rs (s.word z)).Solid) (hw' : (U.shelf rs (s.word w)).Solid)

private lemma probe_tint (t : U.Probe)
    (a : (s.probe t).sense.Moored ((s.probe t).cuts W.dial ps) x)
    (b : t.sense.Moored (t.cuts U.dial rs) (s.e x))
    {M}
    {g : (W.shelf ps z).probeSlot (s.probe t) ⟶ (W.shelf ps w).probeSlot (s.probe t)}
    {f : (U.shelf rs (s.word z)).probeSlot t ⟶ (U.shelf rs (s.word w)).probeSlot t}
    (hg : (s.probe t).sense.Tints x g M)
    (hf : t.sense.Tints (s.e x) f M) :
    (s.probeSlotTxn hz hz' ⟨rfl,m⟩ t).NatRel (s.probeSlotTxn hw hw' ⟨rfl,m⟩ t) g f :=
  (s.probe t).sense.tints_grow s.e (s.probe_sub t)
    (hz.regSense _) (s.descends_probe hz hz' ⟨rfl,m⟩ t)
    (s.descends_probe hw hw' ⟨rfl,m⟩ t) (hz'.regSense _) (hw.regSense _)
    (hw'.regSense _) a b hg hf

end

private lemma probe_sound (h : W.Ward ps x c) (k : U.Ward rs (s.e x) c)
    (r : W.Rear) (u : V.obj.ι → Brume p) (i n) :
    (s.probeSlotTxn (h.front r V) (k.front (s.rear r) V) ⟨s.rear_voice r,m⟩ (probe% U p i n)).NatRel
      (s.probeSlotTxn (h.back r) (k.back (s.rear r)) ⟨s.rear_word r,m⟩ (probe% U p i n))
      (h.sound r u (s.r i) n) (k.sound (s.rear r) u i n) := by
  obtain ⟨_ | w, v⟩ := r
  · let r : W.Rear := .solo
    exact s.probe_tint m (h.front r V) (h.back r)
      (k.front (s.rear r) V) (k.back (s.rear r)) (probe% U p i n) (h.sound_at _) (k.sound_at _)
      (h.tints_sound r u (s.r i) n) (k.tints_sound (s.rear r) u i n)
  · let r : W.Rear := ⟨some w,v⟩
    exact s.probe_tint m (h.front r V) (h.back r)
      (k.front (s.rear r) V) (k.back (s.rear r)) (probe% U p i n) (h.sound_at _) (k.sound_at _)
      (h.tints_sound r u (s.r i) n) (k.tints_sound (s.rear r) u i n)

end Step

namespace Ward

theorem step_rowRear_impl (h : W.Ward ps x c)
    (s : W.Step U) {rs} (k : U.Ward rs (s.e x) c)
    (m : (ps.map s.tm.cut).Perm rs) (r : W.Rear)
    (V : Primary) (p : Nat.Primes) (l : Module.Dual ℚ_[p] (V.dR p)) :
    (s.slotTxnG
      (h.orderly.blank (r.voice_ok V x c h.toHolster.light) (.towerPlus _ p))
      (k.orderly.blank ((s.rear r).voice_ok V (s.e x) c k.toHolster.light) _) ⟨s.rear_voice r,m⟩).NatRel
    (s.slotTxnG (h.orderly.blank r.valid _) (k.orderly.blank (s.rear r).valid _) ⟨s.rear_word r,m⟩)
    ((h.jetRear r V p).row l) ((k.jetRear (s.rear r) V p).row l) := by
  obtain ⟨d,hd,u,j,j'⟩ := h.common_sound r k (s.rear r) l
  exact s.of_traceF (hx := h.front r V) (hy := h.back r)
    (hu := k.front (s.rear r) V) (hv := k.back (s.rear r))
    ⟨s.rear_voice r,m⟩ ⟨s.rear_word r,m⟩ hd j j' (s.probe_sound m h k r u)

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
