module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Duet

/-!
# The additive steps of two-voice reconstruction

`Blend`: matching in a mixed quotient. `Return`: monicity or even
reconstruction on the x side, given matching y. `Track` arguments:
suffices on pieces detected by a spare sector action.
Here the general cap formalism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

set_option autoImplicit false

open Local Studio

open Function Studio.Fabric
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {p : ℕ} [Fact p.Prime]
variable {F : Fabric R D} {S T : List (ℝ →+o D)} {e e' : ℝ →+o D}
variable {C C' : Set D} {d d' : D} {a : ℝ}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0
variable {ι : Type*} {n : ι → Pin →+o D} (k : Clock p F n) {x y : ι}
local notation:max "τ" x:arg => timer p (n x)

section Chorus

lemma square (i : F.CapTo S C d T C' d') (j : F.To C d C' d') (v) :
    Γ i.map (Γ (F.slotCap S C d) v) =
      Γ (F.slotCap T C' d') (Γ j.map v) :=
  Subtype.ext (i.map_slot j v)

lemma pass {S' C'' d''} (i : F.CapTo S C d T C' d') (j : F.CapTo T C' d' S' C'' d'') (v) :
    Γ j.map (Γ i.map v) = Γ (i.trans j).map v :=
  Subtype.ext (i.map_trans j v)

lemma factor_slot (i : F.CapTo [e] ∅ d S C d) (h : F.Seen e C d) (v) :
    ∃ w, Γ i.map v = Γ (F.slotCap S C d) w := by
  obtain ⟨a, ha, j⟩ := (F.seen_iff e).mp h
  have j' : F.To (panes [e] ∅ a) d C d := by simpa [panes] using j
  exact ⟨Γ j'.map (Γ (F.capEval [e] ∅ d a ha) v), Subtype.ext (by
    apply F.cap_ext
    intro t ht
    exact (i.eval_map ha ht (j'.trans (F.to_res (subset_panes _ _ _) d)) v).trans
      (j'.map_trans (F.to_res (subset_panes _ _ _) d) _).symm)⟩

omit [IsOrderedAddMonoid D] in
lemma slot_seen (ha : 0 ≤ a) (g : F.Guard C (e a)) : F.Seen e C d :=
  (F.seen_iff e).mpr ⟨a, ha, (Covers.singleton g).to d⟩

omit [IsOrderedAddMonoid D] in
lemma cap_seen (ha : 0 ≤ a) (g : F.Guard C (e a)) : F.CapSeen e S C d :=
  fun _ _ => slot_seen ha ((F.covers_subset (subset_panes ..)).guard g)

lemma guard_bij (g : F.Guard C d') :
    Bijective (F.capRes S (Set.subset_insert d' C) d).f := by
  have c : F.Covers (insert d' C) C := Covers.ofGuards (by
    rintro _ (rfl|h) hn
    · exact g
    · exact F.guard_mem h hn)
  exact CapTo.map_bij _ (c.capTo ..)

omit [IsOrderedAddMonoid D] in
lemma Plan.entry (pl : Plan e e' S) (d) : F.CapTo [e] ∅ d S ∅ d := more F pl.sub

def enter (pl : Plan e e' S) (d) := Γ ((pl.entry (F := F) d).map)
def tuning (F : Fabric R D) (e : ℝ →+o D) (d) := Γ (F.slotCap [e] ∅ d)

lemma enter_tune (pl : Plan e e' S) (v) :
    enter pl d (tuning F e d v) = Γ (F.slotCap S ∅ d) v := by
  have j := F.to_res (Set.Subset.refl ∅) d
  exact (square (pl.entry d) j v).trans (congrArg (Γ _) (Subtype.ext (j.map_self v)))

variable (pl : Plan (timer p (n x)) (timer p (n y)) S) {f g : Light p}
local notation:max "♪" d:arg => score k pl d

def voice (x) (C) (d) (f) := LinearMap.range (solo k x C d f)

lemma solo_link (i : F.CapTo [τ x] C d [τ x] C' d') (f v) :
    Γ i.map (solo k x C d f v) = solo k x C' d' f (Γ i.map v) :=
  link ..

lemma voice_mem (i : F.CapTo [τ x] C d [τ x] C' d') {v}
    (h : v ∈ voice k x C d f) :
    Γ i.map v ∈ voice k x C' d' f := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, (solo_link _ _ _ _).symm⟩

lemma voice_of (i : F.CapTo [τ x] C d [τ x] C' d')
    (b : Bijective (Γ i.map)) {v}
    (h : Γ i.map v ∈ voice k x C' d' f) :
    v ∈ voice k x C d f := by
  obtain ⟨a, h⟩ := h
  obtain ⟨a, rfl⟩ := b.2 a
  exact ⟨a, b.1 ((solo_link _ _ _ _).trans h)⟩

lemma voice_dvd (h : g ∣ f) : voice k x C d f ≤ voice k x C d g :=
  range_anti (solo k x C d).toMonoidHom h

lemma enter_link (f v) :
    enter pl d (solo k x ∅ d f v) = (♪d).x f (enter pl d v) :=
  link ..

lemma enter_right (f v) :
    enter pl.flip d (solo k y ∅ d f v) = (♪d).y f (enter pl.flip d v) :=
  enter_link k pl.flip _ _

lemma enter_voice {v} (h : v ∈ voice k x ∅ d f) :
    enter pl d v ∈ (♪d).hole f g := by
  obtain ⟨a, rfl⟩ := h
  rw [enter_link]
  exact Duo.hole_left _ _

def Blend (d) (f g) (u) (v) :=
  enter pl d u - enter pl.flip d v ∈ (♪d).hole f g

variable {k pl}
namespace Blend

lemma detune {u} {v} (h : Blend k pl d f g u v) (w) :
    Blend k pl d f g (u - tuning F _ d w) (v - tuning F _ d w) := by
  unfold Blend
  rwa [map_sub, map_sub, enter_tune, enter_tune, sub_sub_sub_cancel_right]

lemma one_side {u} {v} (h : Blend k pl d f g u v)
    (hu : u ∈ voice k x ∅ d f) :
    enter pl.flip d v ∈ (♪d).hole f g :=
  (sub_sub_cancel (enter pl d u) (enter pl.flip d v)) ▸
     ((♪d).hole f g).sub_mem (enter_voice _ pl hu) h

lemma of_enter {u} (h : enter pl d u ∈ (♪d).hole f g) : Blend k pl d f g u 0 := by
  unfold Blend
  rwa [map_zero, sub_zero]

variable {z : ι}

lemma extract {u} {v} (h : Blend k pl d f g u v)
    (j : F.CapTo S ∅ d [τ x] C d)
    (ys : F.CapSeen (τ y) [τ x] C d) (ys' : F.Seen (τ y) C d)
    (zs : F.CapSeen (τ z) [τ x] C d) (zs' : F.Seen (τ z) C d)
    (c : Light p)
    (kill : ∀ a, lamp k z zs c (lamp k y ys g a) = 0)
    (reach : v ≠ 0 → Surjective (Γ (F.res (Set.empty_subset C) d))) :
    let ρ := Γ (F.capRes [τ x] (Set.empty_subset C) d)
    ∃ w, (v = 0 → w = 0) ∧
      lamp k z zs c (ρ u) - ρ (tuning F _ d w) ∈ voice k x C d f := by
  intro ρ
  let xu : F.CapSeen (τ x) [τ x] C d := F.capSeen_of_mem (by simp)
  let i : F.CapTo [τ y] ∅ d [τ x] C d := (pl.flip.entry d).trans j
  let Z := lamp k z zs c
  have localize : ∃ w, (v = 0 → w = 0) ∧ Z (Γ i.map v) = ρ (tuning F _ d w) := by
    by_cases hv : v = 0
    · exact ⟨0, fun _ => rfl, by simp [hv]⟩
    obtain ⟨t, et⟩ := factor_slot i ys' v
    obtain ⟨w, ew⟩ := reach hv (lit k z zs' c t)

    refine ⟨w, fun e => (hv e).elim, ?_⟩
    have s := Set.empty_subset C
    rw [et]
    symm
    refine (square (F.capResTo _ s d) (F.to_res s d) w).trans ?_
    exact (congrArg (Γ _) ew).trans (Subtype.ext ((k.lit z).cap_slot zs zs' c t))
  obtain ⟨w, pw, ew⟩ := localize
  refine ⟨w, pw, ?_⟩
  let A := duet k x y xu ys
  have l : Link (♪d) A (Γ j.map) := duet_link ..
  have mem := l.hole h
  rw [map_sub] at mem
  rw [show Γ j.map (enter pl d u) = ρ u from pass _ _ _,
    show Γ j.map (enter pl.flip d v) = Γ i.map v from pass _ _ _] at mem
  obtain ⟨a, b, eq⟩ := A.mem_hole.mp mem
  have kb : lamp k z zs c (A.y g b) = 0 := kill b
  change lamp k z zs c (Γ i.map v) = _ at ew
  rw [← ew, ← map_sub, ← eq, map_add, kb, add_zero]
  exact ⟨_, (duet k x z xu zs).xy f c a⟩

end Blend

end Chorus

section Track

variable {z : ι}

/-- The indicated spare-axis component of `u` comes from a slot section modulo the
`f` action.  Parameter `Q` allows requiring the stronger vanishing property. -/
def Track (x z : ι) (s : F.CapSeen (τ z) [τ x] C d)
    (f : Light p) (Q : Prop) (u : (F.cap [τ x] ∅ d).cycles 0) (I : Gap p) : Prop :=
  let ρ := Γ (F.capRes [τ x] (Set.empty_subset C) d)
  ∃ w, (Q → w = 0) ∧
    lamp k z s I.zone.ind (ρ u) - ρ (tuning F _ d w) ∈ voice k x C d f

namespace Track
variable {k} {Q : Prop} {f : Light p}
variable {s : F.CapSeen (timer p (n z)) [timer p (n x)] C d}
variable {I J : Gap p}

lemma join {u} {L} (j : I.Join J L)
    (h : Track k x z s f Q u I) (h' : Track k x z s f Q u J) :
    Track k x z s f Q u L := by
  obtain ⟨a, za, ma⟩ := h
  obtain ⟨b, zb, mb⟩ := h'
  refine ⟨a + b, fun h => by rw [za h, zb h, zero_add], ?_⟩
  rw [map_add, map_add, j.zone_ind, map_add, LinearMap.add_apply, add_sub_add_comm]
  exact add_mem ma mb

lemma restrict {u} {t : F.CapSeen (τ z) [τ x] C' d}
    (i : F.CapTo [τ x] C d [τ x] C' d)
    (b : Bijective (Γ i.map)) (h : Track k x z t f Q u I) :
    Track k x z s f Q u I := by
  obtain ⟨w, wz, ww⟩ := h
  refine ⟨w, wz, voice_of k i b ?_⟩
  have eq (v) : Γ i.map (Γ (F.capRes _ (Set.empty_subset _) d) v) =
      Γ (F.capRes _ (Set.empty_subset _) d) v := pass _ _ _
  rw [map_sub, link k z s t, eq, eq]
  exact ww

lemma gather {u} {pos : 0 < Real.log p}
    (b : Bijective (Γ (F.capRes [τ x] (Set.empty_subset C) d)))
    (h : Track k x z s f Q u (Cell.full pos)) :
    ∃ w, (Q → w = 0) ∧ u - tuning F _ d w ∈ voice k x ∅ d f := by
  obtain ⟨w, wz, ww⟩ := h
  refine ⟨w, wz, voice_of k (F.capResTo _ (Set.empty_subset _) d) b ?_⟩
  rw [map_sub]
  simp at ww
  exact ww

end Track

variable (pl : Plan (timer p (n x)) (timer p (n y)) S) {f g : Light p}
local notation:max "♪" d:arg => score k pl d

/-- Reconstruction facing the `y`-axis. If `openSlot`, includes section
matching; otherwise only the `v = 0` case (monicity). -/
def Return (d : D) (openSlot : Prop) (g : Light p) : Prop :=
  ∀ f u v, (v ≠ 0 → openSlot) → Blend k pl d f g u v →
    ∃ w, (v = 0 → w = 0) ∧ u - tuning F _ d w ∈ voice k x ∅ d f

namespace Return
variable {k pl} {o : Prop} (r : Return k pl d o g)
include r

lemma dvd {g'} (b : g ∣ g') : Return k pl d o g' :=
  fun _ _ _ op h => r _ _ _ op (Duo.hole_dvd _ dvd_rfl b h)

lemma mono {u} (h : enter pl d u ∈ (♪d).hole f g) :
    u ∈ voice k x ∅ d f := by
  obtain ⟨w, z, mem⟩ := r _ _ 0 (fun ne => (ne rfl).elim) (Blend.of_enter h)
  rwa [z rfl, map_zero, sub_zero] at mem

lemma tune {w}
    (i : Injective (tuning F (τ x) d))
    (h : tuning F (τ y) d w ∈ voice k y ∅ d g) :
    w = 0 := by
  have h' : enter pl d (tuning F _ d w) ∈ (♪d).hole 0 g := by
    rw [enter_tune, ← enter_tune pl.flip, ← Duo.hole_flip]
    exact enter_voice k pl.flip h
  obtain ⟨_, e⟩ := r.mono h'
  apply i
  rw [← e, map_zero, map_zero]
  rfl

lemma harmony {u} {v} {o'} (r' : Return k pl.flip d o' f)
    (op : o) (h : Blend k pl d f g u v) :
    ∃ w, u - tuning F _ d w ∈ voice k x ∅ d f ∧
      v - tuning F _ d w ∈ voice k y ∅ d g := by
  obtain ⟨w, -, hw⟩ := r _ _ _ (fun _ => op) h
  refine ⟨w, hw, r'.mono ?_⟩
  change _ ∈ (♪d).flip.hole g f
  rw [Duo.hole_flip]
  exact (h.detune w).one_side hw

end Return

end Track

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
