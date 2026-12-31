module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Squeeze
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Chorus

/-!
# Reconstruction at accuracy one

Pick critical activations at a spare z then at detector y; on z-sector I
only a selected narrow y-sector remains, so a high y-leg there acts by
zero. Thus a match comes from a slot there (then for the full sector).

`Beacon.loud` uniform in widths outside y,z.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

set_option autoImplicit false

open Local Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]
variable {S : Stage K} {x y z : ℕ}
variable {d : Paint K} {C : Set (Paint K)} {t : ℝ}
local notation:max "τ" x:arg => timer p (tack K x)
variable {L : List (ℝ →+o Paint K)}
local notation:max "F" m:arg => Warp.F (S.spools.warp p) m
variable (g : Gleam p (S.spools.warp p) (tack K)) {r : Light p}
variable (plan : Plan (timer p (tack K x)) (timer p (tack K y)) L)
variable {m : ℕ} {a b : ℝ} {I J : Gap p}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0
local notation:max "bill" x:arg y:arg t:arg => (seam x y t : Paint K)
open Cell Real ENV
local notation "ζ" => Light.spike p
local notation "ℓ" => Real.log p

section Silence

open Function Studio.Fabric

include plan in
lemma pad_edge {t} (tw : Twin (F 1) (τ x) (τ y)) (nt : 0 ≤ t)
    (guard : (F 1).Guard C (τ y t)) :
    (F 1).CapTo L ∅ d [τ x] C d :=
  ((tw.pay nt).edge plan).trans ((Covers.singleton guard).capTo _ _)

namespace Beacon

variable {g} (w : Beacon g)
variable {E : Seam K} {l h B : ℝ}
include w

lemma mute {k : ℤ}
    (nt : 0 ≤ t) (guard : (F 1).Guard C (τ y t))
    (large : t ≤ a) (hit : Hit J a b k)
    (ys : (F 1).CapSeen (τ y) L C d) :
    lamp (g.clock 1) y ys (J.zone.ind * leg p a b) = 0 := by
  let Y := lamp (g.clock 1) y ys
  have seen (v : Ray p) (hv : v ∈ J.zone) : p ^ k * v.h ∈ Set.Ioc a b := by
    rw [← freq_ray]
    exact hit _ (mem_zone.mp hv)
  have nil : Y (J.zone.ind * ζ k) = 0 := by
    refine LinearMap.ext fun v => Subtype.ext ((guard_bij guard).injective ?_)
    change _ = ((F 1).capRes _ _ _).f 0
    rw [map_zero]
    apply w.hall.shield g ys (fast_spike p k).ne nt
    intro v hv
    rw [tv_spike, mul_comm]
    exact large.trans (seen v hv).1.le
  obtain ⟨c, e⟩ := spike_dvd_leg p seen
  change Y _ = _
  rw [← J.zone.ind_mul_self, mul_assoc, e, ← mul_assoc, map_mul, nil, zero_mul]

lemma silence {k i : ℤ}
    (nt : 0 ≤ t) (guard : (F 1).Guard C (τ y t))
    (large : t ≤ a) (hit : Hit J a b k)
    (fit : (g.venue z y E).Fit l h B) (fits : Fits I J i l h)
    (edge : (F 1).Guard C (bill z y E))
    (zs : (F 1).CapSeen (τ z) L C d)
    (ys : (F 1).CapSeen (τ y) L C d) (v) :
    lamp (g.clock 1) z zs I.zone.ind (lamp (g.clock 1) y ys (leg p a b) v) = 0 := by
  let A := duet (g.clock 1) z y zs ys
  have eq : A.mask I J = A.mask I (full (lp p)) := by
    apply fits.piece (A.mask I) _ (fun _ _ _ => A.mask_join')
    intro j no
    have x := fit.gap_zero ⟨edge, zs, ys⟩ I j no
    have z := congrArg (DC.End.cyclesRing _ 0) x
    rw [map_mul, map_zero] at z
    exact z
  simp [Duo.mask] at eq
  have nil : A.y (J.zone.ind * leg p a b) = 0 := w.mute nt guard large hit ys
  change (A.x I.zone.ind * A.y _) v = 0
  rw [← eq, mul_assoc, ← map_mul, nil, mul_zero]
  rfl

lemma local_track {u} {v} (ne : x ≠ y) {k i : ℤ}
    (nt : 0 ≤ t) (guard : (F 1).Guard C (τ y t))
    {r₀} (nn : 0 ≤ r₀) (base : (F 1).Guard C (τ z r₀))
    (large : t ≤ a) (hit : Hit J a b k)
    (fit : (g.venue z y E).Fit l h B) (fits : Fits I J i l h)
    (edge : (F 1).Guard C (bill z y E))
    (h : Blend (g.clock 1) plan d r (leg p a b) u v)
    (reach : v ≠ 0 → Surjective (Γ ((F 1).res (Set.empty_subset C) d))) :
    Track (g.clock 1) x z (d := d) (cap_seen nn base) r (v = 0) u I :=
  h.extract (pad_edge plan ((w.hall.weave 1).twin ne) nt guard)
    (cap_seen nt guard) (slot_seen nt guard) (cap_seen nn base) (slot_seen nn base) _
    (w.silence nt guard large hit fit fits edge _ _) reach

end Beacon

end Silence

section Stereo

open Function Filter

structure Stereo (S : Stage K) (x y z : ℕ) (d : Paint K) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  zy : z ≠ y
  y_std : S.bed.w d y = S.b y
  z_std : S.bed.w d z = S.b z
  free : Float S {x} d

private lemma two {C' C''} (i : C ⊆ C') (j : C' ⊆ C'')
    (l : Surjective (Γ ((F m).res i d))) (r : Surjective (Γ ((F m).res j d))) :
    Surjective (Γ ((F m).res (i.trans j) d)) := by
  rintro u
  obtain ⟨u, rfl⟩ := r u
  obtain ⟨u, rfl⟩ := l u
  exact ⟨u, Subtype.ext (((F m).to_res i d).map_trans ((F m).to_res j d) _).symm⟩

namespace Beacon
variable {g} (w : Beacon g)
variable {E : Seam K}
local notation "P" => (insert (τ z t) (∅ : Set (Paint K)))
local notation "B" => (insert (bill z y E) P)

include w

lemma slot_pair (st : Stereo S x y z d)
    (nn : 0 ≤ t) (e : 0 ≤ E) (cp : HasCompactSupport E)
    (fee : S.b z = t * ℓ) (cost : E.flip.mass = S.b y)
    (f : Float S ∅ d) :
    Surjective (Γ ((F 1).res (Set.empty_subset B) d)) := by
  have d₁ : Leaf ∅ z (τ z t) _ := .timer (by simp) nn
  have d₂ : Leaf (insert z ∅) y (bill z y E) E.flip.mass :=
    .edge (by simp [st.zy.symm]) (by simp) E e cp
  have loom := w.hall.weave (p := p) 1
  exact two (Set.empty_subset P) (Set.subset_insert _ P)
    (loom.activate d₁ Spindle.nil f (st.z_std.trans fee) _ rfl).2
    (loom.activate d₂ (d₁.full Spindle.nil) (f.mono (by simp))
      (st.y_std.trans cost.symm) _ rfl).2

lemma x_last (st : Stereo S x y z d)
    (nn : 0 ≤ t) (e : 0 ≤ E) (cp : HasCompactSupport E)
    (cost : E.flip.mass = S.b y) :
    Bijective (Γ ((F 1).capRes [τ x] (Set.subset_insert (bill z y E) P) d)) :=
  ((Stem.nil x).leaf (Leaf.second st.xz nn)).activate (w.hall.weave _)
    (.edge (by simp [st.zy.symm, st.xy.symm]) (by simp) E e cp)
    (st.free.mono (by simp)) (st.y_std.trans cost.symm) _ rfl

omit w in
lemma primary (nn : 0 ≤ t) :
    (F 1).Guard P (τ z t) :=
  (F 1).guard_mem (Set.mem_insert ..) (map_nonneg _ nn)

omit w in
private def Audible (nn : 0 ≤ t) (I J : Gap p) (a : ℝ) :=
  ∀ {b k}, Hit J a b k →
    ∀ {d}, Stereo S x y z d →
      ∀ {r u v}, Blend (g.clock 1) plan d r (leg p a b) u v →
        (v ≠ 0 → Float S ∅ d) →
        Track (g.clock 1) x z (d := d) (cap_seen nn (primary nn)) r (v = 0) u I

private lemma audible (ne : z ≠ y) (nn : 0 ≤ t) (fee : S.b z = t * ℓ)
    (J I : Gap p) :
    ∀ᶠ a in atTop, Audible (g := g) (z := z) plan nn I J a := by
  induction I using Cell.subdiv J.width_pos with
  | step _ _ _ j ev ev' =>
    filter_upwards [ev, ev'] with a ha ha'
    intro b k hit d st r u v h f
    exact Track.join j (ha hit st h f) (ha' hit st h f)
  | small I slim =>
    obtain ⟨E', l, h, c, pos, sash, fits, cost⟩ := remote K 0 slim _ (w.hall.pos y).le
    have fit := w.vic.fit ne sash pos
    obtain ⟨T, Tn, g₁⟩ := fit.xy 1 t nn
    let D := bill z y E'
    have g₁' : (F 1).Guard (insert D P) (τ y T) := by
      change (F 1).Guard (insert (τ z t) {D}) _ at g₁
      rw [Set.insert_comm]
      simpa using g₁
    have gz := ((F 1).covers_subset (Set.subset_insert D P)).guard (primary nn)
    have gd := (F 1).guard_mem (Set.mem_insert D P) (seam_nonneg sash.nonneg)
    filter_upwards [eventually_ge_atTop T] with a large
    intro b k hit d st r u v bl f
    have localize := w.local_track plan st.xy Tn g₁' nn gz large hit fit fits gd bl
      (fun hv => w.slot_pair st nn sash.nonneg sash.compact fee cost (f hv))
    exact Track.restrict ((F 1).capResTo _ (Set.subset_insert D P) d)
      (w.x_last st nn sash.nonneg sash.compact cost) localize

private lemma room (ne : z ≠ y) (nn : 0 ≤ t) (fee : S.b z = t * ℓ)
    (J : Gap p) :
    ∀ᶠ a in atTop, ∀ {b k}, Hit J a b k →
      ∀ {d}, Stereo S x y z d →
        Return (g.clock 1) plan d (Float S ∅ d) (leg p a b) := by
  filter_upwards [w.audible plan ne nn fee J (full (lp p))] with a ha
  intro b k hit d st r u v f h
  exact Track.gather
    ((Stem.nil x).activate (w.hall.weave _) (Leaf.second st.xz nn)
      st.free (st.z_std.trans fee) _ rfl) (ha hit st h f)

/-- High-band reconstruction and detection from matching mod two lights.
Only `y,z` widths fixed; other nonnegative widths and x arbitrary. -/
lemma loud (ne : z ≠ y) {ρ : ℝ} (r : 1 < ρ) :
    ∀ᶠ a in atTop, ∀ {b}, ρ * a ≤ b →
      ∀ {d}, Stereo S x y z d →
        Return (g.clock 1) plan d (Float S ∅ d) (leg p a b) := by
  have nn := (div_pos (w.hall.pos z) (lp p)).le
  obtain ⟨s, hs⟩ := fixed_hit (lp p) r
  filter_upwards [eventually_gt_atTop 0, (eventually_all_finset s).mpr (fun j _ =>
    w.room plan ne nn (div_mul_cancel₀ _ (lp p).ne').symm j)] with a pos ha
  obtain ⟨j, hj, k, h⟩ := hs a pos
  exact fun b => ha j hj (k := k) (fun t ht => Set.Ioc_subset_Ioc le_rfl b (h t ht))

lemma loud_zero (ne : x ≠ y) {ρ : ℝ} (r : 1 < ρ) :
    ∀ᶠ a in atTop, ∀ {b}, ρ * a ≤ b →
      Return (g.clock 1) plan 0 (Float S ∅ 0) (leg p a b) := by
  obtain ⟨z, h⟩ := exists_gt (max x y)
  have yz := ((le_max_right x y).trans_lt h).ne.symm
  have st : Stereo S x y z 0 :=
    ⟨ne, ((le_max_left x y).trans_lt h).ne, yz,
      by simp [Stage.bed], by simp [Stage.bed], w.hall.zero⟩
  filter_upwards [w.loud plan yz r] with _ ha
  exact fun b => ha b st

lemma tuning_inj (x : ℕ) :
    Injective (tuning (F 1) (τ x) 0) := by
  have nn := (div_pos (w.hall.pos x) (lp p)).le
  have fee : S.bed.w 0 x = (S.b x / ℓ) * ℓ := by
    rw [div_mul_cancel₀ _ (lp p).ne']; simp [Stage.bed]
  have inj := ((w.hall.weave (p := p) 1).activate
    (Leaf.timer (show x ∉ (∅ : Finset ℕ) by simp) nn)
    Spindle.nil w.hall.zero fee (Set.empty_subset _) rfl).injective
  intro u v eq
  apply inj
  apply Subtype.ext
  exact ((F 1).capEval_slot [τ x] ∅ 0 _ nn u).symm.trans ((congrArg
    (fun z : ((F 1).cap [τ x] ∅ 0).cycles 0 => ((F 1).capEval [τ x] ∅ 0 _ nn).f z) eq).trans
    ((F 1).capEval_slot [τ x] ∅ 0 _ nn v))

end Beacon

end Stereo

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
