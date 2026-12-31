module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Spin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Raw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Tuned

/-!
# Tuning under migration

The chopped-mark identity transfers, and passes to raw frames by strict reflection
of `w`. This reflection is also important for defining the raw `Spin` in the first place.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Scale Studio
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra s κ)

namespace Point.Transfer
variable (I : Batch)
    (F : ∀ n, Fabric (E n).R (Paint K))

private lemma rep_nu (b : I.Blocks) (x) :
    ∀ᶠ ω in T.env, ∀ i, T.rep (((T.fleetSpin I F).mix b.ν).f x) ω i =
      ∑ k with b.pick _ k = b.pick _ i, T.rep x ω k := by
  filter_upwards [T.rep_fleetSpin I F b.ν x] with ω h i
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [b.ν_val, eq_comm (a := b.pick _ i) (b := b.pick _ k)]
  split <;> simp

lemma fleetTuned (h : ∀ᶠ n in uf.f, ∀ a b j, a ⊓ b = 0 → (F n).CRT (mark j a) (mark j b)) :
    (T.fleetSpin I F).Tuned := by
  intro b A a j c d hd x y _ u v
  let ν := ((T.fleetSpin I F).mix b.ν).f
  have D := draw d
  have B := (draw A).mark j
  have p := (draw a).mark j
  rw [T.fleet_w _ (D.sub p), mem_lane] at u
  rw [T.fleet_w _ (D.sub (B.sub p)), mem_lane] at v
  rw [T.fleet_w _ (D.sub B), mem_lane]
  filter_upwards [u, v, T.rep_sub y (ν x), T.rep_sub (ν y) (ν x),
    T.rep_nu I F b x, T.rep_nu I F b y, T.eventually h, T.eventually c.total,
    T.eventually c.split, T.eventually ((draw_zero.le (draw a)).mp c.nonneg),
    T.eventually ((D.laid _).mp hd), T.eventually (((draw A).laid _).mp c.laid)]
    with ω u v sub sub' νx νy crt total split pos fd fA i
  rw [sub', Pi.sub_apply, νy]
  let s := Finset.univ.filter fun k => b.pick _ k = b.pick _ i
  have eq k (hk : k ∈ s) := (Finset.mem_filter.mp hk).2
  have nz k (hk : k ∈ s) : b.ν.val _ k i ≠ 0 := by simp [eq k hk]
  refine Fabric.chopped_sum (mark j) (fun _ _ => mark_le_mark.mpr)
    (fun a b => crt a b j) _ s ⟨i, by simp [s]⟩ (reps a _) _ (fun k _ => pos k) (total i)
    ?_ _ _ ?_ ?_
  · exact fun k hk l hl ne => split k l ne ((eq k hk).trans (eq l hl).symm)
  · intro k hk
    specialize u k
    rw [fd k i (nz k hk), sub, Pi.sub_apply, νx, eq k hk] at u
    rwa [νx]
  · intro k hk
    specialize v k
    rwa [fd k i (nz k hk), fA k i (nz k hk)] at v

end Point.Transfer

namespace Studio.Raw

open Lens DC

variable {T} {P : Packets K} {b : ℕ → ℝ}

variable (U : Raw P b T) (I : Batch)

abbrev poolSpin : (U.pool I).Spin := T.fleetSpin I U.base

def loopMix : I.Mix →+* (U.F I).A.End where
  toFun g := Lens.map (T.mix I U.M g)
  map_zero' := by rw [map_zero, map_zero_hom]
  map_one' := by rw [map_one]; exact Lens.map_id
  map_mul' _ _ := by rw [map_mul]; exact Lens.map_comp _ _
  map_add' _ _ := by rw [map_add, map_add_hom]

lemma migrate_loopMix (g : I.Mix) (x : (U.F I).A) :
    (U.migrate I).f ((U.loopMix I g).f x) =
      ((U.poolSpin I).mix g).f ((U.migrate I).f x) := by
  obtain ⟨m, y, rfl⟩ := burst_exists x
  let z (k : Dot m) := T.mix I U.M g (y k)
  rw [show (U.loopMix I g).f (burst T.target.R _ m y) = burst T.target.R _ m z from map_burst ..]
  apply T.lanes_ext
  filter_upwards [U.rep_migrate I m y, U.rep_migrate I m z,
    T.rep_fleetSpin I U.base g ((U.migrate I).f (burst T.target.R _ m y)),
    eventually_all.mpr (fun k => T.rep_mix I U.M g (y k))]
    with ω a b c d i
  have eq : (fun k => T.rep (z k) ω i) =
      ∑ j, g.val (T.idx ω) i j • (fun k => T.rep (y k) ω j) := by
    funext k
    simpa only [Finset.sum_apply, Pi.smul_apply] using d k i
  rw [b, c, eq]
  simp_rw [a, map_sum, map_zsmul]

def spin (ok : U.OK) : (U.F I).Spin where
  mix := U.loopMix I
  stay := by
    intro g d h x hx
    rw [← ok.migrate_w, U.migrate_loopMix]
    exact (U.poolSpin I).stay h _ ((ok.migrate_w _ _).mpr hx)

lemma migrate_spin (ok : U.OK) (g : I.Mix) (x : (U.F I).A) :
    (U.migrate I).f (((U.spin I ok).mix g).f x) =
      ((U.poolSpin I).mix g).f ((U.migrate I).f x) :=
  U.migrate_loopMix I g x

lemma spinTuned (ok : U.OK)
    (h : ∀ᶠ n in uf.f, ∀ a b j, a ⊓ b = 0 → (U.base n).CRT (mark j a) (mark j b)) :
    (U.spin I ok).Tuned :=
  (T.fleetTuned I U.base h).sub (U.migrate I) (fun d => (ok.comap_w d).symm)
    (U.migrate_spin I ok)

end Studio.Raw

end OAI.NumberTheory.Langlands.BlochKato.TP
