module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Horizon

/-!
# Projection from high detectors

`Catch` records a detection estimate for one seam test. Erase auxiliary
boundary conditions by changing to critical width, use joint coverage
and regularity, detect vanishing with stereo at all accuracies, then glue
adjacent bands. `Beacon.projection`.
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
variable (g : Gleam p (S.spools.warp p) (tack K)) {r s : Light p}
variable (plan : Plan (timer p (tack K x)) (timer p (tack K y)) L)
variable {m : ℕ} {a b : ℝ}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0
local notation:max "bill" x:arg y:arg t:arg => (seam x y t : Paint K)

section Catch

open Function

/-- A uniform divisibility-detection cost. -/
def Catch (m x y : ℕ) (d : Paint K) (C D : Set (Paint K)) (r s : Light p) (k : ℕ) :=
  ∀ (j : (F m).CapTo [τ x] C d [τ x] D d)
    (ys : (F m).CapSeen (τ y) [τ x] D d) (v),
    lamp (g.clock m) y ys s (Γ j.map v) ∈ voice (g.clock m) x D d r →
    p ^ k • v ∈ voice (g.clock m) x C d r

variable {D C' D' : Set (Paint K)} {d' : Paint K} {E : Seam K} {k : ℕ}

namespace Beacon
variable {g} (w : Beacon g)
variable (ne : x ≠ y) (e : Slice E)

local notation "edge₀" => bill x y E

include w ne e

lemma close (h : edge₀ ∈ D) :
    (F m).CoTimer (τ x) (τ y) D :=
  (w.pay ne e m).co.restrict ((F m).covers_subset (Set.singleton_subset_iff.mpr h))

lemma exchange (sub : C ⊆ D) (sub' : C' ⊆ D') (h : edge₀ ∈ D) (h' : edge₀ ∈ D')
    (i : (F m).CapTo [τ x] C d [τ x] C' d') (bi : Bijective (Γ i.map))
    (j : (F m).CapTo [τ x] D d [τ x] D' d') (bj : Bijective (Γ j.map)) :
    Catch g m x y d C D r s k ↔ Catch g m x y d' C' D' r s k := by
  have ys := (w.close (m := m) ne e h).cap_seen d
  have ys' := (w.close (m := m) ne e h').cap_seen d'
  have f := (F m).capResTo [τ x] sub d
  have f' := (F m).capResTo [τ x] sub' d'
  have eq v : Γ j.map (lamp (g.clock m) y ys s (Γ f.map v)) =
      lamp (g.clock m) y ys' s (Γ f'.map (Γ i.map v)) := by
    rw [link _ y ys ys', pass, pass]
  constructor
  · intro step _ _ v catch'
    obtain ⟨v, rfl⟩ := bi.2 v
    rw [← map_nsmul]
    apply voice_mem _ i
    apply step f ys
    exact voice_of _ j bj (by rwa [eq])
  · intro step _ _ v catch'
    apply voice_of _ i bi
    rw [map_nsmul]
    apply step f' ys'
    rw [← eq]
    exact voice_mem _ j catch'

variable {i : ℕ} {H : Seam K}
local notation "pre" => ({bill x i H} : Set (Paint K))
local notation "due" => insert edge₀ pre

lemma slip (xi : x ≠ i) (pays : Slice H) (n : Nudge i d d') :
    Catch g m x y d pre due r s k ↔ Catch g m x y d' pre due r s k := by
  have sub := Set.subset_insert edge₀ pre
  have mem := Set.mem_insert edge₀ pre
  exact w.exchange ne e sub sub mem mem
    ((F m).capUpTo _ _ n.le)
      ((w.hall.weave m).nudgeOne n (w.close xi pays (by simp)))
    ((F m).capUpTo _ _ n.le)
      ((w.hall.weave m).nudgeOne n (w.close xi pays (by simp)))

lemma use_leaf (xi : x ≠ i) (yi : y ≠ i) (pays : Slice H)
    (fee : S.bed.w d i = H.flip.mass) (f : Float S {x} d) :
    Catch g m x y d ∅ {edge₀} r s k ↔ Catch g m x y d pre due r s k := by
  have sub : ({edge₀} : Set (Paint K)) ⊆ due := by simp
  have leaf : Leaf {x, y} i (bill x i H) H.flip.mass :=
    .edge (by simp [xi.symm, yi.symm]) (by simp) H pays.nn pays.cp
  exact w.exchange ne e (Set.empty_subset _) (Set.subset_insert ..) (by simp) (by simp)
    ((F m).capResTo _ (Set.empty_subset _) _)
    ((Stem.nil x).activate (w.hall.weave _) (pays.leaf xi) f fee
      (Set.empty_subset _) (by simp))
    ((F m).capResTo _ sub _)
    ((Stem.leaf_one (e.leaf ne)).activate (w.hall.weave _) leaf
      (f.mono (by simp)) fee sub (by rw [Set.pair_comm]))

omit ne e in
private lemma stereo_of_widths
    (xy : x ≠ y) (xz : x ≠ z) (zy : z ≠ y) (yi : y ≠ i) (zi : z ≠ i)
    (eq : d.2 = 0) (nn : 0 ≤ S.bed.w d i)
    (std : ∀ j, j ≠ x → j ≠ i → S.bed.w d j = S.b j) :
    Stereo S x y z d := by
  refine ⟨xy, xz, zy, std _ xy.symm yi, std _ xz.symm zi, ⟨fun _ _ _ => by simp [eq], ?_⟩⟩
  intro j hj
  by_cases ji : j = i
  · exact ji.symm ▸ nn
  · rw [std j (by simpa using hj) ji]
    exact (w.hall.pos j).le

lemma erase (xz : x ≠ z) (zy : z ≠ y)
    (xi : x ≠ i) (yi : y ≠ i) (zi : z ≠ i)
    (mono : ∀ d, Stereo S x y z d → Catch g m x y d ∅ {edge₀} r s k)
    (ground : Aglow.Ground S x i d C) :
    Catch g m x y d C (insert edge₀ C) r s k := by
  obtain ⟨eq, std, h⟩ := ground
  rcases h with ⟨rfl, nn⟩ | ⟨H, nn, cp, rfl⟩
  · simpa using mono d (w.stereo_of_widths ne xz zy yi zi eq nn std)
  · have sl : Slice H := ⟨nn, cp⟩
    obtain ⟨t⟩ := trim S i d H.flip.mass
    have st : Stereo S x y z t.low :=
      w.stereo_of_widths ne xz zy yi zi (t.snd.trans eq)
        (t.fee.symm ▸ (sl.leaf xi).fee_nn)
        (fun j xj ij => (t.at_ne ij).trans (std j xj ij))
    rw [w.slip ne e xi sl t.left, ← w.slip ne e xi sl t.right,
      ← w.use_leaf ne e xi yi sl t.fee st.free]
    exact mono t.low st

end Beacon

end Catch

section Project

open Filter ENV

lemma Stereo.bearing (st : Stereo S x y z d) : Bearing S x y d :=
  ⟨st.xy, st.free.mono (by simp), st.free.skirts⟩

namespace Beacon
variable {g} (w : Beacon g)
local notation:max "♪" d:arg => score (g.clock m) plan d
variable {n : ℕ} {A B : ℝ}
include w

lemma reel (pos : 0 < n)
    (st : Stereo S x y z d)
    (ab : Span p a b) (AB : Span p A B)
    {E} (e : Slice E) (th : Aglow.Thick E (2 * n) a b A B)
    (j : (F m).CapTo [τ x] ∅ d [τ x] {bill x y E} d)
    (ys : (F m).CapSeen (τ y) [τ x] {bill x y E} d)
    (v)
    (h : lamp (g.clock m) y ys s (Γ j.map v) ∈
      voice (g.clock m) x _ d (leg p a b ^ n)) :
    (♪d).y s (enter plan d v) ∈
      (♪d).hole (leg p a b ^ n) (leg p A B ^ (n + 1)) := by
  have th' : Aglow.Thick E ((2 * n : ℕ) : ℝ) a b A B := by push_cast; exact th
  have k := w.edge plan (m := m) (d := d) st.xy e
  have rel : Link (♪d) (joint g x y ys) (Γ k.map) := duet_link ..
  rw [← w.hoop plan st.bearing (by omega) (by omega) e ab AB th' ys k, rel.y,
    show Γ k.map (enter plan d v) = Γ j.map v from pass _ _ _]

  exact Submodule.mem_sup_left h

variable {i : ℕ}

lemma cast_net
    (xy : x ≠ y) (xi : x ≠ i) (yi : y ≠ i)
    (xz : x ≠ z) (zy : z ≠ y) (zi : z ≠ i)
    (pos : 0 < n) (AB : Span p A B) (le : B ≤ t)
    (ret : ∀ {d}, Stereo S x y z d →
      Return (g.clock 1) plan d (Float S ∅ d) (leg p A B))
    (ground : Aglow.Ground S x i d C) :
    ∃ k, ∀ {a b}, Span p a b → ∀ {E}, Slice E → Aglow.Thick E (2 * n) a b A B →
      ∀ m, Catch g m x y d C (insert (bill x y E) C)
        (leg p a b ^ n) (leg p 0 t ^ n) k := by
  obtain ⟨k, clear⟩ := Duo.extra_leg p n AB.pos.le AB.le le
  use k
  intro a b ab E e th m
  refine w.erase xy e xz zy xi yi zi ?_ ground
  intro d' st j ys v h
  have fx := (fast_leg p ab.le).pow n
  have fy := fast_leg p AB.le
  apply w.high_mono plan xy st.free fx fy.ne (ret st)
  rw [map_nsmul]
  exact clear _ _
    (w.hall.score_reg g plan xy fx (fy.pow n).ne m) _
    (w.reel plan pos st ab AB e th j ys v h)

omit w in
private lemma step_le {f : ℕ → ℝ} {N}
    (h : ∀ i < N, f i ≤ f (i + 1)) {i j} (ij : i ≤ j) (hj : j ≤ N) :
    f i ≤ f j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ _ _ ih => exact (ih (by omega)).trans (h _ (by omega))

lemma projection : Aglow.Projection S g := by
  intro x y i xy xi yi ρ rp short
  have pl : Plan (τ x) (τ y) [τ x, τ y] := List.Perm.refl _
  obtain ⟨z, hz⟩ := exists_gt (x + y + i)
  have zy : z ≠ y := by omega
  obtain ⟨L, Lp, high⟩ := threshold (w.loud pl zy rp)
  refine ⟨L, Lp, ?_⟩
  intro d C ground n N pos f f0 seq c r t low stop highY
  obtain ⟨cp, ret⟩ := high c low
  have band : Span p c (ρ * c) :=
    ⟨cp, wide cp rp, mul_le_mul_of_nonneg_right short cp.le⟩
  obtain ⟨k, net⟩ := w.cast_net pl xy xi yi (by omega) zy (by omega)
    pos band highY (ret le_rfl) ground
  have mono {u v} := step_le (fun j h => (seq j h).1) (i := u) (j := v)
  have fp j (h : j < N) := f0.trans_le (mono (Nat.zero_le _) h.le)
  obtain ⟨l, combine⟩ := chain p n f N (fun j h => ⟨(fp j h).le, (seq j h).1⟩)
  use l + k
  intro m v init glow

  rw [pow_add, mul_smul]
  refine combine (solo (g.clock m) x C d) _ (nsmul_mem init _) ?_
  intro j h
  have fj : Span p (f j) (f (j + 1)) := ⟨fp j h, (seq j h).1, (seq j h).2⟩
  obtain ⟨E, nn, cpE, th, ys, hyp⟩ := glow j h
  refine net fj ⟨nn, cpE⟩ th m
    ((F m).capResTo _ (Set.subset_insert ..) d) ys v ?_
  have le : f (j + 1) ≤ r := (mono h le_rfl).trans stop
  exact voice_dvd _ (pow_dvd_pow_of_dvd (leg_dvd_leg p fj.pos.le fj.le le) n) hyp

end Beacon

end Project

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
