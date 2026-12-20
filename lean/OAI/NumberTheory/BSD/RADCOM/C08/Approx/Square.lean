module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Nice
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Readout
import Mathlib.Tactic.Linarith

/-!
# Joint square readout
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

namespace Side

def start : Side → Pin
  | c | u => .x
  | d => .r
  | v => .y

def stop : Side → Pin
  | c => .y
  | u => .r
  | d | v => .s

lemma ne (e : Side) : e.start ≠ e.stop := by cases e <;> decide
lemma no (e f : Side) : ¬(e.start = f.stop ∧ e.stop = f.start) := by
  cases e <;> cases f <;> decide

end Side

open Tag

def obs₁ {L : Type} (l : Tag → L) : Obs L := (l (link .x),l (link .r),l (side .u))
def obs₂ {L : Type} (l : Tag → L) : Obs L := (l (link .y),l (link .s),l (side .v))

section
variable {R : Type*} [Ring R] {V : Cut R} {f g : R}
lemma Cut.Fixed.mul (h : V.Fixed f) (h' : V.Fixed g) : V.Fixed (f*g) :=
  fun _ hv ↦ by rw [mul_assoc, h' hv, h hv]

lemma Cut.Fixed.out_bound [Lab R] (h : V.Fixed f) {U : Cut R} (hu : V ≤ U) :
    mass V ≤ out f U :=
  mass_mono fun _ hv ↦ mem_map.mpr ⟨_,hu hv,h hv⟩
end

variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d}

variable [LinearOrder I]

/-- Square readout in a common corner. -/
structure Square (W : Arena E G) (good : I → Prop) where
  A : Corner R
  s : I → ℕ
  s' : I → ℕ
  n₁ : Nice W good A s
  n₂ : Nice W good A s'
  pin : Pin → ℕ
  inj : Function.Injective pin
  away : ∀ a, pin a ∉ A.zone

namespace Square

variable {W : Arena E G} {good : I → Prop} (S : Square W good) {i j : I}

def site (i j : I) : Pin → ℕ
  | .x => S.s i
  | .y => S.s j
  | .r => S.s' i
  | .s => S.s' j

def extP (e : Side) := E.p (S.pin e.start) (S.pin e.stop)

def p (i j : I) : Tag → L → R
  | link a => E.p (S.site i j a) (S.pin a)
  | side e => S.extP e

def joint (i j : I) := Readout.joint (S.p i j) S.A.cut

lemma meas (i j : I) (a) : CompleteOrthogonalIdempotents (S.p i j a) := by
  cases a <;> exact E.meas ..

lemma direct (i j : I) : Cut.Direct (S.joint i j) :=
  Readout.joint_direct (S.meas i j) _

lemma sub (i j l) : S.joint i j l ≤ S.A.cut :=
  fun _ h ↦ (Readout.mem_joint.mp h).1

lemma fix (i j l a) : (S.joint i j l).Fixed (S.p i j a (l a)) :=
  fun _ h ↦ (mem_im_idem ((S.meas ..).idem _)).mp ((Readout.mem_joint.mp h).2 a)

lemma ext_on (e a) : On S.A.zoneᶜ (S.extP e a) := E.on (S.away _) (S.away _) _

def tol := t.z * mass S.A.cut
lemma tol_nn : 0 ≤ S.tol := mul_nonneg t.hz.le S.A.mass_pos.le

lemma ext_small {f : R} (loc : On S.A.zoneᶜ f) (low : rk f ≤ t.β) :
    out f S.A.cut ≤ S.tol := by
  rw [out.local_mul S.A.loc loc disjoint_compl_left]
  exact mul_le_mul_of_nonneg_right (low.trans t.external) S.A.mass_pos.le

lemma fresh {a b} (hne : a ≠ b) : Away S.A.zone (S.pin a) (S.pin b) :=
  ⟨S.away a, S.away b, S.inj.ne hne⟩

section
variable (hi : good i) (hj : good j)
include hi hj

lemma site_good (a) :
    ∃ s k, Nice W good S.A s ∧ good k ∧ S.site i j a = s k := by
  cases a
  · exact ⟨_,_,S.n₁,hi,rfl⟩
  · exact ⟨_,_,S.n₁,hj,rfl⟩
  · exact ⟨_,_,S.n₂,hi,rfl⟩
  · exact ⟨_,_,S.n₂,hj,rfl⟩

lemma leakage (a b) : leak (S.p i j a b) S.A.cut ≤ S.tol := by
  cases a with
  | link a =>
    obtain ⟨s,k,h,hk,he⟩ := S.site_good hi hj a
    rw [p, he]
    exact h.leakage hk (S.away a) _
  | side e =>
    refine (leak.bound (S.A.loc.preserved (S.ext_on e b) disjoint_compl_left)
      le_rfl).trans ?_
    rw [sub_self]
    exact S.tol_nn

lemma error (a b k l) :
    out (cm (S.p i j a k) (S.p i j b l)) S.A.cut ≤ S.tol := by
  have mix (u e k l) :
      out (cm (S.p i j (link u) k) (S.extP e l)) S.A.cut ≤ S.tol := by
    obtain ⟨s,r,h,hr,he⟩ := S.site_good hi hj u
    rw [p,he]
    exact h.link_external hr (S.fresh e.ne) _ _ _
  rcases a with a|a <;> rcases b with b|b
  · rcases eq_or_ne a b with rfl|hne
    · rw [cm_zero (by exact E.same ..), out.zero]
      exact S.tol_nn
    · obtain ⟨s,r,h,hr,he⟩ := S.site_good hi hj a
      obtain ⟨s',r',h',_,he'⟩ := S.site_good hi hj b
      rw [p,p,he,he']
      exact h.link_pair hr (S.fresh hne) (h'.mem r') _ _
  · exact mix a b k l
  · rw [out.cm_symm]
    exact mix b a l k
  · exact S.ext_small ((S.ext_on ..).cm (S.ext_on ..))
      ((E.pair (S.inj.ne a.ne) (S.inj.ne b.ne) (fun h ↦
        a.no b ⟨S.inj h.1,S.inj h.2⟩) ..).trans t.base)

end

lemma ext_square (l) (big : S.tol < mass (S.joint i j l)) :
    dist (E.k (l (side .c)) * E.k (l (side .v)))
      (E.k (l (side .u)) * E.k (l (side .d))) ≤ 2*g.δ := by
  by_contra! bad
  have fix := (((S.fix i j l (side .c)).mul (S.fix i j l (side .v))).mul
    (S.fix i j l (side .d))).mul (S.fix i j l (side .u))
  refine (not_le.mpr big) ((fix.out_bound (S.sub ..)).trans ?_)
  refine S.ext_small ((((S.ext_on .c _).mul (S.ext_on .v _)).mul
    (S.ext_on .d _)).mul (S.ext_on .u _)) ?_
  exact E.square (S.inj.ne Side.c.ne) (S.inj.ne Side.v.ne)
    (S.inj.ne (by decide)) (S.inj.ne Side.u.ne) (S.inj.ne Side.d.ne) bad

lemma sync [Bi K] (hi : good i) (arc : G.Arc i j)
    (l) (big : S.tol < mass (S.joint i j l)) :
    Sync g E.k (W.label i j) (obs₁ l) (obs₂ l) := by
  have test₁ : W.test i j (l (link .x)) (l (side .c)) (l (link .y)) := by
    by_contra bad
    have fix := ((S.fix i j l (link .x)).mul (S.fix i j l (side .c))).mul
      (S.fix i j l (link .y))
    exact (not_le.mpr big) ((fix.out_bound (S.sub ..)).trans
      (S.n₁.bad hi (S.fresh Side.c.ne) arc bad))
  have test₂ : W.test i j (l (link .r)) (l (side .d)) (l (link .s)) := by
    by_contra bad
    have fix := ((S.fix i j l (link .r)).mul (S.fix i j l (side .d))).mul
      (S.fix i j l (link .s))
    exact (not_le.mpr big) ((fix.out_bound (S.sub ..)).trans
      (S.n₂.bad hi (S.fresh Side.d.ne) arc bad))
  exact Bi.glue (S.ext_square _ big) test₁ test₂

open Finset

def heavy (i j : I) : Finset (Tag → L) := {l | S.tol < mass (S.joint i j l)}

lemma heavy_sync [Bi K] (hi : good i) (arc : G.Arc i j) {l} (hl : l ∈ S.heavy i j) :
    Sync g E.k (W.label i j) (obs₁ l) (obs₂ l) :=
  S.sync hi arc l (mem_filter.mp hl).2

lemma heavy_bound [Nonempty L] (hi : good i) (hj : good j) :
    (1 - t.ξ) * mass S.A.cut ≤ ∑ l ∈ S.heavy i j, mass (S.joint i j l) := by
  have total : mass S.A.cut ≤ (∑ l, mass (S.joint i j l)) +
      size (Tag → L) * ((size Tag)^2 * S.tol) :=
    Readout.joint_bound (S.meas i j) S.A.cut S.tol_nn (S.leakage hi hj) (S.error hi hj)
  have gap : (∑ l, mass (S.joint i j l)) - (∑ l ∈ S.heavy i j, mass (S.joint i j l))
      ≤ size (Tag → L) * S.tol := by
    rw [heavy,sum_filter,← sum_sub_distrib]
    refine size.sum_le fun l ↦ ?_
    split
    · rw [sub_self]; exact S.tol_nn
    · next h => rw [sub_zero]; exact not_lt.mp h
  unfold tol at total gap
  linarith only [total,gap,mul_le_mul_of_nonneg_right t.read S.A.mass_pos.le]

end Square
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
