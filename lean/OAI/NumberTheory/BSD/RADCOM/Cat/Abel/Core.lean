module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Test

/-!
# Test kernel and image calculus

The formulas use only the base lattice (plus map/comap).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

/-- Subdomain of a test leg which is zero in the quotient. -/
def nullCut (T I : Tile C) (a : C.Arr) : C.Cut :=
  T.hi ⊓ a.comap I.lo

lemma null_hi (T I : Tile C) (a : C.Arr) : nullCut T I a ≤ T.hi :=
  inf_le_left

lemma mem_null (ha : a :ₒ T.X ⟶ I.X) {u : C.El} :
    u ∈ nullCut T I a ↔ u ∈ T.hi ∧ a u ∈ I.lo := by
  unfold nullCut
  rw [Cut.mem_inf, mem_comap, ha.src]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, T.bound h.1, h.2⟩⟩

lemma Window.mem_null (A : Window j I) (dt : j.Dom T.X) (ha : Leg T I a) :
    z ∈ j.cut (nullCut T I a) ↔ z ∈ j.cut T.hi ∧ A.cls (j.arr a z) = 0 := by
  have le : a.comap I.lo ≤ T.X.full := ha.on.src ▸ comap_le_full ..
  rw [nullCut, j.cut_inf dt T.bound le,
    j.cut_comap (ha.on.src ▸ dt) (ha.on.tgt ▸ A.dom) (ha.on.tgt ▸ I.low),
    Cut.mem_inf, mem_comap, (j.arr_on ha.on).src]
  apply and_congr_right
  intro hz
  rw [A.ker (ha.mem dt A.dom hz), and_iff_right (j.cut_le_full dt T.bound hz)]


lemma Test.compat [j.Reflects] (h : Test A B f T a b) :
    nullCut T I a ≤ nullCut T J b := by
  apply Map.Reflects.le_of h.dom ((null_hi ..).trans T.bound) ((null_hi ..).trans T.bound)
  intro z hz
  obtain ⟨hz, zero⟩ := (A.mem_null h.dom h.left).mp hz
  exact (B.mem_null h.dom h.right).mpr ⟨hz, by rw [← h.eval hz, zero, map_zero]⟩

def kerCore (T J : Tile C) (a b : C.Arr) : C.Cut :=
  a.map (nullCut T J b)

def imCore (T J : Tile C) (b : C.Arr) : C.Cut :=
  b.map T.hi ⊔ J.lo

lemma Leg.ker_hi (ha : Leg T I a) (J : Tile C) (b : C.Arr) :
    kerCore T J a b ≤ I.hi :=
  (a.map_mono (null_hi ..)).trans ha.hi

lemma Leg.im_hi (hb : Leg T J b) :
    imCore T J b ≤ J.hi :=
  sup_le hb.hi J.led

namespace Test

lemma ker_bound (h : Test A B f T a b) :
    kerCore T J a b ≤ I.X.full :=
  (h.left.ker_hi J b).trans I.bound

lemma im_bound (h : Test A B f T a b) :
    imCore T J b ≤ J.X.full :=
  h.right.im_hi.trans J.bound

lemma pull_ker (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    A.pull f.ker = j.cut (kerCore T J a b) := by
  rw [kerCore, cut_map_on h.left.on h.dom A.dom ((null_hi ..).trans T.bound)]
  have iff (z) (hz : z ∈ j.cut T.hi) :
      j.arr a z ∈ A.pull f.ker ↔ z ∈ j.cut (nullCut T J b) := by
    have ha := h.in_mem hz
    rw [A.mem_pull ha, mem_ker, h.on.src, and_iff_right (A.mem ha),
      h.eval hz, B.mem_null h.dom h.right, and_iff_right hz]
  apply le_antisymm
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := h.left.cover h.dom A.dom cov (A.pull_hi _ hx)
    exact mem_map_of_mem _ ((iff z hz).mp hx)
  · apply map_le_iff.mpr
    intro z hz
    exact (iff z (j.cut_mono (null_hi ..) hz)).mpr hz

lemma pull_im (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    B.pull f.im = j.cut (imCore T J b) := by
  rw [imCore, j.cut_sup, cut_map_on h.right.on h.dom B.dom T.bound]
  apply le_antisymm
  · intro y hy
    have hy' := B.pull_hi _ hy
    rw [B.mem_pull hy', mem_im, h.on.src] at hy
    obtain ⟨x, hx, e⟩ := hy
    obtain ⟨z, hz, rfl⟩ := A.cover h.left h.dom cov hx
    rw [h.eval hz] at e
    have hsub := (B.sub_lo hy' (h.out_mem hz)).mpr e.symm
    exact Cut.mem_sup.mpr ⟨_, mem_map_of_mem _ hz, _, hsub, add_sub_cancel _ _⟩
  · refine sup_le (map_le_iff.mpr ?_) (B.pull_lo _)
    intro z hz
    rw [B.mem_pull (h.out_mem hz), ← h.eval hz]
    exact apply_mem_im ..

lemma exact_core [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi)
    {d} (k : Test B L g S c d) (cov' : c.map S.hi = J.hi) (ex : Exact f g) :
    imCore T J b = kerCore S K c d := by
  apply reflect_eq B.dom h.im_bound k.ker_bound
  rw [← h.pull_im cov, ← k.pull_ker cov', ex.eq]

lemma of_exact_core (h : Test A B f T a b) (cov : a.map T.hi = I.hi)
    {d} (k : Test B L g S c d) (cov' : c.map S.hi = J.hi)
    (e : imCore T J b = kerCore S K c d) : Exact f g := by
  refine ⟨h.on.tgt.trans k.on.src.symm, ?_⟩
  apply (B.valid.pull_inj (h.on.tgt ▸ f.im_le_full) (k.on.src ▸ g.ker_le_full)).mp
  rw [h.pull_im cov, k.pull_ker cov', e]

lemma mono_iff [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    f.Mono ↔ kerCore T J a b = I.lo := by
  rw [Mono, ← A.valid.pull_inj (h.on.src ▸ f.ker_le_full) bot_le,
      h.pull_ker cov, Slice.pull_bot, A.eq_lo]
  exact ⟨reflect_eq A.dom h.ker_bound I.low, congrArg _⟩

lemma epi_iff [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    f.Epi ↔ imCore T J b = J.hi := by
  rw [Epi, h.on.tgt, ← B.valid.pull_inj (h.on.tgt ▸ f.im_le_full) le_rfl,
      h.pull_im cov, B.valid.pull_full, B.eq_hi]
  exact ⟨reflect_eq B.dom h.im_bound J.bound, congrArg _⟩

end Test

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
