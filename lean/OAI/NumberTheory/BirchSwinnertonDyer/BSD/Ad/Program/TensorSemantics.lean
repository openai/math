module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Presentations

/-!
# Tensor product semantics

For presentations the intended product program results by simply
restricting the product of the two generators. Here we verify this,
using the witness lemma and freeness at column level.

This is slightly different syntax from Ad: it yields a product without
choosing an order for projections and restrictions between factors.
The issue of interchange will arise nevertheless: tensoring by a fixed
presentation commutes automatically with restriction, but commutes
with projection only if an appropriate interchange condition holds.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program
open H.Row Mat

variable {A B C D E F : Slot} {e : Env}
  {x : Program e A} {y : Program e B} {z : Program e C} {w : Program e D}
  {a b : Gauge}

/-- Program has some presentation (no size bound). -/
@[expose] def Rep (x : Program e A) :=
  ∃ (B : Slot) (i : Op B A) (G : e.Gen B), i.Inj ∧ x = pull i (e.gen G)

theorem Rep.gen (G : e.Gen A) : (e.gen G).Rep :=
  ⟨_, _, _, .one, (pull_one _).symm⟩

theorem Rep.zero : (0 : Program e A).Rep := Rep.gen _

theorem PP.rep (h : x.PP a) : x.Rep := by
  obtain ⟨_, _, -, rfl⟩ := h; exact ⟨_, _, _, inj_inl, rfl⟩

theorem Atom.rep (h : x.Atom) : x.Rep := by
  obtain ⟨_, rfl⟩ := h; exact .gen _

private theorem tensor_le_gen (G : e.Gen C) (H : e.Gen D)
    {f : Op C A} {g : Op D B} (hf : x.push f ≤ e.gen G) (hg : y.push g ≤ e.gen H) :
    (x.ten y).push (f ⍟ g) ≤ e.gen (G.ten H) := by
  rw [push_le, ten]
  apply sSup_le
  rintro _ ⟨_, _, _, _, G', H', hi, hj, rfl, rfl, rfl⟩
  obtain ⟨p, rfl, hp⟩ := (e.witness _ _ hi _).mp hf
  obtain ⟨q, rfl, hq⟩ := (e.witness _ _ hj _).mp hg
  rw [← kron_mm, ← pull_pull]
  apply pull_mono
  rw [← push_le, e.sends]
  obtain ⟨_, hk, he⟩ := (e.sends ..).mp hp
  obtain ⟨_, hl, hh⟩ := (e.sends ..).mp hq
  exact ⟨_, e.law.layers.kron hk hl, by simp only [Layers.Gen.ten, kron_mm, he, hh]⟩

/-- Computation by any presentations. -/
theorem ten_pull_gen (G : e.Gen C) (H : e.Gen D)
    {i : Op C A} {j : Op D B} (hi : i.Inj) (hj : j.Inj) :
    (pull i (e.gen G)).ten (pull j (e.gen H)) = pull (i ⍟ j) (e.gen (G.ten H)) := by
  apply le_antisymm
  · rw [← push_le]
    exact tensor_le_gen _ _ (push_pull_le _ _) (push_pull_le _ _)
  · exact le_sSup (s:=_) (show _ from ⟨_, _, _, _, _, _, hi, hj, rfl, rfl, rfl⟩)

theorem ten_gen (G : e.Gen A) (H : e.Gen B) :
    (e.gen G).ten (e.gen H) = e.gen (G.ten H) := by
  simpa using ten_pull_gen G H .one .one

theorem ten_carry (hz : z.Rep) (hw : w.Rep)
    {f : Op C A} {g : Op D B} (hf : x.push f ≤ z) (hg : y.push g ≤ w) :
    (x.ten y).push (f ⍟ g) ≤ z.ten w := by
  obtain ⟨_, _, _, hi, rfl⟩ := hz
  obtain ⟨_, _, _, hj, rfl⟩ := hw
  rw [← push_le, push_push] at hf hg
  rw [ten_pull_gen _ _ hi hj, ← push_le, push_push, kron_mm]
  exact tensor_le_gen _ _ hf hg

theorem ten_mono {z : Program e A} {w : Program e B}
    (hz : z.Rep) (hw : w.Rep) (h : x ≤ z) (k : y ≤ w) : x.ten y ≤ z.ten w := by
  simpa using ten_carry hz hw (f:=1) (g:=1) (x:=x) (y:=y) (by simpa) (by simpa)

theorem ten_pull (hx : x.Rep) (hy : y.Rep) {k : Op A C} {l : Op B D}
    (hk : k.Inj) (hl : l.Inj) :
    (pull k x).ten (pull l y) = pull (k ⍟ l) (x.ten y) := by
  obtain ⟨_, _, _, hi, rfl⟩ := hx
  obtain ⟨_, _, _, hj, rfl⟩ := hy
  rw [pull_pull, pull_pull, ten_pull_gen _ _ (hi.mm hk) (hj.mm hl),
    ten_pull_gen _ _ hi hj, pull_pull, kron_mm]

theorem ten_change (hx : x.Rep) (hy : y.Rep) (u : BasisChange C A) (v : BasisChange D B) :
    (x.push u.mat).ten (y.push v.mat) = (x.ten y).push (u.kron v).mat := by
  rw [push_change, push_change, push_change]
  exact ten_pull hx hy u.symm.inj v.symm.inj

theorem shift_ten (hx : x.Rep) (hy : y.Rep) (s) :
    (x.shift s).ten y = (x.ten y).shift s := by
  simpa [shift] using ten_change hx hy (e.lift A s) (.refl B)

theorem ten_shift (hx : x.Rep) (hy : y.Rep) (s) :
    x.ten (y.shift s) = (x.ten y).shift s := by
  simpa [shift] using ten_change hx hy (.refl A) (e.lift B s)

theorem PP.ten (hx : x.PP a) (hy : y.PP b) : (x.ten y).PP (a * b) := by
  obtain ⟨_, _, hf, rfl⟩ := hx
  obtain ⟨_, _, hg, rfl⟩ := hy
  rw [ten_pull_gen _ _ inj_inl inj_inl]
  exact .pull_gen _ (hf.mul hg) (inj_inl.kron inj_inl)

theorem Atom.ten (hx : x.Atom) (hy : y.Atom) : (x.ten y).Atom := by
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  rw [ten_gen]
  exact .gen _

theorem Rep.ten (hx : x.Rep) (hy : y.Rep) : (x.ten y).Rep := by
  obtain ⟨_, _, _, hi, rfl⟩ := hx
  obtain ⟨_, _, _, hj, rfl⟩ := hy
  exact ⟨_, _, _, hi.kron hj, ten_pull_gen _ _ hi hj⟩

theorem push_change_iff (u : BasisChange B A) :
    x.push u.mat = y ↔ x = y.pull u.mat := by
  constructor
  · rintro rfl; exact (pull_push _ _ u.im).symm
  · rintro rfl; exact push_pull _ _ u.mi

theorem push_gen_perm (G : e.Gen A) (H : e.Gen B)
    (r : Reindex A B) (s : Reindex G.col H.col) (hs : e.Tie G.lay H.lay s)
    (hr : r.mat ℂ ◆ G.row = H.row ◆ s.mat ℂ) :
    (e.gen G).push (r.mat ℂ) = e.gen H := by
  apply le_antisymm ((e.sends ..).mpr ⟨_, hs.2, hr⟩)
  change _ ≤ push (BasisChange.perm r).mat _
  rw [push_change, ← push_le, e.sends]
  refine ⟨_, hs.1, ?_⟩
  have t := congrArg (fun z => r.symm.mat ℂ ◆ z ◆ s.symm.mat ℂ) hr
  simpa using t.symm

private theorem lift_perm (G : e.Gen C) (H : e.Gen D) (i : Op C A) (j : Op D B)
    (a : Reindex A B) (b : Reindex C D) (s : Reindex G.col H.col)
    (h : b.mat ℂ ◆ i = j ◆ a.mat ℂ) (hs : e.Tie G.lay H.lay s)
    (hb : b.mat ℂ ◆ G.row = H.row ◆ s.mat ℂ) :
    (pull i (e.gen G)).push (a.mat ℂ) = pull j (e.gen H) :=
  (push_change_iff (.perm a)).mpr (by
    rw [(push_change_iff (.perm b)).mp (push_gen_perm G H b s hs hb),
      pull_pull, pull_pull, BasisChange.perm_mat, h];rfl)

theorem ten_swap (hx : x.Rep) (hy : y.Rep) :
    (x.ten y).push ((Reindex.swap A B).mat ℂ) = y.ten x := by
  obtain ⟨_, _, G, hi, rfl⟩ := hx
  obtain ⟨_, _, H, hj, rfl⟩ := hy
  rw [ten_pull_gen _ _ hi hj, ten_pull_gen _ _ hj hi]
  exact lift_perm _ _ _ _ _ _ _ (Reindex.swap_nat ..)
    (e.law.layers.swap G.lay H.lay) (Reindex.swap_nat G.row H.row)

theorem ten_assoc (hx : x.Rep) (hy : y.Rep) (hz : z.Rep) :
    ((x.ten y).ten z).push ((Reindex.assoc A B C).mat ℂ) = x.ten (y.ten z) := by
  obtain ⟨_, _, G, hi, rfl⟩ := hx
  obtain ⟨_, _, H, hj, rfl⟩ := hy
  obtain ⟨_, _, K, hk, rfl⟩ := hz
  rw [ten_pull_gen _ _ hi hj, ten_pull_gen _ _ hj hk, ten_pull_gen _ _ (hi.kron hj) hk,
    ten_pull_gen _ _ hi (hj.kron hk)]
  exact lift_perm _ _ _ _ _ _ _ (Reindex.assoc_nat ..)
    (e.law.layers.assoc G.lay H.lay K.lay) (Reindex.assoc_nat G.row H.row K.row)

theorem ten_unitL (hx : x.Rep) :
    ((0 : Program e 1).ten x).push ((Reindex.unitL A).mat ℂ) = x := by
  obtain ⟨_, _, G, hi, rfl⟩ := hx
  rw [show (0 : Program e 1) = pull 1 (e.gen (e.base 1)) from (pull_one _).symm,
    ten_pull_gen _ _ .one hi]
  exact lift_perm _ _ _ _ _ _ _ (Reindex.unitL_nat _)
    (e.law.layers.unitL G.lay) (Reindex.unitL_nat G.row)

@[simp] theorem ten_zero_zero : (0 : Program e A).ten (0 : Program e B) = 0 := by
  change (e.gen _).ten (e.gen _) = e.gen (e.base _)
  rw [ten_gen]
  have h := push_gen_perm ((e.base A).ten (e.base B)) (e.base _) (.refl _) _
    (e.law.layers.root_prod A B) (by simp [Layers.base, Layers.Gen.ten])
  simpa using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program
