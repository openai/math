module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Pay
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Dial

/-!
# Low/high jet observations

One pair of dials (low : a → C, high : C → B) over a commutative ring L.
Caps for this layer are just abelian groups with an action by L. An edge has
two commuting actions x,y (a Mesh): we use x for the low and high root
intervals and y for the low leaf interval.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


structure Scope (ι L : Type) where
  w : ℕ
  /-- Effective weight -/
  e : ι → ℕ
  /-- Shortened weight -/
  k : ι → ℕ
  z : L
  low : Dial ι L
  high : Dial ι L

namespace Scope

variable {L V W : Type} [CommRing L] [AddCommGroup V] [AddCommGroup W]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : Scope ι L)

abbrev X := s.low.X
abbrev H := s.high.X
abbrev DR := s.low.D * s.high.dn

structure Good : Prop where
  low : s.low.Ok s.w s.e
  high : s.high.Ok s.w s.e
  short : ∀ i, s.k i ≤ s.e i
  eff : ∀ i, s.e i ≤ s.w
  xh : IsCoprime s.X s.H
  xz : IsCoprime s.X s.z
  hz : IsCoprime s.H s.z

structure Tate : Prop where
  w : s.w = 1
  k : ∀ i, s.k i = 1
  up : s.low.up = s.X • 1
  hi : s.high.up = s.H • 1

variable (a : Act L V) (m : Mesh L V)

def rows (G : ι → AddSubgroup V) : AddSubgroup (ι → V) where
  carrier := {x | ∀ i, x i ∈ G i}
  add_mem' h g i := add_mem (h i) (g i)
  zero_mem' _ := zero_mem _
  neg_mem' h i := neg_mem (h i)

/-- Vertex low kernel. -/
def kernel :=
  (rows (fun i => ran (a (s.X ^ s.k i)))).comap (mv a s.low.D)

/-- Edge low kernel. -/
def lo :=
  (rows (fun i => m.pair (s.X ^ s.k i) (s.X ^ s.k i))).comap (mv m.x s.DR)

/-- Crossing observation kernel (using root action only). -/
def cross :=
  (rows (fun i => ran (a (s.H ^ s.e i)))).comap (mv a s.high.D)

/-- Joint observations vanish. -/
def obs := s.lo m ⊓ s.cross m.x

abbrev inc := mv a s.low.up
abbrev up := mv a s.high.up

omit [DecidableEq ι] in
lemma mem_kernel (v) :
    v ∈ s.kernel a ↔ ∀ i, mv a s.low.D v i ∈ ran (a (s.X ^ s.k i)) :=
  Iff.rfl

omit [DecidableEq ι] in
lemma mem_lo (v) :
    v ∈ s.lo m ↔ ∀ i, mv m.x s.DR v i ∈ m.pair (s.X ^ s.k i) (s.X ^ s.k i) :=
  Iff.rfl

omit [DecidableEq ι] in
lemma mem_cross (v) :
    v ∈ s.cross a ↔ ∀ i, mv a s.high.D v i ∈ ran (a (s.H ^ s.e i)) :=
  Iff.rfl

variable {s}

lemma Good.bound (h : s.Good) (i) : s.k i ≤ s.w :=
  (h.short i).trans (h.eff i)

lemma Good.contains (h : s.Good) :
    ran (s.inc a) ≤ s.kernel a :=
  fun v hv i => ran_le a (pow_dvd_pow _ (h.short i)) (((h.low.read_iff a v).mpr hv) i)

lemma Good.kernel_tate (h : s.Good) (t : s.Tate) :
    s.kernel a = ran (s.inc a) := by
  apply le_antisymm _ (h.contains a)
  intro v hv
  refine (h.low.read_iff a v).mp fun i => ran_le a (pow_dvd_pow _ ?_) (hv i)
  exact (h.eff i).trans_eq (t.w.trans (t.k i).symm)

lemma Good.cross_eq (h : s.Good) :
    s.cross a = ran (s.up a) :=
  AddSubgroup.ext fun v => h.high.read_iff a v

lemma Good.kernel_pow (h : s.Good) {r : L} (d : s.X ^ s.w ∣ r) :
    ran (col (a r)) ≤ s.kernel a :=
  fun _ hv i => ran_le a (dvd_trans (pow_dvd_pow _ (h.bound i)) d)
    (col_range.mp (mv_mem a s.low.D hv) i)

lemma Good.lo_pow (h : s.Good) {r : L} (d : s.X ^ s.w ∣ r) :
    ran (col (m.x r)) ⊔ ran (col (m.y r)) ≤ s.lo m := by
  intro v hv i
  have := dvd_trans (pow_dvd_pow _ (h.bound i)) d
  exact m.pair_mono this this (m.mv_pair s.DR (ran_pair_col.mp hv) i)

lemma Good.read_root (h : s.Good) (v) :
    mv a s.DR (s.up a v) = col (a (s.H ^ s.w)) (mv a s.low.D v) := by
  rw [up,← mv_mul,DR,Matrix.mul_assoc,h.high.dn_up,Matrix.mul_smul,
      Matrix.mul_one,mv_smul]

lemma Good.root_obs (h : s.Good) {v} (hv : v ∈ s.kernel m.x) :
    s.up m.x v ∈ s.obs m := by
  refine ⟨fun i => m.pair_left ?_, by rw [h.cross_eq]; exact mem_ran _ _⟩
  rw [h.read_root]
  exact act_mem m.x _ (hv i)

variable {a} {b : Act L W} {f : V →+ W}

omit [DecidableEq ι] in
lemma kernel_send (hs : Sync a b f) {v} (hv : v ∈ s.kernel a) :
    col f v ∈ s.kernel b := by
  intro i
  rw [← map_mv a b f hs]
  exact hs.send (hv i)

lemma Good.kernel_reflect (h : s.Good) (hp : Pay s.z a b f)
    {v} (hv : col f v ∈ s.kernel b) : v ∈ s.kernel a := by
  rw [mem_kernel, ← map_mv a b f hp.sync] at hv
  exact fun i => hp.reflect h.xz.pow_left (hv i)

lemma Good.cross_reflect (h : s.Good) (hp : Pay s.z a b f)
    {v} (hv : col f v ∈ s.cross b) : v ∈ s.cross a := by
  rw [mem_cross, ← map_mv a b f hp.sync] at hv
  exact fun i => hp.reflect h.hz.pow_left (hv i)

end Scope

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
