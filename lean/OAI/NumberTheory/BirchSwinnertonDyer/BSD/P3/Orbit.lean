module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Residue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WindowActions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Residue.Residue


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set TopologicalSpace

namespace BSD.P3
open P2 Common.Hodge

variable {p : Nat.Primes} {R S : Type*} [Ring R] [Ring S]

namespace WindowActions

def residue (A : WindowActions p R) : Wk0 p →+* R :=
  A.t.comp (algebraMap _ _)

lemma residue_teich (A : WindowActions p R) (x : k0 p) :
    A.residue (WittVector.teichmuller p x) =
      A.t (AInf.teich (algebraMap _ _ x)) := by
  rw [AInf.teich_wk0]; rfl

lemma map_residue (A : WindowActions p R) (f : R →+* S) :
    (A.map f).residue = f.comp A.residue := rfl

/-- Event cutting out a time set and place set. -/
def band (A : WindowActions p R) (B : Set ℝ) (s : Clopens (PhasePlace p)) : R :=
  A.time B * A.place s

lemma map_band (A : WindowActions p R) (f : R →+* S) (B s) :
    (A.map f).band B s = f (A.band B s) := by simp [band]

structure Joint (X Y : WindowActions p R) : Prop where
  left : X.Laws
  right : Y.Laws
  commute (i j) : Commute (X.eval i) (Y.eval j)

variable {X Y : WindowActions p R}

lemma Joint.symm (h : X.Joint Y) : Y.Joint X :=
  ⟨h.right, h.left, fun _ _ => (h.commute ..).symm⟩

lemma Joint.map (h : X.Joint Y) (f : R →+* S) : (X.map f).Joint (Y.map f) :=
  ⟨h.left.map _, h.right.map _, fun i j => by simpa using (h.commute i j).map f⟩

/-- Commutes with all window operators. -/
def Clear (X : WindowActions p R) (z : R) : Prop :=
  ∀ i, Commute z (X.eval i)

namespace Clear
variable {a b : R}

lemma zero : X.Clear 0 := fun _ => Commute.zero_left _

lemma one : X.Clear 1 := fun _ => Commute.one_left _

lemma mul (ha : X.Clear a) (hb : X.Clear b) : X.Clear (a * b) :=
  fun _ => (ha _).mul_left (hb _)

lemma add (ha : X.Clear a) (hb : X.Clear b) : X.Clear (a + b) :=
  fun _ => (ha _).add_left (hb _)

lemma sub (ha : X.Clear a) (hb : X.Clear b) : X.Clear (a - b) :=
  fun _ => (ha _).sub_left (hb _)

lemma pow (ha : X.Clear a) (n : ℕ) : X.Clear (a ^ n) :=
  fun _ => (ha _).pow_left _

lemma map (ha : X.Clear a) (f : R →+* S) : (X.map f).Clear (f a) :=
  fun i => by simpa using (ha i).map f

variable (ha : X.Clear a)
include ha

lemma t (b) : Commute a (X.t b) := ha (.t b)

lemma residue (b) : Commute a (X.residue b) := ha.t _

lemma time (B) : Commute a (X.time B) := ha (.time B)

lemma place (s) : Commute a (X.place s) := ha (.place s)

lemma band (B s) : Commute a (X.band B s) :=
  (ha.time _).mul_right (ha.place _)

lemma repl (u b I) : Commute a (X.marker.repl u b I) := ha (.repl u b I)

lemma tay (u b d) : Commute a (X.marker.tay u b d) := ha.repl ..

lemma proj (u I) : Commute a (X.marker.proj u I) := ha (.proj u I)

end Clear

namespace Laws
variable (h : X.Laws)
include h

lemma clear_t (b) : X.Clear (X.t b) := h.t_comm _

lemma clear_residue (b) : X.Clear (X.residue b) := h.clear_t _

lemma clear_time (B) : X.Clear (X.time B) := h.time_comm _

lemma clear_place (s) : X.Clear (X.place s) := h.place_comm _

lemma clear_band (B s) : X.Clear (X.band B s) :=
  (h.clear_time _).mul (h.clear_place _)

lemma band_idem (B s) : IsIdempotentElem (X.band B s) :=
  .mul_of_commute (h.time_place ..) (X.time.idempotent _) (h.place_idem _)

end Laws

namespace Joint
variable (h : X.Joint Y)
include h

lemma clear (i) : Y.Clear (X.eval i) := h.commute _

lemma clear_t (b) : Y.Clear (X.t b) := h.clear (.t _)

lemma clear_residue (b) : Y.Clear (X.residue b) := h.clear_t _

lemma clear_time (B) : Y.Clear (X.time B) := h.clear (.time _)

lemma clear_place (s) : Y.Clear (X.place s) := h.clear (.place _)

lemma clear_band (B s) : Y.Clear (X.band B s) :=
  (h.clear_time _).mul (h.clear_place _)

lemma clear_repl (u b I) : Y.Clear (X.marker.repl u b I) := h.clear (.repl ..)

lemma clear_tay (u b d) : Y.Clear (X.marker.tay u b d) := h.clear_repl _ _ _

lemma clear_proj (u I) : Y.Clear (X.marker.proj u I) := h.clear (.proj ..)

lemma residue_comm (a b) : Commute (X.residue a) (Y.residue b) :=
  (h.clear_residue a).residue b

end Joint
end WindowActions

/-- A finite joint location test. -/
@[ext]
structure OrbitTest (p : Nat.Primes) where
  Bx : Set ℝ
  By : Set ℝ
  sx : Clopens (PhasePlace p)
  sy : Clopens (PhasePlace p)
  tests : Finset (k0 p × k0 p)

namespace OrbitTest
variable (t : OrbitTest p) (X Y : WindowActions p R)

def bands : R := X.band t.Bx t.sx * Y.band t.By t.sy

def eval : R := Residue.tests X.residue Y.residue t.tests * t.bands X Y

/-- Exact orbital relation allowed by this test. Use the continuous
place-section g_w (`w.transport`). We (arbitrarily) fix y's absolute
residue reference to be in this section; x's then uses g_x τ⁻¹. -/
def Hits (labels : Set TimeAxis) : Prop :=
  ∃ tx ∈ closure (t.Bx ∩ Ico 0 (Phase.period p)),
    ∃ ty ∈ closure (t.By ∩ Ico 0 (Phase.period p)),
    ∃ wx ∈ t.sx, ∃ wy ∈ t.sy, ∃ τ : Gp p, (∀ z ∈ t.tests, τ • z.1 = z.2) ∧
    ∃ label ∈ labels, Phase.of p ⟨tx, wx.transport * (ratPlace p).loc τ⁻¹⟩ =
      label • Phase.of p ⟨ty, wy.transport⟩

lemma map_bands (f : R →+* S) :
    f (t.bands X Y) = t.bands (X.map f) (Y.map f) := by
  simp [bands, WindowActions.map_band]

lemma map_eval (f : R →+* S) :
    f (t.eval X Y) = t.eval (X.map f) (Y.map f) := by
  rw [eval, eval, map_mul, map_bands, Residue.tests, Residue.pair_map]
  rfl

variable {X Y}

lemma commute_eval {a : R} (hx : X.Clear a) (hy : Y.Clear a) : Commute a (t.eval X Y) :=
  (Residue.commute_pair _ _ hx.residue hy.residue _).mul_right
    ((hx.band ..).mul_right (hy.band ..))

variable (h : X.Joint Y)
include h

lemma clear_bands_left : X.Clear (t.bands X Y) :=
  (h.left.clear_band _ _).mul (h.symm.clear_band _ _)

lemma clear_bands_right : Y.Clear (t.bands X Y) :=
  (h.clear_band _ _).mul (h.right.clear_band _ _)

lemma clear_left : X.Clear (t.eval X Y) := by
  refine WindowActions.Clear.mul ?_ (t.clear_bands_left h)
  intro i
  exact (Residue.commute_pair _ _ (fun _ => (h.left.clear_residue _ i).symm)
    (h.clear i).residue _).symm

lemma clear_right : Y.Clear (t.eval X Y) := by
  refine WindowActions.Clear.mul ?_ (t.clear_bands_right h)
  intro i
  exact (Residue.commute_pair _ _ (h.symm.clear i).residue
    (fun _ => (h.right.clear_residue _ i).symm) _).symm

lemma bands_idem : IsIdempotentElem (t.bands X Y) :=
  .mul_of_commute ((h.clear_band _ _).band ..)
    (h.left.band_idem ..) (h.right.band_idem ..)

lemma idem : IsIdempotentElem (t.eval X Y) :=
  letI := ZMod.algebra (k0 p) p
  .mul_of_commute
    (Residue.commute_pair _ _ (t.clear_bands_left h).residue (t.clear_bands_right h).residue _).symm
    (Residue.tests_idem h.residue_comm _)
    (t.bands_idem h)

omit h in
private lemma fix_mul {a b : R} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (c : Commute a b) (z : R) :
    a * b * z = z ↔ a * z = z ∧ b * z = z := by
  constructor
  · intro e
    rw [← e]
    constructor
    · rw [← mul_assoc, ← mul_assoc, ha.eq]
    · rw [c.eq, ← mul_assoc, ← mul_assoc, hb.eq]
  · rintro ⟨h,h'⟩
    rw [mul_assoc, h', h]

lemma eval_mul_iff (z : R) :
    t.eval X Y * z = z ↔
    (∀ r s, (r,s) ∈ t.tests →
      X.residue (WittVector.teichmuller p r) * z = Y.residue (WittVector.teichmuller p s) * z) ∧
    (X.time t.Bx * z = z ∧ X.place t.sx * z = z) ∧
    (Y.time t.By * z = z ∧ Y.place t.sy * z = z) := by
  let := ZMod.algebra (k0 p) p
  rw [eval, fix_mul (Residue.tests_idem h.residue_comm _) (t.bands_idem h),
    Residue.tests_mul_iff h.residue_comm]
  · rw [bands, fix_mul (h.left.band_idem ..) (h.right.band_idem ..)
      ((h.clear_band _ _).band ..), WindowActions.band, WindowActions.band,
      fix_mul (X.time.idempotent _) (h.left.place_idem _) (h.left.time_place ..),
      fix_mul (Y.time.idempotent _) (h.right.place_idem _) (h.right.time_place ..)]
  · exact (Residue.commute_pair _ _ (t.clear_bands_left h).residue
      (t.clear_bands_right h).residue _).symm

end OrbitTest

namespace WindowActions
variable {X Y : WindowActions p R}
variable {X' Y' : WindowActions p S} {r : R → S → Prop}

lemma Rel.residue (h : X.Rel X' r) (a) : r (X.residue a) (X'.residue a) :=
  h.t _

lemma Rel.test (h : X.Rel X' r) (k : Y.Rel Y' r)
    (zero : r 0 0) (add : ∀ {a b c d}, r a b → r c d → r (a+c) (b+d))
    (mul : ∀ {a b c d}, r a b → r c d → r (a*c) (b*d))
    (t : OrbitTest p) : r (t.eval X Y) (t.eval X' Y') :=
  mul (Residue.relation_pair _ _ _ _ _ zero add mul h.residue k.residue _)
    (mul (mul (h.time _) (h.place _)) (mul (k.time _) (k.place _)))

/-- Phase support on a labelled orbit, detected with finite tests. -/
def Orbit (X Y : WindowActions p R) (labels : Set TimeAxis) : Prop :=
  ∀ t : OrbitTest p, t.eval X Y ≠ 0 → t.Hits labels

lemma Orbit.map {labels : Set TimeAxis} (h : X.Orbit Y labels) (f : R →+* S) :
    (X.map f).Orbit (Y.map f) labels :=
  fun t ht => h t fun e => ht (by rw [← t.map_eval, e, map_zero])

end WindowActions
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
