module

public import OAI.NumberTheory.BSD.C02.Backup.Split
public import OAI.NumberTheory.BSD.C02.Backup.Pad
public import OAI.NumberTheory.BSD.C02.Weight
public import OAI.NumberTheory.BSD.C02.Backup.Pairs
public import OAI.NumberTheory.BSD.C02.Backup.Probe

/-!
# Binary grading and comparison scores

Body in three parts: the pointwise interface for grades, pointwise diagram
identities, and comparison sessions over all samples including spectator
invariance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Backup

open HeckeWeil.AR

variable {I : Type*} {Site : Type} {C : Catalog Site}

structure Slice (W : RowWeb I C) where
  U : Ultrafilter I
  cut (R : Rack C) {A B : Row I} :
    Row.Match U A B → Split (W R A) (W R B) (W R (A+B))
  p_eq (R) {A B} (h : Row.Match U A B) :
    (cut R h).p = Row.prop U A B
  move_add {R S : Rack C} {A B D E}
      (h : Row.Match U A B) (k : Row.Match U D E)
      (e : R.Iso S) (a : A.Iso D) (b : B.Iso E)
      (x : W R A) (y : W R B) :
    W.move e (a.sum b) ((cut R h).add x y) =
      (cut S k).add (W.move e a x) (W.move e b y)
  move_first {R S : Rack C} {A B}
      (h : Row.Match U A B) (e : R.Iso S) (x : W R (A+B)) :
    (cut S h).first (W.move e (.refl _) x) =
      W.move e (.refl _) ((cut R h).first x)
  move_last {R S : Rack C} {A B}
      (h : Row.Match U A B) (e : R.Iso S) (x : W R (A+B)) :
    (cut S h).last (W.move e (.refl _) x) =
      W.move e (.refl _) ((cut R h).last x)
  ten_add {R S : Rack C} {A B D} (h : Row.Match U B D)
      (x : W R A) (y : W S B) (z : W S D) :
    W.reindex (Row.prodSum A B D) (W.ten x ((cut S h).add y z)) =
      (cut (R*S) (h.mul_left A)).add (W.ten x y) (W.ten x z)
  ten_first {R S : Rack C} {A B D} (h : Row.Match U B D)
      (x : W R A) (y : W S (B+D)) :
    (cut (R*S) (h.mul_left A)).first
        (W.reindex (Row.prodSum A B D) (W.ten x y)) =
      W.ten x ((cut S h).first y)
  ten_last {R S : Rack C} {A B D} (h : Row.Match U B D)
      (x : W R A) (y : W S (B+D)) :
    (cut (R*S) (h.mul_left A)).last
        (W.reindex (Row.prodSum A B D) (W.ten x y)) =
      W.ten x ((cut S h).last y)

namespace Slice

variable {W : RowWeb I C} (s : Slice W)

section Pull

open Filter
open scoped Topology

variable {J : Type*} (f : I → J)

lemma pullMatch {U : Ultrafilter I} {A B : Row J}
    (h : Row.Match (U.map f) A B) : Row.Match U (A ∘ f) (B ∘ f) := by
  obtain ⟨r, hr, t⟩ := h
  exact ⟨r, hr, t.comp tendsto_map⟩

def pull : Slice (W.pull f) where
  U := s.U.map f
  cut R _ _ h := s.cut R (pullMatch f h)
  p_eq R _ _ h := (s.p_eq R (pullMatch f h)).trans
    (tendsto_nhds_unique (pullMatch f h).tendsto_prop (h.tendsto_prop.comp tendsto_map))
  move_add h k e a b x y :=
    s.move_add (pullMatch f h) (pullMatch f k) e
      (RowWeb.pullIso f a) (RowWeb.pullIso f b) x y
  move_first h e x := s.move_first (pullMatch f h) e x
  move_last h e x := s.move_last (pullMatch f h) e x
  ten_add h x y z := s.ten_add (pullMatch f h) x y z
  ten_first h x y := s.ten_first (pullMatch f h) x y
  ten_last h x y := s.ten_last (pullMatch f h) x y

end Pull

variable {R S : Rack C} {A B D E : Row I}
open RowWeb
open scoped RowWeb.Coh

lemma layout_add (h : Row.Match s.U A B)
    (e : R.Iso S) (x : W R A) (y : W R B) :
    W.move e (.refl _) ((s.cut R h).add x y) =
      (s.cut S h).add (W.move e (.refl _) x) (W.move e (.refl _) y) := by
  have a : (Row.Iso.refl A).sum (.refl B) = .refl _ := by
    funext i; apply Equiv.ext; rintro (_|_) <;> rfl
  simpa only [a] using s.move_add h h e (.refl _) (.refl _) x y

private lemma reorder (W : RowWeb I C)
    (x : W 1 A) (y : W R (B+D)) :
    W.reindex (Row.prodSum A B D) (W.ltensor x y) =
      W.move (.leftUnit R) (.refl _)
        (W.reindex (Row.prodSum A B D) (W.ten x y)) := by
  web_diagram

lemma ltensor_add (h : Row.Match s.U B D)
    (x : W 1 A) (y : W R B) (z : W R D) :
    W.reindex (Row.prodSum A B D) (W.ltensor x ((s.cut R h).add y z)) =
      (s.cut R (h.mul_left A)).add (W.ltensor x y) (W.ltensor x z) := by
  rw [reorder, s.ten_add, s.layout_add]
  rfl

lemma ltensor_first (h : Row.Match s.U B D)
    (x : W 1 A) (y : W R (B+D)) :
    (s.cut R (h.mul_left A)).first
        (W.reindex (Row.prodSum A B D) (W.ltensor x y)) =
      W.ltensor x ((s.cut R h).first y) := by
  rw [reorder, s.move_first, s.ten_first]; rfl

lemma ltensor_last (h : Row.Match s.U B D)
    (x : W 1 A) (y : W R (B+D)) :
    (s.cut R (h.mul_left A)).last
        (W.reindex (Row.prodSum A B D) (W.ltensor x y)) =
      W.ltensor x ((s.cut R h).last y) := by
  rw [reorder, s.move_last, s.ten_last]; rfl

lemma pad_add (R : Rack C) (h : Row.Match s.U A B) (x : W 1 A) (y : W 1 B) :
    W.pad R ((s.cut 1 h).add x y) = (s.cut R h).add (W.pad R x) (W.pad R y) := by
  rw [W.pad_left R x, W.pad_left R y,
    ← s.move_add (h.mul_left 1) h, ← s.ten_add h, W.pad_left]
  web_diagram
  funext i; apply Equiv.ext; rintro ⟨_, _|_⟩ <;> rfl

lemma reindex_add (h : Row.Match s.U A B) (k : Row.Match s.U D E)
    (a : A.Iso D) (b : B.Iso E) (x : W R A) (y : W R B) :
    W.reindex (a.sum b) ((s.cut R h).add x y) =
      (s.cut R k).add (W.reindex a x) (W.reindex b y) :=
  s.move_add h k _ _ _ _ _

lemma q_eq (R : Rack C) (h : Row.Match s.U A B) :
    (s.cut R h).q = Row.prop s.U B A := by
  apply add_left_cancel (a := (s.cut R h).p)
  rw [(s.cut R h).one, s.p_eq, h.prop_add]

abbrev slot (R : Rack C) (L M : Slot) :
    Split (W R L.row) (W R M.row) (W R (L+M).row) :=
  s.cut R (Row.Match.const L M)

end Slice

def share (L M : Slot) : ℝ := (Fintype.card L : ℝ) / (Fintype.card L + (Fintype.card M : ℝ))

lemma share_pos (L M : Slot) : 0 < share L M :=
  div_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (add_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos))

lemma share_add (L M : Slot) : share L M + share M L = 1 := by
  unfold share
  rw [add_comm (Fintype.card M : ℝ), ← add_div, div_self]
  exact (add_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)).ne'

lemma prop_slot (U : Ultrafilter I) (L M : Slot) :
    Row.prop U L.row M.row = share L M := by
  rw [Row.prop, (Row.Match.const L M).wt_add, Row.wt_const, Row.wt_const]
  rfl

lemma share_mul (L M N : Slot) :
    share (L*M) (L*N) = share M N := by
  simp only [share, Slot.card_mul, Nat.cast_mul]
  rw [← mul_add, mul_div_mul_left]
  exact (Nat.cast_pos.mpr Fintype.card_pos).ne'

end OAI.NumberTheory.BSD.C02.Backup

/-!
## Identities for source expressions
-/

namespace OAI.NumberTheory.BSD.C02.Backup

open HeckeWeil.AR RowWeb Assign
open scoped RowWeb.Coh

variable {I : Type*} {Site : Type} {C : Catalog Site} (W : RowWeb I C)
variable {R S : Rack C} {A B D E : Row I}

lemma move_source (e : R.Iso S) (d : D.Iso E)
    (x : W 1 A) (k : W 1 (B*D)) :
    W.move e (.prod (.refl (A*B)) d) (source W R x k) =
      source W S x (W.reindex (.prod (.refl B) d) k) := by
  unfold source
  rw [move_pad]
  apply congrArg (W.pad _)
  web_diagram

lemma move_target (e : R.Iso S) (d : D.Iso E)
    (m : W 1 A) (y : W R D) :
    W.move e (.prod (.refl A) d) (W.ltensor m y) =
      W.ltensor m (W.move e d y) := by
  rw [move_ltensor, reindex, move_refl]

lemma source_shift (R : Rack C) (x : W 1 A) (k : W 1 (B*D)) (s : ℝ) :
    source W R x (shift k s) = shift (source W R x k) s := by
  unfold source reindex
  rw [ltensor_shift, move_shift, pad_shift]

lemma reindex_pad (R : Rack C) (a : A.Iso B) (x : W 1 A) :
    W.reindex a (W.pad R x) = W.pad R (W.reindex a x) :=
  W.move_pad (.refl R) a x

/-- Add stationary spectator to the auxiliary-test input. -/
def encores (E : Row I) (k : W 1 (B*D)) : W 1 (B*(D*E)) :=
  W.reindex (Row.prodAssoc B D E) (W.ltensor k (W.o 1 E))

lemma ten_source (R S : Rack C) (E : Row I) (x : W 1 A) (k : W 1 (B*D)) :
    W.reindex (Row.prodAssoc (A*B) D E) (W.ten (source W R x k) (0 : W S E)) =
      source W (R*S) x (encores W E k) := by
  unfold source encores
  rw [← W.pad_zero S E, ten_pad_pad, reindex_pad]
  apply congrArg (W.pad _)
  web_diagram

variable {W}

/-- Sum auxiliary-test inputs along the D row of a (B*D)-layout. -/
def Slice.paste (s : Slice W) (h : Row.Match s.U D E)
    (k : W 1 (B*D)) (l : W 1 (B*E)) : W 1 (B*(D+E)) :=
  W.reindex (Row.prodSum B D E).symm ((s.cut 1 (h.mul_left B)).add k l)

lemma source_paste (s : Slice W) (R : Rack C) (h : Row.Match s.U D E)
    (x : W 1 A) (k : W 1 (B*D)) (l : W 1 (B*E)) :
    W.reindex (Row.prodSum (A*B) D E) (source W R x (s.paste h k l)) =
      (s.cut R (h.mul_left (A*B))).add (source W R x k) (source W R x l) := by
  unfold source Slice.paste
  rw [reindex_pad, ← s.pad_add]
  apply congrArg (W.pad R)
  rw [← s.reindex_add ((h.mul_left B).mul_left A), ← s.ltensor_add (h.mul_left B)]
  web_diagram
  funext i; apply Equiv.ext; rintro ⟨_, _|_⟩ <;> rfl

end OAI.NumberTheory.BSD.C02.Backup

/-!
## Comparison session

Fixed ray, test, probe. Defines scores on further targets and tests.
-/

namespace OAI.NumberTheory.BSD.C02.Backup

open HeckeWeil.AR RowWeb Assign

variable {I Ω : Type*} {Site : Type} {C : Catalog Site}
variable (W : Ω → RowWeb I C)
variable {R S : Rack C} {A B : Row I}

/-- Stability of two observables across samples; sufficient target condition
for backup. No test membership needed. -/
structure Stable (x : ∀ ω, W ω R A) : Prop where
  size_eq (ω ω' : Ω) : size (x ω) = size (x ω')
  len_eq (ω ω' : Ω) : len (x ω) = len (x ω')

section

variable {W} {x : ∀ ω, W ω R A}

lemma Stable.move (h : Stable W x) (e : R.Iso S) (a : A.Iso B) :
    Stable W (fun ω => (W ω).move e a (x ω)) where
  size_eq ω ω' := by rw [size_move, size_move, h.size_eq ω ω']
  len_eq ω ω' := by rw [len_move, len_move, h.len_eq ω ω']

lemma Stable.ten [∀ ω, (W ω).Orthogonal] {y : ∀ ω, W ω S B}
    (h : Stable W x) (k : Stable W y) :
    Stable W (fun ω => (W ω).ten (x ω) (y ω)) where
  size_eq ω ω' := by
    apply (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp
    rw [size_sq_ten, size_sq_ten, h.size_eq ω ω', k.size_eq ω ω', h.len_eq ω ω', k.len_eq ω ω']
  len_eq ω ω' := by rw [len_ten, len_ten, h.len_eq ω ω', k.len_eq ω ω']

end

/-- Test closure under heterogeneous sum on constant rows. -/
def Heterogeneous (slice : ∀ ω, Slice (W ω)) (test : TestPred W) : Prop :=
  ∀ {L M : Slot} {g : Paths W L.row} {k : Paths W M.row},
    test g → test k → test (fun ω t => ((slice ω).slot 1 L M).add (g ω t) (k ω t))

variable [∀ ω, (W ω).TrayData]

structure Session where
  slice (ω) : Slice (W ω)
  roster : Roster I
  test : TestPred W
  vow : VowPred W
  laws : TestLaws W roster test
  heterogeneous : Heterogeneous W slice test
  vowLaws : VowLaws W roster test vow
  /-- Vowed path row -/
  A : Row I
  ok : roster.allows A
  /-- Control slots -/
  K : Slot
  /-- Vowed path -/
  x : Paths W A
  c : ℝ
  x_vow : vow x c
  /-- Control test -/
  m : Paths W (A*K.row)
  m_ok : test m
  /-- Score probe -/
  p : Probe Ω

namespace Session
variable {W} (s : Session W) {D : Slot}

/-- Further test shape. -/
abbrev Aux (D : Slot) := Paths W (s.K.row * D.row)

def dir (R : Rack C) (k : s.Aux D) (ω : Ω) : ℝ → W ω R (s.A*s.K.row*D.row) :=
  fun t => source (W ω) R (s.x ω t) (k ω t)

def data (y : ∀ ω, W ω R D.row) (ω : Ω) : W ω R (s.A*s.K.row*D.row) :=
  (W ω).ltensor (s.m ω 1) (y ω)

def obs (y : ∀ ω, W ω R D.row) (k : s.Aux D) (ω : Ω) : ℝ :=
  -rayPair (s.dir R k ω) (s.data y ω)

/-- Attainable scores at a target. -/
def score (y : ∀ ω, W ω R D.row) : Set ℝ :=
  {v | ∃ k : s.Aux D, s.test k ∧ s.p.test (s.obs y k) = v}

def ref : Ω := Classical.choice s.p.old.nonempty

lemma test_zero (A : Row I) (ok : s.roster.allows A) :
    s.test (A := A) (fun _ _ => 0) := by
  simpa only [zero_mul, shift_zero] using s.laws.scalar ok 0

lemma aux_ok (D : Slot) : s.roster.allows (s.K.row * D.row) := s.roster.slot (s.K * D)

lemma score_nonempty (y : ∀ ω, W ω R D.row) : (s.score y).Nonempty :=
  ⟨_, _, s.test_zero _ (s.aux_ok D), rfl⟩

lemma data_stable [∀ ω, (W ω).Orthogonal] {y : ∀ ω, W ω R D.row} (hy : Stable W y) :
    Stable W (s.data y) := by
  have ok := s.roster.mul s.ok (s.roster.slot s.K)
  have v := s.vowLaws.of_test ok s.m_ok
  have hm : Stable W (fun ω => s.m ω 1) :=
    ⟨fun ω ω' => s.vowLaws.size_eq ok v ω ω' 1,
      fun ω ω' => s.vowLaws.len_eq ok v ω ω' 1⟩
  exact (hm.ten hy).move _ _

def raw (k : s.Aux D) : Paths W (s.A * (s.K.row * D.row)) :=
  fun ω t => (W ω).ltensor (s.x ω t) (k ω t)

lemma raw_ok (D : Slot) : s.roster.allows (s.A * (s.K.row * D.row)) :=
  s.roster.mul s.ok (s.aux_ok D)

lemma raw_vow {k : s.Aux D} (hk : s.test k) : s.vow (s.raw k) s.c := by
  have h := s.vowLaws.tensor s.ok (s.aux_ok D) s.x_vow
    (s.vowLaws.of_test (s.aux_ok D) hk)
  rwa [add_zero] at h

lemma dir_eq (R : Rack C) (k : s.Aux D) (ω : Ω) (t : ℝ) :
    s.dir R k ω t =
      (W ω).pad R ((W ω).move (.refl _)
        (Row.prodAssoc s.A s.K.row D.row).symm (s.raw k ω t)) := rfl

def ray (R : Rack C) {k : s.Aux D} (hk : s.test k) (ω : Ω) :
    Tits (W ω R (s.A*s.K.row*D.row)) where
  path := s.dir R k ω
  isRay := (W ω).isRay_pad _ ((W ω).isRay_move _ _
    (s.vowLaws.isRay (s.raw_ok D) (s.raw_vow hk) ω))
  nonpos t ht := by
    rw [dir_eq, s.vowLaws.nonpos (s.raw_ok D) (s.raw_vow hk) ω t ht, move_zero, pad_zero]

lemma dir_stable (R : Rack C) {k : s.Aux D} (hk : s.test k) (t : ℝ) :
    Stable W (fun ω => s.dir R k ω t) where
  size_eq ω ω' := by
    simp only [dir_eq, size_pad, size_move]
    exact s.vowLaws.size_eq (s.raw_ok D) (s.raw_vow hk) ω ω' t
  len_eq ω ω' := by
    simp only [dir_eq, len_pad, len_move]
    exact s.vowLaws.len_eq (s.raw_ok D) (s.raw_vow hk) ω ω' t

private lemma clip_pad_move (U : RowWeb I C) (R : Rack C) (a : A.Iso B)
    (x : U 1 A) (l u : ℝ) :
    clip (U.pad R (U.move (.refl _) a x)) l u =
      U.pad R (U.move (.refl _) a (clip x l u)) := by
  simp only [clip, anchor, move_sup, move_inf, move_shift, move_zero, pad_sup, pad_inf, pad_shift,
    pad_zero]

lemma dir_tight (R : Rack C) {k : s.Aux D} (hk : s.test k) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ ω, ∀ t : ℝ, 0 < t →
      dist (s.dir R k ω t) (clip (s.dir R k ω t) (-(M*t)) (M*t)) ≤ ε * t := by
  obtain ⟨M, hM, h⟩ := s.vowLaws.tight (s.raw_ok D) (s.raw_vow hk) ε hε
  refine ⟨M, hM, fun ω t ht => ?_⟩
  rw [dir_eq, clip_pad_move, dist_pad, dist_move]
  exact h ω t ht

lemma obs_bounded [∀ ω, (W ω).Orthogonal]
    {y : ∀ ω, W ω R D.row} (hy : Stable W y) {k : s.Aux D} (hk : s.test k) :
    RankCircuits.Mean.Bounded (s.obs y k) := by
  refine ⟨size (s.dir R k s.ref 1) * size (s.data y s.ref), fun ω => ?_⟩
  rw [obs, abs_neg, (s.dir_stable R hk 1).size_eq s.ref ω, (s.data_stable hy).size_eq s.ref ω]
  exact abs_rayPair (s.ray R hk ω) _

lemma obs_close {y z : ∀ ω, W ω R D.row} {k : s.Aux D} (hk : s.test k)
    (δ : ℝ) (h : ∀ ω, dist (y ω) (z ω) ≤ δ) :
    s.p.test (s.obs y k) - s.p.test (s.obs z k) ≤ 2 * (size (s.dir R k s.ref 1) * δ) := by
  refine s.p.test_sub_le _ _ _ (fun ω => ?_)
  rw [(s.dir_stable R hk 1).size_eq s.ref ω, obs, obs, ← neg_sub', abs_neg]
  exact (abs_rayPair_sub (s.ray R hk ω) _ _).trans
    (mul_le_mul_of_nonneg_left (by rw [data, data, dist_ltensor_l]; exact h ω) (size_nonneg _))

lemma score_move {E : Slot} (e : R.Iso S) (d : Row.Iso D.row E.row)
    (y : ∀ ω, W ω R D.row) :
    s.score y ⊆ s.score (fun ω => (W ω).move e d (y ω)) := by
  rintro _ ⟨k, hk, rfl⟩
  let a : Row.Iso (s.K.row*D.row) (s.K.row*E.row) := .prod (.refl _) d
  refine ⟨_, s.laws.reindex (s.aux_ok D) (s.aux_ok E) a hk, ?_⟩
  refine congrArg _ (funext (fun ω => ?_))
  unfold obs dir data a
  simp only [← move_source (W ω) e d, ← move_target, rayPair_move]

lemma score_move_rev {E : Slot} (e : R.Iso S) (d : Row.Iso D.row E.row)
    (y : ∀ ω, W ω R D.row) :
    s.score (fun ω => (W ω).move e d (y ω)) ⊆ s.score y := by
  simpa only [move_symm_move] using
    s.score_move e.symm d.symm (fun ω => (W ω).move e d (y ω))

variable [∀ ω, (W ω).Orthogonal] {E : Slot}

omit [∀ ω, (W ω).Orthogonal] in
lemma test_encores (E : Slot) {k : s.Aux D} (hk : s.test k) :
    s.test (fun ω t => encores (W ω) E.row (k ω t)) :=
  s.laws.reindex (s.roster.mul (s.aux_ok D) (s.roster.slot E)) (s.aux_ok (D*E)) _
    (s.laws.tensor (s.aux_ok D) (s.roster.slot E) hk (s.test_zero _ (s.roster.slot E)))

lemma score_enlarge_right (y : ∀ ω, W ω R D.row) {z : ∀ ω, W ω S E.row} (hz : Stable W z) :
    s.score y ⊆ s.score (D := D * E) (fun ω => (W ω).ten (y ω) (z ω)) := by
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨_, s.test_encores E hk, s.p.test_eq (-(len (s.dir R k s.ref 1) * len (z s.ref)))
    (fun ω => ?_)⟩
  rw [(s.dir_stable R hk 1).len_eq s.ref ω, hz.len_eq s.ref ω]
  unfold obs dir data
  simp only [← ten_source, ← ltensor_ten_assoc, reindex, rayPair_move, ← neg_add]
  exact congrArg Neg.neg ((W ω).rayPair_ten_zero (s.ray R hk ω) (s.data y ω) (z ω))

lemma score_enlarge_left {y : ∀ ω, W ω R D.row} (hy : Stable W y)
    (z : ∀ ω, W ω S E.row) :
    s.score z ⊆ s.score (D := D * E) (fun ω => (W ω).ten (y ω) (z ω)) := by
  refine (s.score_enlarge_right z hy).trans ?_
  simpa only [move_swap] using s.score_move (D := E * D) (E := D * E) (.swap ..)
    (Row.prodComm E.row D.row) (fun ω => (W ω).ten (z ω) (y ω))

end Session
end OAI.NumberTheory.BSD.C02.Backup
