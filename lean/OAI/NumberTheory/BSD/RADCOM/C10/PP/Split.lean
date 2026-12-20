module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Desk
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cat

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I J K L : Type}

namespace Split

variable {f : I ↪ K} {g : J ↪ K}

theorem inl_inr (I J : Type) :
    Split (.inl : I ↪ I ⊕ J) (.inr : J ↪ I ⊕ J) := by
  constructor
  · intro i j; simp
  · rintro (i | j)
    · exact .inl ⟨i, rfl⟩
    · exact .inr ⟨j, rfl⟩

theorem symm (h : Split f g) : Split g f :=
  ⟨fun j i => (h.disj i j).symm, fun k => (h.cover k).symm⟩

@[elab_as_elim]
theorem eliminate (h : Split f g) {motive : K → Prop} (k : K)
    (left : ∀ i, motive (f i)) (right : ∀ j, motive (g j)) : motive k := by
  rcases h.cover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact left _
  · exact right _

def equiv (h : Split f g) : I ⊕ J ≃ K :=
  Equiv.ofBijective (stitch f g h.disj)
    ⟨(stitch f g h.disj).injective, fun k => h.eliminate k
      (fun i => ⟨.inl i, rfl⟩)
      (fun j => ⟨.inr j, rfl⟩)⟩

@[simp] theorem equiv_inl (h : Split f g) (i : I) : h.equiv (.inl i) = f i := rfl
@[simp] theorem equiv_inr (h : Split f g) (j : J) : h.equiv (.inr j) = g j := rfl

/-- Glue injections. -/
def glue (h : Split f g) (u : I ↪ L) (v : J ↪ L) (sep : Sep u v) : K ↪ L :=
  h.equiv.symm.toEmbedding.trans (stitch u v sep)

@[simp] theorem glue_left (h : Split f g) (u : I ↪ L) (v : J ↪ L) (sep : Sep u v) (i) :
    h.glue u v sep (f i) = u i := by
  change stitch u v sep (h.equiv.symm (h.equiv (.inl i))) = _
  rw [Equiv.symm_apply_apply, stitch_inl]

@[simp] theorem glue_right (h : Split f g) (u : I ↪ L) (v : J ↪ L) (sep : Sep u v) (j) :
    h.glue u v sep (g j) = v j := by
  change stitch u v sep (h.equiv.symm (h.equiv (.inr j))) = _
  rw [Equiv.symm_apply_apply, stitch_inr]

theorem orthogonal (h : Split f g) [Finite I] [Finite J] :
    QMat.select f * (QMat.select g).adj = 0 := by
  classical
  ext i j : 1
  rw [QMat.mul_adj_select_apply, QMat.select_apply, ite_eq_right (h.disj i j)]
  rfl

theorem resolution (h : Split f g) [Finite I] [Finite J] [Finite K] :
    (QMat.select f).adj * QMat.select f +
    (QMat.select g).adj * QMat.select g = 1 := by
  ext k k' : 1
  induction k using h.eliminate with
  | left i =>
    rw [← QMat.select_mul_apply, ← QMat.select_mul_apply f 1, QMat.mul_add,
      ← QMat.mul_assoc, QMat.select_mul_adj f.injective, QMat.one_mul,
      ← QMat.mul_assoc, h.orthogonal, QMat.zero_mul, add_zero, QMat.mul_one]
  | right j =>
    rw [← QMat.select_mul_apply, ← QMat.select_mul_apply g 1, QMat.mul_add,
      ← QMat.mul_assoc, h.symm.orthogonal, QMat.zero_mul, zero_add,
      ← QMat.mul_assoc, QMat.select_mul_adj g.injective, QMat.one_mul, QMat.mul_one]

theorem cov_decomp (h : Split f g) [Finite I] [Finite J] [Finite K] (A : QMat L K) :
    A.cov =
      (A * (QMat.select f).adj).cov +
      (A * (QMat.select g).adj).cov := by
  apply HMat.ext
  simp only [HMat.mat_add, HMat.mat_cov, QMat.adj_mul, QMat.adj_adj]
  calc
    _ = A * (1 : QMat K K) * A.adj := by rw [QMat.mul_one]
    _ = _ := by simp only [← h.resolution, QMat.mul_add, QMat.add_mul, QMat.mul_assoc]

end Split

variable [Finite I] {P R Q : Pins I}

/-- Splitting for concatenation. -/
def Pins.split (P R : Pins I) : PinSplit P R (P.cat R) where
  left := P.inl R
  right := P.inr R
  left_anc := rfl
  right_anc := rfl
  pin := Split.inl_inr _ _

@[simp] theorem Pins.split_left (P R : Pins I) : (P.split R).left = P.inl R := rfl
@[simp] theorem Pins.split_right (P R : Pins I) : (P.split R).right = P.inr R := rfl

namespace PinSplit

def flip (t : PinSplit P R Q) : PinSplit R P Q :=
  ⟨t.right, t.left, t.right_anc, t.left_anc, t.pin.symm⟩

theorem left_adj (t : PinSplit P R Q) : Q.mat * (QMat.select t.left.pin).adj = P.mat := by
  rw [t.left.compat, t.left_anc, select_emb_refl, QMat.adj_one, QMat.one_mul]

theorem right_adj (t : PinSplit P R Q) : Q.mat * (QMat.select t.right.pin).adj = R.mat :=
  t.flip.left_adj

theorem cov (t : PinSplit P R Q) : Q.mat.cov = P.mat.cov + R.mat.cov := by
  rw [t.pin.cov_decomp Q.mat, t.left_adj, t.right_adj]

@[simp] theorem mat_left (t : PinSplit P R Q) (i j) : Q.mat i (t.left.pin j) = P.mat i j := by
  rw [← QMat.mul_adj_select_apply, t.left_adj]

@[simp] theorem mat_right (t : PinSplit P R Q) (i j) : Q.mat i (t.right.pin j) = R.mat i j :=
  t.flip.mat_left i j

variable (t : PinSplit P R Q)
variable {Q' : Pins J} (u : PinEmb P Q') (v : PinEmb R Q')
  (ha : u.anc = v.anc) (hp : Sep u.pin v.pin)

/-- Combine two embeddings along a pin split. -/
def glue (t : PinSplit P R Q) (u : PinEmb P Q') (v : PinEmb R Q')
    (ha : u.anc = v.anc) (hp : Sep u.pin v.pin) : PinEmb Q Q' where
  anc := u.anc
  pin := t.pin.glue u.pin v.pin hp
  compat := by
    apply PinEmb.compat_iff.mpr
    constructor
    · intro i k
      induction k using t.pin.eliminate with
      | left => rw [Split.glue_left, mat_left]; exact u.mat_at ..
      | right => rw [Split.glue_right, mat_right, ha]; exact v.mat_at ..
    · intro i hi k
      induction k using t.pin.eliminate with
      | left => rw [Split.glue_left]; exact u.mat_off hi _
      | right => rw [Split.glue_right]; exact v.mat_off (ha ▸ hi) _

@[simp] theorem glue_anc : (t.glue u v ha hp).anc = u.anc := rfl

@[simp] theorem left_glue : t.left.trans (t.glue u v ha hp) = u := by
  apply PinEmb.ext
  · simp
  · ext j
    exact t.pin.glue_left _ _ hp j

@[simp] theorem right_glue : t.right.trans (t.glue u v ha hp) = v := by
  apply PinEmb.ext
  · simp [ha]
  · ext j
    exact t.pin.glue_right _ _ hp j

include t in
theorem emb_ext {a b : PinEmb Q Q'}
    (hl : t.left.trans a = t.left.trans b)
    (hr : t.right.trans a = t.right.trans b) : a = b := by
  apply PinEmb.ext
  · simpa using congrArg PinEmb.anc hl
  · ext j
    induction j using t.pin.eliminate with
    | left j => exact congrArg (fun k => k.pin j) hl
    | right j => exact congrArg (fun k => k.pin j) hr

end PinSplit

variable [Finite J] {P' R' Q' : Pins J}

/-- Installing the same pins after extending the initial pin list. -/
structure PinSplit.Square (t : PinSplit P R Q) (t' : PinSplit P' R' Q')
    (left : PinEmb P P') (full : PinEmb Q Q') where
  right : PinEmb R R'
  left_full : t.left.trans full = left.trans t'.left
  right_full : t.right.trans full = right.trans t'.right
  surj : Function.Surjective right.pin

namespace PinSplit.Square

variable {t : PinSplit P R Q} {t' : PinSplit P' R' Q'}
  {e : PinEmb P P'} {f : PinEmb Q Q'}

theorem left_anc (p : t.Square t' e f) : e.anc = f.anc := by
  simpa using congrArg PinEmb.anc p.left_full.symm

theorem right_anc (p : t.Square t' e f) : p.right.anc = f.anc := by
  simpa using congrArg PinEmb.anc p.right_full.symm

theorem full_pin_right (p : t.Square t' e f) (j) :
    f.pin (t.right.pin j) = t'.right.pin (p.right.pin j) :=
  congrArg (fun k => k.pin j) p.right_full

def restrict (p : t.Square t' e f)
    {α' : R'.J ↪ ℕ} {c' : Ctx P'} {d' : Ctx Q'} (j : t'.Pair α' c' d')
    {α : R.J ↪ ℕ} (ht : α = p.right.pin.trans α') :
    t.Pair α (c'.restrict e) (d'.restrict f) where
  toEmb := j.toEmb
  anc_surj := j.anc_surj
  comm := by
    change (e.trans c'.incl).trans j.toPinEmb = t.left.trans (f.trans d'.incl)
    rw [PinEmb.trans_assoc, j.comm, ← PinEmb.trans_assoc, ← p.left_full]
    rfl
  split := by
    change Split j.pin (t.right.pin.trans (f.pin.trans d'.incl.pin))
    constructor
    · intro i k
      change _ ≠ d'.incl.pin (f.pin (t.right.pin k))
      rw [p.full_pin_right]
      exact j.split.disj _ _
    · intro l
      rcases j.split.cover l with h | ⟨k, rfl⟩
      · exact .inl h
      obtain ⟨k, rfl⟩ := p.surj k
      refine .inr ⟨k, congrArg d'.incl.pin (p.full_pin_right k)⟩
  colors := by
    rw [ht, j.colors]
    ext k
    exact congrArg (fun z => d'.paint (d'.incl.pin z)) (p.full_pin_right k).symm

end PinSplit.Square

namespace PinSplit

/-- Square induced by embeddings of the left and right parts. -/
def cross (t : PinSplit P R Q) (t' : PinSplit P' R' Q')
    (u : PinEmb P P') (v : PinEmb R R') (ha : u.anc = v.anc) :
    PinEmb Q Q' :=
  t.glue (u.trans t'.left) (v.trans t'.right) (by simp [ha])
    (fun _ _ => t'.pin.disj _ _)

variable (t : PinSplit P R Q) (t' : PinSplit P' R' Q')
    (u : PinEmb P P') (v : PinEmb R R') (ha : u.anc = v.anc)

@[simp] theorem left_cross :
    t.left.trans (t.cross t' u v ha) = u.trans t'.left := by
  rw [cross, left_glue]

@[simp] theorem right_cross :
    t.right.trans (t.cross t' u v ha) = v.trans t'.right := by
  rw [cross, right_glue]

def squareCross (hs : Function.Surjective v.pin) :
    t.Square t' u (t.cross t' u v ha) :=
  ⟨v, left_cross .., right_cross .., hs⟩

end PinSplit

end OAI.NumberTheory.BSD.RADCOM.C10
