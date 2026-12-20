module
public import OAI.NumberTheory.BSD.C02.LA.Barrage
public import OAI.NumberTheory.BSD.C02.Compare.Path
public import OAI.NumberTheory.BSD.C02.Pair.API

/-!
# Alignment and recovered points

Fix a trial, with prices honest (from arithmetic hot prices), and a
local realization `c : Coda ..`. We compute q-prices from
single-copy energies by the preceding expansion. In particular
a funded note aligns with itself and defines a point. We translate
rearrangements of finite repeated tensors to operations on the
points.

All this also holds at any bisection depth. We take care with slot
types: the row equivalence for a bisection exists eventually, not
necessarily everywhere. We construct an actual permutation after
tensoring both sides with dummy filled rows.

Main results: `q_price`, `aligned`, `point_reindex`, `point_prod`,
`point_bisect`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.LA

open Filter
open scoped Classical RankCircuits

variable {I : Type 1} {D : Catalog Arena2}

section depiction

variable {K : Type} [Field K] [CharZero K]
variable {cv : Canvas I K} [cv.toAtmos.Air]
variable {A A' : Row I}

/-- Product in the empty-rack points. -/
abbrev tensor (c : Coda cv D) (p : c.W 1 A) (q : c.W 1 A') : c.W 1 (A*A') :=
  c.W.via (.leftUnit 1) (c.W.ten p q)

def Depicts (c : Coda cv D) (x : ∀ i, Silk Arena2 (A i → K)) (p : c.W 1 A) : Prop :=
  ∃ m : Mist cv.U K 1 A, m.val = (fun i => (x i).spit _) ∧
    c.Gen 1 m ∧ c.point 1 m = p

variable {c : Coda cv D} {x y : ∀ i, Silk Arena2 (A i → K)}
  {x' : ∀ i, Silk Arena2 (A' i → K)}
  {p q : c.W 1 A} {p' : c.W 1 A'}

lemma Depicts.eq (hx : Depicts c x p) (hy : Depicts c y q)
    (h : ∀ᶠ i in cv.U, (x i).Splice (y i)) : p = q := by
  obtain ⟨a,ha,-,rfl⟩ := hx
  obtain ⟨b,hb,-,rfl⟩ := hy
  apply c.point_match
  rw [ha,hb]
  exact h.mono fun _ hi => hi.match_spit

lemma Depicts.reindex (hx : Depicts c x p) (e : Row.Iso A A') :
    Depicts c (fun i => (x i).reindex (e i)) (c.W.perm e p) := by
  obtain ⟨a,ha,g,rfl⟩ := hx
  refine ⟨a.reindex e, ?_, g.reindex e, c.point_reindex g e⟩
  change (fun i => (a i).reindex (e i)) = _
  rw [ha]
  rfl

lemma Depicts.prod (hx : Depicts c x p) (hx' : Depicts c x' p') :
    Depicts c (fun i => (x i).kron (x' i)) (tensor c p p') := by
  obtain ⟨a,ha,g,rfl⟩ := hx
  obtain ⟨b,hb,h,rfl⟩ := hx'
  let e := Rack.Iso.leftUnit (1 : Rack D)
  refine ⟨(a.kron b).remap e.perm, ?_, (g.kron h).remap e,
    (c.point_remap (g.kron h) e).trans (congrArg _ (c.point_kron g h))⟩
  change (fun i => ((a i).kron (b i)).remap e.perm) = _
  rw [ha,hb]
  rfl

private lemma depicts_zero (c : Coda cv D) (A : Row I) :
    Depicts c (fun i => Silk.record K (A i) 0) 0 := by
  let m : Mist cv.U K 1 A :=
    ⟨fun i => (Silk.record K (A i) 0).spit _, Tiny.of_centered
      (.of_forall fun _ => Format.supp_atom ..)⟩
  let o := Mist.origin cv.U K 1 A
  have h : ∀ᶠ i in cv.U, (m i).Match (o i) := .of_forall fun _ => Silk.match_origin ..
  refine ⟨m,rfl,?_,(c.point_match 1 h).trans (c.point_origin ..)⟩
  rw [Coda.Gen, Coda.emit, c.kit.R.emit_match 1 h]
  exact c.gen_origin ..

omit [CharZero K] in
/-- Stabilize an eventual row equivalence by swapping. -/
private lemma snapshot {R S : Slot} {a : Silk Arena2 (R → K)} {b : Silk Arena2 (S → K)}
    {f : S ≃ R} (h : a.Splice (b.reindex f)) :
    ∃ e : (R × S) ≃ (R × S),
      (a.kron (Silk.record K S 0)).Splice
        (((Silk.record K R 0).kron b).reindex e) := by
  refine ⟨(Equiv.prodComm _ _).trans (Equiv.prodCongr f f.symm), ?_⟩
  apply (h.kron (Silk.splice_record_reindex K R S 0 f.symm).symm).trans
  exact ⟨.prodComm _ _, fun _ _ _ h => ⟨h.2,h.1⟩,
    fun _ => funext fun _ => mul_comm .., fun _ => add_comm ..⟩

lemma Depicts.stable (hx : Depicts c x p) (hx' : Depicts c x' p')
    (h : ∀ᶠ i in cv.U, ∃ f : A' i ≃ A i, (x i).Splice ((x' i).reindex f)) :
    ∃ e : Row.Iso (A*A') (A*A'),
      tensor c p 0 = c.W.perm e (tensor c 0 p') := by
  have ex (i) : ∃ e : (A i × A' i) ≃ (A i × A' i),
      (∃ f : A' i ≃ A i, (x i).Splice ((x' i).reindex f)) →
        ((x i).kron (Silk.record K (A' i) 0)).Splice
          (((Silk.record K (A i) 0).kron (x' i)).reindex e) := by
    by_cases he : ∃ f : A' i ≃ A i, (x i).Splice ((x' i).reindex f)
    · obtain ⟨_,hf⟩ := he
      obtain ⟨e,hf'⟩ := snapshot hf
      exact ⟨e,fun _ => hf'⟩
    · exact ⟨.refl _,fun he' => (he he').elim⟩
  choose e he using ex
  exact ⟨e,(hx.prod (depicts_zero ..)).eq
    (((depicts_zero c A).prod hx').reindex (A' := A*A') e)
    (h.mono fun i hi => he i hi)⟩

end depiction

variable {B : Bench} {R : Run B} {v : B.V} {l : Gear}
variable (T : Trial R v l I) (c : Coda T.cv D) (k : ℕ)
variable {A A' : Row ℕ+} {x y : Note v.val.1 A} {z z' : ℝ}

/-- A point obtained by playing a note (intended for funded notes).
Usually we use k=0, the full play. -/
def point (x : Note v.val.1 A) : c.W 1 (row T k A) :=
  c.point 1 (repeatStream T k x)

abbrev left (hx : x.Fits) :=
  c.kit.L.emit 1 (reprise T k hx)

abbrev right (hx : x.Fits) :=
  c.kit.R.emit 1 (reprise T k hx)

private lemma reprise_origin (A : Row ℕ+) (i : I) :
    (reprise T k (Note.fits_origin _ A) i).Match
      (Mist.origin T.uf (B.K v) 1 (row T k A) i) :=
  Format.Match.trans
    (Silk.Splice.match_spit (R := row T k A i) (Note.volley_origin ..))
    (Silk.match_origin ..)

lemma left_origin (A : Row ℕ+) :
    left T c k (Note.fits_origin _ A) = c.kit.L.P.o 1 (row T k A) :=
  (c.kit.L.emit_match 1 (.of_forall (reprise_origin T k A))).trans (c.kit.L.emit_origin ..)

lemma right_origin (A : Row ℕ+) :
    right T c k (Note.fits_origin _ A) = c.kit.R.P.o 1 (row T k A) :=
  (c.kit.R.emit_match 1 (.of_forall (reprise_origin T k A))).trans (c.kit.R.emit_origin ..)

lemma point_rep (hx : x.Fits) : point T c k x = c.rep (right T c k hx) :=
  c.point_def 1 (reprise T k hx)

lemma point_origin (A : Row ℕ+) :
    point T c k (Note.origin _ A) = 0 := by
  rw [point_rep _ _ _ (Note.fits_origin ..), right_origin]
  exact c.recov.rep_o ..

variable (hr : R.Honest)
include hr

lemma q_price (hx : x.Fits) (hy : y.Fits)
    (h : Note.Energy B.size x y z) {j : ℝ} (hj : 0 < j) :
    c.B.q j (left T c k hx) (right T c k hy) =
      ↑(((l:ℝ) ^ 2 * z / 2^k) / (2*j) : ℝ) := by
  choose P hP using fun i => hr v l (T.atIdx i)
  let f (i : I) := Note.scaledSum x y B.grid B.size l j (T.time i) (count k (T.time i).n) (P i).rate
  have eq : T.cv.reward j (reprise T k hx) (reprise T k hy) = fun i => ↑(f i) :=
    funext fun i => Note.cash_volley hx hy (hP i) _ _
  refine (c.kit.q_ordinary hj (reprise T k hx) (reprise T k hy)).trans ?_
  rw [eq, Cost.mkB_coe, Cost.stB_eq_iff, WithBot.coe_eq_coe, Cost.mk_eq_real,
      div_eq_inv_mul ((l:ℝ)^2 * z), ← mul_assoc]
  exact h.barrage B.grid l.2 hj (count_density k) T.tendsto_time P

lemma q_left (hx : x.Funded B.size z) {j : ℝ} (hj : 0 < j) :
    c.B.q j (left T c k hx.fits) (c.kit.R.P.o 1 (row T k A)) =
      ↑(((l:ℝ) ^ 2 * z / 2^k) / (2*j) : ℝ) := by
  rw [← right_origin]
  exact q_price T c k hr _ _ hx.left hj

lemma q_right (hx : x.Funded B.size z) {j : ℝ} (hj : 0 < j) :
    c.B.q j (c.kit.L.P.o 1 (row T k A)) (right T c k hx.fits) =
      ↑(((l:ℝ) ^ 2 * z / 2^k) / (2*j) : ℝ) := by
  rw [← left_origin]
  exact q_price T c k hr _ _ hx.right hj

lemma pair (hx : x.Funded B.size z) :
    c.B.Pair (left T c k hx.fits) (right T c k hx.fits) where
  left j hj := by
    rw [Bilateral.op_q, q_left T c k hr hx hj]
    exact EReal.coe_ne_top _
  right j hj := by
    rw [q_right T c k hr hx hj]
    exact EReal.coe_ne_top _
  q_zero j hj := by
    rw [q_price T c k hr _ _ hx.self hj]
    simp

variable [api : PairAPI]
include api

lemma aligned (hx : x.Funded B.size z) :
    c.B.Aligned (left T c k hx.fits) (right T c k hx.fits) :=
  c.B.effects.pair_aligned (pair T c k hr hx)

lemma depicts (hx : x.Funded B.size z) :
    Depicts c (raw T k x) (point T c k x) :=
  ⟨reprise T k hx.fits, rfl, (aligned T c k hr hx).right, rfl⟩

open HeckeWeil.AR

lemma len_point (hx : x.Funded B.size z) : len (point T c k x) = 0 := by
  have gen := (aligned T c k hr hx).right
  have tr := c.B.effects.good_trend (c.B.effects.safe_good gen.toSafe)
  rw [point_rep _ _ _ hx.fits, Coda.rep, c.recov.len_rep gen]
  apply tendsto_nhds_unique tr.tendsto_charge
  apply (tendsto_const_nhds.div_atTop
    (tendsto_id.const_mul_atTop (show (0:ℝ)<2 by norm_num))
    (a := (l:ℝ)^2*z / 2^k)).congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  rw [Bilateral.charge, q_right T c k hr hx hj, EReal.toReal_coe]
  rfl

lemma point_splice (hx : x.Funded B.size z) (hy : y.Funded B.size z')
    (h : ∀ n d t, (x n d t).Splice (y n d t)) :
    point T c k x = point T c k y :=
  (depicts T c k hr hx).eq (depicts T c k hr hy)
    (.of_forall fun _ => Note.volley_splice _ _ _ _ _ (fun _ => h ..))

abbrev rowMap (e : Row.Iso A A') : Row.Iso (row T k A) (row T k A') :=
  fun i => Equiv.piCongrRight (fun _ => e (T.time i).n)

abbrev rowZip (A A' : Row ℕ+) : Row.Iso ((row T k A)*(row T k A')) (row T k (A*A')) :=
  fun i => (Equiv.arrowProdEquivProdArrow _ (fun _ => A (T.time i).n)
    (fun _ => A' (T.time i).n)).symm

lemma point_reindex (hx : x.Funded B.size z) (e : Row.Iso A A') :
    point T c k (x.reindex e) = c.W.perm (rowMap T k e) (point T c k x) :=
  (depicts T c k hr (hx.reindex e)).eq
    ((depicts T c k hr hx).reindex (rowMap T k e))
    (.of_forall fun _ => .of_eq (Note.volley_reindex ..))

lemma point_prod {x' : Note v.val.1 A'} (hx : x.Funded B.size z) (hx' : x'.Funded B.size z') :
    point T c k (x.prod x') =
      c.W.perm (rowZip T k A A') (tensor c (point T c k x) (point T c k x')) :=
  (depicts T c k hr (hx.prod hx')).eq
    (((depicts T c k hr hx).prod (depicts T c k hr hx')).reindex (rowZip T k A A'))
    (.of_forall fun _ => Note.volley_prod ..)

lemma point_bisect (hx : x.Funded B.size z) :
    let L := row T k A
    let H := row T (k+1) A
    let q := point T c (k+1) x
    ∃ e : Row.Iso (L*(H*H)) (L*(H*H)), tensor c (point T c k x) 0 =
      c.W.perm e (tensor c 0 (tensor c q q)) := by
  have child := depicts T c (k+1) hr hx
  apply (depicts T c k hr hx).stable (child.prod child)
  filter_upwards [(Time.tendsto_n.comp T.tendsto_time).eventually
    (count_split k)] with i hi
  exact Note.volley_split B.grid B.size l (T.time i) _ x _ _ hi

end OAI.NumberTheory.BSD.C02.LA
