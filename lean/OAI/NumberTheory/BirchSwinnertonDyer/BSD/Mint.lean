module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BoxOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Spec.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankAdd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Complete


@[expose] public section
noncomputable section

/-!
## Uniformity helpers for constructing packing matrices
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Pack
open Log _root_.CategoryTheory CategoryTheory

variable {R : Type*} [Ring R] {I : Type}

structure Stream (L : Plot R) (S : I → Subring R) (x : I → R) : Prop where
  tame : L.Tame (.basic 0) x
  mem (i) : x i ∈ S i

structure Flow (L : Plot R) (S : I → Subring R) {m n : I → Log.Shape}
    (x : ∀ i, Matrix (m i) (n i) R) : Prop where
  good : L.Good (.basic 0) x
  mem (i a b) : x i a b ∈ S i

abbrev Bounded (m : I → Log.Shape) := (Budget.basic 0).Fits m

variable {L : Plot R} {S : I → Subring R} {m n k : I → Log.Shape}
  {x : ∀ i, Matrix (m i) (n i) R}

lemma Bounded.embed (h : Bounded m) :
    ∃ d : ℕ, Nonempty (∀ i, (m i) ↪ Fin (d+1)) := by
  obtain ⟨P,hP⟩ := ((Budget.basic _).moderate h).bound
  obtain ⟨d,hd⟩ := exists_nat_gt (Real.exp (P.eval 1))
  refine ⟨d,⟨fun i => (Function.Embedding.nonempty_of_card_le ?_).some⟩⟩
  rw [Fintype.card_fin]
  apply Nat.le_succ_of_le
  rw [← Nat.cast_le (α := ℝ)]
  apply le_trans _ hd.le
  simpa [Budget.basic_u] using hP i

lemma Stream.enlarge {y} (h : Stream L S y) {T} (le : S ≤ T) :
    Stream L T y :=
  ⟨h.tame,fun i => le i (h.mem i)⟩

lemma Stream.choose {α : Type*} [Finite α] {y : α → I → R}
    (h : ∀ a, Stream L S (y a)) (f : I → α) :
    Stream L S (fun i => y (f i) i) := by
  refine ⟨.cover (fun a => {i | f i = a}) (fun _ => ⟨_,rfl⟩) ?_, fun i => (h _).mem i⟩
  intro a
  exact ((h a).tame.comp _).congr fun i => by rw [show f i = a from i.2]

lemma Stream.comp {y} (h : Stream L S y) {J : Type} (r : J → I) :
    Stream L (fun j => S (r j)) (fun j => y (r j)) :=
  ⟨h.tame.comp r, fun _ => h.mem _⟩

namespace Flow

lemma bit (hm : Bounded m) (hn : Bounded n) (h : ∀ i a b, x i a b = 0 ∨ x i a b = 1) :
    Flow L S x := by
  refine ⟨.bit hm hn h, fun i a b => ?_⟩
  rcases h i a b with h | h <;> rw [h]
  · exact (S i).zero_mem
  · exact (S i).one_mem

lemma test (hm : Bounded m) (hn : Bounded n)
    (h : ∀ {J : Type} (r : J → I) (a : ∀ j, m (r j)) (b : ∀ j, n (r j)),
      Stream L (fun j => S (r j)) (fun j => x (r j) (a j) (b j))) :
    Flow L S x :=
  ⟨.test hm hn (fun r a b => (h r a b).tame),
    fun i a b => (h (fun _ : Unit => i) (fun _ => a) (fun _ => b)).mem ()⟩

lemma comp (h : Flow L S x) {J : Type} (r : J → I) :
    Flow L (fun j => S (r j)) (m := m ∘ r) (n := n ∘ r) (fun j => x (r j)) :=
  ⟨h.good.comp r,fun _ => h.mem _⟩

lemma enlarge (h : Flow L S x) {T} (le : S ≤ T) :
    Flow L T x :=
  ⟨h.good,fun i a b => le i (h.mem i a b)⟩

lemma entry (h : Flow L S x) (a : ∀ i, m i) (b : ∀ i, n i) :
    Stream L S (fun i => x i (a i) (b i)) :=
  ⟨h.good.entry a b, fun i => h.mem i _ _⟩

lemma mul {y : ∀ i, Matrix (n i) (k i) R} (h : Flow L S x) (hy : Flow L S y) :
    Flow L S (m := m) (n := k) (fun i => x i * y i) := by
  refine ⟨h.good.mul hy.good, fun i a b => ?_⟩
  rw [Matrix.mul_apply]
  exact (S i).sum_mem fun _ _ => (S i).mul_mem (h.mem ..) (hy.mem ..)

lemma one (hm : Bounded m) : Flow L S (m := m) (n := m) (fun _ => 1) :=
  bit hm hm fun _ _ _ => by rw [Matrix.one_apply]; split <;> simp

lemma smul {c} (h : Flow L S x) (hc : Stream L S c) :
    Flow L S (m := m) (n := n) (fun i => c i • x i) :=
  ⟨.test h.good.row h.good.col (fun r a b => (hc.tame.comp r).mul ((h.good.comp r).entry a b)),
    fun i a b => (S i).mul_mem (hc.mem i) (h.mem i a b)⟩

variable {X Y : I → Raw R} {f : ∀ i, X i ⟶ Y i}

lemma shows (h : Flow L S (VP.matrices f)) : L.Shows (.basic 0) S f :=
  ⟨h.mem,h.good⟩

lemma obj (h : Flow L S (VP.pmatrix X)) : L.ShowsObj (.basic 0) S X :=
  ⟨h.mem,h.good⟩

end Flow

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Shows.flow {X Y : I → Raw R} {f : ∀ i, X i ⟶ Y i}
    (h : L.Shows (.basic 0) S f) :
    Flow L S (VP.matrices f) :=
  ⟨h.good,h.over⟩

end BSD.P4.Pack

/-!
## Splitting a scalar wire into equal parts

Simple consequence of the binary law for pole sections.
-/

namespace BSD.P4.Pack
open _root_.CategoryTheory CategoryTheory Limits

variable {R S : Type*} [Ring R] [Ring S]

/-- Matrix units. -/
structure Grid (n : ℕ) (R : Type*) [Ring R] where
  u : Fin n → Fin n → R
  mul (i j k l) : u i j * u k l = if j = k then u i l else 0
  sum : ∑ i, u i i = 1

variable {n : ℕ}

def Grid.map (g : Grid n R) (f : R →+* S) : Grid n S where
  u i j := f (g.u i j)
  mul i j k l := by rw [← map_mul, g.mul]; split <;> simp
  sum := by rw [← map_sum,g.sum,map_one]

variable {C : Type*} [Category* C] [Preadditive C]

structure Copies (n : ℕ) (X Y : C) where
  i : Fin n → (X ⟶ Y)
  p : Fin n → (Y ⟶ X)
  ip (a b) : i a ≫ p b = if a=b then 𝟙 _ else 0
  sum : ∑ a, p a ≫ i a = 𝟙 _

variable {X Y Z : C}

namespace Copies

def grid (d : Copies n X Y) : Grid n (End Y) where
  u a b := d.p b ≫ d.i a
  mul i j k l := by
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc, ← Category.assoc (d.i _), d.ip]
    by_cases h : j = k <;> simp [h, Ne.symm]
  sum := d.sum

open P2 Rect

def move (d : Copies n X Y) (e : Y ≅ Z) : Copies n X Z where
  i a := d.i a ≫ e.hom
  p a := e.inv ≫ d.p a
  ip a b := by simp [d.ip]
  sum := by
    simpa [Preadditive.sum_comp,Preadditive.comp_sum] using
      congrArg (fun f => e.inv ≫ f ≫ e.hom) d.sum

def step (d : Copies n X Y) {i : X ⟶ Z} {j : Y ⟶ Z} (h : Duo i j) :
    Copies (n+1) X Z where
  i := Fin.cases i (fun a => d.i a ≫ j)
  p := Fin.cases h.fst (fun a => h.snd ≫ d.p a)
  ip := by
    intro a b
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [d.ip]
    exact fun e => (Fin.succ_ne_zero _ e.symm).elim
  sum := by
    rw [Fin.sum_univ_succ]
    suffices h.fst ≫ i + h.snd ≫ (∑ a, d.p a ≫ d.i a) ≫ j = 𝟙 _ by
      simpa [Preadditive.sum_comp,Preadditive.comp_sum] using this
    rw [d.sum,Category.id_comp]
    exact h.sums.total

attribute [local instance 2000] Preorder.smallCategory

variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Flexible P] {V : P ⥤ C}

lemma exists_of_mass (h : Binary (0:ℝ) V) {p r : P} (hp : 0 ≤ p) (hm : 0 ≤ mass p)
    (he : mass r = (n : ℝ)*mass p) : Nonempty (Copies n (V.obj p) (V.obj r)) := by
  induction n generalizing r with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, (h.zero _ (by simp [he])).eq_of_src ..⟩
  | succ n ih =>
    obtain ⟨q,hq,w⟩ := fresh hp (mul_nonneg (Nat.cast_nonneg n) hm)
    obtain ⟨d⟩ := ih w
    refine ⟨(d.step (h.duo ⟨hq,hq.sup_eq_add⟩ (by simp))).move (h.iso_nonneg ?_ ?_).some⟩
    · rw [map_add,w]; positivity
    · rw [map_add,w,he,Nat.cast_succ]; ring

lemma exists_part (h : Binary (0:ℝ) V) {r : P} (hr : 0 ≤ mass r) (hn : 0 < n)
    (e : Y ≅ V.obj r) :
    ∃ p : P, 0 ≤ p ∧ mass p = mass r / n ∧ Nonempty (Copies n (V.obj p) Y) := by
  have hw := div_nonneg hr (Nat.cast_nonneg n)
  obtain ⟨p,hp,w⟩ := fresh (le_refl (0:P)) hw
  obtain ⟨d⟩ := exists_of_mass (r := r) (n := n) h hp.right (w.symm ▸ hw)
    (by rw [w,mul_div_cancel₀ _ (by positivity)])
  exact ⟨p,hp.right,w,⟨d.move e.symm⟩⟩

end Copies
end BSD.P4.Pack

/-!
## The success coin from a projective and auxiliary matrix units
-/

namespace BSD.P4.Pack
open Log _root_.CategoryTheory CategoryTheory

variable {R : Type*} [Ring R] {d : ℕ} [NeZero d]

/-- Uniform row scaling. -/
abbrev Slides {m n : Type*} (a : R) (M : Matrix m n R) (b : R) :=
  Slide (fun _ => a) M (fun _ => b)

lemma Slides.pass {m n k : Type*} [Fintype n] {a b : R} {M : Matrix m n R}
    (h : Slides a M b) (N : Matrix n k R) :
    a • (M * N) = M * (b • N) :=
  Slide.through h N

lemma Slides.one {m : Type*} [DecidableEq m] {a : R} :
    Slides a (1 : Matrix m m R) a := Slide.one

lemma Slides.kron {m n k l : Log.Shape} {a b c : R}
    {C : Matrix m n R} {D : Matrix k l R}
    (h : Slides a C b) (g : Slides b D c) :
    Slides a (mkron C D) c := by
  intro i j
  rw [mkron_apply, ←mul_assoc,h,mul_assoc,g,←mul_assoc]

structure Coin (d : ℕ) (X : Raw R) where
  g : Grid d R
  f : X.shape ↪ Fin d
  comm (i j) : Slides (g.u i j) X.proj (g.u i j)

namespace Coin

variable {X : Raw R} (c : Coin d X)

def row : Matrix (1 : Log.Shape) X.shape R := Matrix.of fun _ j => c.g.u (c.f j) 0
def col : Matrix X.shape (1 : Log.Shape) R := Matrix.of fun i _ => c.g.u 0 (c.f i)

def enc : X ⟶ Raw.unit _ :=
  Raw.hom (c.row * X.proj)
    (by rw [Matrix.mul_assoc,X.proj_idem]) (Matrix.one_mul _)

def dec : Raw.unit _ ⟶ X :=
  Raw.hom (X.proj * c.col)
    (Matrix.mul_one _) (by rw [← Matrix.mul_assoc,X.proj_idem])

def b : R := (c.enc.matrix * c.dec.matrix) () ()

def y : R := c.g.u 0 0

lemma y_idem : c.y * c.y = c.y := by rw [y,c.g.mul,ite_eq_left rfl]
lemma y_slide : Slides c.y X.proj c.y := c.comm _ _

lemma col_row : c.col * c.row = c.y • (1 : Matrix X.shape X.shape R) := by
  ext i j
  let : Unique (1 : Log.Shape) := inferInstanceAs (Unique Unit)
  rw [Matrix.mul_apply,Fintype.sum_unique]
  simp [row,col,c.g.mul,c.f.injective.eq_iff,Matrix.one_apply,y]

lemma dec_enc : c.dec.matrix * c.enc.matrix = c.y • X.proj := by
  change (X.proj * c.col) * (c.row * X.proj) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc c.col,c.col_row,Matrix.smul_mul,Matrix.one_mul,
    ← c.y_slide.pass,X.proj_idem]

lemma enc_dec : c.enc.matrix * c.dec.matrix = c.b • (1 : Matrix (Raw.unit R).shape (Raw.unit R).shape R) := by
  ext ⟨⟩ ⟨⟩
  rw [Matrix.smul_apply, Matrix.one_apply_eq,smul_eq_mul,mul_one]
  rfl

lemma y_dec : c.y • c.dec.matrix = c.dec.matrix := by
  have k : c.y • c.col = c.col := by ext; simp [col,y,c.g.mul]
  change c.y • (X.proj * c.col) = _
  rw [c.y_slide.pass,k]
  rfl

lemma b_idem : c.b * c.b = c.b := by
  have : c.b • (c.enc.matrix * c.dec.matrix) = c.enc.matrix * c.dec.matrix := by
    conv_lhs => rw [← Matrix.one_mul (c.enc.matrix * c.dec.matrix),
      ← Matrix.smul_mul,← c.enc_dec]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc c.dec.matrix,c.dec_enc,Matrix.smul_mul,
      c.dec.left_matrix,c.y_dec]
  exact Matrix.ext_iff.mpr this () ()

private lemma slide_of {m n : Log.Shape} {a b : R} {M : Matrix m n R}
    (h : a • M = M * (b • (1 : Matrix n n R))) :
    Slides a M b := by
  intro i j
  have := Matrix.ext_iff.mpr h i j
  simpa [Matrix.mul_apply,Matrix.one_apply] using this

lemma slide_enc : Slides c.b c.enc.matrix c.y := by
  apply slide_of
  conv_lhs =>
    rw [← Matrix.one_mul c.enc.matrix,← Matrix.smul_mul,← c.enc_dec,
      Matrix.mul_assoc,c.dec_enc]
  conv_rhs =>
    rw [← c.enc.right_matrix,Matrix.mul_assoc,← c.y_slide.pass, Matrix.mul_one]

lemma slide_dec : Slides c.y c.dec.matrix c.b := by
  apply slide_of
  rw [← c.enc_dec,← Matrix.mul_assoc,c.dec_enc,Matrix.smul_mul,c.dec.left_matrix]

variable {I : Type} {S : I → Subring R} {L : Plot R}
    {x : I → Raw R} (u : ∀ i, Coin d (x i))
    (hx : L.ShowsObj (.basic 0) S x)
    (hg : ∀ a b, Stream L S (fun i => (u i).g.u a b))

include hx hg

lemma shows_enc :
    L.Shows (.basic 0) S (fun i => (u i).enc) := by
  have h : Flow L S (fun i => (u i).row) := by
    refine .test (Budget.Fits.one _) hx.good.col ?_
    exact fun r _ b => Stream.choose (fun j => (hg j 0).comp r)
      (fun i => (u _).f (b i))
  exact Flow.shows (h.mul hx.id.flow)

lemma shows_dec :
    L.Shows (.basic 0) S (fun i => (u i).dec) := by
  have h : Flow L S (fun i => (u i).col) := by
    refine .test hx.good.row (Budget.Fits.one _) ?_
    exact fun r b _ => Stream.choose (fun j => (hg 0 j).comp r)
      (fun i => (u _).f (b i))
  exact Flow.shows (hx.id.flow.mul h)

lemma stream_b : Stream L S (fun i => (u i).b) :=
  ((shows_enc u hx hg).flow.mul (shows_dec u hx hg).flow).entry
    (fun _ => ()) (fun _ => ())

end Coin
end BSD.P4.Pack

/-!
## The success coin has the bead rank divided by the grid size

Also with spectator.
-/

namespace BSD.P4.Pack
open Log

variable {R : Type*} [Ring R] {m n : Log.Shape} {rk : Rank R}

/-- Additivity on orthogonal idempotents. -/
def Plus (rk : Rank R) : Prop :=
  ∀ {m : Log.Shape} {x y : Matrix m m R}, x*x=x → y*y=y → x*y=0 → y*x=0 →
    rk.mat (x+y) = rk.mat x + rk.mat y

lemma Plus.sum (h : Plus rk) {ι : Type*}
    (p : ι → Matrix m m R)
    (hp : ∀ i, p i * p i = p i)
    (orth : ∀ {i j}, i ≠ j → p i * p j = 0)
    (s : Finset ι) :
    rk.mat (∑ i ∈ s, p i) = ∑ i ∈ s, rk.mat (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,h (hp _),ih]
    · rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Matrix.mul_sum,
        Finset.sum_eq_single_of_mem j hj (fun k _ h => orth h.symm), hp]
    · rw [Matrix.mul_sum]
      exact Finset.sum_eq_zero (fun _ hj => orth (ne_of_mem_of_not_mem hj hi).symm)
    · rw [Matrix.sum_mul]
      exact Finset.sum_eq_zero (fun _ hj => orth (ne_of_mem_of_not_mem hj hi))

private lemma le_rotate (rk : Rank R) {x : Matrix m n R} {y : Matrix n m R}
    (h : (x*y)*(x*y)=x*y) : rk.mat (x*y) ≤ rk.mat (y*x) := by
  rw [← h,Matrix.mul_assoc,← Matrix.mul_assoc y]
  exact (rk.mul_le_right ..).trans (rk.mul_le_left ..)

lemma rotate (rk : Rank R) (x : Matrix m n R) (y : Matrix n m R)
    {p : Matrix m m R} {q : Matrix n n R}
    (h : x*y = p) (h' : y*x=q)
    (hp : p*p=p) (hq : q*q=q) :
    rk.mat p = rk.mat q := by
  subst p; subst q
  exact (le_rotate rk hp).antisymm (le_rotate rk hq)

lemma Slides.scalar_mul {P : Matrix m m R} {b : R} (h : Slides b P b) (a : R)
    (hp : P*P=P) :
    (a • P) * (b • P) = (a*b) • P := by
  rw [Matrix.smul_mul,← h.pass,hp,smul_smul]

lemma Slides.scalar_idem {P : Matrix m m R} {b : R} (h : Slides b P b)
    (hb : b*b=b) (hp : P*P=P) :
    (b • P) * (b • P) = b • P := by
  rw [h.scalar_mul _ hp,hb]

lemma Plus.partition (h : Plus rk)
    {P : Matrix m m R} {b : R} (hp : P*P=P) (hb : b*b=b) (hc : Slides b P b) :
    rk.mat ((1-b) • P) = rk.mat P - rk.mat (b • P) := by
  have hd : Slides (1-b) P (1-b) := by
    intro i j; rw [sub_mul,mul_sub,hc]; simp
  have hb' := IsIdempotentElem.one_sub hb
  rw [eq_sub_iff_add_eq, ← h (hd.scalar_idem hb' hp) (hc.scalar_idem hb hp)]
  · simp [sub_smul]
  · rw [hc.scalar_mul _ hp,sub_mul,hb]; simp
  · rw [hd.scalar_mul _ hp,mul_sub,hb]; simp

variable {d : ℕ}

lemma Grid.rank (g : Grid d R) (h : Plus rk)
    {P : Matrix m m R} (hp : P*P=P) (hc : ∀ i j, Slides (g.u i j) P (g.u i j))
    (a : Fin d) :
    d * rk.mat (g.u a a • P) = rk.mat P := by
  have idm i := (hc i i).scalar_idem (by rw [g.mul,ite_eq_left rfl]) hp
  have e i := rotate rk (g.u i a • P) (g.u a i • P)
    (by rw [(hc _ _).scalar_mul _ hp,g.mul,ite_eq_left rfl])
    (by rw [(hc _ _).scalar_mul _ hp,g.mul,ite_eq_left rfl])
    (idm i) (idm a)
  have o := h.sum _ idm (fun {i j} ne => by
    rw [(hc _ _).scalar_mul _ hp,g.mul,ite_eq_right ne,zero_smul]) Finset.univ
  rw [← Finset.sum_smul,g.sum,one_smul] at o
  exact o.trans (by simp [e]) |>.symm

lemma smul_mkron (a : R) (P : Matrix m m R) (Z : Matrix n n R) :
    a • mkron P Z = mkron (a • P) Z := by
  ext; exact (mul_assoc ..).symm

lemma Slides.kron_right {a : R} {P : Matrix m m R} (h : Slides a P a) (Z : Matrix n n R) :
    a • mkron P Z = mkron P (a • Z) := by
  ext; simp only [Matrix.smul_apply,smul_eq_mul,mkron_apply]
  rw [← mul_assoc,h,mul_assoc]

variable [NeZero d] {X : Raw R}

lemma Coin.rank (c : Coin d X) (h : Plus rk)
    {S T U : Subring R} (cross : Cross S T U)
    (hx : X.over S)
    (hg : ∀ i j, c.g.u i j ∈ S)
    (hb : c.b ∈ S)
    (he : c.enc.over S) (hd : c.dec.over S)
    {Z : Matrix n n R} (idZ : Z*Z=Z) (hz : ∀ i j, Z i j ∈ T) :
    d * rk.mat (c.b • Z) = rk.mat (mkron X.proj Z) := by
  have hP : mkron X.proj Z * mkron X.proj Z = mkron X.proj Z := by
    rw [cross.mul _ _ _ _ hx hz,X.proj_idem,idZ]
  have comm i j := (c.comm i j).kron
    (show Slides _ Z _ from fun _ _ => cross.commute _ (hg ..) _ (hz ..))
  rw [← c.g.rank h hP comm 0]
  let k := (Raw.unit R).shape
  let F : (k*n : Log.Shape) ≃ n := Equiv.punitProd n
  have eq : (c.b • Z).submatrix F F = c.b • mkron (1 : Matrix k k R) Z := by
    ext ⟨⟨⟩,_⟩ ⟨⟨⟩,_⟩
    rw [Matrix.smul_apply,mkron_apply,Matrix.one_apply_eq,one_mul]
    rfl
  rw [← rk.submatrix_equiv (c.b • Z) F F,eq]
  congr 1
  refine rotate rk (mkron c.enc.matrix Z) (mkron c.dec.matrix Z) ?_ ?_ ?_
    ((comm 0 0).scalar_idem c.y_idem hP)
  · rw [cross.mul _ _ _ _ hd hz,c.enc_dec,idZ,smul_mkron]
  · rw [cross.mul _ _ _ _ he hz,c.dec_enc,idZ,smul_mkron]
    rfl
  · have cb : Slides c.b Z c.b := fun _ _ => cross.commute _ hb _ (hz ..)
    refine (Slides.one.kron cb).scalar_idem c.b_idem ?_
    rw [cross.mul _ _ _ _ ?_ hz,Matrix.one_mul,idZ]
    intro i j; rw [Matrix.one_apply]; split <;> simp

end BSD.P4.Pack

/-!
## Reserve matrix units

On any physical axis, uniformly tame.
-/

namespace BSD.P4.Pack
open _root_.CategoryTheory CategoryTheory Limits Log P2

namespace Reserve

variable (R : Realization) [R.World]

open Box

omit [R.World] in
private lemma fits (p : Pole) :
    Box.Fits (.basic 0) (fun x : ℝ => {x}) (fun x => (single x p : R.Rect)) :=
  Box.Fits.single id (fun _ => rfl) (.const ..)

private def net :
    Pole ⥤ VP R.plot (.basic 0) (fun x : ℝ => R.palette {x}) where
  obj p := R.cert.obj (fits R p)
  map f := R.cert.map _ _ (fun _ => R.single_mono _ f.le)
  map_id _ := R.cert.map_id _
  map_comp _ _ := (R.cert.map_map _ _ _ _ _).symm

private lemma binary : Rect.Binary (0 : ℝ) (net R) where
  zero p hp := R.cert.vanishes (fits R p) (fun i => ⟨i,by simpa using hp⟩)
  duo t hm := R.cert.split _ _ _ (fun i => (R.singleSlice i).vary.split
    ⟨t.sup_eq,by simpa [t.inf_eq] using hm⟩) (fun _ => rfl)
  same e hm := R.cert.iso _ _ _ (fun i =>
    iso_vary _ (R.singleSlice i).vary e (by simpa using hm))

private abbrev one :=
  VP.free R.plot (fun x : ℝ => R.palette {x}) 1 (.one (.basic 0))

variable {n : ℕ} (hn : 0 < n)

include hn in
private lemma exists_vp :
    ∃ p : Pole, 0 ≤ p ∧ mass p = mass R.ref / n ∧
      Nonempty (Copies n ((net R).obj p) (one R)) := by
  have := R.cert.iso_unit (fits R R.ref) (by simp)
  refine Copies.exists_part (binary R) ?_ hn (@asIso _ _ _ _ _ this)
  exact le_of_lt Positive.pos

private def bundle : Grid n (End (one R)) :=
  (exists_vp R hn).choose_spec.2.2.some.grid

/-- Reserve grid via a scalar wire of width b/n. -/
@[no_expose] def grid (x : ℝ) : Grid n R.A :=
  (bundle R hn).map ((Raw.scalar R.A).symm.toRingHom.comp
    ((VP.eval x).mapEndRingHom (one R)))

lemma grid_mem (x i j) : (grid R hn x).u i j ∈ R.palette {x} :=
  VP.Hom.over ((bundle R hn).u i j) x () ()

lemma grid_tame (i j) : R.plot.Tame (.basic 0) (fun x => (grid R hn x).u i j) := by
  have c : (one R).IsConcrete := VP.free_isConcrete ..
  exact ((VP.good_iff_concrete c c _).mp
    (VP.Hom.good ((bundle R hn).u i j))).entry (fun _ => ()) (fun _ => ())

end Reserve
end BSD.P4.Pack

end OAI.NumberTheory.BirchSwinnertonDyer
