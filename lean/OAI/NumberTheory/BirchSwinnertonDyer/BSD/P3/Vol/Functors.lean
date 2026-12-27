module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Functors on soft-precision moment categories

* `PMBase.rePull`: reindex. `PMBase.weaken`: relax bounds.
* `PMBase.kronecker`: external product under a commutation hypothesis.
* `PMBase.static`: constants, from the archimedean category at
  matching hard precision. Also use `Arch.fromExact` from
  `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Functors` to start from the exact category instead.

We give proofs of `Log.Reindex`, `Log.Kronecker` and a
`Log.Transform` respectively, so in each case use `.functor`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C]
  {W : C} {I J : Type*} {m n m' n' : I → Shape}

variable (A B D : PMBase W I) {F : PMMF W m n}

section Reindex

variable [CostCat C]

lemma Envelope.pull {u neg pos w : I → ℝ}
    (h : Envelope u neg pos w F) (r : J → I) :
    Envelope (fun j => u (r j)) (fun j => neg (r j)) (fun j => pos (r j))
      (fun j => w (r j)) (F.pull r) := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, h.pull r⟩

lemma good_pull (h : A.Good F) (r : J → I) : (A.pull r).Good (F.pull r) :=
  ⟨h.row.pull _, h.col.pull _, fun j => h.mem (r j), h.wt.pull _⟩

lemma small_pull (h : A.Small F) (r : J → I) : (A.pull r).Small (F.pull r) := by
  obtain ⟨c, hc, hcF⟩ := h.wt
  exact ⟨A.good_pull h.good _, c, hc, hcF.pull r⟩

lemma Envelope.of_le_add {u neg pos w v p : I → ℝ}
    (h : Envelope u neg pos w F) (hp : Poly u p) (hv : ∀ i, w i ≤ v i + p i) :
    Envelope u neg pos v F := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, h.of_le_add hp hv⟩

lemma Envelope.weaken {u neg pos w u' neg' pos' : I → ℝ}
    (h : Envelope u neg pos w F) (hu : Poly u' u)
    {k : ℝ} (hk : 0 < k)
    (hn : ∀ i, neg i ≤ k * neg' i) (hp : ∀ i, pos i ≤ k * pos' i) :
    Envelope u' neg' pos' w F := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨b*k, mul_pos hb hk, (h.mono hu).relax ?_ ?_⟩
  · intro i; rw [← neg_mul, mul_assoc]
    exact mul_le_mul_of_nonpos_left (hn i) (neg_nonpos.mpr hb.le)
  · intro i; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hp i) hb.le

variable [CostLinear ℝ C]

lemma rePull (r : J → I) : Reindex A.ctrl r (A.pull r).ctrl :=
  ⟨fun h => A.good_pull h r, fun h => A.small_pull h r⟩

lemma weaken_soft (hu : Poly B.u A.u) (hS : ∀ i, A.S i ≤ B.S i)
    {k : ℝ} (hk : 0 < k)
    (hn : ∀ i, A.neg i ≤ k * B.neg i) (hp : ∀ i, A.pos i ≤ k * B.pos i)
    {c : ℝ} (hc : 0 < c) {p : I → ℝ} (hpoly : Poly B.u p)
    (hprec : ∀ i, c * B.prec i ≤ A.prec i + p i) :
    Reindex A.ctrl (fun i => i) B.ctrl := by
  have good {m n : I → Shape} {F : PMMF W m n} (h : A.Good F) : B.Good F :=
    ⟨hu.trans h.row, hu.trans h.col,
      fun i x y => Formal.support_mono (hS i) (h.mem i x y), h.wt.weaken hu hk hn hp⟩
  refine ⟨fun h => good h, ?_⟩
  intro m n f h
  obtain ⟨d, hd, hf⟩ := h.wt
  refine ⟨good h.good, d*c, mul_pos hd hc,
    (hf.weaken hu hk hn hp).of_le_add ((Poly.const _ d).mul hpoly) ?_⟩
  intro i
  linarith [mul_le_mul_of_nonneg_left (hprec i) hd.le]

lemma weaken (hu : Poly B.u A.u) (hS : ∀ i, A.S i ≤ B.S i)
    (hn : ∀ i, A.neg i ≤ B.neg i) (hp : ∀ i, A.pos i ≤ B.pos i)
    (hprec : ∀ i, B.prec i ≤ A.prec i) :
    Reindex A.ctrl (fun i => i) B.ctrl :=
  A.weaken_soft B hu hS zero_lt_one (by simpa) (by simpa)
    zero_lt_one (Poly.const _ 0) (by simpa)

end Reindex

section Kronecker

variable [CostCat C] [CostLinear ℝ C] {G : PMMF W m' n'}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMMWeight.kron {u a b a' b' w w' : I → ℝ}
    (hf : PMMWeight u a b w F) (hg : PMMWeight u a' b' w' G) :
    PMMWeight u (fun i => a i + a' i) (fun i => b i + b' i) (fun i => w i + w' i)
      (F.kron G) := by
  let r (e : Σ i, ((m*m') i) × ((n*n') i)) := e.1
  exact PMWeight.mul
    (hf.entryAt r (fun e => e.2.1.1) (fun e => e.2.2.1))
    (hg.entryAt r (fun e => e.2.1.2) (fun e => e.2.2.2))

lemma Envelope.kron {u neg pos w w' : I → ℝ}
    (hf : Envelope u neg pos w F) (hg : Envelope u neg pos w' G) :
    Envelope u neg pos (fun i => w i + w' i) (F.kron G) := by
  obtain ⟨k, hk, hf⟩ := hf
  obtain ⟨l, hl, hg⟩ := hg
  refine ⟨k+l, add_pos hk hl, ?_⟩
  simp only [neg_add, add_mul]
  exact hf.kron hg

lemma good_kron (hf : A.Good F) (hg : A.Good G) : A.Good (F.kron G) :=
  ⟨hf.row.mul hg.row, hf.col.mul hg.col,
    fun i x y => (Formal.support (A.S i)).mul_mem (hf.mem i x.1 y.1) (hg.mem i x.2 y.2),
    by simpa only [add_zero] using hf.wt.kron hg.wt⟩

lemma small_kron (hf : A.Small F) (hg : A.Good G) : A.Small (F.kron G) := by
  obtain ⟨c, hc, hf'⟩ := hf.wt
  exact ⟨A.good_kron hf.good hg, c, hc, by simpa only [add_zero] using hf'.kron hg.wt⟩

lemma kron_small (hf : A.Good F) (hg : A.Small G) : A.Small (F.kron G) := by
  obtain ⟨c, hc, hg'⟩ := hg.wt
  exact ⟨A.good_kron hf hg.good, c, hc, by simpa only [zero_add] using hf.wt.kron hg'⟩

lemma kronecker (ha : Reindex A.ctrl (fun i => i) D.ctrl) (hb : Reindex B.ctrl (fun i => i) D.ctrl)
    (hc : ∀ i, ∀ x ∈ A.S i, ∀ y ∈ B.S i, Commute x y) :
    Kronecker A.ctrl B.ctrl D.ctrl where
  commute hf hg i _ _ _ _ := Formal.support_commute (hc i) (hf.mem i _ _) (hg.mem i _ _)
  good hf hg := D.good_kron (ha.good hf) (hb.good hg)
  small₁ hf hg := D.small_kron (ha.small hf) (hb.good hg)
  small₂ hf hg := D.kron_small (ha.good hf) (hb.small hg)

end Kronecker

section Static

section
omit [Linear ℝ C]

/-- View an ordinary archimedean matrix as constant series. -/
abbrev staticMF (f : MF (fun _ => End W) m n) : PMMF W m n :=
  fun i => (f i).map (Formal.constRingHom W)

@[simp]
lemma staticMF_apply (f : MF (fun _ => End W) m n) (i : I) (x : m i) (y : n i) :
    staticMF f i x y = Formal.constRingHom W (f i x y) := rfl

lemma staticMF_mul (f : MF (fun _ => End W) m n) (g : MF (fun _ => End W) n m') :
    staticMF (f*g) = staticMF f * staticMF g := by
  ext i x y : 3
  simp only [staticMF_apply, MF.mul_apply, Matrix.mul_apply, map_sum, map_mul]

lemma staticMF_sub (f g : MF (fun _ => End W) m n) :
    staticMF (f-g) = staticMF f - staticMF g := by
  ext i x y : 3
  exact map_sub (Formal.constRingHom W) (f i x y) (g i x y)

lemma staticMF_kron (f : MF (fun _ => End W) m n) (g : MF (fun _ => End W) m' n') :
    staticMF (f.kron g) = (staticMF f).kron (staticMF g) := by
  ext i x y : 3
  exact map_mul (Formal.constRingHom W) (f i x.1 y.1) (g i x.2 y.2)

end

variable [CostCat C] [CostLinear ℝ C]
  {f : MF (fun _ => End W) m n}

lemma envelope_static {w : I → ℝ} (hf : MWeight A.u w f) :
    Envelope A.u A.neg A.pos w (staticMF f) :=
  ⟨1, zero_lt_one, (PMWeight.const hf).relax
    (fun e => by simpa using A.neg_nonneg e.1)
    (fun e => by simpa using A.pos_nonneg e.1)⟩

lemma good_static (hf : A.arch.Good f) : A.Good (staticMF f) :=
  ⟨hf.row, hf.col, fun i x y => (Formal.const_mem_support _).mpr (hf.mem i x y),
    A.envelope_static hf.wt⟩

lemma small_static (hf : A.arch.Small f) : A.Small (staticMF f) := by
  refine ⟨A.good_static hf.good, 1, zero_lt_one, A.envelope_static ?_⟩
  simpa only [neg_mul, one_mul] using hf.wt

/-- Constants, from matching hard precision to soft-precision moments. -/
abbrev static : Transform A.arch.ctrl A.ctrl where
  shape m := m
  map := staticMF
  map_good := A.good_static
  map_small := A.small_static
  map_sub hf _ := .of_eq hf.row hf.col (staticMF_sub ..)
  map_mul hf hg := .of_eq hf.row hg.col (staticMF_mul ..)

/-- Constants commute with reindexing (given both reindex maps).
Objects are definitionally equal; arrow computation. -/
lemma static_reindex {B : PMBase W J} {r : J → I}
    (ha : Reindex A.arch.ctrl r B.arch.ctrl) (hb : Reindex A.ctrl r B.ctrl)
    {X Y : A.arch.Cat} (f : X ⟶ Y) :
    B.static.functor.map (ha.functor.map f) = hb.functor.map (A.static.functor.map f) := by
  induction f using Proj.Hom.induction
  rfl

end Static
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase
