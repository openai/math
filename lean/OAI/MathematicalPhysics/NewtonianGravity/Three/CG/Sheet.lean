module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Workshop
public import OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam.PolyBCH
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Page
import OAI.MathematicalPhysics.NewtonianGravity.Three.Nominal
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Weight

/-!
# Transport and fusion of log sheets

## Transport of logs and point algebra

With an ambient model and fixed parameters (`Kit`), we can transport
a log past a nominal command by truncated ad (`turn`). Also we can
do a calculation on Hamiltonians at analytic germ points (`Realizes`),
even when our indices are pulled along some view of the index filter
or widened (e.g. uniform in machine calls).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter Cal PolyHam
open scoped FastCore

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι} {D : Dim}

namespace CG

/-- Specification of a pullback of index-dependent data. -/
structure View (l : Filter ι) (u : Filter κ) where
  map : κ → ι
  tend : Tendsto map u l

def View.id (l : Filter ι) : View l l where
  map i := i
  tend := tendsto_id

abbrev cols (l : Filter ι) (n : ι → ℕ) := widen l fun i => Fin (n i)

def View.wide (v : View l u) (n : κ → ℕ) : View l (cols u n) where
  map i := v.map i.1
  tend := v.tend.comp tendsto_widen_fst

/-- Ambient model and parameters for BCH calculations. -/
structure Kit (D : Dim) (l : Filter ι) where
  M : Model D l
  η : ι → ℝ
  bounded : η =O[l] (1 : ι → ℝ)
  depth : ℕ
  trunc : ℕ
  dep_pos : 0 < depth
  pos : 0 < trunc

def Kit.reindex (k : Kit D l) (h : Tendsto ρ u l) : Kit D u where
  M := k.M.reindex h
  η i := k.η (ρ i)
  bounded := k.bounded.comp_tendsto h
  depth := k.depth
  trunc := k.trunc
  dep_pos := k.dep_pos
  pos := k.pos

def Kit.pull (k : Kit D l) (v : View l u) := k.reindex v.tend

def Kit.wide (k : Kit D l) (n : ι → ℕ) : Kit D (cols l n) :=
  k.reindex tendsto_widen_fst

/-! ### Point realizations -/

/-- Polynomial Hamiltonian over analytic germs at a single NB point. -/
abbrev PointLog (D : Dim) (x : D.NB) := PolyHam D.d (AGerm (.point x) ℝ)

abbrev coordinates (D : Dim) (ι : Type) :=
  ι → (x : D.NB) → PointLog D x

abbrev here (D : Dim) (l : Filter ι) := (ADom.local l D.nbDom).filter

/-- Evaluation of a log at points. -/
def Realizes (H : NHam D l) (f : coordinates D ι) : Prop :=
  ∀ᶠ z in here D l, pt z.1 z.2 H = f z.1 z.2

namespace Realizes
variable {H K : NHam D l} {f g : coordinates D ι}

theorem refl (H : NHam D l) : Realizes H (fun i x => pt i x H) :=
  Eventually.of_forall fun _ => rfl

theorem ext (h : Realizes H f) (h' : Realizes K f) : H = K :=
  pt_ext ((Eventually.and h h').mono fun _ e => e.1.trans e.2.symm)

theorem congr (h : Realizes H f)
    (e : ∀ᶠ z in here D l, f z.1 z.2 = g z.1 z.2) : Realizes H g :=
  (Eventually.and h e).mono fun _ p => p.1.trans p.2

theorem eq (h : Realizes H f) (h' : Realizes K g)
    (e : ∀ᶠ z in here D l, f z.1 z.2 = g z.1 z.2) : H = K :=
  (h.congr e).ext h'

theorem reidx (h : Realizes H f) (t : Tendsto ρ u l) :
    Realizes (H.reidx t) (fun j x => f (ρ j) x) :=
  Realizes.congr (f := fun j x => pt (ρ j) x H) (pt_reidx t H)
     ((ADom.tendsto_local_reindex t).eventually h)

theorem add (h : Realizes H f) (h' : Realizes K g) :
    Realizes (H + K) (fun i x => f i x + g i x) :=
  (Eventually.and h h').mono fun _ e =>
    (map_add ..).trans (congrArg₂ _ e.1 e.2)

theorem neg (h : Realizes H f) :
    Realizes (-H) (fun i x => -(f i x)) :=
  Eventually.mono h fun _ e => (map_neg ..).trans (congrArg _ e)

theorem scale (h : Realizes H f) (r : ι → ℝ) :
    Realizes (H.scale r) (fun i x => r i • f i x) :=
  ((pt_scale r H).and h).mono fun _ e => e.1.trans (congrArg _ e.2)

theorem sum {A : Type} [Fintype A] {F : A → NHam D l} {g : A → coordinates D ι}
    (h : ∀ a, Realizes (F a) (g a)) :
    Realizes (∑ a, F a) (fun i x => ∑ a, g a i x) :=
  (eventually_all.mpr h).mono fun _ e =>
    (map_sum ..).trans (Finset.sum_congr rfl fun a _ => e a)

end Realizes

def indicator (a : ι → Bool) (i : ι) : ℝ := if a i then 1 else 0

def mask (a : ι → Bool) (H : NHam D l) := H.scale (indicator a)

theorem Realizes.mask {H : NHam D l} {f : coordinates D ι} (h : Realizes H f) (a : ι → Bool) :
    Realizes (mask a H) (fun i x => if a i then f i x else 0) := by
  refine (h.scale (indicator a)).congr (Eventually.of_forall fun z => ?_)
  rw [indicator]
  split
  · exact one_smul ..
  · exact zero_smul ..

/-- Sum over widened index. -/
def collect {n : ι → ℕ} (H : NHam D (cols l n)) : NHam D l :=
  H.aggregate _ 1

theorem Realizes.collect {n : ι → ℕ} {H : NHam D (cols l n)} {g} (h : Realizes H g) :
    Realizes (collect H) (fun i x => ∑ j, g ⟨i, j⟩ x) :=
  ((pt_aggregate _ 1 H).and (ADom.eventually_local_widen.mp h)).mono fun _ e =>
    e.1.trans ((one_smul ℝ _).trans (Finset.sum_congr rfl fun j _ => e.2 j))

/-! ### Turn -/

namespace Kit
variable (k : Kit D l)

/-- Negative generator, for pulling errors back past the command. -/
def ad (a : ι → Cmd D.d) := -(k.M.gen k.η a)

/-- Transport by truncated ad. -/
def turn (a : ι → Cmd D.d) : NHam D l →+ NHam D l :=
  letI := k.M.tensor.poisson
  (BCH.cut k.depth (Poisson.pbLinear (k.ad a))).toAddMonoidHom

theorem turn_def (a : ι → Cmd D.d) (H : NHam D l) :
    letI := k.M.tensor.poisson
    k.turn a H = pbExp k.depth (k.ad a) H := rfl

theorem turn_blank {a : ι → Cmd D.d} (h : ∀ᶠ i in l, a i = .blank)
    (H : NHam D l) : k.turn a H = H := by
  let := k.M.tensor.poisson
  rw [turn_def, ad, k.M.gen_blank k.η h, neg_zero]
  exact pbExp_zero k.dep_pos _

theorem turn_congr {a b : ι → Cmd D.d} (h : a =ᶠ[l] b) : k.turn a = k.turn b := by
  simp only [turn, ad, k.M.gen_congr k.η h]

theorem turn_scale (a : ι → Cmd D.d) (r : ι → ℝ) (H : NHam D l) :
    k.turn a (H.scale r) = (k.turn a H).scale r :=
  pbExp_scale k.M.tensor k.depth (k.ad a) r H

theorem reidx_ad (h : Tendsto ρ u l) (a : ι → Cmd D.d) :
    (k.ad a).reidx h = (k.reindex h).ad (a ∘ ρ) := by
  rw [ad, reidx_neg, k.M.reidx_gen]
  rfl

theorem reidx_turn (h : Tendsto ρ u l) (a : ι → Cmd D.d) (H : NHam D l) :
    (k.turn a H).reidx h = (k.reindex h).turn (a ∘ ρ) (H.reidx h) := by
  rw [turn_def, reidx_pbExp, k.M.reidx_tensor, reidx_ad]
  rfl

/-- Pointwise transport. -/
def angle (i : ι) (x : D.NB) (c : Cmd D.d) : PointLog D x →+ PointLog D x :=
  letI := (k.M.tensor.pt i x).poisson
  (BCH.cut k.depth (Poisson.pbLinear (-(pt i x (k.M.fixed k.η c))))).toAddMonoidHom

theorem angle_blank (i : ι) (x : D.NB) (X : PointLog D x) :
    k.angle i x .blank X = X := by
  let := (k.M.tensor.pt i x).poisson
  rw [angle, k.M.fixed_blank, map_zero, neg_zero]
  exact pbExp_zero k.dep_pos X

theorem tensor_pull (v : View l u) :
    ∀ᶠ z in here D u,
      (k.pull v).M.tensor.pt z.1 z.2 = k.M.tensor.pt (v.map z.1) z.2 := by
  change ∀ᶠ z in here D u, (k.M.reindex v.tend).tensor.pt z.1 z.2 = _
  rw [← k.M.reidx_tensor]
  exact k.M.tensor.pt_reidx v.tend

end Kit

def isEqSc {A : Type} [DecidableEq A] (a : ι → A) (c : A) (i : ι) : ℝ :=
  if a i = c then 1 else 0

/-- Select by a finite index. -/
def mux {A : Type} [DecidableEq A] [Fintype A]
    (a : ι → A) (H : A → NHam D l) :=
  ∑ c, (H c).scale (isEqSc a c)

theorem Realizes.mux {A : Type} [DecidableEq A] [Fintype A]
    {H : A → NHam D l} {f : A → coordinates D ι}
    (h : ∀ c, Realizes (H c) (f c)) (a : ι → A) :
    Realizes (mux a H) (fun i => f (a i) i) := by
  refine (Realizes.sum fun c => (h c).scale (isEqSc a c)).congr
    (Eventually.of_forall fun z => ?_)
  rw [Finset.sum_eq_single_of_mem (a z.1) (Finset.mem_univ _)]
  · rw [isEqSc, ite_eq_left rfl, one_smul]
  · intro c _ hn
    rw [isEqSc, ite_eq_right (Ne.symm hn), zero_smul]

variable (k : Kit D l) (v : View l u)

theorem Kit.realizes_ad (a : κ → Cmd D.d) :
    Realizes ((k.pull v).ad a)
      (fun j x => -(pt (v.map j) x (k.M.fixed k.η (a j)))) := by
  have h (c) :
      Realizes ((k.M.reindex v.tend).fixed (k.η ∘ v.map) c)
        (fun j x => pt (v.map j) x (k.M.fixed k.η c)) := by
    rw [← k.M.reidx_fixed v.tend]
    exact pt_reidx _ _
  exact (Realizes.mux h a).neg

theorem Realizes.turn {H : NHam D u} {f} (h : Realizes H f)
    (a : κ → Cmd D.d) :
    Realizes ((k.pull v).turn a H)
      (fun j x => k.angle (v.map j) x (a j) (f j x)) := by
  rw [Kit.turn_def]
  filter_upwards [pt_pbExp (k.pull v).M.tensor (k.pull v).depth ((k.pull v).ad a) H,
    k.tensor_pull v, k.realizes_ad v a, h] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  rfl

theorem Realizes.bch {n : κ → ℕ} {H : NHam D (cols u n)} {g} (h : Realizes H g) :
    Realizes (vtrunc (k.pull v).M.tensor k.trunc n H)
      (fun j x =>
        letI := (k.M.tensor.pt (v.map j) x).poisson
        pbTrunc k.trunc (List.ofFn fun i => g ⟨j, i⟩ x)) := by
  filter_upwards [pt_vtrunc (k.pull v).M.tensor k.trunc n H, k.tensor_pull v,
    ADom.eventually_local_widen.mp h] with z h₁ h₂ h₃
  rw [h₁, h₂, funext h₃]

open Asymptotics MvPolynomial

/-! ### Degrees and weights -/

/-- Total degree bound in offset variables. -/
def Degree (d : ℕ) (H : NHam D l) := H.totalDegree ≤ d

namespace Degree
variable {H K : NHam D l} {d : ℕ}

theorem mono {e} (h : Degree d H) (he : d ≤ e) : Degree e H := le_trans h he

theorem reidx (h : Degree d H) (t : Tendsto ρ u l) : Degree d (H.reidx t) :=
  (totalDegree_reidx_le ..).trans h

theorem add (h : Degree d H) (h' : Degree d K) : Degree d (H + K) :=
  (totalDegree_add ..).trans (max_le h h')

theorem neg (h : Degree d H) : Degree d (-H) := (totalDegree_neg ..).le.trans h

theorem scale (h : Degree d H) (r : ι → ℝ) : Degree d (H.scale r) :=
  (totalDegree_scale_le ..).trans h

theorem collect {n : ι → ℕ} {F : NHam D (cols l n)} (h : Degree d F) : Degree d (collect F) :=
  (totalDegree_aggregate_le ..).trans h

theorem fixed (M : Model D l) (η : ι → ℝ) (a : Cmd D.d) :
    Degree 3 (M.fixed η a) := by
  rw [Degree, Model.fixed, Shape.ham, nmono_def]
  refine (totalDegree_monomial_le ..).trans ?_
  change a.shape.index.degree ≤ _
  rw [Shape.degree_index]
  cases a.shape <;> simp [Shape.degree]

theorem ad (a : ι → Cmd D.d) : Degree 3 (k.ad a) :=
  Degree.neg <| totalDegree_finsetSum_le fun c _ =>
    (fixed k.M k.η c).scale (isEqSc a c)

theorem turn (h : Degree d H) (a : ι → Cmd D.d) :
    Degree (k.depth * 3 + d) (k.turn a H) :=
  letI := k.M.tensor.poisson
  (totalDegree_pbExp_le k.depth (k.ad a) H).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (ad k a)) h)

end Degree

theorem indicator_bound (a : ι → Bool) :
    indicator a =O[l] (1 : ι → ℝ) := by
  refine isBigO_of_le _ fun i => ?_
  rw [indicator]
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

variable {M : Model D l} {p : ℝ} {H : NHam D l}

theorem weight_mask (h : M.Weight p H) (a : ι → Bool) :
    M.Weight p (mask a H) :=
  h.scale_bdd (indicator_bound a)

private theorem weight_mux {A : Type} [DecidableEq A] [Fintype A]
    {F : A → NHam D l}
    (h : ∀ c, M.Weight p (F c)) (a : ι → A) :
    M.Weight p (mux a F) := by
  refine .sum fun c _ => (h c).scale_bdd (isBigO_of_le _ fun i => ?_)
  rw [isEqSc]
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

/-- Interpret an ad iteration at a point. -/
def Kit.nest (i : ι) (x : D.NB) (n : ℕ) (a b : PointLog D x) :=
  letI := (k.M.tensor.pt i x).poisson
  pbIter n a b

private theorem Realizes.iter {K : NHam D l} {f g}
    (h : Realizes H f) (h' : Realizes K g) (n : ℕ) :
    letI := k.M.tensor.poisson
    Realizes (pbIter n H K) (fun i x => k.nest i x n (f i x) (g i x)) :=
  ((pt_pbIter k.M.tensor n H K).and (Eventually.and h h')).mono fun _ e =>
    e.1.trans (congrArg₂ (k.nest _ _ n) e.2.1 e.2.2)

namespace Kit

private theorem time (c : Cmd D.d) :
    k.M.Unitless 0 (AGerm.const (fun i => c.time (k.η i))) := by
  refine .const ?_
  rw [k.M.w_zero]
  exact c.time_bound k.bounded

theorem weight_ad (a : ι → Cmd D.d) : k.M.Weight 0 (k.ad a) :=
  (weight_mux (F := k.M.fixed k.η) (fun c => (k.time c).shape _) a).neg

theorem weight_turn (h : k.M.Weight p H) (a : ι → Cmd D.d) :
    k.M.Weight p (k.turn a H) :=
  (k.weight_ad a).pbExp h k.depth

theorem tick_turn {c} (h : k.M.Tick c H) (a : ι → Cmd D.d) :
    k.M.Tick c (k.turn a H) :=
  h.pbExp (k.weight_ad a) k.dep_pos

private theorem iter_ad (n : ℕ) (a : ι → Cmd D.d) (H : NHam D l) :
    letI := k.M.tensor.poisson
    pbIter n (k.ad a) H =
      mux a (fun c => pbIter n (-(k.M.fixed k.η c)) H) := by
  let := k.M.tensor.poisson
  have hid := k.realizes_ad (.id _) a
  exact (Realizes.iter k (H := k.ad a) hid (.refl H) n).ext
    (Realizes.mux (fun c => Realizes.iter k (.neg (.refl (k.M.fixed k.η c))) (.refl H) n) a)

theorem tail (h : k.M.Weight p H) (a : ι → Cmd D.d) :
    letI := k.M.tensor.poisson
    k.M.Weight (p - 0.001 * ((k.depth - 1 - H.totalDegree : ℕ) : ℝ))
      (pbIter k.depth (k.ad a) H) := by
  let := k.M.tensor.poisson
  rw [iter_ad]
  refine weight_mux (fun c => ?_) a
  rw [← k.M.fixed_rev]
  exact h.pbIter_shape (k.time c.rev) k.depth _

end Kit
end CG
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Fusing logs with endpoint corrections

`Sheet` packages a BCH calculation at variable length with two extra
entries. We separate the linear and higher parts; in particular we have
a weight improvement on *differences* of higher parts.

This organization is for moving up a layer and also for producing
the final letters (a similar calculation with flanking blanks).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CG
open Filter Cal PolyHam Asymptotics
open scoped FastCore

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι} {D : Dim}

/-- Index with a column position. -/
abbrev Col (n : ι → ℕ) := Σ i, Fin (n i)

theorem cols_map (n : ι → ℕ) (h : Tendsto ρ u l) :
    Tendsto (fun j => ⟨ρ j.1, j.2⟩) (cols u (n ∘ ρ)) (cols l n) :=
  tendsto_widen_iff.mpr (h.comp tendsto_widen_fst)

/-- Model with a column position. -/
def stretched (M : Model D l) (n : ι → ℕ) : Model D (cols l n) :=
  M.reindex tendsto_widen_fst

/-- A few ticks, at most. -/
def Few (M : Model D l) (n : ι → ℕ) : Prop :=
  (fun i => (n i : ℝ)) =O[l] M.w 0.00001

variable {M : Model D l} {p : ℝ}

theorem Few.reindex {n} (hn : Few M n) (h : Tendsto ρ u l) :
    Few (M.reindex h) (n ∘ ρ) := IsBigO.comp_tendsto hn h

theorem Few.mono {m n} (hn : Few M n) (hle : m ≤ᶠ[l] n) : Few M m := by
  refine IsBigO.trans ?_ hn
  refine isBigO_iff.mpr ⟨1, hle.mono fun i hi => ?_⟩
  rw [one_mul, Real.norm_natCast, Real.norm_natCast]
  exact Nat.cast_le.mpr hi

theorem Few.const (M : Model D l) (a : ℕ) : Few M (fun _ => a) := by
  refine IsBigO.trans ?_ (M.big (p := 0) (q := 0.00001) (by norm_num))
  rw [M.w_zero]
  exact isBigO_const_one ..

theorem Few.add {m n} (hm : Few M m) (hn : Few M n) :
    Few M (fun i => m i + n i) := by
  simp only [Few, Nat.cast_add]
  exact IsBigO.add hm hn

theorem Few.collect {n} (hn : Few M n) {H : NHam D (cols l n)}
    (h : (stretched M n).Weight p H) :
    M.Weight (p + 0.00001) (collect H) := by
  refine h.aggregate ?_
  simp only [Pi.one_apply, one_mul, Fintype.card_fin]
  exact hn

/-! ### Lengths -/

/-- (Everywhere) positive length. -/
structure Len (ι : Type) where
  val : ι → ℕ
  pos : ∀ i, 0 < val i

namespace Len
variable (n : Len ι)

def reindex (ρ : κ → ι) : Len κ where
  val i := n.val (ρ i)
  pos _ := n.pos _

/-- Length including bookends. -/
abbrev plus (i : ι) := n.val i + 2

/-- Saturating selection of a middle entry. -/
def focus (j : Col n.plus) : Col n.val :=
  ⟨j.1, min (j.2.val - 1) (n.val j.1 - 1),
    lt_of_le_of_lt (Nat.min_le_right ..) (Nat.sub_lt (n.pos _) (by decide))⟩

theorem tend_focus : Tendsto n.focus (cols l n.plus) (cols l n.val) :=
  tendsto_widen_iff.mpr tendsto_widen_fst

theorem focus_mid (i : ι) (j : Fin (n.val i)) :
    (n.focus ⟨i, j.succ.castSucc⟩).2 = j :=
  Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt j.isLt))

def first (j : Col n.plus) : Bool := j.2.val == 0

def last (j : Col n.plus) : Bool := j.2.val == n.val j.1 + 1

def middle (j : Col n.plus) : Bool := !(n.first j || n.last j)

end Len

/-- Triple of logs for fusion in BCH order: post, mid entries, pre
(so `pre` acts first). -/
structure Sheet (D : Dim) (l : Filter ι) (n : Len ι) where
  pre : NHam D l
  post : NHam D l
  mid : NHam D (cols l n.val)

namespace Sheet
variable {n : Len ι} (s : Sheet D l n)

def pack : NHam D (cols l n.plus) :=
  mask n.first (s.post.reidx tendsto_widen_fst) +
    mask n.middle (s.mid.reidx n.tend_focus) +
    mask n.last (s.pre.reidx tendsto_widen_fst)

/-- Linear part of BCH. -/
def linear := s.post + collect s.mid + s.pre

/-- BCH with bookends. -/
def fuse (k : Kit D l) := vtrunc k.M.tensor k.trunc n.plus s.pack

/-! ### Pointwise page -/

def page (i : ι) (x : D.NB) : Page (n.val i) (PointLog D x) where
  pre := pt i x s.pre
  post := pt i x s.post
  mid j := pt ⟨i, j⟩ x s.mid

/-- A pointwise expression for the sheet. -/
structure Picture (f : (i : ι) → (x : D.NB) → Page (n.val i) (PointLog D x)) : Prop where
  pre : Realizes s.pre (fun i x => (f i x).pre)
  post : Realizes s.post (fun i x => (f i x).post)
  mid : Realizes s.mid (fun j x => (f j.1 x).mid j.2)

theorem picture : s.Picture s.page := ⟨.refl _, .refl _, .refl _⟩

private theorem entry_eq {R : Type} [AddCommGroup R] (i : ι)
    (p : Page (n.val i) R) (j : Fin (n.plus i)) :
    (if n.first ⟨i, j⟩ then p.post else 0) +
        (if n.middle ⟨i, j⟩ then p.mid (n.focus ⟨i, j⟩).2 else 0) +
        (if n.last ⟨i, j⟩ then p.pre else 0) =
      p.entry j := by
  unfold Len.middle Len.first Len.last
  change Fin (n.val i + 2) at j
  induction j using pageCases with
  | post => rw [p.entry_zero]; simp
  | mid t =>
    rw [p.entry_mid, n.focus_mid]
    simp [t.isLt.ne]
  | pre => rw [p.entry_last]; simp

namespace Picture
variable {s} {f : (i : ι) → (x : D.NB) → Page (n.val i) (PointLog D x)}

theorem pack (h : s.Picture f) :
    Realizes s.pack (fun j x => (f j.1 x).entry j.2) :=
  have ha := (h.post.reidx tendsto_widen_fst).mask n.first
  have hb := (h.mid.reidx n.tend_focus).mask n.middle
  have hc := (h.pre.reidx tendsto_widen_fst).mask n.last
  ((ha.add hb).add hc).congr (Eventually.of_forall fun z =>
    entry_eq _ (f z.1.1 z.2) _)

theorem linear (h : s.Picture f) :
    Realizes s.linear (fun i x => (f i x).linear) :=
  (h.post.add h.mid.collect).add h.pre

theorem fuse (h : s.Picture f) (k : Kit D u) (v : View u l) :
    Realizes (s.fuse (k.pull v))
      (fun i x =>
        letI := (k.M.tensor.pt (v.map i) x).poisson
        (f i x).bch k.trunc) :=
  h.pack.bch k v

end Picture

theorem linear_eq : s.linear = collect s.pack :=
  s.picture.linear.eq s.picture.pack.collect <|
    Eventually.of_forall fun z => (s.page z.1 z.2).sum_entry.symm

theorem higher_eq (k : Kit D l) :
    s.fuse k - s.linear = vhigher k.M.tensor k.trunc n.plus s.pack := by
  rw [s.linear_eq]
  rfl

theorem pack_post :
    s.pack.reidx
      (show Tendsto (fun i => ⟨i, 0⟩) l (cols l n.plus) from tendsto_widen_iff.mpr tendsto_id) =
      s.post :=
  (s.picture.pack.reidx _).eq s.picture.post <|
    Eventually.of_forall fun z => (s.page z.1 z.2).entry_zero

theorem pack_mid :
    s.pack.reidx
      (show Tendsto (fun j => ⟨j.1, j.2.succ.castSucc⟩) (cols l n.val) (cols l n.plus)
        from tendsto_widen_iff.mpr tendsto_widen_fst) =
      s.mid :=
  (s.picture.pack.reidx _).eq s.picture.mid <|
    Eventually.of_forall fun z => (s.page z.1.1 z.2).entry_mid z.1.2

theorem pack_pre :
    s.pack.reidx
      (show Tendsto (fun i => ⟨i, Fin.last _⟩) l (cols l n.plus)
        from tendsto_widen_iff.mpr tendsto_id) =
      s.pre :=
  (s.picture.pack.reidx _).eq s.picture.pre <|
    Eventually.of_forall fun z => (s.page z.1 z.2).entry_last

def reindex (h : Tendsto ρ u l) : Sheet D u (n.reindex ρ) where
  pre := s.pre.reidx h
  post := s.post.reidx h
  mid := s.mid.reidx (cols_map n.val h)

theorem reidx_fuse (k : Kit D l) (h : Tendsto ρ u l) :
    (s.fuse k).reidx h = (s.reindex h).fuse (k.reindex h) := by
  have hr : (s.reindex h).Picture (fun j => s.page (ρ j)) :=
    ⟨s.picture.pre.reidx h, s.picture.post.reidx h,
      s.picture.mid.reidx (cols_map n.val h)⟩
  exact ((s.picture.fuse k (.id _)).reidx h).ext (hr.fuse k ⟨ρ, h⟩)

/-! ### Degrees and weights in fusion -/

structure Bound (M : Model D l) (p : ℝ) : Prop where
  pre : M.Weight p s.pre
  post : M.Weight p s.post
  mid : (stretched M n.val).Weight p s.mid

variable {s}

theorem degree {d} (ha : Degree d s.pre) (hb : Degree d s.post) (hc : Degree d s.mid)
    (k : Kit D l) :
    Degree (k.trunc * d) (s.fuse k) := by
  have h : Degree d s.pack :=
    (((hb.reidx _).scale _).add ((hc.reidx _).scale _)).add ((ha.reidx _).scale _)
  exact (totalDegree_vtrunc_le ..).trans (Nat.mul_le_mul_left _ h)

theorem Bound.pack (h : s.Bound M p) :
    (stretched M n.plus).Weight p s.pack :=
  ((weight_mask (h.post.reidx tendsto_widen_fst) n.first).add
    (weight_mask (h.mid.reidx n.tend_focus) n.middle)).add
    (weight_mask (h.pre.reidx tendsto_widen_fst) n.last)

abbrev Small (s : Sheet D l n) (M : Model D l) := s.Bound M (-0.0008)

variable {k : Kit D l} {t : Sheet D l n}

theorem Small.higher (h : s.Small k.M) (hn : Few k.M n.val) :
    k.M.Weight (-0.0013) (s.fuse k - s.linear) := by
  rw [higher_eq]
  exact h.pack.vhigher (hn.add (.const _ 2)) k.pos

def minus (s t : Sheet D l n) : Sheet D l n where
  pre := s.pre - t.pre
  post := s.post - t.post
  mid := s.mid - t.mid

private theorem pack_minus :
    (s.minus t).pack = s.pack - t.pack := by
  simp only [pack, minus, mask, reidx_sub, scale_sub]
  rw [sub_add_sub_comm, sub_add_sub_comm]

/-- When linear charges agree, we can use an output discrepancy
allowance a power smaller than the input discrepancy allowance. -/
theorem Small.gap (h : s.Small k.M) (h' : t.Small k.M) (hn : Few k.M n.val)
    (hd : (s.minus t).Bound k.M p) (e : s.linear = t.linear) :
    k.M.Weight (p - 0.0007) (s.fuse k - t.fuse k) := by
  rw [← sub_sub_sub_cancel_right _ _ s.linear, higher_eq, e, higher_eq]
  have hb := hd.pack
  rw [pack_minus] at hb
  exact h.pack.vhigher_sub h'.pack hb (hn.add (.const _ 2)) k.pos

end Sheet

/-! ### Calibrated sums -/

def mass (n : ι → ℕ) (i : ι) : ℝ := n i

variable {m n : ι → ℕ} {b : Prop} {H K : NHam D l} {k : Kit D l}

theorem invMass_mul (hn : ∀ᶠ i in l, 0 < n i) :
    (mass n)⁻¹ * mass n =ᶠ[l] 1 :=
  hn.mono fun _ hi => inv_mul_cancel₀ (Nat.cast_pos.mpr hi).ne'

theorem share_le (h : m ≤ᶠ[l] n) (hn : ∀ᶠ i in l, 0 < n i) :
    ((mass n)⁻¹ * mass m) =O[l] (1 : ι → ℝ) := by
  refine isBigO_iff.mpr ⟨1, (h.and hn).mono fun i hi => ?_⟩
  change ‖(n i : ℝ)⁻¹ * (m i : ℝ)‖ ≤ 1 * ‖(1 : ℝ)‖
  rw [one_mul, norm_one, norm_mul, norm_inv, Real.norm_natCast, Real.norm_natCast,
    inv_mul_le_iff₀ (Nat.cast_pos.mpr hi.2), mul_one]
  exact Nat.cast_le.mpr hi.1

theorem invMass_bound (hn : ∀ᶠ i in l, 0 < n i) :
    (mass n)⁻¹ =O[l] (1 : ι → ℝ) := by
  have h := share_le (m := fun _ => 1) hn hn
  have e : (mass (fun _ : ι => 1)) = 1 := funext fun _ => Nat.cast_one
  rwa [e, mul_one] at h

def avg (n : ι → ℕ) (H : NHam D l) := H.scale (mass n)⁻¹

theorem scale_avg (H : NHam D l) (hn : ∀ᶠ i in l, 0 < n i) :
    (avg n H).scale (mass n) = H := by
  rw [avg, ← mul_scale, mul_comm, scale_congr _ (invMass_mul hn), one_scale]

/-- Calibrated when divided by the count. We need the marker
when blank (`b`). -/
structure Beat (M : Model D l) (n : ι → ℕ) (b : Prop) (H : NHam D l) : Prop where
  pos : ∀ᶠ i in l, 0 < n i
  tick : M.Tick 1 (avg n H)
  mark : b → M.Mark 1 (avg n H)

namespace Beat

theorem unit (ht : M.Tick 1 H) (hm : M.Mark 1 H) : Beat M (fun _ => 1) b H := by
  have e : avg (fun _ => 1) H = H := by
    have h : mass (fun _ : ι => 1) = 1 := funext fun _ => Nat.cast_one
    rw [avg, h, inv_one, one_scale]
  exact ⟨Eventually.of_forall fun _ => Nat.zero_lt_one,
    e.symm ▸ ht, fun _ => e.symm ▸ hm⟩

theorem mono (h : Beat M n b H) {b' : Prop} (hb : b' → b) : Beat M n b' H :=
  ⟨h.pos, h.tick, fun hb' => h.mark (hb hb')⟩

theorem weight (h : Beat M n b H) (hn : Few M n) : M.Weight (-0.0009) H := by
  rw [← scale_avg H h.pos]
  exact (h.tick.weight.scale hn).mono (by norm_num)

theorem congr (h : Beat M m b H) (e : m =ᶠ[l] n) : Beat M n b H := by
  have ha : avg m H = avg n H :=
    scale_congr _ (e.mono fun _ hi => congrArg (fun x : ℕ => (x : ℝ)⁻¹) hi)
  refine ⟨(e.and h.pos).mono fun _ hi => hi.1 ▸ hi.2, ?_, ?_⟩
  · rw [← ha]
    exact h.tick
  · rw [← ha]
    exact h.mark

theorem turn (h : Beat k.M n b H) (a : ι → Cmd D.d)
    (ha : b → ∀ᶠ i in l, a i = .blank) :
    Beat k.M n b (k.turn a H) := by
  refine ⟨h.pos, ?_, fun hb => ?_⟩
  · rw [avg, ← k.turn_scale]
    exact k.tick_turn h.tick a
  · rw [k.turn_blank (ha hb)]
    exact h.mark hb

theorem perturb (h : Beat M n b H) (hd : M.Weight (-0.0013) (K - H)) :
    Beat M n b K := by
  have hd := hd.scale_bdd (invMass_bound h.pos)
  have e : avg n K = avg n (K - H) + avg n H := by
    rw [avg, avg, avg, ← scale_add, sub_add_cancel]
  refine ⟨h.pos, ?_, fun hb => ?_⟩
  · rw [e]
    exact ((hd.tick (by norm_num)).add h.tick).congr (Eventually.of_forall fun _ => zero_add _)
  · rw [e]
    exact ((hd.mark le_rfl).add (h.mark hb)).congr (Eventually.of_forall fun _ => zero_add _)

theorem multiple (h : Beat M n b H) (hm : ∀ᶠ i in l, 0 < m i) :
    Beat M (m * n) b (H.scale (mass m)) := by
  have e : avg (m * n) (H.scale (mass m)) = avg n H := by
    rw [avg, ← mul_scale]
    refine scale_congr _ (hm.mono fun i hi => ?_)
    change ((↑(m i * n i) : ℝ))⁻¹ * (m i : ℝ) = _
    rw [Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hi).ne', mul_one]
    rfl
  refine ⟨hm.mp (h.pos.mono fun _ hi hj => Nat.mul_pos hj hi), ?_, ?_⟩
  · rw [e]
    exact h.tick
  · rw [e]
    exact h.mark

theorem add (h : Beat M m b H) (h' : Beat M n b K) : Beat M (m + n) b (H + K) := by
  have pos : ∀ᶠ i in l, 0 < (m + n) i := h.pos.mono fun _ hi => Nat.add_pos_left hi _
  have hl := share_le (m := m) (Eventually.of_forall fun _ => Nat.le_add_right ..) pos
  have hr := share_le (m := n) (Eventually.of_forall fun _ => Nat.le_add_left ..) pos
  let r := (mass (m + n))⁻¹
  have e : avg (m + n) (H + K) =
      (avg m H).scale (r * mass m) + (avg n K).scale (r * mass n) := by
    rw [mul_scale, scale_avg _ h.pos, mul_scale, scale_avg _ h'.pos, ← scale_add]
    rfl
  have ec : (r * mass m) * 1 + (r * mass n) * 1 =ᶠ[l] 1 := by
    have em : mass (m + n) = mass m + mass n := funext fun _ => Nat.cast_add ..
    rw [mul_one, mul_one, ← mul_add, ← em]
    exact invMass_mul pos
  refine ⟨pos, ?_, fun hb => ?_⟩
  · rw [e]
    exact ((h.tick.scale hl).add (h'.tick.scale hr)).congr ec
  · rw [e]
    exact (((h.mark hb).scale hl).add ((h'.mark hb).scale hr)).congr ec

/-- Calibrate a sum by averaging over a column. -/
theorem collect (hn : ∀ᶠ i in l, 0 < n i) (hm : ∀ᶠ i in l, 0 < m i)
    {F : NHam D (cols l n)}
    (h : Beat (stretched M n) (m ∘ Sigma.fst) b F) :
    Beat M (n * m) b (collect F) := by
  have e : avg (n * m) (CG.collect F) =
      (avg (m ∘ Sigma.fst) F).aggregate _ (mass n)⁻¹ := by
    have em : (mass (n * m))⁻¹ = (mass m)⁻¹ * (mass n)⁻¹ := by
      have : mass (n * m) = mass n * mass m := funext fun _ => Nat.cast_mul ..
      rw [this]
      exact funext fun _ => mul_inv_rev ..
    change _ = (F.scale ((mass m)⁻¹ ∘ Sigma.fst)).aggregate _ (mass n)⁻¹
    rw [avg, CG.collect, scale_aggregate, mul_one, em, aggregate_scale_fst, scale_aggregate]
  have bd : (fun i => (mass n)⁻¹ i * (Fintype.card (Fin (n i)) : ℝ)) =O[l] (1 : ι → ℝ) := by
    simp only [Fintype.card_fin]
    exact share_le (Eventually.of_forall fun _ => le_rfl) hn
  have ec : (fun i => (mass n)⁻¹ i * ∑ _ : Fin (n i), (1 : ℝ)) =ᶠ[l] 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact invMass_mul hn
  refine ⟨(hn.and hm).mono fun _ hi => Nat.mul_pos hi.1 hi.2, ?_, fun hb => ?_⟩
  · rw [e]
    exact (h.tick.aggregate bd).congr ec
  · rw [e]
    exact ((h.mark hb).aggregate bd).congr ec

end Beat

theorem Sheet.Small.beat {c : Len ι} {s : Sheet D l c} (hs : s.Small k.M) (hc : Few k.M c.val)
    (h : Beat k.M n b s.linear) :
    Beat k.M n b (s.fuse k) :=
  h.perturb (hs.higher hc)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CG
