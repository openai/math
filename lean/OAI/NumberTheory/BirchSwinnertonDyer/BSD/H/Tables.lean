module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Matrices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArrayPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Tables and quote
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

section
variable {P Q K : Type} [CommSemiring K] {I J Λ Γ : Type}

theorem Match.matmul [Fintype Λ] {L : Layout P I} {a : Λ → I → K}
    {M : Layout P J} {b : Λ → J → K} {r} (h : Match L a M b r)
    (f : Matrix Γ Λ K) :
    Match L (f * Matrix.of a) M (f * Matrix.of b) r where
  left {g i} hi := by
    obtain ⟨l,-,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact h.left (right_ne_zero_of_mul hl)
  right {g i} hi := by
    obtain ⟨l,-,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact h.right (right_ne_zero_of_mul hl)
  agrees := h.agrees
  score := h.score
  entry {i j} hr _ := Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (h.entry hr l)

namespace Factor

section

variable [Fintype Λ]

/-- Apply matrix to rows, i.e. to label system. -/
def matmul (f : Matrix Γ Λ K) : Factor P K Λ → Factor P K Γ :=
  lift (fun L a => of L (f * Matrix.of a)) (fun h => of_eq.mpr ⟨_,h.matmul _⟩)

@[simp] theorem matmul_of (f : Matrix Γ Λ K) (L : Layout P I) (a : Λ → I → K) :
    matmul f (of L a) = of L (f * Matrix.of a) := rfl

variable (A : Factor P K Λ)

@[simp] theorem matmul_one [DecidableEq Λ] : matmul 1 A = A := by cases A; simp; rfl


@[simp] theorem matmul_matmul [Fintype Γ] {Δ : Type} (f : Matrix Γ Λ K) (g : Matrix Δ Γ K) :
    matmul g (matmul f A) = matmul (g * f) A := by
  cases A
  rw [matmul_of, matmul_of, matmul_of, Matrix.mul_assoc]
  rfl

theorem map_matmul (f : Matrix Γ Λ K) (g : P → Q) :
    map g (matmul f A) = matmul f (map g A) := by cases A; rfl

theorem scale_matmul (f : Matrix Γ Λ K) (c : ℝ) :
    scale c (matmul f A) = matmul f (scale c A) := by cases A; rfl

theorem mapCoeff_matmul {R : Type} [CommSemiring R] (f : Matrix Γ Λ K) (g : K →+* R) :
    mapCoeff g (matmul f A) = matmul (f.map g) (mapCoeff g A) := by
  cases A
  rw [matmul_of, mapCoeff_of, mapCoeff_of, matmul_of]
  exact of_congr rfl fun _ _ => by simp [Matrix.mul_apply]

@[simp] theorem matmul_mul_cash (f : Matrix Γ Λ K) (c : ℝ) :
    matmul f (A * cash c) = matmul f A * cash c := by cases A; simp [of_mul_cash]

theorem matmul_eq_pull [DecidableEq Λ] {f : Matrix Γ Λ K} (g : Γ → Λ)
    (h : ∀ n l, f n l = if g n = l then 1 else 0) :
    matmul f A = pull g A := by
  cases A
  rw [matmul_of, pull_of]
  exact of_congr rfl fun n i => by simp [Matrix.mul_apply, h]

theorem On.matmul {A : Factor P K Λ} {s} (h : A.On s) (f : Matrix Γ Λ K) :
    (Factor.matmul f A).On s := by
  obtain ⟨_,_,_,h',rfl⟩ := h.exists_of
  exact .of h' _

theorem Interp.matmul [PseudoMetricSpace P] {A B C : Factor P K Λ} {t}
    (h : Interp t A B C) (f : Matrix Γ Λ K) :
    Interp t (Factor.matmul f A) (Factor.matmul f B) (Factor.matmul f C) := by
  obtain ⟨_,_,_,_,_,hh,rfl,rfl,rfl⟩ := h
  exact .of hh _

end

theorem matmul_kron [Fintype Λ] [Fintype Γ] (A : Factor P K Λ) (B : Factor P K Γ)
    (f : Matrix I Λ K) (g : Matrix J Γ K) {fg : Matrix (I × J) (Λ × Γ) K}
    (h : ∀ i l, fg i l = f i.1 l.1 * g i.2 l.2) :
    matmul fg (pull Prod.fst A * pull Prod.snd B) =
      pull Prod.fst (matmul f A) * pull Prod.snd (matmul g B) := by
  cases A; cases B
  simp only [pull_of, of_mul, matmul_of]
  refine of_congr rfl fun i x => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply, h, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ => mul_mul_mul_comm ..

end Factor
end

namespace Row

open Filter Topology

variable {J : Type} {A B : Shape J} {K : Type}

/-- Table of rows, equivalently one factor per index. -/
def Scroll (A : Shape J) (K : Type) [Zero K] := ∀ j, Factor Point K (A j)

namespace Scroll

section

variable [CommRing K]

/-- Origin, symbol at zero. -/
def origin (A : Shape J) : Scroll A K := fun _ => .record 0 id

/-- Shift scores. -/
def shift (f : J → ℝ) (x : Scroll A K) : Scroll A K := fun j => x j * .cash (f j)

/-- Left multiply, acting on rows. -/
def act (f : Mat B A K) (x : Scroll A K) : Scroll B K := fun j => (x j).matmul (f j)

/-- Tensor. Product after pullback to common (paired) label. -/
def tensor (x : Scroll A K) (y : Scroll B K) : Scroll (A*B) K :=
  fun j => Factor.pull Prod.fst (x j) * Factor.pull Prod.snd (y j)

variable (x : Scroll A K)

@[simp] theorem origin_apply (j) :
    (origin A : Scroll A K) j = .record 0 id := rfl
@[simp] theorem shift_apply (f) (j) :
    x.shift f j = x j * .cash (f j) := rfl
@[simp] theorem act_apply (f : Mat B A K) (j) :
    x.act f j = (x j).matmul (f j) := rfl
@[simp] theorem tensor_apply (y : Scroll B K) (j) :
    x.tensor y j = Factor.pull Prod.fst (x j) * Factor.pull Prod.snd (y j) := rfl

@[simp] theorem act_one : x.act 1 = x := by
  classical
  funext j
  simp


variable {C D : Shape J}

@[simp] theorem act_act (g : Mat C B K) (f : Mat B A K) :
    (x.act f).act g = x.act (g ◆ f) := by funext j; simp

@[simp] theorem shift_zero : x.shift 0 = x := by funext j; simp

@[simp] theorem shift_shift (a b) :
    (x.shift a).shift b = x.shift (a+b) := by funext j; simp [Factor.cash_add, mul_assoc]

theorem act_shift (f : Mat B A K) (a) :
    (x.shift a).act f = (x.act f).shift a := by funext j; simp

theorem tensor_act (f : Mat C A K) (g : Mat D B K) (y : Scroll B K) :
    (x.act f).tensor (y.act g) = (x.tensor y).act (f ⍟ g) := by
  funext j
  symm
  exact Factor.matmul_kron _ _ _ _ (fun _ _ => rfl)

theorem act_tr_graph_apply (f : ∀ j, B j → A j) (j) :
    x.act (Mat.graph K f).tr j = Factor.pull (f j) (x j) := by
  classical
  exact Factor.matmul_eq_pull _ _ (fun _ _ => rfl)

theorem act_reindex_apply (e : Reindex A B) (j) :
    x.act (e.mat K) j = Factor.pull (e j).symm (x j) := by
  rw [← Mat.tr_tr (e.mat K), e.tr_mat]
  exact act_tr_graph_apply ..

end

end Scroll


/-- Samples, chart orientation, metric and temperature scaling, and
tensor functional. -/
structure Setup (J K : Type) [NormedField K] where
  u : Ultrafilter J
  e : Axis
  L : J → ℝ
  t : J → ℝ
  p : J → Flat.TF Point K
  L_pos (j) : 0 < L j
  t_pos (j) : 0 < t j
  scale : Tendsto (fun j => L j * t j) u atTop
  realizes (j) : (p j).Realizes
  large (j) : (p j).Large
  temp (j) : (p j).AtTemp (t j)
  invariant (j) (f : Base → Base) (hf : Isometry f) : (p j).Invariant (Space.map f)
  norm_surj {r : ℝ} : 0 ≤ r → ∃ x : K, ‖x‖ = r

namespace Setup

variable [NormedField K] (s : Setup J K)

/-- Right scrolls are placed to the right of their partners for the
positive separations tested in this construction. Translate *partner* to
the left. -/
def offset (d : ℝ) (j : J) : Point → Point :=
  Space.map (· + (-(s.L j * d) • (s.e : Base)))

def test (y x : Scroll A K) (d : ℝ) (j : J) : Factor Point K (A j) :=
  Factor.map (s.offset d j) (y j) * x j

def bill (y x : Scroll A K) (d : ℝ) (j : J) : EReal :=
  (s.test y x d j).price (s.p j) / (s.L j : EReal) -
    ((d * Real.log (A.card j) : ℝ) : EReal)

def quote (y x : Scroll A K) (d : ℝ) : EReal :=
  limUnder s.u (s.bill y x d)

theorem tendsto_quote (y x : Scroll A K) (d) :
    Tendsto (s.bill y x d) s.u (𝓝 (s.quote y x d)) :=
  (s.u.map _).le_nhds_lim

/-- Near-base cluster, radius o(s.L), only actual support matters. -/
def Near (x : Scroll A K) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ j in s.u,
    (x j).On {p | p ∈ Set.range Base.place ∧ dist p 0 ≤ ε * s.L j}

/-- Alignment. Used for positive-cardinality shapes. -/
structure Pair (y x : Scroll A K) : Prop where
  near_left : s.Near y
  near_right : s.Near x
  paired (d : ℝ) (hd : 0 < d) : s.quote y x d = 0
  left (d : ℝ) (hd : 0 < d) : s.quote y (.origin A) d ≠ ⊤
  right (d : ℝ) (hd : 0 < d) : s.quote (.origin A) x d ≠ ⊤

/-- Admits a partner. -/
def Aligned (x : Scroll A K) : Prop := ∃ y, s.Pair y x

variable {s} {x x' y y' : Scroll A K}

theorem Pair.aligned (h : s.Pair y x) : s.Aligned x := ⟨_,h⟩

theorem near_origin : s.Near (.origin A) := by
  intro ε hε
  refine Eventually.of_forall fun j => Factor.on_record ?_ _
  exact ⟨⟨0,rfl⟩, by simpa using mul_nonneg hε.le (s.L_pos j).le⟩

theorem Near.act (h : s.Near x) (f : Mat B A K) : s.Near (x.act f) :=
  fun ε hε => (h ε hε).mono fun _ hj => hj.matmul _

theorem Near.shift (h : s.Near x) (f) : s.Near (x.shift f) :=
  fun ε hε => (h ε hε).mono fun _ hj => hj.mul (Factor.on_cash _)

theorem Near.tensor (h : s.Near x) {z : Scroll B K} (g : s.Near z) :
    s.Near (x.tensor z) :=
  fun ε hε => ((h ε hε).and (g ε hε)).mono fun _ hj =>
    (hj.1.pull _).mul (hj.2.pull _)

theorem Near.congr (h : s.Near x) (e : ∀ᶠ j in s.u, x j = x' j) :
    s.Near x' := fun ε hε => by
  filter_upwards [h ε hε, e] with j hj ej
  rwa [← ej]

theorem quote_congr (f : ∀ᶠ j in s.u, y j = y' j) (e : ∀ᶠ j in s.u, x j = x' j) (d) :
    s.quote y x d = s.quote y' x' d := by
  refine tendsto_nhds_unique ((s.tendsto_quote y x d).congr' ?_) (s.tendsto_quote y' x' d)
  filter_upwards [f,e] with j fj ej
  simp only [bill, test, fj, ej]

theorem Pair.congr (h : s.Pair y x)
    (f : ∀ᶠ j in s.u, y j = y' j) (e : ∀ᶠ j in s.u, x j = x' j) :
    s.Pair y' x' where
  near_left := h.near_left.congr f
  near_right := h.near_right.congr e
  paired d hd := (quote_congr f e _).symm.trans (h.paired d hd)
  left d hd := (quote_congr f (.of_forall fun _ => rfl) _).symm.trans_ne (h.left d hd)
  right d hd := (quote_congr (.of_forall fun _ => rfl) e _).symm.trans_ne (h.right d hd)

/-- Real form of quote. -/
theorem quote_eq_coe_iff (d z : ℝ) :
    s.quote y x d = z ↔
      (∀ᶠ j in s.u, (s.test y x d j).Bdd (s.p j)) ∧
      Tendsto (fun j => (s.test y x d j).cost (s.p j) / s.L j - d * Real.log (A.card j))
        s.u (𝓝 z) := by
  rw [← EReal.tendsto_coe]
  have f (j) (h : (s.test y x d j).Bdd (s.p j)) :
      s.bill y x d j =
      (((s.test y x d j).cost (s.p j) / s.L j - d * Real.log (A.card j) : ℝ) : EReal) := by
    rw [bill,h.price_eq,EReal.coe_sub,EReal.coe_div]
  constructor
  · intro h
    have q := s.tendsto_quote y x d
    rw [h] at q
    have hb : ∀ᶠ j in s.u, (s.test y x d j).Bdd (s.p j) := by
      filter_upwards [q.eventually (Ioo_mem_nhds (EReal.bot_lt_coe z) (EReal.coe_lt_top z))] with j hj
      constructor
      · intro e
        exact hj.1.ne' (by
          rw [bill,e,div_eq_mul_inv,← EReal.coe_inv,
            EReal.bot_mul_coe_of_pos (inv_pos.mpr (s.L_pos _)), EReal.bot_sub])
      · intro e
        exact hj.2.ne (by
          rw [bill,e,div_eq_mul_inv,← EReal.coe_inv,
            EReal.top_mul_coe_of_pos (inv_pos.mpr (s.L_pos _)), EReal.top_sub_coe])
    exact ⟨hb,q.congr' (hb.mono f)⟩
  · rintro ⟨hb,h⟩
    exact tendsto_nhds_unique ((s.tendsto_quote ..).congr' (hb.mono f)) h

end Setup
end Row
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
