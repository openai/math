module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyPane


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial
open _root_.CategoryTheory CategoryTheory Real P2 P3 Columns Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound Box Proxy

structure Profile where
  x : ℝ
  X : Pole
  S : Pane arch
  below : S.Below X
  level : S.depth = S.depth.width • Pole.atBase arch

variable {R : Realization} [R.World]
    {A B C : Coeff} {j : A ⟶ B} {k : B ⟶ C}
    {s : Matrix.Splitting j.matrix k.matrix}

namespace Profile

variable (P : Profile)

abbrev W (R : Realization) [R.World] : R.Rect := single P.x P.X

abbrev L (R : Realization) [R.World] : R.Rect := single P.x P.S.τ


abbrev eyeRaw (R : Realization) [R.World] (p n) :=
  RawOver.forget (R.palette {P.x}) ⋙ R.eye p n

abbrev reading (R : Realization) [R.World] (p n) (f : Local arch ℤ) :
    (R.eye p n).obj (R.rectW.obj (P.W R)) ⟶ (R.eye p n).obj (R.rectW.obj (P.L R)) :=
  (P.eyeRaw R p n).map (P.S.read (R.sWire P.x) P.X) ≫
  (P.eyeRaw R p n).map (emit (R.binary_sWire P.x) P.S f)

variable {E : R.Rect}

/-- Follow a column of readings by the row g (in an eye). -/
def seen (g : A.ι → Op (P.L R) E) (p n) (τ : A.ι → Local arch ℤ) :
    (R.eye p n).obj (R.rectW.obj (P.W R)) ⟶ (R.eye p n).obj (R.rectW.obj E) :=
  ∑ a, P.reading R p n (τ a) ≫ (R.eye p n).map (g a)

structure Painted (s : Matrix.Splitting j.matrix k.matrix) (c : C.ι)
    (g : A.ι → Op (P.L R) E) where
  σ (p : Nat.Primes) (n : ℕ) (a b : A.ι) : Local arch ℤ
  τ (p : Nat.Primes) (n : ℕ) (a : A.ι) : Local arch ℤ
  σ_eq p n x a b : ((σ p n a b x : ℤ) : ZMod (p.val ^ n)) = residue A p n x a b
  τ_eq p n x a : ((τ p n a x : ℤ) : ZMod (p.val ^ n)) = offDiag s p n x a c
  kills p n b : P.seen g p n (fun a => σ p n a b) = 0


variable {P} {c : C.ι} {g : A.ι → Op (P.L R) E}

def Painted.test (h : P.Painted s c g) : Tests (P.W R) E :=
  fun p n => P.seen g p n (h.τ p n)

variable (P)

/-- Ask at sufficient budget. -/
structure Ask where
  v : ℝ
  m : ℕ
  one_le : 1 ≤ v
  wide : P.X.width ≤ exp v
  deep : P.S.depth.width ≤ exp v
  large : 1 < m
  small : log m ≤ exp v

variable {P}

abbrev Ask.query (a : P.Ask) : Query :=
  ⟨P.x,P.X,P.S,a.v,a.m,P.below,P.level,a.one_le,a.wide,a.deep,a.large,a.small⟩

variable {q : P.Ask}

open Category Limits Preadditive

private lemma congruent {X Y} {f g : X ⟶ Y} {p : Nat.Primes} {n : ℕ}
    (h : Congruent (p.val ^ n) f g) :
    (P.eyeRaw R p n).map f = (P.eyeRaw R p n).map g := by
  obtain ⟨z,hz⟩ := h
  have a : p.val ^ n • 𝟙 ((P.eyeRaw R p n).obj X) = 0 :=
    CoeffMod.map_char (R.eval.flip.obj X.raw) _
  rw [← sub_eq_zero, ← Functor.map_sub, hz, Functor.map_nsmul, ← id_comp ((P.eyeRaw R p n).map z),
    ← nsmul_comp,a,zero_comp]


private lemma cover (h : P.Painted s c g) (r : Answer R s q.query c) :
    Covers h.test q.m (∑ a, ((r.F a).raw : Op (P.W R) (P.L R)) ≫ g a) := by
  intro p n hd
  let F (a) : Op (P.W R) (P.L R) := (r.F a).raw
  let z (b) : Op (P.W R) (P.W R) := (r.z b).raw
  change (R.eye p n).map (∑ a, F a ≫ g a) = _
  have e a : (R.eye p n).map (F a) =
      (∑ b, (R.eye p n).map (z b) ≫ P.reading R p n (h.σ p n a b)) +
      P.reading R p n (h.τ p n a) := by
    have w := congruent (P := P) (r.square p n hd a (h.σ p n a) (h.τ p n a)
      (fun _ _ => h.σ_eq ..) (fun _ => h.τ_eq ..))
    simp only [Functor.map_add,Functor.map_sum,Functor.map_comp] at w
    exact w
  simp only [Functor.map_sum,Functor.map_comp,e, add_comp, Finset.sum_add_distrib,
    sum_comp, assoc]
  rw [Finset.sum_comm]
  change _ + h.test p n = h.test p n
  rw [add_eq_right]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← comp_sum]
  change _ ≫ P.seen g p n (fun a => h.σ p n a b) = _
  rw [h.kills, comp_zero]


private lemma over (r : Answer R s q.query c) {S : Set ℝ} (hx : P.x ∈ S)
    (hg : ∀ a, (g a).over (R.palette S)) :
    (∑ a, ((r.F a).raw : Op (P.W R) (P.L R)) ≫ g a).over (R.palette S) := by
  refine Finset.sum_induction _ (fun f => Proj.Hom.over f _) (fun _ _ => Proj.Hom.over.add) .zero ?_
  intro a _
  exact Proj.Hom.over.comp
    (fun i j => R.palette.mono (Set.singleton_subset_iff.mpr hx) ((r.F a).raw_over i j))
    (hg a)

private lemma majorant {ι : Type*} [Fintype ι] (p : ι → Growth) :
    ∃ t : Growth, ∀ i v, p i v ≤ t v := by
  classical
  suffices ∀ s : Finset ι, ∃ t : Growth, ∀ i ∈ s, ∀ v, p i v ≤ t v by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨p i+t, fun j hj v => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_add_of_nonneg_right (t.nonneg _)
    · exact (ht _ hj _).trans (le_add_of_nonneg_left ((p i).nonneg _))

end Profile

/-- Project the off-diagonal column c modulo the kernel readings. -/
theorem project {ι : Type} {b : Budget ι} (hb : b.Light) (P : ι → Profile)
    (hx : WidthOK b (fun i => (P i).X)) (hs : WidthOK b (fun i => (P i).S.τ))
    {S : ι → Set ℝ} (mem : ∀ i, (P i).x ∈ S i)
    (o : Output R s) (c : C.ι)
    {E : ι → R.Rect} (hE : Fast b E)
    (g : ∀ i, A.ι → Op ((P i).L R) (E i))
    (hg : ∀ a, R.plot.Good b (fun i => (g i a).matrix))
    (supp : ∀ i a, (g i a).over (R.palette (S i)))
    (h : ∀ i, (P i).Painted s c (g i)) :
    ∃ f : ∀ i, Op ((P i).W R) (E i),
      R.plot.Good b (fun i => (f i).matrix) ∧
      (∀ i, (f i).over (R.palette (S i))) ∧
      ∀ i p n, (R.eye p n).map (f i) = (h i).test p n := by
  obtain ⟨w,hw⟩ := (hb.scaledModerate_iff.mp hx.sm).bound
  obtain ⟨d,hd⟩ := (hb.scaledModerate_iff.mp (WidthOK.pane_iff.mp hs)).bound
  obtain ⟨K,hK,out⟩ := o.cost c
  choose p hp using fun a =>
    price_of_good (Fast.single _ hs) hE (fun i => g i a) (hg a)
  obtain ⟨t,ht⟩ := Profile.majorant p

  let N : ℝ := Fintype.card A.ι
  have nn : 0 ≤ N := Nat.cast_nonneg _
  have fac : 4 * N ≤ exp (4*N) := by linarith [add_one_le_exp (4*N)]
  let z := Growth.const (4*N)
  have zz v : z v = 4*N := abs_of_nonneg (by positivity)
  let u := Growth.id + w + d + z
  apply realize hb (Fast.single _ hx) hE _ _ (z + (Growth.const K * u + t.comp u))
  intro i v hv m hm sm
  have bu := b.one_le_u i
  have e : u v = v + w v + d v + 4*N := by
    simp [u, zz, show 0 ≤ v by linarith]
  have v' : v ≤ u v := by linarith [w.nonneg v,d.nonneg v]
  have vl : |b.u i| ≤ v := by rwa [abs_of_nonneg (by linarith)]
  let q : (P i).Ask :=
    ⟨u v,m,bu.trans (hv.trans v'),
    (le_posPart _).trans ((le_abs_self _).trans ((hw i).trans
      (exp_le_exp.mpr (by linarith [w.mono vl,d.nonneg v])))),
    (le_abs_self _).trans ((hd i).trans
      (exp_le_exp.mpr (by linarith [d.mono vl,w.nonneg v]))),
    hm,sm.trans (exp_le_exp.mpr v')⟩
  let r := o.ans q.query c
  refine ⟨_,Profile.cover (h i) r,Profile.over r (mem i) (supp i),?_⟩
  have price := Price.sum fun a => (out q.query a).comp
    ((hp a i _ (hv.trans v') m).mono (exp_le_exp.mpr (ht a _)) le_rfl)

  refine (R.digitCost_mono _ _ le_rfl ?_).trans
    ((price.bound 4 (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [Growth.add_apply,Growth.mul_apply,Growth.comp_apply,Growth.const_apply,
      abs_of_nonneg hK,zz,exp_add]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right fac (by positivity)
  · change N * (exp (-u v) + exp (-u v)) ≤ exp (-v)
    rw [← two_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (show N*2 ≤ exp (4*N) by linarith) (exp_pos _).le).trans
      (by rw [← exp_add]; exact exp_le_exp.mpr (by linarith [w.nonneg v,d.nonneg v]))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial
