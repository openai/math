module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Loom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Sharp

/-! # Meromorphic models and obstruction

A model `m` simply specifies a function at each point. An obstruction to
realizing it globally is a Web representative (after fill). Work with the
relation. This file includes single-model and finite-list wrappers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

/-- Family of prescribed germs; sometimes used with no finiteness. -/
abbrev Model (X : Type) := X → X → ℂ

/-- Single-point model. -/
def one (x : X) (f : X → ℂ) : Model X :=
  fun y => if y=x then f else 0

variable {f g : X → ℂ} {x y : X}

/-- The obstruction. -/
def Web.Obs (w : Web X) (m : Model X) (q : w.Q) : Prop :=
  w.Rep (fun x => fill (m x)) q

namespace Web.Obs
variable {w : Web X} {m n : Model X} {q r : w.Q}

lemma unique (h : w.Obs m q) (h' : w.Obs m r) : q = r := Rep.unique h h'

lemma add (h : w.Obs m q) (h' : w.Obs n r) : w.Obs (m+n) (q+r) := by
  simp only [Obs,Pi.add_apply,map_add]
  exact Rep.add h h'

lemma sub (h : w.Obs m q) (h' : w.Obs n r) : w.Obs (m-n) (q-r) := by
  simp only [Obs, Pi.sub_apply, map_sub]; exact Rep.sub h h'

lemma smul (h : w.Obs m q) (a : ℂ) : w.Obs (a • m) (a • q) := by
  simp only [Obs, Pi.smul_apply, map_smul]; exact Rep.smul h a

lemma soluble (f : X → ℂ) (h : ∀ x, Depth x 0 (f - m x)) :
    w.Obs m 0 :=
  Rep.zero_iff.mpr ⟨fill f, fun x => by simpa only [map_sub] using (h x).fill_hol⟩

lemma solve (h : w.Obs m 0) (hm : ∀ x, Mer x (m x)) :
    ∃ f, ∀ x, Depth x 0 (f - m x) := by
  obtain ⟨f,hf⟩ := Rep.zero_iff.mp h
  exact ⟨f, fun x => (hf x).depth.congr ((EventuallyEq.refl _ _).sub (hm x).fill_eq)⟩

lemma trivial (h : ∀ x, Depth x 0 (m x)) : w.Obs m 0 :=
  soluble 0 fun x => by simpa using (h x).neg

lemma zero : w.Obs 0 0 := trivial fun _ => depth_zero

lemma change (h : w.Obs m q) (he : ∀ x, Depth x 0 (n x - m x)) :
    w.Obs n q := by
  have ht : w.Obs (n - m) 0 := trivial he
  simpa using ht.add h

lemma eq (h : w.Obs m q) (h' : w.Obs n r)
    (he : ∀ x, Depth x 0 (m x - n x)) : q = r :=
  h.unique (h'.change he)

lemma sum {ι : Type*} {f : ι → Model X} {q : ι → w.Q} {s : Finset ι}
    (h : ∀ i ∈ s, w.Obs (f i) (q i)) :
    w.Obs (∑ i ∈ s, f i) (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))

end Web.Obs

/-- Single-point obstruction. -/
def Web.Block (w : Web X) (x : X) (f : X → ℂ) (q : w.Q) : Prop :=
  w.Obs (one x f) q

namespace Web.Block
variable {w : Web X} {q r : w.Q}

lemma change (h : w.Block x f q) (he : Depth x 0 (g - f)) :
    w.Block x g q := by
  apply Obs.change h
  intro y
  by_cases hy : y=x
  · subst y; simpa [one]
  · simpa [one,hy] using (depth_zero (x:=y) (n:=0))

lemma eq (h : w.Block x f q) (h' : w.Block x g r)
    (he : Depth x 0 (f - g)) : q = r :=
  Obs.unique h (h'.change he)

lemma add (h : w.Block x f q) (h' : w.Block x g r) :
    w.Block x (f+g) (q+r) := by
  rw [Block, show one x (f+g) = one x f + one x g from funext fun y => by
    by_cases hy : y=x <;> simp [one,hy]]
  exact Obs.add h h'

lemma smul (h : w.Block x f q) (a : ℂ) :
    w.Block x (a • f) (a • q) := by
  rw [Block, show one x (a • f) = a • one x f from funext fun y => by
    by_cases hy : y=x <;> simp [one,hy]]
  exact Obs.smul h a

lemma trivial (h : Depth x 0 f) : w.Block x f 0 := by
  apply Obs.trivial
  intro y
  by_cases hy : y=x
  · subst y; simpa [one]
  · simpa [one,hy] using (depth_zero (x:=y) (n:=0))

lemma zero : w.Block x 0 0 := trivial depth_zero

lemma sum {ι : Type*} {f : ι → X → ℂ} {q : ι → w.Q} {s : Finset ι}
    (h : ∀ i ∈ s, w.Block x (f i) (q i)) :
    w.Block x (∑ i ∈ s, f i) (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))

end Web.Block

lemma Web.Obs.batch {w : Web X} {s : Finset X} {m : Model X} {q : X → w.Q}
    (h : ∀ x ∈ s, w.Block x (m x) (q x))
    (he : ∀ x ∉ s, Depth x 0 (m x)) :
    w.Obs m (∑ x ∈ s, q x) := by
  apply (sum h).change
  intro x
  simp only [Finset.sum_apply, one]
  by_cases hx : x ∈ s
  · simpa [hx] using (depth_zero (x:=x) (n:=0))
  · simpa [hx] using he x hx

variable [CompactSpace X] [ConnectedSpace X]

/-- Model order for pole mode n. -/
def mode (n : ℕ) : ℤ := -n - 1

/-- A finite-growing obstruction spectrum.

`l.q x`''s zeroth coefficient `l.node x` is the first obstruction for x,
and higher coefficients correspond to higher order poles.
-/
structure Spectrum (X : Type) [MetricSpace X] [Surface X] [CompactSpace X] [ConnectedSpace X] where
  w : Web X
  l : Loom X w.Q
  pole : X → ℕ → X → ℂ
  sharp : ∀ x n, Sharp x (mode n) (pole x n)
  block : ∀ x n, w.Block x (pole x n) ((l.q x).c n)

namespace Spectrum
variable (p : Spectrum X)

lemma block_exists (hf : Mer x f) :
    ∃ q ∈ p.l.space, p.w.Block x f q := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨n,hn⟩ : ∃ n : ℕ, -(n:ℤ) ≤ k := ⟨(-k).toNat, by omega⟩
  replace hk := hk.weaken hn
  clear hn k
  induction n generalizing f with
  | zero =>
    exact ⟨0,p.l.space.zero_mem,Web.Block.trivial (by simpa using hk)⟩
  | succ n ih =>
    rw [show -(↑(n+1):ℤ) = mode n by unfold mode; omega] at hk
    obtain ⟨a,ha⟩ := hk.peel (p.sharp x n)
    rw [show mode n + 1 = -(n:ℤ) by unfold mode; omega] at ha
    obtain ⟨q,hq,h⟩ := ih ha
    exact ⟨_,p.l.space.add_mem hq (p.l.space.smul_mem a (p.l.coeff_mem x n)), by simpa using h.add ((p.block x n).smul a)⟩

lemma obs_exists {m : Model X} (hm : ∀ x, Mer x (m x))
    (hfin : {x | ¬ Depth x 0 (m x)}.Finite) :
    ∃ q ∈ p.l.space, p.w.Obs m q := by
  choose q hq h using fun x => p.block_exists (hm x)
  refine ⟨_,p.l.space.sum_mem (fun x _ => hq x),
    Web.Obs.batch (s:=hfin.toFinset) (fun x _ => h x) ?_⟩
  simp

/-- At any fixed point, arbitrary vector can be attained with bounded pole order. -/
lemma block_all (c : X) :
    ∃ N : ℕ, ∀ q ∈ p.l.space, ∃ f, Depth c (-(N:ℤ)) f ∧ p.w.Block c f q := by
  obtain ⟨s,hs⟩ := p.l.pick_coeff c
  refine ⟨s.sup (fun n => n+1), fun q hq => ?_⟩
  obtain ⟨a,rfl⟩ := hs.writes hq
  refine ⟨∑ n ∈ s, a n • p.pole c n, depth_sum ?_, Web.Block.sum (fun n _ => (p.block _ _).smul _)⟩
  intro n hn
  refine ((p.sharp c n).depth.smul _).weaken ?_
  have := Finset.le_sup (f:=fun n => n+1) hn
  unfold mode; omega

include p

/-- Correct a problem at one point. -/
lemma solve_away (c : X) :
    ∃ N : ℕ, ∀ m : Model X, (∀ x, Mer x (m x)) → {x | ¬ Depth x 0 (m x)}.Finite →
      ∃ f, Depth c (-(N:ℤ)) (f - m c) ∧ ∀ x, x ≠ c → Depth x 0 (f - m x) := by
  obtain ⟨N,hN⟩ := p.block_all c
  refine ⟨N, fun m hm hfin => ?_⟩
  obtain ⟨q,hq,h⟩ := p.obs_exists hm hfin
  obtain ⟨g,hg,hg'⟩ := hN q hq
  have hm' (x : X) : Mer x ((m - one c g) x) := by
    by_cases hx : x=c
    · subst x; simpa [one] using (hm c).sub hg.mer
    · simpa [one,hx] using hm x
  obtain ⟨f,hf⟩ := Web.Obs.solve (w:=p.w) (by simpa using h.sub hg') hm'
  simp only [Pi.sub_apply,one] at hf
  refine ⟨f, ?_, fun x hx => by simpa [hx] using hf x⟩
  simpa [show f - (m c - g) - g = f - m c by abel] using ((hf c).weaken (by omega)).sub hg

lemma one_mer (c : X) (n : ℕ) (x : X) : Mer x (one c (p.pole c n) x) := by
  by_cases hx : x=c
  · subst x; simpa [one] using (p.sharp c n).depth.mer
  · rw [one,_root_.ite_eq_right hx]; exact (depth_zero (n:=0)).mer

lemma one_fin (c : X) (n : ℕ) :
    {x | ¬ Depth x 0 (one c (p.pole c n) x)}.Finite :=
  (finite_singleton c).subset fun x hx => not_ne_iff.mp fun he => hx (by rw [one,_root_.ite_eq_right he]; exact depth_zero)

lemma lone_pole (c : X) :
    ∃ f, (∃ n < 0, Sharp c n f) ∧ ∀ x, x ≠ c → HolAt f x := by
  obtain ⟨N,hN⟩ := p.solve_away c
  obtain ⟨f,hf,hreg⟩ := hN _ (p.one_mer c N) (p.one_fin c N)
  simp only [one,ite_true] at hf
  have hs := (p.sharp c N).of_diff hf (by unfold mode; omega)
  refine ⟨fill f, ⟨_, by unfold mode; omega, hs.congr hs.depth.mer.fill_eq.symm⟩,
    fun x hx => Depth.fill_hol (by simpa [one,hx] using hreg x hx)⟩

lemma simple_pole {c y : X} (hy : y ≠ c) :
    ∃ f, Sharp y (-1) f ∧ Mer c f ∧ ∀ x, x ≠ c → x ≠ y → HolAt f x := by
  obtain ⟨N,hN⟩ := p.solve_away c
  obtain ⟨f,hc,h⟩ := hN _ (p.one_mer y 0) (p.one_fin y 0)
  have hy' := h y hy
  simp only [one,ite_true] at hy'
  have hs := (p.sharp y 0).of_diff hy' (by decide)
  simp only [one,_root_.ite_eq_right (Ne.symm hy), sub_zero] at hc
  exact ⟨fill f, hs.congr hs.depth.mer.fill_eq.symm, hc.mer.congr hc.mer.fill_eq.symm,
    fun x hx hx' => Depth.fill_hol (by simpa [one,hx'] using h x hx)⟩

end Spectrum
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
