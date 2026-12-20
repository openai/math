module

public import OAI.NumberTheory.EllipticRank.LEX.Bid

/-! Free knowledge and valid generator calculus. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace
variable {τ : E.Trace} {v : E.Mode} {X Y : Test (E.port v) E.Ω}
  {A B C : Exact E.Ω} {a : ℝ}

lemma limit_of_eventually (g : τ.Supported) (x : Based τ.roots X)
    (h : ∀ S ∈ 𝓝 a, ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, τ.bill c v X κ ∈ S) :
    τ.Limit v X a := by
  filter_upwards [g.charts,x.charts] with c p t
  intro S hs
  obtain ⟨_,s,b⟩ := ((p.bill_stable t).and (h S hs)).exists
  exact (s.and b).mono fun κ k => show τ.bill c v X κ ∈ S by rw [← k.1]; exact k.2

lemma Limit.discount (h : τ.Limit v Y a)
    (g : τ.Supported) (x : Based τ.roots X)
    (l : τ.Discount v X Y 0) (r : τ.Discount v Y X 0) : τ.Limit v X a := by
  refine limit_of_eventually g x fun S hs => ?_
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [h,l _ (half_pos pos),r _ (half_pos pos)] with c t u b
  filter_upwards [t.eventually (Metric.ball_mem_nhds a (half_pos pos)),u,b] with κ p i j
  specialize i 0
  specialize j 0
  simp only [add_zero] at i j
  apply ball
  simp only [Metric.mem_ball,Real.dist_eq,abs_lt] at p ⊢
  constructor <;> linarith only [i,j,p.1,p.2]

namespace Knows

lemma may (h : τ.Knows A B) (d) : τ.May (A.stamp d) (B.stamp d) := by
  intro v
  rw [add_comm]
  exact h.free d v

lemma mk' (b : ∀ {s : Set E.Root}, ↑τ.roots ⊆ s → Based s B → Based s A)
    (f : ∀ d, τ.May (A.stamp d) (B.stamp d)) : τ.Knows A B where
  based := b
  free d v := by rw [add_comm]; exact f d v

/-- If determined after forgetting depths. -/
lemma blind (l : A.stamp 0 ≤ B.stamp 0) : τ.Knows A B := by
  refine mk' (fun _ b => Based.stamp_iff.mp ((Based.stamp_iff.mpr b).down l)) fun d => ?_
  exact .le (by simpa using Test.stamp_mono d l)

lemma le (l : A ≤ B) : τ.Knows A B := blind (Test.stamp_mono _ l)

lemma refl : τ.Knows A A := le le_rfl

lemma trans (h : τ.Knows A B) (k : τ.Knows B C) : τ.Knows A C :=
  mk' (fun l b => h.based l (k.based l b)) (fun d => by simpa using (h.may d).trans (k.may d))

lemma down (h : τ.Knows A B) (l : C ≤ A) : τ.Knows C B := (le l).trans h

lemma up (h : τ.Knows A B) (l : B ≤ C) : τ.Knows A C := h.trans (le l)

lemma add (h : τ.Knows A C) (k : τ.Knows B C) : τ.Knows (A+B) C :=
  mk' (fun l b => (h.based l b).add (k.based l b))
    (fun d => by simpa using (h.may d).add (k.may d))

lemma bind (h : τ.Knows A B) (k : τ.Knows C (B+A)) : τ.Knows C B :=
  k.trans (refl.add h)

lemma zero : τ.Knows 0 A := le Test.nonneg

lemma sum {ι : Type*} {s : Finset ι} {A : ι → Exact E.Ω}
    (h : ∀ i ∈ s, τ.Knows (A i) B) : τ.Knows (∑ i ∈ s, A i) B :=
  Finset.sum_induction _ (fun x => τ.Knows x B) (fun _ _ => add) zero h

lemma add_iff : τ.Knows (A+B) C ↔ τ.Knows A C ∧ τ.Knows B C :=
  ⟨fun h => ⟨h.down Test.fst_le,h.down Test.snd_le⟩, fun h => h.1.add h.2⟩

lemma sum_iff {ι : Type*} {s : Finset ι} {A : ι → Exact E.Ω} :
    τ.Knows (∑ i ∈ s, A i) B ↔ ∀ i ∈ s, τ.Knows (A i) B :=
  ⟨fun h _ m => h.down (Test.le_sum m), sum⟩

lemma congr {A' B'} (l : A.stamp 0 = A'.stamp 0) (r : B.stamp 0 = B'.stamp 0) :
    τ.Knows A B ↔ τ.Knows A' B' :=
  ⟨fun h => ((blind l.ge).trans h).trans (blind r.le),
    fun h => ((blind l.le).trans h).trans (blind r.ge)⟩

@[simp] lemma stamp_l {d} : τ.Knows (A.stamp d) B ↔ τ.Knows A B :=
  congr (by simp) rfl
@[simp] lemma stamp_r {d} : τ.Knows A (B.stamp d) ↔ τ.Knows A B :=
  congr rfl (by simp)

@[simp] lemma shift_l {d} : τ.Knows (A.shift d) B ↔ τ.Knows A B :=
  congr (by simp) rfl
@[simp] lemma shift_r {d} : τ.Knows A (B.shift d) ↔ τ.Knows A B :=
  congr rfl (by simp)

@[simp] lemma dil_l {d} : τ.Knows (A.dil d) B ↔ τ.Knows A B :=
  congr (by simp) rfl
@[simp] lemma dil_r {d} : τ.Knows A (B.dil d) ↔ τ.Knows A B :=
  congr rfl (by simp)

@[simp] lemma retime_l {d} : τ.Knows (A.retime d) B ↔ τ.Knows A B :=
  congr (by simp) rfl
@[simp] lemma retime_r {d} : τ.Knows A (B.retime d) ↔ τ.Knows A B :=
  congr rfl (by simp)

lemma on_trace (h : τ.Knows A B) : Based τ.roots B → Based τ.roots A :=
  h.based (Set.Subset.refl _)

end Knows

variable {F G H : Type} {f : E.Ω → F} {g : E.Ω → G}

lemma knows_tap {d} : τ.Knows (tap f d) B ↔ τ.Live B f :=
  Knows.congr rfl rfl

namespace Live

lemma tap (h : τ.Live B f) (d) : τ.Knows (Env.tap f d) B := knows_tap.mpr h

lemma at_depth (h : τ.Live B f) (d) : τ.May (Env.tap f d) (B.stamp d) :=
  h.may d

lemma of (h : τ.Live B f) (k : ∀ x y, f x = f y → g x = g y) : τ.Live B g :=
  h.down (Test.exact_le.mpr fun _ _ a => k _ _ (a.eq le_rfl))

lemma map (h : τ.Live B f) (k : F → G) : τ.Live B (k ∘ f) :=
  h.of fun _ _ => congrArg k

lemma map₂ (h : τ.Live B f) (j : τ.Live B g) (k : F → G → H) :
    τ.Live B (fun x => k (f x) (g x)) :=
  (h.add j).down (Test.exact_le.mpr fun _ _ a => congrArg₂ k (a.eq Test.fst_le) (a.eq Test.snd_le))

lemma pair (h : τ.Live B f) (j : τ.Live B g) : τ.Live B (fun x => (f x, g x)) :=
  h.map₂ j _

lemma pi {ι : Type} [Finite ι] {F : ι → Type} {f : E.Ω → ∀ i, F i}
    (h : ∀ i, τ.Live B (fun x => f x i)) : τ.Live B f := by
  let := Fintype.ofFinite ι
  let t (i : ι) := Env.tap (fun x => f x i)
  have s : τ.Knows (∑ i, t i) B := .sum fun i _ => h i
  exact s.down (Test.exact_le.mpr fun _ _ a =>
    funext fun i => a.eq (Test.le_sum (T := t) (Finset.mem_univ i)))

lemma pull (h : τ.Live B f) (T : Exact F) : τ.Knows (T.pull f) B := by
  induction T using Test.plain_induction with
  | zero => exact .zero
  | exact => exact tap (h.map _) _
  | add _ _ i j => rw [Test.add_pull]; exact i.add j

lemma on (h : τ.Live B f) (b : Based τ.roots B) : On τ.roots f :=
  Based.exact_iff.mp (h.on_trace b)

end Live

namespace Good

lemma transfer (g : τ.Good A) (l : τ.Knows B A) (r : τ.Knows A B) :
    τ.Good B where
  supported := g.supported
  based := l.on_trace g.based
  base v := (g.base v).discount g.supported
    (Based.widen_iff.mpr (Based.stamp_iff.mpr (l.on_trace g.based)))
    ((l.may _).discount _) ((r.may _).discount _)

lemma add (g : τ.Good A) (l : τ.Knows B A) : τ.Good (A+B) :=
  g.transfer (.add .refl l) (.le Test.fst_le)

lemma tap (g : τ.Good A) (l : τ.Live A f) (d) : τ.Good (A + Env.tap f d) :=
  g.add (l.tap d)

/-- Validity of sandwich between an anchor and data known from that anchor.
Lower bound via a discount, not necessarily containment of the anchor. -/
lemma sandwich (g : τ.Good A) (h : τ.Knows X.solid A)
    (r : τ.Knows A X.solid)
    (low : τ.Discount v (widen (A.stamp 0)) (X.stamp 0) 0) :
    τ.Valid v X where
  supported := g.supported
  based := Based.solid_iff.mp (h.on_trace g.based)
  base := (g.base v).discount g.supported
    (Based.stamp_iff.mpr (Based.solid_iff.mp (h.on_trace g.based)))
    (((h.may _).discount _).down (by simpa using Test.le_solid (X.stamp 0)))
    low
  solid := (g.transfer h r).cold.base

lemma contains (g : τ.Good A) (h : τ.Knows X.solid A)
    (low : widen (A.stamp 0) ≤ X.stamp 0) : τ.Valid v X :=
  g.sandwich h (.blind (by simpa using Test.solid_mono low)) (.le low)

lemma valid_add (g : τ.Good A) (h : τ.Knows X.solid A) :
    τ.Valid v (widen A + X) :=
  g.contains (by simpa using Knows.refl.add h) (by simp)

lemma valid_pull (g : τ.Good A) (h : τ.Live A f) (T : Test (E.port v) F) :
    τ.Valid v (widen A + T.pull f) :=
  g.valid_add (by rw [Test.pull_solid]; exact h.pull _)

end Good

namespace Valid

lemma solid_valid (V : τ.Valid v X) : τ.Valid none X.solid where
  supported := V.supported
  based := Based.solid_iff.mpr V.based
  base := V.solid
  solid := by simpa using V.solid

/-- Transfer validity by upper and lower price comparisons at depth zero. -/
lemma transfer (V : τ.Valid v X)
    (h : τ.Knows Y.solid X.solid)
    (r : τ.Knows X.solid Y.solid)
    (l : τ.Discount v (Y.stamp 0) (X.stamp 0) 0)
    (k : τ.Discount v (X.stamp 0) (Y.stamp 0) 0) : τ.Valid v Y := by
  have y := h.on_trace V.solid_valid.based
  exact ⟨V.supported,Based.solid_iff.mp y,
    V.base.discount V.supported (Based.stamp_iff.mpr (Based.solid_iff.mp y)) l k,
    V.solid.discount V.supported (Based.stamp_iff.mpr y) (h.may _).cold (r.may _).cold⟩

lemma equivalent (V : τ.Valid v X)
    (l : Y.stamp 0 ≤ X.stamp 0) (r : X.stamp 0 ≤ Y.stamp 0) : τ.Valid v Y :=
  V.transfer (.blind (by simpa using Test.solid_mono l)) (.blind (by simpa using Test.solid_mono r))
    (.le l) (.le r)

/-- May append data known from part of hot test. -/
lemma add (V : τ.Valid v X)
    (h : τ.Knows Y.solid A)
    (l : widen (A.stamp 0) ≤ X.stamp 0) :
    τ.Valid v (X + Y) := by
  have k : τ.Knows A X.solid := .blind (by simpa using Test.solid_mono l)
  apply V.transfer
  · rw [Test.add_solid]; exact .add .refl (h.trans k)
  · rw [Test.add_solid]; exact .le Test.fst_le
  · rw [Test.add_stamp]
    exact (((h.may _).discount _).down
      (by simpa using Test.le_solid (Y.stamp 0))).append l
  · rw [Test.add_stamp]; exact .le Test.fst_le

lemma stitch (V : τ.Valid v X)
    (W : τ.Valid v Y) (U : τ.Valid none A) (s : Y.Stitch A X) :
    τ.q v X ≤ τ.q v Y + τ.p A := (W.bid.stitch U.bid s).bound V

lemma mono (V : τ.Valid v X) (W : τ.Valid v Y) (l : X ≤ Y) :
    τ.q v X ≤ τ.q v Y := (W.bid.down l).bound V

end Valid
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
