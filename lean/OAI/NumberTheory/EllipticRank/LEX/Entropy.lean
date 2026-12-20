module

public import OAI.NumberTheory.EllipticRank.LEX.Step

/-! Live entropy calculus. -/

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
variable {τ : E.Trace} {A B : Exact E.Ω} {F G : Type} {f : E.Ω → F} {h : E.Ω → G}
  {v : E.Mode} {T U : Test (E.port v) E.Ω}

namespace Good

lemma read (g : τ.Good A) (l : τ.Live A f) (d) :
    τ.Good (A.stamp 0 + Env.tap f d) :=
  (g.stamp 0).tap (Knows.stamp_r.mpr l) d

lemma H_at (g : τ.Good A) (l : τ.Live A f) {d} (p : 0 ≤ d) :
    τ.p (A.stamp 0 + Env.tap f d) = d * τ.H A f := by
  simpa [Env.tap,H] using (g.read l 1).scale p

lemma H_bid (g : τ.Good A) (l : τ.Live A f) :
    τ.Bid none (A.stamp 0 + Env.tap f 1) (τ.H A f) :=
  (g.read l 1).bid

lemma H_bid_at (g : τ.Good A) (l : τ.Live A f) {d} (p : 0 ≤ d) :
    τ.Bid none (A.stamp 0 + Env.tap f d) (d * τ.H A f) := by
  rw [← g.H_at l p]; exact (g.read l _).bid

lemma H_nn (g : τ.Good A) (l : τ.Live A f) : 0 ≤ τ.H A f :=
  g.zero.ge.trans ((g.stamp 0).cold.mono (g.read l 1).cold Test.fst_le)

end Good

variable {x y : ℝ}

lemma Bid.boundH (b : τ.Bid none (A.stamp 0 + tap f 1) x)
    (g : τ.Good A) (l : τ.Live A f) : τ.H A f ≤ x :=
  b.cold (g.read l _)

lemma Bid.furnish (b : τ.Bid none B y)
    (r : A.stamp 0 ≤ B) {C} (k : τ.Knows C A) :
    τ.Bid none (B + C.stamp 0) y :=
  b.free (k.may _) r

lemma Bid.preserve (b : τ.Bid v T x) (c : τ.Bid none B y)
    (r : A.stamp 0 ≤ B) (k : τ.Knows T.solid A) (s : T.Stitch B U) :
    τ.Bid v (T+U) (x+y) := by
  refine b.stitch (c.furnish r k) (.add ?_ (s.up le_rfl Test.fst_le))
  have i : T.Stitch (T.solid.stamp 0) T := by simpa using T.stitch_dil 1 0
  exact i.up le_rfl Test.snd_le

lemma Bid.extend (b : τ.Bid v T x) (k : τ.Knows T.solid A)
    (g : τ.Good A) (l : τ.Live A f) {a} (r : Test.exact a f ≤ T)
    (d : ℝ) (p : a ≤ d) :
    τ.Bid v (T + .exact d f) (x + (d-a)*τ.H A f) :=
  b.preserve (g.H_bid_at l (sub_nonneg.mpr p)) Test.fst_le k
    (.tap _ _ r Test.snd_le (by linarith only))

lemma Bid.extendOne (b : τ.Bid v T x) (k : τ.Knows T.solid A)
    (g : τ.Good A) (l : τ.Live A f) (r : Test.exact 0 f ≤ T) :
    τ.Bid v (T + .exact 1 f) (x + τ.H A f) := by
  simpa using b.extend k g l r 1 zero_le_one

lemma Bid.addH (b : τ.Bid v T x) (k : τ.Knows T.solid A)
    (g : τ.Good A) (l : τ.Live A f) (r : widen (A.stamp 0) ≤ T) :
    τ.Bid v (T + .exact 1 f) (x + τ.H A f) := by
  have i := b.freeW (l.at_depth 0) r
  rw [show widen (J := E.port v) (tap f) = .exact 0 f from rfl] at i
  refine (i.extendOne ?_ g l Test.snd_le).down (add_le_add Test.fst_le le_rfl)
  rw [Test.add_solid]
  exact k.add l

lemma Good.H_compare (g : τ.Good A) (l : τ.Live A f) (m : τ.Live A h)
    (k : τ.May (Env.tap f 1) (A.stamp 0 + Env.tap h 1) y) :
    τ.H A f ≤ τ.H A h + y :=
  (((g.H_bid m).use k le_rfl).down (add_le_add Test.fst_le le_rfl)).boundH g l

lemma Good.H_mono (g : τ.Good A) (l : τ.Live A f)
    (j : ∀ x y, f x = f y → h x = h y) :
    τ.H A h ≤ τ.H A f :=
  ((g.H_bid l).down (add_le_add le_rfl
    (Test.exact_le.mpr fun _ _ a => j _ _ (a.eq le_rfl)))).boundH g (l.of j)

lemma Good.H_frame (g : τ.Good A) (j : τ.Good B) (l : τ.Live B f)
    (k : τ.Knows B A) : τ.H B f ≤ τ.H A f :=
  (((g.H_bid (l.trans k)).furnish Test.fst_le k).down
    (Test.add_le.mpr ⟨Test.snd_le,Test.snd_le.trans Test.fst_le⟩)).boundH j l

lemma Good.H_pair (g : τ.Good A) (l : τ.Live A f) (m : τ.Live A h) :
    τ.H A (fun ω => (f ω,h ω)) ≤ τ.H A f + τ.H A h := by
  have i := g.H_bid l
  have k := Knows.add (A := A.stamp 0) (Knows.stamp_l.mpr .refl) (l.tap 1)
  have j := i.addH (by simpa using k) g m (by rw [Test.widen_plain]; exact Test.fst_le)
  refine (j.down ?_).boundH g (l.pair m)
  exact Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le,Test.exact_le.mpr fun _ _ a =>
    Prod.ext (a.eq (Test.snd_le.trans Test.fst_le)) (a.eq Test.snd_le)⟩

lemma Good.H_cap (g : τ.Good A) (l : τ.Live A f)
    (h : τ.May (Env.tap f 1) (A.stamp 0) x) : τ.H A f ≤ x := by
  have i : τ.Bid none (A.stamp 0) 0 := by
    simpa only [g.zero] using (g.stamp 0).bid
  simpa using (i.use h le_rfl).boundH g l

lemma Good.H_zero (g : τ.Good A) (c : ∀ x y, f x = f y) : τ.H A f = 0 :=
  let l : τ.Live A f := .le (Test.exact_le.mpr fun _ _ _ => c _ _)
  le_antisymm (g.H_cap l (.le (Test.exact_le.mpr fun _ _ _ => c _ _))) (g.H_nn l)

variable {ι : Type} {F' : ι → Type}

lemma Good.bundle (g : τ.Good A) {s : Finset ι}
    {f : ∀ i, E.Ω → F' i} (l : ∀ i ∈ s, τ.Live A (f i)) :
    τ.Bid none (A.stamp 0 + ∑ i ∈ s, Env.tap (f i) 1) (∑ i ∈ s, τ.H A (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [g.zero] using (g.stamp 0).bid
  | @insert i s n ih =>
    have k := fun j m => l j (Finset.mem_insert_of_mem m)
    rw [Finset.sum_insert n, Finset.sum_insert n, add_comm (Env.tap _ _), ← add_assoc,
      add_comm (τ.H _ _)]
    refine (ih k).addH ?_ g (l i (by simp)) (by rw [Test.widen_plain]; exact Test.fst_le)
    rw [Test.solid_plain]
    exact .add (Knows.stamp_l.mpr .refl) (.sum fun j m => (k j m).tap _)

lemma Good.H_pi (g : τ.Good A) [Fintype ι] {f : E.Ω → ∀ i, F' i}
    (l : ∀ i, τ.Live A (fun x => f x i)) :
    τ.H A f ≤ ∑ i, τ.H A (fun x => f x i) := by
  refine ((g.bundle fun i _ => l i).down (add_le_add le_rfl ?_)).boundH g (Live.pi l)
  exact Test.exact_le.mpr fun _ _ a => funext fun i =>
    a.eq (Test.le_sum (T := fun i => Env.tap (fun x => f x i) 1) (Finset.mem_univ i))

variable {s : Finset E.Root}

lemma Live.enlarge_left (l : τ.Live A f) (s B) :
    (τ.enlarge s).Live (A+B) f :=
  (l.persist (extends_left ..)).up Test.fst_le

lemma Live.enlarge_right (l : (start s).Live B f) (τ : E.Trace) (A) :
    (τ.enlarge s).Live (A+B) f :=
  (l.persist (extends_right ..)).up Test.snd_le

lemma Good.H_left (g : τ.Good A) (r : (start s).Good B) (d : Disjoint τ.roots s)
    (l : τ.Live A f) : (τ.enlarge s).H (A+B) f = τ.H A f := by
  rw [H,Test.add_stamp,add_right_comm]
  exact (g.read l 1).spectate r d

lemma Good.H_right (g : τ.Good A) (r : (start s).Good B) (d : Disjoint τ.roots s)
    (l : (start s).Live B f) : (τ.enlarge s).H (A+B) f = (start s).H B f := by
  rw [H,Test.add_stamp,add_assoc]
  exact ((g.stamp 0).enlarge_p (r.read l 1) d).trans (by rw [g.zero,zero_add]; rfl)

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
