module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Studio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Product

/-!
# Outer assembly across pages

It remains to have uniform Classy estimates on the
parallel factors: the washes, and, along short paths
with fixed representative slot timings, the collapsed
products masked by their history.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open CategoryTheory P3.Stars P4
open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rack Real

structure Layers (C : Type*) [Category* C] [Preadditive C] [RankCat C] [Price C] : Prop where
  wash {I : Type} (g : Studio I C) (r : ∀ i, (g.s i).Node) :
    g.Top (fun i => (g.b i).wash (r i))
  fleet {I : Type} (g : Studio I C) (p : Page) {k : I → ℕ}
      (short : Sublin g.T (fun i => k i)) (w : ∀ i, (g.s i).Path (k i))
      (_ : ∀ i, (w i).Simple)
      (_ : ∀ i, (w i).Watch p) :
    g.Top (fun i => (g.b i).fleet (w i) * (g.b i).cut ((w i).trace p))

variable {I : Type}

lemma short_count {u r : I → ℝ} (h : Poly u r)
    {k : I → ℕ} (short : Sublin u (fun i => k i)) :
    ExpLin u (fun i => r i ^ k i) := by
  obtain ⟨P,hh⟩ := h
  obtain ⟨c,hc,e⟩ := P.ell_le
  have est (i) : ell (r i) ≤ c * logpace (u i) :=
    (ell_le_iff.mpr ((hh i).trans (le_abs_self _))).trans
    ((e _).trans (by rw [ell_abs]; rfl))
  obtain ⟨b,_,be⟩ := short.bound
  refine (Lin.exp ((lin_pace u).const_mul (b*c))).of_le' fun i => ?_
  calc
    _ ≤ exp (k i * ell (r i)) := by rw [abs_pow,exp_nat_mul,exp_ell]; gcongr; linarith
    _ ≤ exp ((b * spiral (u i)) * (c * logpace (u i))) := by
      gcongr
      · exact (le_abs_self _).trans (be i)
      · exact est i
    _ = _ := by rw [mul_mul_mul_comm,spiral_mul_logpace]

namespace Studio

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] [Price C]
  (g : Studio I C)

lemma many :
    Poly g.T (fun i => Fintype.card (g.s i).Addr) := by
  have slot : Poly g.T (fun i => Fintype.card (g.s i).Slot) := by
    refine (((Poly.refl g.T).pow 3).add (.const _ 2)).of_le' fun i => ?_
    rw [Nat.abs_cast]
    simp only [Slot,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    have h : 0 ≤ g.T i := (g.s i).g.pos.le
    exact (add_le_add_left (Nat.ceil_lt_add_one (pow_nonneg h 3)).le 1).trans_eq (by ring)
  exact (slot.mul g.m.nat.poly).congr fun i => by simp [Addr,(g.s i).card_node]

lemma sum {K : I → Type} [∀ i, Fintype (K i)] {f : ∀ i, K i → (g.b i).Op}
    (c : ExpLin g.T (fun i => Fintype.card (K i)))
    (h : (g.via Sigma.fst).Top (fun j : Sigma K => f j.1 j.2)) :
    g.Top (fun i => ∑ j, f i j) :=
  Classy.sum (F:=f) c h

variable (p : Page)

lemma column {f : ∀ i, (g.s i).Addr → (g.b i).Op}
    (h : (g.via Sigma.fst).Top
      (fun j : Σ i, (g.s i).Addr => f j.1 j.2)) :
    g.Top (fun i => (g.b i).column p (f i)) :=
  g.sum (f:=fun i u => f i u * (g.b i).cut ((g.s i).rect p u))
    g.many.expLin (h.mul ((g.via (fun j : Σ i, (g.s i).Addr => j.1)).rect p (fun j => j.2)))

variable (l : Layers C)
include l

lemma wave (u : ∀ i, (g.s i).Addr) (v : ∀ i, (g.s i).Addr) :
    g.Top (fun i => (g.b i).wave p (u i).2 (v i)) :=
  (g.rect p v).mul (l.wash g _)

lemma jump (u v : ∀ i, (g.s i).Addr) :
    g.Top (fun i => (g.b i).jump p (u i) (v i)) :=
  Classy.zero.ite (g.wave p l u v) (fun i => (u i).2 = (v i).2)

omit l in
abbrev more := g.via (fun j : Σ i, (g.s i).Addr => j.1)

lemma jumps (u : ∀ i, (g.s i).Addr) :
    g.Top (fun i => ∑ v, (g.b i).jump p (u i) v) :=
  g.sum g.many.expLin (g.more.jump p l (fun j => u j.1) (fun j => j.2))

lemma step :
    g.Top (fun i => (g.b i).step p) :=
  g.column p (g.more.jumps p l (fun j => j.2))

lemma stopped (u v : ∀ i, (g.s i).Addr) :
    g.Top (fun i => if (u i).2 = (v i).2 then (g.b i).wave p (u i).2 (v i) else 0) :=
  (g.wave p l u v).ite Classy.zero (fun i => (u i).2 = (v i).2)

lemma stop (h : g.Top (fun i => (g.b i).done p.val)) (u : ∀ i, (g.s i).Addr) :
    g.Top (fun i => (g.b i).stop p (u i)) := by
  unfold Booth.stop
  exact (h.mul (l.wash ..)).add (g.sum g.many.expLin
    (g.more.stopped p l (fun j => u j.1) (fun j => j.2)))

lemma finish (h : g.Top (fun i => (g.b i).done p.val)) :
    g.Top (fun i => (g.b i).finish p) :=
  g.column p (g.more.stop p l (h.reindex Sigma.fst) (fun j => j.2))

variable {k : I → ℕ}

lemma walk_nz (short : Sublin g.T (fun i => k i)) (w : ∀ i, (g.s i).Path (k i))
    (nz : ∀ i, (g.b i).walk p (w i) ≠ 0) :
    g.Top (fun i => (g.b i).walk p (w i)) := by
  have simp := fun i => Booth.simple (nz i)
  have t (i) := Booth.exists_at (nz i)
  have f := l.fleet g p short w simp
    (fun i => ⟨(t i).choose,(t i).choose_spec.2⟩)
  refine (f.mul (g.root p short w)).congr fun i => ?_
  rw [mul_assoc,((g.b i).root_at (simp i)).eq,(g.b i).collapse (simp i)]

lemma walk (short : Sublin g.T (fun i => k i)) (w : ∀ i, (g.s i).Path (k i)) :
    g.Top (fun i => (g.b i).walk p (w i)) := by
  let H (i) := (g.b i).walk p (w i) ≠ 0
  exact Classy.cases H
    ((g.via (fun i : Subtype H => i.val)).walk_nz p l (short.comp _) (fun i => w i.1) (fun i => i.2))
    (Classy.zero.congr fun i => (not_not.mp i.2).symm)

lemma block_short (short : Sublin g.T (fun i => k i)) :
    g.Top (fun i => (g.b i).block p (k i)) := by
  refine g.sum ?_ ((g.via (fun j : Σ i, (g.s i).Path (k i) => j.1)).walk p l
    (short.comp _) (fun j => j.2))
  simp only [Path,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact short_count g.many (by simpa using short.add (.const _ 1))

/-- Tameness before truncating paths.
Use step powers to avoid the number of paths. -/
lemma block_mild (many : Lin g.T (fun i => k i)) :
    Mild g.T (fun i => (g.b i).block p (k i)) := by
  have pow : Mild g.T (fun i => (g.b i).step p ^ k i) := by
    have h := Affordable.nprod_paid (F:=fun i (_ : ℕ) => (g.b i).step p)
      ((g.step p l).mild.reindex Sigma.fst) (fun i => Finset.range (k i))
    simp only [nprod_const,Finset.card_range] at h
    exact h.mild many.poly
  have z := g.block_short p l (k := fun _ => 0) (.const ..)
  refine (z.mild.comp pow).congr fun i => ?_
  change (g.b i).step p ^ k i * _ = _
  induction k i with
  | zero => rw [pow_zero,one_mul]
  | succ k ih => rw [pow_succ',mul_assoc,ih,Booth.block_succ]

lemma select (K : ℝ) (k : I → ℕ) :
    g.Top (fun i => if k i ≤ K * spiral (g.T i) then (g.b i).block p (k i) else 0) := by
  let H i := k i ≤ K * spiral (g.T i)
  have short : Sublin (g.T ∘ (Subtype.val : Subtype H → I)) (fun i => k i.1) :=
    ((sublin_spiral _).const_mul K).of_le (fun i => by
      rw [Nat.abs_cast]; exact le_trans i.2 (le_abs_self _))
  exact Classy.cases H
    (((g.via (fun i : Subtype H => i.val)).block_short p l short).congr fun i => (_root_.ite_eq_left i.2).symm)
    (Classy.zero.congr fun i => (_root_.ite_eq_right i.2).symm)

variable [RankAdd C]

lemma block (many : Lin g.T (fun i => k i)) :
    g.Top (fun i => (g.b i).block p (k i)) := by
  refine Classy.of_approx (g.block_mild p l many) fun L => ?_
  obtain ⟨B,b,c⟩ := g.m.nat
  obtain ⟨K,h⟩ := Booth.rank_decay (C:=C) L B b
  refine ⟨_,g.select p l K k,fun i => ?_⟩
  split
  · rw [sub_self,RankCat.rk_zero]
    positivity
  · next hi =>
    erw [sub_zero]
    exact (h _ ((le_abs_self _).trans (c i)) _ (g.q.here.cube i) _ _ (le_of_not_ge hi)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)

lemma geom :
    g.Top (fun i => ∑ d : Fin (g.s i).n.toNat, (g.b i).block p d) := by
  let v := fun j : Σ i, Fin (g.s i).n.toNat => j.1
  refine g.sum (by simpa using g.m.nat.poly.expLin)
    ((g.via v).block p l (k:=fun j => j.2.val) ?_)
  refine (g.m.nat.comp v).of_le' fun j => ?_
  rw [Nat.abs_cast]
  exact Nat.cast_le.mpr j.2.isLt.le

lemma next (h : g.Top (fun i => (g.b i).done p.val)) :
    g.Top (fun i => (g.b i).done (p.val+1)) := by
  refine (h.add ((g.finish p l h).mul (g.geom p l))).congr fun i => ?_
  let b := g.b i
  change b.done p.val + b.finish p * (∑ d : Fin (g.s i).n.toNat, b.block p d) = b.done (p.val+1)
  rw [b.next p,Fin.sum_univ_eq_sum_range (b.block p),Finset.mul_sum]

lemma latch :
    g.Top (fun i => (g.b i).latch) := by
  have loop (d : ℕ) (le : d ≤ 3000) : g.Top (fun i => (g.b i).done d) := by
    induction d with
    | zero => exact Classy.zero.congr fun i => (g.b i).done_zero.symm
    | succ d ih => exact g.next ⟨d,le⟩ l (ih (by omega))
  exact (loop 3000 le_rfl).congr fun i => (g.b i).done_all

end Studio
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
