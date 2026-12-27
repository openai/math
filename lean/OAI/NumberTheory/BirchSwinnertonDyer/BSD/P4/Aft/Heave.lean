module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft.Axle

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft

open _root_.CategoryTheory CategoryTheory Log

open Pack

variable {C : Context} {I : Type}

private lemma cut (P : I → Pool C) (c : I → Tint) {s : I → Set ℝ} (hs : waters P ≤ s)
    (f : I × ℕ → ∀ p, C.R.F p) (F : I → ∀ p, C.R.F p)
    (d : Drops C (.basic 0) (s ∘ Prod.fst) f)
    (h : ∀ i p, (((P i).win.finite p).cut (c i)).Has (fun n => f (i,n) p) (F i p)) :
    Drops C (.basic 0) s F := by
  obtain ⟨x,t,o,e⟩ := d
  have a := Pool.armedRational C
  obtain ⟨u,k⟩ := a.builds.assembly 0 (fun i => (P i,c i)) (fun i n => x (i,n)) t
  refine ⟨_,u,fun i => a.closed _ _ (hs i) _ (fun n =>
    C.R.paletteAQ.live.mono (hs i) (a.e ..)) (k i) (fun n => o (i,n)),?_⟩
  intro i p
  exact (((k i).map (C.R.af p)).congr (fun n => e (i,n) p)).eq_of_same
    ((Pool.armedFinite C p).sep _ _) (h i p)

abbrev sets (P : I → Pool C) (i : I × ℕ) := (P i.1).trialSet i.2

abbrev aligns (P : I → Pool C)
    {x : I × ℕ → Raw C.R.W.AQ} {X : I → Raw C.R.W.AQ} :=
  Align C.R.W.plotAQ (.basic 0) (C.R.paletteAQ.live ∘ sets P)
    (C.R.paletteAQ.live ∘ waters P) x X (W := fun i => (P i).win.rational)



private lemma algebra {R d m n : Type*} [Ring R] [Fintype d] [Fintype m] [Fintype n]
    (e : R) (x w : d → R) (f : d → n → m → R) (a : n → R) (b : m → R)
    (h : ∀ k, e * x k = e * ∑ u, (∑ t, a t * f k t u) * b u)
    (c : ∀ u k, Commute (b u) (w k)) :
    e * (∑ k, x k * w k) =
      e * ∑ u, ∑ t, a t * (∑ k, f k t u * w k) * b u := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, h]
  simp_rw [mul_assoc e, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_assoc,(c u k).eq]

lemma heave (P : I → Pool C)
    {x y : I × ℕ → Raw C.R.W.AQ} {X Y : I → Raw C.R.W.AQ}
    {a : Patching (fun i => (P i).win.rational) x X}
    {b : Patching (fun i => (P i).win.rational) y Y}
    (α : aligns P a) (β : aligns P b)
    {d : Nat.Primes → Log.Shape}
    (f : ∀ j p, d p → ((x j).toFinite p ⟶ (y j).toFinite p))
    (F : ∀ i p, d p → ((X i).toFinite p ⟶ (Y i).toFinite p))
    (h : ∀ i p k, ((a i).toFinite p).Has ((b i).toFinite p)
      (fun n => f (i,n) p k) (F i p k))
    {s : I → Set ℝ} (hs : ∀ i, Disjoint (P i).supp (s i))
    (w : I → ∀ p, d p → C.R.F p)
    (hw : ∀ i p k, w i p k ∈ Plus C p (s i))
    (r : ∀ i, (Y i).shape) (c : ∀ i, (X i).shape)
    (g : ∀ {J : Type} (z : J → I × ℕ) (t : ∀ j, (y (z j)).shape) (u : ∀ j, (x (z j)).shape),
      Drops C (.basic 0) (fun j => sets P (z j) ∪ s (z j).1)
        (fun j p => ∑ k, (f (z j) p k).matrix (t j) (u j) * w (z j).1 p k)) :
    Drops C (.basic 0) (fun i => (P i).supp ∪ s i)
      (fun i p => ∑ k, (F i p k).matrix (r i) (c i) * w i p k) := by
  let enc (j : I × ℕ) p t := (((b j.1).enc j.2).toFinite p).matrix (r j.1) t
  let dec (j : I × ℕ) p u := (((a j.1).dec j.2).toFinite p).matrix u (c j.1)
  let G (j : I × ℕ) (u : (x j).shape) (t : (y j).shape) p :=
    enc j p t * (∑ k, (f j p k).matrix t u * w j.1 p k) * dec j p u
  refine cut P (fun i => (b i).tint (r i)) (fun _ => Set.subset_union_left)
    (fun j p => ∑ u, ∑ t, G j u t p) _ ?_ ?_
  · let K := Σ j, (x j).shape
    let J := Σ k : K, (y k.1).shape
    let z (v : J) := v.1.1
    apply Drops.sum α.loc.fits (fun j u p => ∑ t, G j u t p)
    apply Drops.sum
      (β.loc.fits.comp (fun k : K => k.1)) (fun k t => G k.1 k.2 t)
    exact (((sight_drops (β.enc.reindex z) (fun v => r _) (·.2)).mono
      (fun _ => Set.subset_union_left)).mul
      ((g z (·.2) (·.1.2)).mono (fun _ =>
        Set.union_subset_union ((P _).root_subset _) (Set.Subset.refl _)))).mul
      ((sight_drops (α.dec.reindex z) (·.1.2) (fun v => c _)).mono
        (fun _ => Set.subset_union_left))
  · intro i p
    refine ⟨fun n => algebra _ _ _ (fun k => (f (i,n) p k).matrix)
      (enc (i,n) p) (dec (i,n) p)
      (fun k => ((h i p k).mat.entry (r i) (c i)).piece n) ?_⟩
    exact fun u k => (Plus C p).commute (hs i)
      _ (C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF p _).mpr
        (α.dec.over (i,n) u (c i)))) _ (hw i p k)

variable {b : Budget I} (V : Primary)

lemma Drops.raise {s f} (h : Drops C (.basic 0) s f) (l : b.Light) :
    Drops C b s f := by
  obtain ⟨x,t,k⟩ := h
  exact ⟨x,t.mono (zero_le l),k⟩

lemma towed_N (l : b.Light) (P : I → Pool C) : Towed b (N V P) := by
  intro Q hd d e
  have a := (Pool.alignN C V).rational
  have c := (Pool.alignS C).rational
  constructor
  all_goals
    intro J r x y
    let R := P ∘ r
    let T (j : J × ℕ) := (R j.1).trial j.2
    have h : Towed (.basic 0) (bead V T) := bead_towed V C.horiz
      (fun j : J × ℕ => (R j.1).root j.2) 1
    have k := h (Q ∘ r ∘ Prod.fst) (fun j =>
      (hd (r j.1)).mono_left ((R j.1).root_subset _)) e
    have α := a.atPools R (Budget.light_basic 0)
    have β := c.atPools R (Budget.light_basic 0)
  · let DQ := (D V Q).low e
    refine Drops.raise (heave R α β
      (fun j p k => ((T j).jetN V p).row ((twin e p).coord k))
      (fun i p k => ((R i).jetN V p).row ((twin e p).coord k))
      (fun i p k => ((R i).has_jetN V p).row _) (fun i => hd (r i))
      (fun i => DQ.vec (r i) (y i)) (fun i => DQ.over (r i) (y i))
      (fun i => (x i).1) (fun i => (x i).2) ?_) (l.comp r)
    intro _ z t u
    exact k.1 z (fun i => (t i,u i)) (fun i => y (z i).1)
  · let DQ := (D V Q).high e
    refine Drops.raise (heave R β α
      (fun j p k => ((T j).jetN V p).col (twin e p k))
      (fun i p k => ((R i).jetN V p).col (twin e p k))
      (fun i p k => ((R i).has_jetN V p).col _) (fun i => hd (r i))
      (fun i => DQ.vec (r i) (y i)) (fun i => DQ.over (r i) (y i))
      (fun i => (x i).1) (fun i => (x i).2) ?_) (l.comp r)
    intro _ z t u
    exact k.2 z (fun i => (t i,u i)) (fun i => y (z i).1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft
