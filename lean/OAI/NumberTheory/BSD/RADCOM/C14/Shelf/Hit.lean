module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Fits
public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Zone
public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Bnd
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten

/-! Batch hits. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
open Sheet Atlas Crash OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Addr

variable {W : Coh} [W.Metric] {R ι κ : Type} [AddCommGroup R] [Fintype R]
  [Fintype ι] [Fintype κ]
variable [W.Strict] [BackAPI]
variable {M : Type 1} [RankLat M] {p : Param} {L : Lodge W R}
  {v : W.Place} {t : Torch W R ι κ} {ρ err : ℝ}
  (b : Board M p L v t ρ err)


def hit (s : Finset ℕ) (i : ι) : RIso M M := s.ten (fun j => b.singleHit j i)

variable {s u : Finset ℕ} {j k : ℕ} {i l : ι} {S : Set ℕ} {x : F M}

theorem hit_empty (i) : b.hit ∅ i = 1 := Finset.ten_empty _

theorem hit_singleton (j i) : b.hit {j} i = b.singleHit j i := Finset.ten_singleton ..

omit [BackAPI] in
theorem pad_disjoint (ne : j ≠ k) : Disjoint (pad j) (pad k) := by
  simp [pad, ne.symm]

theorem single_comm (ne : j ≠ k) :
    Commute (b.singleHit j i) (b.singleHit k l) :=
  (b.loc_pair _).spin_comm (b.loc_next ..)
    (b.loc_pair _) (b.loc_next ..) (pad_disjoint ne)

theorem hit_comm (dj : Disjoint s u) : Commute (b.hit s i) (b.hit u l) :=
  Finset.commute_ten _ fun k hk => (Finset.commute_ten _ fun j hj =>
    b.single_comm (fun (e : k = j) => Finset.disjoint_left.mp dj hj (e ▸ hk))).symm

theorem hit_union (dj : Disjoint s u) :
    b.hit (s ∪ u) i = b.hit s i * b.hit u i :=
  Finset.ten_union dj (fun _ _ _ _ => b.single_comm)

theorem hit_insert (hj : j ∉ s) :
    b.hit (insert j s) i = b.singleHit j i * b.hit s i :=
  Finset.ten_insert hj (fun _ _ _ _ => b.single_comm)

omit [BackAPI] in
theorem pad_sub (hj : j ∈ s) : (pad j : Set Addr) ⊆ rail ⁻¹' zone s := by
  simp [pad, zone, rail, Set.insert_subset_iff, hj]

theorem hit_invariant (q : F M → Prop)
    (good : ∀ j ∈ s, ∀ {A e d}, b.atlas.Loc (pad j) A e →
      b.atlas.Loc (pad j) A d → ∀ {x}, q x → q (run (b.atlas.spin e d) x)) :
    q (run (b.hit s i) x) ↔ q x := by
  refine Finset.ten_induction (fun u => ∀ x, q (run u x) ↔ q x)
    (fun _ _ f g x => by rw [run_mul, f, g]) (by simp) ?_ x
  intro j hj x
  refine ⟨fun h => ?_, good j hj (b.loc_pair _) (b.loc_next ..)⟩
  rw [← inv_run_cancel (b.singleHit j i) x, singleHit, (b.loc_pair _).spin_inv (b.loc_next ..)]
  exact good j hj (b.loc_next ..) (b.loc_pair _) h

theorem hit_on (sub : zone s ⊆ S) :
    b.blk.On S (run (b.hit s i) x) ↔ b.blk.On S x :=
  b.hit_invariant _ fun _ hj _ _ _ he hd _ =>
    he.spin_on hd ((pad_sub hj).trans (Set.preimage_mono sub))

theorem hit_fix (dj : Disjoint (zone s) S) (hx : b.blk.On S x) :
    run (b.hit s i) x = x := by
  refine Finset.ten_induction (fun u => run u x = x)
    (fun _ _ f g => by rw [run_mul, g, f]) (by simp) ?_
  intro j hj
  exact (b.loc_pair j).spin_id (b.loc_next j i)
    ((dj.preimage rail).mono_left (pad_sub hj)) hx

theorem hit_ok [W.TensorCompat] [Coh.BackLocal] (hk : k ∉ s) :
    b.OK k (run (b.hit s i) x) ↔ b.OK k x :=
  b.hit_invariant _ fun _ hj _ _ _ he hd _ h =>
    h.spin he hd (pad_disjoint (ne_of_mem_of_not_mem hj hk))

end OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
