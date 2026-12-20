module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Stage.Rank
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.API

import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic
import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Basic

/-!
# Approximating the chamber event cut by packet rectangle cuts

Fix a normalized split width. On each y axis approximate the one-pair
cone by the span of rectangles all the way through the box.
Directness gives their collective rank, a good approximation to
the cone's rank. Crucially this uses a **fixed finite set** of sites
and **fixed amplitude ratios**, independent of the shrinking stage.

This reduces the clearance test in the tape to low-degree estimates
on those rectangles.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired.Stage

open SF HMat Cones Sheet OAI.NumberTheory.HeckeWeil.AR Filter

variable {T : Tower} {h : Color} {W : Coh} {P : GoodSet}
  [W.Coords] [W.RRegular P] {v : VMark T h W P} {K : ℝ}
  {p q : Finset Pos} {k : Chamber} {A C : HMat ℕ}

variable {x : Pos} {α β : ℝ}

abbrev fr (v : VMark T h W P) (k : Chamber) (p : Finset Pos) (A C : HMat ℕ) (x : Pos) :=
  (net v k A C).frame (pairing p) x.b

/-- Rectangle at a site. -/
abbrev rect (v : VMark T h W P) (k : Chamber) (p : Finset Pos) (A C : HMat ℕ)
    (x : Pos) (α β : ℝ) (t : (h.curve T.E).dyadic) :=
  (fr v k p A C x).rect t (k.s * α) (k.c * β) k.B

private abbrev coneIdx (v : VMark T h W P) (k : Chamber) (p : Finset Pos)
    (A C : HMat ℕ) (i : ℕ) :=
  (net v k A C).cone k.B (pairing p) (k.test i)

private lemma coneIdx_eq (v : VMark T h W P) (k p A C x) :
    coneIdx v k p A C x.b = (fr v k p A C x).cone k.price k.B :=
  Net.cone_singleton _ _ _ k.valid

variable [W.TorComplete] [LoomTheory]

section Pointwise
variable (S : Session v p K) (g : k.Good) (f : Split p A C)
include S g f

private lemma cut_sup (q : Finset Pos) :
    cut v k p q A C = (yAxes q).sup (coneIdx v k p A C) := by
  unfold cut Chamber.event
  nth_rw 2 [← Finset.toList_toFinset (yAxes q)]
  induction (yAxes q).toList with
  | nil =>
    simp
    exact (law S g f).grid.root
  | cons i l ih =>
    rw [List.foldr_cons, Net.event_inf, Net.event_cone, List.toFinset_cons,
      Finset.sup_insert, ih]

variable (hx : x ∈ p)
include hx

private lemma fr_reg :
    (fr v k p A C x).Regular k.B len (loom v k A C).mult
      (k.s * A.diagonal x.b) (k.c * C.diagonal x.a) := by
  simpa [shape, Shape.diag, diagonal_rat_smul] using
    (law S g f).regular (b_mem_yAxes.mpr hx)

private lemma fr_direct :
    (fr v k p A C x).Direct k.B len (loom v k A C).mult
      (k.s * A.diagonal x.b) (k.c * C.diagonal x.a) := by
  simpa [shape, Shape.diag, diagonal_rat_smul] using
    ((law S g f).single (b_mem_yAxes.mpr hx)).direct

variable [Coh.HorizontalAPI]

private lemma pack_rank {I : Finset (h.curve T.E).dyadic} (hne : I.Nonempty)
    (pk : Single.Pack k.B.band (k.s * A.diagonal x.b) (k.c * C.diagonal x.a)
      0 I (fun _ => k.s * α) (fun _ => k.c * β)) :
    (obj v k A C).codim (I.inf' hne (rect v k p A C x α β)) / k.unit p =
      volume p (A+C) * (I.card * (α / A.diagonal x.b * (β / C.diagonal x.a))) := by
  have r := fr_reg S g f hx
  have b := r.amount_pack (fr_direct S g f hx) (D := k.B.cell) le_rfl pk
  rw [r.nested_pack.amount_cell r.grid le_rfl, r.pack_eq le_rfl,
    area_cell, mult_mass S g f, Finset.sum_const, nsmul_eq_mul,
    mul_div_mul_left _ _ g.s_pos'.ne', mul_div_mul_left _ _ g.c_pos'.ne',
    fmeet_eq_inf' _ _ hne, inf_eq_right.mpr] at b
  · rw [div_eq_iff (g.unit_pos p).ne', mul_comm _ (k.unit p), ← mul_assoc]
    exact b
  · obtain ⟨i, hi⟩ := hne
    exact (Finset.inf'_le _ hi).trans (r.nested_rect.bound le_rfl).2

variable [PairedThm.{0,1}]

private lemma cone_bound :
    (obj v k A C).codim (coneIdx v k p A C x.b) / k.unit p ≤
      volume p (A+C) * occ A C x := by
  have b := (estimates S g f (Finset.singleton_subset_iff.mpr hx)).2
  rwa [cut_sup S g f, yAxes, Finset.image_singleton, Finset.sup_singleton, target,
    Finset.prod_singleton] at b

private lemma cone_dist {I : Finset (h.curve T.E).dyadic} (hne : I.Nonempty)
    (paid : Single.Paid k.price (k.s * α) (k.c * β) k.B)
    (pk : Single.Pack k.B.band (k.s * A.diagonal x.b) (k.c * C.diagonal x.a)
      0 I (fun _ => k.s * α) (fun _ => k.c * β)) :
    dist (coneIdx v k p A C x.b) (I.inf' hne (rect v k p A C x α β)) / k.unit p ≤
      volume p (A+C) * (occ A C x -
        I.card * (α / A.diagonal x.b * (β / C.diagonal x.a))) := by
  have h : coneIdx v k p A C x.b ≤ I.inf' hne (rect v k p A C x α β) := by
    rw [coneIdx_eq, Finset.le_inf'_iff]
    exact fun _ _ => (fr_reg S g f hx).cone_le_rect le_rfl le_rfl paid
  rw [Cut.dist_eq, d1_of_le h, mul_sub, ← pack_rank S g f hx hne pk]
  apply le_trans _ (sub_le_sub_right (cone_bound S g f hx) _)
  rw [← sub_div, Ob.codim, Ob.codim, sub_sub_sub_cancel_left]

end Pointwise

omit [LoomTheory] in
private lemma comap_inf' {D : Sheet} (f : D.Arr) {ι : Type*} {s : Finset ι}
    (hne : s.Nonempty) (u : ι → D.Cut) :
    f.comap (s.inf' hne u) = s.inf' hne (fun i => f.comap (u i)) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i s hi hs ih => rw [Finset.inf'_cons hs, Finset.inf'_cons hs, Arr.comap_inf, ih]

omit [LoomTheory] in
private lemma comap_sup {D : Sheet} {f : D.Arr} (iso : f.Iso) {ι : Type*}
    (s : Finset ι) (u : ι → D.Cut) :
    f.comap (s.sup u) = s.sup (fun i => f.comap (u i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using iso.mono.ker
  | @insert i s hi ih => rw [Finset.sup_insert, Finset.sup_insert, iso.epi.comap_sup, ih]

variable [Coh.HorizontalAPI] [PairedThm.{0,1}]

/-- Approximate clearance from through-box rectangles. -/
lemma almostCheap (S : Session v p K) (f : Split p A C)
    {L : Filter ℕ} {k : ℕ → Chamber} (shr : Chamber.Shrinks L k)
    {Y : ℕ → W.C.Ob} (floor : Floor L (fun n => (k n).unit p) Y)
    {m : ℕ → W.G.Arr} (iso : ∀ᶠ n in L, (m n).Iso)
    (cheap : ∀ x ∈ p, ∀ α β, 0 < α → α ≤ A.diagonal x.b →
      0 < β → β ≤ C.diagonal x.a → ∀ t,
        Cheap L (fun n => (k n).unit p) Y
          (fun n => (m n).comap (rect v (k n) p A C x α β t))) :
    AlmostCheap L (fun n => (k n).unit p) Y
      (fun n => (m n).comap (cut v (k n) p p A C)) := by
  refine (AlmostCheap.finset_sup floor (s := yAxes p)
    (Z := fun i n => (m n).comap (coneIdx v (k n) p A C i)) ?_).congr ?_
  · intro i hi ε hε
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    have point : occ A C x - ε / volume p (A+C) < occ A C x :=
      sub_lt_self _ (div_pos hε f.fit.volume_pos)
    obtain ⟨α, β, I, ha, ha', hb, hb', hne, ht, test⟩ :=
      shr.amplitudes (h.curve T.E).dyadic (f.balance hx) point
    refine ⟨_, Cheap.finset_inf' floor hne (fun t _ => cheap x hx α β ha ha' hb hb' t), ?_⟩
    filter_upwards [shr.good, test] with n g stage
    rw [← comap_inf']
    apply le_trans (div_le_div_of_nonneg_right ((m n).dist_comap_le ..)
      (g.unit_pos p).le)
    apply le_trans (cone_dist S g f hx hne stage.1 stage.2)
    rw [← le_div_iff₀' f.fit.volume_pos, sub_le_comm]
    exact ht.le
  · filter_upwards [shr.good, iso] with n g i
    rw [cut_sup S g f, comap_sup i]

end OAI.NumberTheory.BSD.RADCOM.Paired.Stage
