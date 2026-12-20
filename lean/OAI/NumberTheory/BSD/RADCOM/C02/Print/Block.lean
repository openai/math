module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Bill
import OAI.NumberTheory.HeckeWeil.T.Width.Basic

/-!
# Diagonal blocks

Off-diagonal zero on one side. Keep diagonal entries by a face, then
direct sum on the two diagonal blocks.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.BSD.RADCOM.Print Filter
open scoped Classical Pointwise Topology

namespace OAI.NumberTheory.BSD.RADCOM.Print

structure Frame (K R A : Type) [Field K] where
  e : Plane
  J : ℝ
  x : Bool → Gen K R
  y : Bool → Gen K (R × A)

namespace Frame

variable {K R A : Type} [Field K] {C : Tariff K} (f : Frame K R A)

abbrev l := Gen.concat ∅ f.x
abbrev r := Gen.concat ∅ f.y
abbrev ls := insert 0 (uses f.l)
abbrev rs := insert 0 (uses f.r)
abbrev move (p : Plane) := p - f.J • f.e

def sites := f.ls.image f.move ∪ f.rs

lemma spot : -(f.J • f.e) ∈ f.sites :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_insert_self .., zero_sub _⟩)

lemma zero : 0 ∈ f.sites := Finset.mem_union_right _ (Finset.mem_insert_self ..)

lemma narrow {d : ℝ} (hd : 0 ≤ d) (hl : Small d (uses f.l)) (hr : Small d (uses f.r))
    (he : ‖f.e‖ = 1) (hJ : 0 ≤ f.J) :
    dist (width f.sites) f.J ≤ 4 * d := by
  let t := ({-(f.J • f.e),0} : Finset Plane)
  let u := f.ls ∪ f.rs
  have hu : u.Nonempty := ⟨0, Finset.mem_union_left _ (Finset.mem_insert_self ..)⟩
  have wt : width t = f.J := by
    rw [Width.pair, dist_zero_right, norm_neg, norm_smul, he,
      Real.norm_eq_abs, abs_of_nonneg hJ, mul_one]
  have lo : f.J ≤ width f.sites := wt.ge.trans (Width.mono
    (Finset.insert_subset f.spot (Finset.singleton_subset_iff.mpr f.zero)))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr lo), sub_le_iff_le_add]
  calc
    _ ≤ width (u + t) := by
      apply Width.mono
      intro p hp
      rcases Finset.mem_union.mp hp with hp|hp
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_add.mpr ⟨q, Finset.mem_union_left _ hq, _,
          Finset.mem_insert_self .., (sub_eq_add_neg ..).symm⟩
      · exact Finset.mem_add.mpr ⟨p, Finset.mem_union_right _ hp, 0, by simp [t], add_zero _⟩
    _ = width u + f.J := by rw [Width.add hu (Finset.insert_nonempty ..), wt]
    _ ≤ _ := by
      have h := Width.ball (s := u) hd ((hl.insert hd).union (hr.insert hd))
      rw [show Module.finrank ℝ Plane = 2 by simp [Plane]] at h
      norm_num at h
      exact add_le_add_left h _

variable [Fintype R]

abbrev cell (i j : Bool) := Gen.contract f.e f.J (f.x i) (f.y j)
abbrev all := Gen.contract f.e f.J f.l f.r

lemma supp : f.all.supp ⊆ f.sites := by
  intro p hp
  rcases (f.l.view.map f.move).supp_prod f.r.view hp with h|h
  · rw [View.supp_map] at h
    obtain ⟨q,hq,rfl⟩ := h
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simpa [ls, uses] using Or.inr hq))
  · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (by simpa [uses]))

lemma tag_l {p : Plane} (hp : p ∈ f.ls) {a b}
    (h : f.all.view.rel (f.move p) a b) : a.1.1 = b.1.1 := by
  refine (h.1 p rfl ?_).choose.symm
  rcases Finset.mem_insert.mp hp with rfl|hs
  · exact .inl rfl
  · exact Gen.supp_sumView f.x ((Set.Finite.mem_toFinset _).mp hs)

lemma tag_r {p : Plane} (hp : p ∈ f.rs) {a b}
    (h : f.all.view.rel p a b) : a.2.1 = b.2.1 := by
  refine (h.2 ?_).choose.symm
  rcases Finset.mem_insert.mp hp with rfl|hs
  · exact .inl rfl
  · exact Gen.supp_sumView f.y ((Set.Finite.mem_toFinset _).mp hs)

def mat (i : Bool) : Matrix A f.all.X K :=
  Matrix.of fun a t => if t.1.1 = i ∧ t.2.1 = i then f.all.T a t else 0

abbrev diag := f.all.set (f.mat true + f.mat false)

lemma mat_tag {i a t} (h : f.mat i a t ≠ 0) : t.1.1 = i ∧ t.2.1 = i :=
  by_contra fun hp => h (ite_eq_right hp)

lemma split : f.diag.Split f.sites (f.mat true) (f.mat false) := by
  refine ⟨f.supp, ?_, rfl⟩
  intro p hp _ _ s t hs ht h
  rcases Finset.mem_union.mp hp with hp|hp
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have := f.tag_l hq h
    simp [(f.mat_tag hs).1, (f.mat_tag ht).1] at this
  · have := f.tag_r hp h
    simp [(f.mat_tag hs).2, (f.mat_tag ht).2] at this

lemma off_zero {i j} (h : (f.cell i j).T = 0) {t : f.all.X}
    (hi : t.1.1 = i) (hj : t.2.1 = j) (a) : f.all.T a t = 0 := by
  subst i j
  exact congrArg (fun m => m a (t.1.2,t.2.2)) h

lemma diag_eq (h : (f.cell false true).T = 0) (h' : (f.cell true false).T = 0) :
    f.diag = f.all := by
  change f.all.set _ = f.all.set f.all.T
  congr 1
  ext a t
  cases i : t.1.1 <;> cases j : t.2.1 <;> simp [mat, i, j]
  · exact (f.off_zero h i j a).symm
  · exact (f.off_zero h' i j a).symm

variable [Finite A] [C.Full] [ScoreAPI]

lemma cheaper [GetsAPI] (h : (f.cell false true).T = 0) : Gen.Cheaper C f.diag f.all 0 := by
  let v : Bool → ℝ := fun i => if i then 1 else 0
  have l : f.all.view.Score (fun t => v t.1.1) :=
    .site (f.move 0) (fun _ _ h => congrArg v (f.tag_l (Finset.mem_insert_self ..) h))
  have r : f.all.view.Score (fun t => -v t.2.1) :=
    .site 0 (fun _ _ h => congrArg (fun i => -v i) (f.tag_r (Finset.mem_insert_self ..) h))
  refine (Gen.Gets.face (in_uses _) (l.add r) ?_ ?_).cheaper
  · intro a t ht
    cases i : t.1.1 <;> cases j : t.2.1 <;> simp [v]
    exact False.elim (ht (f.off_zero h i j a))
  · intro a t
    cases i : t.1.1 <;> cases j : t.2.1 <;> simp [v,i,j,mat]

lemma pin_eq (i) (P : Price Site C) (z : Gen K A) :
    Gen.pin P z (f.diag.set (f.mat i)) = Gen.pin P z (f.cell i i) := by
  rw [Gen.pin_eq, Gen.pin_eq]
  let j : (f.cell i i).X → f.all.X := fun t => (⟨i,t.1⟩,⟨i,t.2⟩)
  refine Gen.ask_congr P (fun x => (x.1, j x.2)) id ?_ ?_
    (fun x _ => ⟨x,rfl⟩) (fun _ => rfl) ?_
  · exact fun _ _ _ => and_congr_right' (and_congr
      (forall_congr' (fun _ => forall_congr' (fun _ => Gen.rel_sumView ..)))
      (Gen.rel_sumView ..))
  · rintro ⟨x,⟨a,s⟩,b,t⟩ hn
    obtain ⟨r,h⟩ : ∃ r, f.mat i r (⟨a,s⟩,⟨b,t⟩) ≠ 0 := by
      by_contra! he
      change ∑ᶠ r, z.T r x * f.mat i r _ ≠ 0 at hn
      simp [he] at hn
    obtain ⟨ha,hb⟩ : a = i ∧ b = i := f.mat_tag h
    subst a b
    exact ⟨(x,s,t),rfl⟩
  · rintro ⟨x,t⟩
    refine finsum_congr (fun a => congrArg (z.T a x * ·) ?_)
    exact ite_eq_left (And.intro rfl rfl)

end Frame
end OAI.NumberTheory.BSD.RADCOM.Print

namespace OAI.NumberTheory.BSD.RADCOM.Print.Table
open Stamp Filter OAI.NumberTheory.HeckeWeil.T PP Moment Layout
open scoped Classical Topology

variable {I : Type 1} {K τ : Type} [Field K] [CharZero K] {A B : Rows I} {L M : Layout τ}
    {S : Setup K I} {s : Spec S} {D : Decor τ}
    (T : Table S) (r : Ribbon s D) (J : ℝ)

variable [ScoreAPI] [GetsAPI]

public theorem fee_block (hJ : 0 < J)
    (u u' : T.X A) (v v' : T.Y D A L)
    (h : T.fee r J u v' = ⊥) :
    let p := T.fee r J (u ⊔ u') (v ⊔ v')
    let q := Money.lse J (fun b : Bool => if b then T.fee r J u' v' else T.fee r J u v)
    q ≤ p ∧ (T.fee r J u' v = ⊥ → p = q) := by
  obtain ⟨x,hx,rfl,rfl⟩ := T.repr_two u u'
  obtain ⟨y,hy,rfl,rfl⟩ := T.repr_two v v'
  let f (i) : Frame K (A i) (D.Let L) := ⟨D.dir, J, fun a => x a i, fun b => y b i⟩
  let H := r.hand J
  have single a b : Caged S.u (fun i => (f i).cell a b) :=
    (hx a).caged.joint (hy b).caged J
  have cost a b : T.fee r J (T.deck A (x a)) (T.deck (D.rows A L) (y b)) =
      H.val (L := L) (fun i => (f i).cell a b) := T.fee_deck r J (hx a) (hy b)
  have l : Near S.u (fun i => (f i).l) := .concat hx .empty
  have t : Near S.u (fun i => (f i).r) := .concat hy .empty
  have all : Caged S.u (fun i => (f i).all) := l.caged.joint t.caged J
  have d : Caged S.u (fun i => (f i).diag) := all
  have width_lim : Tendsto (fun i => width (f i).sites) S.u (𝓝 J) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have he' : 0 < ε/8 := by positivity
    filter_upwards [l.uses_close _ he', t.uses_close _ he'] with i hl hr
    exact ((f i).narrow he'.le hl hr D.unit hJ.le).trans_lt (by linarith)
  have block b : H.val (L := L) (fun i => (f i).diag.set ((f i).mat b)) =
      T.fee r J (T.deck A (x b)) (T.deck (D.rows A L) (y b)) := by
    rw [cost]
    have m : Caged S.u (fun i => (f i).diag.set ((f i).mat b)) := d
    apply le_antisymm
    · refine H.cheaper_zero m (single b b) (Eventually.of_forall fun i P z => ?_)
      simp [(f i).pin_eq]
    · refine H.cheaper_zero (single b b) m (Eventually.of_forall fun i P z => ?_)
      simp [(f i).pin_eq]
  intro p q
  have eq : q = H.val (L := L) (fun i => (f i).diag) := by
    unfold H q
    rw [← block, ← block]
    exact (r.direct hJ d (Eventually.of_forall fun i =>
      ⟨(f i).zero, (f i).spot, (f i).split⟩) width_lim).symm
  have ep : p = H.val (L := L) (fun i => (f i).all) := by
    unfold p
    rw [← T.deck_concat x hx, ← T.deck_concat y hy]
    exact T.fee_deck r J l t
  rw [eq, ep]
  have zero a b (k : T.fee r J (T.deck A (x a)) (T.deck (D.rows A L) (y b)) = ⊥) :
      ∀ᶠ i in S.u, ((f i).cell a b).T = 0 := by
    rw [cost] at k
    by_contra n
    rw [not_eventually, Ultrafilter.frequently_iff_eventually] at n
    exact (H.ne_bot (single a b)).mpr n k
  constructor
  · exact H.cheaper_zero d all ((zero _ _ h).mono fun i hi => (f i).cheaper hi)
  · intro k
    symm
    refine H.val_congr d all ?_
    filter_upwards [zero _ _ h, zero _ _ k] with i hi ki
    exact (f i).diag_eq hi ki

end OAI.NumberTheory.BSD.RADCOM.Print.Table
