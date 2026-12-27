module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Unary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
# Local solver, with spectator

In any product of pencils, use a selector in one factor. Apply
the high-rank matrix argument of Press in that factor, tensoring
both matrices (for input and output) with identity elsewhere.
Thus one side of the redistribution preserves any spectator jet:
a kernel at another factor.

Consequently the convolution transfer of splitting onto synthetic
runs works also on these spectator kernels. (When there is only one
pencil we need the same argument without that constraint.)
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open BSD.P2 BSD.P3.Jets BSD.SharedCat

namespace BSD.P4.Masks

open Count

section

variable {σ : Scale} {c c' : Coords σ} {F : Level} {z : Place F} {h h' : ℝ}

private lemma laur_keeps {U : Spaces c z.Completion} {V : Spaces c' z.Completion}
    {M : Mat c c' z.Completion} (hM : LocalMatBound σ (h'-h) M)
    (he : ∀ᶠ n in σ.f, ∀ x ∈ U n, (M n).mulVec x ∈ V n) :
    (c.span F z h U).push (laur c c' F z h h' M) ≤ c'.span F z h' V := by
  refine (Run.le_iff_image _).mpr fun d => ?_
  rw [image_laur_push hM, Coords.image_span, Coords.image_span]
  exact slotSpan_push_le (.of_shorter hM le_rfl) he

private lemma laur_full {M : Mat c c z.Completion} (hM : LocalMatBound σ 0 M)
    (he : ∀ n, M n * M n = M n)
    {r : ℕ → ℝ} (hr : Tendsto r σ.f (nhds 1))
    (hl : ∀ᶠ n in σ.f, r n * c.card n ≤ (M n).rank) (le : h ≤ h') :
    laur c c F z h h' M = (c.run F z).incl le := by
  have b : LocalMatBound σ (h-h) M := by rw [sub_self]; exact hM
  have : Epi (laur c c F z h h M) := by
    rw [← image_eq_top_iff]
    refine Run.ext_image _ fun d => eq_of_le_of_size_le (Run.image_mono _ d le_top) ?_
    simpa using size_laur b (.of_forall he) hr hl d
  rw [← cancel_epi (laur c c F z h h M), laur_incl b,
    laur_comp b (hM.mono (sub_nonneg.mpr le)), funext he]

end

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
open Canvas
variable (P : ι → Pencil) (a : ι → ℚ) (F : Level) (z : Place F)
variable (n m : ℕ)

private lemma mem_update (j : ι) (b : (P j).Point) (x) :
    x ∈ localKer P a F z j b n m ↔
      ∀ y, (((P j).taylor b (degrees P a n j) m).map (localize F z)).mulVec
        (fun k => x (Function.update y j k)) = 0 := by
  rw [mem_localKer, kernel_iff (map_zero _)]
  simp_rw [← split_update]
  refine ⟨fun h y => h _, fun h s => ?_⟩
  let k : (P j).HMon (degrees P a n j) := Classical.ofNonempty
  simpa only [Equiv.apply_symm_apply] using h ((split P a j n).symm (k,s))

-- As for `repeatOn_other` globally, but for local kernels.
private lemma keeps {j i : ι} (ne : j ≠ i) (b : (P j).Point)
    {x} (hx : x ∈ localKer P a F z j b n m) (Y) :
    (block (split P a i n) (split P a i n) Y).mulVec x ∈ localKer P a F z j b n m := by
  rw [mem_update] at hx ⊢
  intro y
  have eq : (fun k => (block (split P a i n) (split P a i n) Y).mulVec x (Function.update y j k)) =
      ∑ s, Y (y i) s • (fun k => x (Function.update (Function.update y i s) j k)) := by
    funext k
    simp only [block_mulVec, split_update, Function.update_comm ne]
    have e : (split P a i n (Function.update y j k)).1 = y i := Function.update_of_ne ne.symm _ _
    simp [e, Matrix.mulVec, dotProduct]
  rw [eq]
  simp [Matrix.mulVec_sum, Matrix.mulVec_smul, hx]
end

variable {A : Program ι} {F : Level} {u : Factorial} {z : Place F} {i : ι}
variable {I : Type}

private abbrev Cols (A : Program ι) (i : ι) (n : ℕ) := Col (A.P i) (A.a i) n.factorial

namespace Press
variable {K : Type} [NormedField K] {e : Qbar →+* K} {J : ℕ → Type}
variable (p : Press A u F z e J)

private abbrev Lines (A : Program ι) (i : ι) (K : Type) :=
  ∀ n, Cols A i n → Cols A i n → K

open Canvas

open Classical in
private def tile (x : Lines A i K) : p.Batch :=
  fun n k l =>
    let σ := split A.P A.a i n
    let y := (p.addr n).symm l
    if (σ k).2 = (σ y).2 then x n (σ k).1 (σ y).1 else 0

open Classical in
private lemma tile_addr (x : Lines A i K) (n k y) :
    p.tile x n k (p.addr n y) =
      let σ := split A.P A.a i n
      if (σ k).2 = (σ y).2 then x n (σ k).1 (σ y).1 else 0 := by
  unfold tile
  rw [Equiv.symm_apply_apply]

private lemma tile_sub (x y : Lines A i K) : p.tile x - p.tile y = p.tile (x-y) := by
  funext n k l
  simp only [Pi.sub_apply, tile]
  split <;> simp

private lemma tile_small [∀ n, Fintype (J n)] (x : Lines A i K)
    (n) {r : ℝ} (hr : 0 ≤ r) (h : ∀ j, ‖x n j‖ ≤ r) (k) :
    ‖p.tile x n k‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr; intro l
  dsimp only [tile]; split
  · exact (norm_le_pi_norm _ _).trans (h _)
  · simpa only [norm_zero] using hr

private lemma tile_push (x : Lines A i K) {b : (A.P i).Point}
    (hb : (A.P i).GoodPoint b F)
    {c} (hx : p.Fee (p.tile x) c) (h) (B) {s}
    (he : ∀ᶠ n in u.f, ∀ j, JetZero (A.P i) (A.a i) e n.factorial b s (x n j)) :
    push (p.action (p.tile x) h c) B ≤ (A.localJet u F z i b hb).van h s := by
  refine (push_mono _ le_top).trans ?_
  rw [push_top]
  refine Im_jet hx hb h (he.mono fun n hn j d => ?_)
  generalize hz : (fun r => _) = zz
  classical
  let σ := split A.P A.a i n
  suffices zz = (if (σ j).2 = d then x n (σ j).1 else 0) by
    rw [this]
    split
    · exact hn _
    · exact Matrix.mulVec_zero _
  rw [← hz]
  funext r
  rw [tile_addr]
  dsimp only [σ]
  rw [Equiv.apply_symm_apply]
  dsimp only
  split <;> rfl

private def desc (x : Lines A i K) (n) :=
  descent p.retract (Equiv.refl _) (x n)

private lemma mat_tile (x : Lines A i K) (n) :
    p.mat (p.tile x) n =
      block (split A.P A.a i n) (split A.P A.a i n) (p.desc x n) := by
  ext
  simp only [mat, tile_addr, Matrix.of_apply, block]
  split
  · rfl
  · exact map_zero _

private lemma full (x : Lines A i K) (hx : p.Fee (p.tile x) 0)
    (he : ∀ n, p.desc x n * p.desc x n = p.desc x n)
    {r : ℕ → ℝ} (hr : Tendsto r u.f (nhds 1))
    (hl : ∀ᶠ n in u.f, r n * Fintype.card (Cols A i n) ≤ (p.desc x n).rank)
    {c} (hc : 0 ≤ c) (h) :
    p.action (p.tile x) h c = (A.run u F z).incl (sub_le_self h hc) := by
  refine laur_full hx (fun n => ?_) hr (hl.mono fun n hn => ?_) _
  · erw [mat_tile, block_mul, he]
  · erw [mat_tile, rank_block, Nat.card_eq_fintype_card, Index.card,
      Fintype.card_congr (split A.P A.a i n), Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
      ← mul_assoc, mul_comm _ ((p.desc x n).rank:ℝ)]
    exact mul_le_mul_of_nonneg_right hn (by positivity)

end Press

namespace Plate
variable (P : Plate A F i I)

private structure Keeps (B : (P.chart u z).tower.Leaf) : Prop where
  pull {h h'} (le : h ≤ h') : (B.obj h').pull ((A.run u F z).incl le) = B.obj h
  tile {K : Type} [NormedField K] {e : Qbar →+* K} {J : ℕ → Type}
      (p : Press A u F z e J) (y : Press.Lines A i K)
      {c} (hy : p.Fee (p.tile y) c) (h) :
    (B.obj (h-c)).push (p.action (p.tile y) h c) ≤ B.obj h

private lemma keeps_all : P.Keeps (P.chart u z).tower.all where
  pull _ := pull_top _
  tile _ _ _ _ _ := le_top

private lemma keeps_spectator {j : ι} (ne : j ≠ i) {b : (A.P j).Point}
    (hb : (A.P j).GoodPoint b F) (s) :
    P.Keeps ((P.chart u z).spectator (A.localJet u F z j b hb) s) where
  pull le := (A.localJet _ _ _ _ _ hb).pull_van le s
  tile p y _ hy h := by
    refine laur_keeps (hy.bound h) (.of_forall fun n x hx => ?_)
    rw [p.mat_tile]
    exact keeps _ _ _ _ _ _ ne b hx _

private lemma selector {B} (keep : P.Keeps (u := u) (z := z) B)
    {K : Type} [NormedField K] {e : Qbar →+* K} {J : ℕ → Type} [∀ n, Fintype (J n)]
    (p : Press A u F z e J) {S c} (hc : 0 ≤ c) (sel : P.SelectorOver e S c) :
    (P.chart u z).Selector B S c := by
  intro h t ht
  obtain ⟨x,δ,hd,hx,idem,rank⟩ :=
    Press.columns p.retract (fun n => Equiv.refl (Cols A i n)) 1 _
      (fun ε hε => (sel t ht ε hε).filter_mono u.toFilter_le)
  obtain ⟨y,hy⟩ := pull_choices (hx.mono fun _ hn j => (hn j).2)
  have x0 : p.Fee (p.tile x) 0 := Press.fee_of_unit
    (hx.mono fun n hn => p.tile_small x n zero_le_one (fun j => (hn j).1))
  have yc : p.Fee (p.tile y) c := Press.fee_of_exp hd
    (hy.mono fun n hn => p.tile_small y n (Real.exp_pos _).le (fun j => (hn j).1))
  rw [← (A.run u F z).image_incl (sub_le_self h hc) rfl, ← push_pull, keep.pull,
    ← p.full x x0 idem (by simpa using! hd.const_sub 1) rank hc]
  refine (Press.push_split (x0.mono hc) yc _ _).trans
    (sup_le_sup ?_ (le_inf ?_ (keep.tile p y yc h)))
  · have dif := (x0.mono hc).sub yc
    rw [p.tile_sub] at dif ⊢
    exact le_iInf₂ fun k hk => p.tile_push _ (P.good k) dif h _
      (hy.mono fun _ hn j => (hn j).2.1 k hk)
  · exact le_iInf₂ fun k hk => p.tile_push _ (P.good k) yc h _
      (hy.mono fun _ hn j => (hn j).2.2 k hk)

variable [Finite I] {x : AbsPlace} (hx : x.res F = z)
variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {V : ProCompletion C} {R : Run V} {T : Chart R I}
variable {W : Comparison (A.run u F z) R} (p : Chart.Pair W (P.chart u z) T)
variable (det : T.Detects)
include hx p det

private lemma can_via {B} {B' : T.tower.Leaf} (keep : P.Keeps (u := u) (z := z) B)
    (pair : ∀ h, ∃ Z Z', ∃ s : ℝ, (W.cuts h).flags Z Z' ∧ Z s = B.obj h ∧ Z' s = B'.obj h)
    {S c} (hs : P.Affordable x.abs S c) : T.tower.Can B' S c := by
  induction hs with
  | selector _ he hc sel =>
    obtain ⟨press,-⟩ := Press.exists_addr (A := A) (u := u) (fun _ => Equiv.refl _) x hx he
    exact p.can P.pos det pair hc (P.selector keep press hc sel)
  | empty => exact .empty
  | mono _ le ih => exact ih.mono le
  | compl _ ih => exact ih.compl
  | inter _ _ ih ih' => exact ih.inter ih'
  | union _ _ hd ih ih' => exact ih.union ih' hd

public lemma can {S c} (hs : P.Affordable x.abs S c) :
    T.tower.Can T.tower.all S c :=
  P.can_via hx p det P.keeps_all (fun h => ⟨_,_,0,W.depth h,
    Run.tail_eq_top _ h le_rfl, Run.tail_eq_top _ h le_rfl⟩) hs

public lemma can_spectator {j : ι} (ne : j ≠ i) {b : (A.P j).Point}
    {hb : (A.P j).GoodPoint b F} {g : R.Jet}
    (m : W.MatchJet (A.localJet u F z j b hb) g) (s)
    {S c} (hs : P.Affordable x.abs S c) :
    T.tower.Can (T.spectator g s) S c :=
  P.can_via hx p det (P.keeps_spectator ne hb s) (fun h => ⟨_,_,s,m.flags h,rfl,rfl⟩) hs

end Plate
end BSD.P4.Masks

end OAI.NumberTheory.BirchSwinnertonDyer
