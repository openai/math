module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.FixedBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.SharpLat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Slim

/-!
# Recenter boxes using fine stripes and a rank approximation

One only needs prices for boxes centered at the root.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4
open Depth RankCat P5 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rack

namespace PartialSectorProj

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
variable {ι : Type*} {I : Finset ι} {X : C} (P : PartialSectorProj I X)
variable {s t : Set (ι → ℝ)}

lemma rk_union (hs : IsSector I s) (ht : IsSector I t) :
    rk (P.cut (s ∪ t)) ≤ rk (P.cut s) + rk (P.cut t) := by
  rw [← P.split (hs.union ht) hs, Set.union_inter_cancel_left,
    Set.union_sdiff_left]
  refine (rk_add_le ..).trans (add_le_add le_rfl ?_)
  rw [show t \ s = t ∩ sᶜ from rfl, P.inter ht hs.compl]
  exact rk_comp_le_left ..

lemma rk_biUnion {α : Type*} {S : α → Set (ι → ℝ)}
    (h : ∀ a, IsSector I (S a)) (A : Finset α) :
    rk (P.cut (⋃ a ∈ A, S a)) ≤ ∑ a ∈ A, rk (P.cut (S a)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [P.empty]
  | insert _ _ ha ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert ha]
    exact (P.rk_union (h _) (.biUnion (fun a _ => h a))).trans
      (add_le_add le_rfl ih)

lemma rk_iUnion {α : Type*} [Fintype α] {S : α → Set (ι → ℝ)}
    (h : ∀ a, IsSector I (S a)) :
    rk (P.cut (⋃ a, S a)) ≤ ∑ a, rk (P.cut (S a)) := by
  simpa using P.rk_biUnion h Finset.univ


variable {P}

lemma SupportedOn.rk_gap {u bad : Set (ι → ℝ)} (p : P.SupportedOn u)
    (hs : IsSector I s) (ht : IsSector I t) (hb : IsSector I bad)
    (h : ∀ x ∈ u, x ∉ bad → (x ∈ s ↔ x ∈ t)) :
    rk (P.cut s - P.cut t) ≤ rk (P.cut bad) := by
  have e := p.congr (hs.sdiff hb) (ht.sdiff hb)
    (fun x hx => and_congr_left (fun y => h x hx y))
  rw [← P.split hs hb, ← P.split ht hb, e, add_sub_add_right_eq_sub,
    P.inter hs hb, P.inter ht hb, ← Preadditive.sub_comp]
  exact rk_comp_le_right ..

end PartialSectorProj

namespace Ribbon
open Time Rays


variable {C : Context}

private lemma recenter {X : Ribbon} (hx : X.Valid C)
    {p : Nat.Primes} (hp : X.ShortAt p) (k l)
    {I : Finset ℝ} (sub : I ⊆ X.star.face) (hr : X.star.root ∈ I)
    {s : Set (ℝ → ℝ)} {c} (hs : BoxSector I c s)
    {L B M δ : ℝ}
    (len : ∀ t ∈ X.times, |t c - t X.star.root| ≤ L)
    (hB : ∀ i ∈ X.leaves, X.flare C k l i ≤ B)
    (hM : ∀ i ∈ X.leaves, ∀ g t, X.star.spoke i g t ≤ M)
    (nn : 0 ≤ B*M) (hd : 0 < δ) :
    ∃ u : Fin (⌈2*L/δ⌉₊+1) → Set (ℝ → ℝ),
      (∀ j, BoxSector I X.star.root (u j)) ∧
      rk ((hx.bandPrism hp k l).cut s - ∑ j, (hx.bandPrism hp k l).cut (u j))
        ≤ (X.star.face.card * 4 * (B*M)) * δ := by
  obtain ⟨u,bu,disj,a,h⟩ := hs.recenter hr (L:=L) hd
  let J := I.erase c
  let w (j : ↥J × Bool) := slab j.1.val c (a j.1 j.2) δ
  have jm (i : J) := Finset.mem_erase.mp i.property
  have sw j : IsSector X.star.face (w j) :=
    .slab (sub (jm _).2) (sub hs.mem) ..
  have su j := (bu j).isSector.mono sub
  let P := hx.bandPrism hp k l
  refine ⟨u,bu,?_⟩
  have e : P.cut (⋃ j, u j) = ∑ j, P.cut (u j) := by
    simpa using P.biUnion (A:=Finset.univ) (fun j _ => su j)
      (fun _ _ _ _ ne => disj ne)
  rw [← e]
  have gap := (hx.bandPrism_supported hp k l).rk_gap
    (hs.isSector.mono sub) (.iUnion su) (.iUnion sw)
    (fun t ht off => h t (len t ht) (fun i hi n b => by
      by_contra! small
      rw [abs_le] at small
      exact off (Set.mem_iUnion.mpr ⟨(⟨i,Finset.mem_erase.mpr ⟨n,hi⟩⟩,b),
        (show t i - t c ∈ Set.Icc (a i b - δ) (a i b + δ) from
          ⟨by linarith,by linarith⟩)⟩)))
  refine gap.trans ((P.rk_iUnion sw).trans ((Finset.sum_le_sum
    (fun j _ => hx.bandPrism_slab hp k l (sub (jm _).2) (sub hs.mem)
      (jm _).1 hB hM _ hd.le)).trans ?_))
  have lt : J.card ≤ X.star.face.card :=
    Finset.card_le_card ((Finset.erase_subset ..).trans sub)
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ = J.card * 4 * (B*M) * δ := by ring
    _ ≤ _ := by gcongr


namespace Skinny

variable {I : Type} {u : I → ℝ} {X : I → Ribbon}
variable {p : I → Nat.Primes} {k l : I → ℝ}

lemma radii (hx : Skinny C u X) :
    ∃ L, ExpLin u L ∧ (∀ i, 0 ≤ L i) ∧ ∀ i, ∀ t ∈ (X i).times,
      ∀ j ∈ (X i).star.face, |t j - t (X i).star.root| ≤ L i := by
  obtain ⟨_,h,b⟩ := hx.edges.radius
  obtain ⟨M,_,e⟩ := h.expLin.bound
  refine ⟨_,((Lin.refl _).pace.const_mul M).exp,fun _ => (Real.exp_pos _).le,
    fun i t ht j hj => ?_⟩
  by_cases a : j = (X i).star.root
  · rw [a, sub_self, abs_zero]; positivity
  have m := (X i).mem_leaves.mpr ⟨hj,a⟩
  obtain ⟨g,p⟩ := (X i).mem_times.mp ht j m
  exact (b (i,j) g _ (by simpa [(X i).edge_of_mem m] using p)).trans
    ((le_abs_self _).trans (e _))

lemma heights (hx : Skinny C u X) :
    ∃ H, ExpLin u H ∧ (∀ i, 0 ≤ H i) ∧
      ∀ i, ∀ j ∈ (X i).leaves, ∀ g t, (X i).star.spoke j g t ≤ H i := by
  obtain ⟨_,h,b⟩ := hx.edges.deriv 0
  obtain ⟨M,_,e⟩ := h.bound
  refine ⟨_,((Lin.refl _).pace.const_mul M).exp,fun _ => (Real.exp_pos _).le,
    fun i j hj g t => ?_⟩
  rw [← (X i).edge_of_mem hj]
  apply (le_abs_self _).trans
  simpa [pace] using (b (i,j) g t).trans ((le_abs_self _).trans (e _))

lemma light (hx : Skinny C u X) (hk : ExpLin u k) (hl : ExpLin u l) :
    ExpLin u (fun i => (X i).brightness C (k i) (l i)) := by
  let d i := (X i).support C.R.ref \ (X i).star.face
  have c : Lin u (fun i => (d i).card) :=
    hx.card.of_le' fun i => by
      simpa using Finset.card_le_card (show d i ⊆ _ from Finset.sdiff_subset)
  obtain ⟨M,w⟩ := hx.width_bound
  have nn i j := div_nonneg (hx.nonneg i j) C.R.b_pos.le
  have prod : ExpLin u (fun i => ∏ j ∈ d i, (X i).width j / C.R.b) :=
    (P2.Box.Slim.pow c (M / C.R.b)).of_le' fun i => by
      rw [abs_of_nonneg (Finset.prod_nonneg (fun j _ => nn i j)),
        ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun j _ => nn i j)
        (fun j _ => div_le_div_of_nonneg_right (w ..) C.R.b_pos.le)
  have dur := (hl.sub hk).max (.const _ 0)
  have inv := P2.Box.Slim.pow hx.leaves_card (C.R.b)⁻¹
  have c₀ := ExpLin.const u ((Fintype.card (1 : Wrd Unit).ι : ℝ) / C.R.b)
  refine (((c₀.mul dur).mul inv).mul prod).congr fun i => ?_
  rw [(X i).brightness_eq C (hx.valid i).coe_support.ge,hx.scalar,inv_pow,
    ← div_eq_mul_inv]


lemma flares (hx : Skinny C u X) (hk : ExpLin u k) (hl : ExpLin u l) :
    ∃ B, ExpLin u B ∧ (∀ i, 0 ≤ B i) ∧
      ∀ i j, (X i).flare C (k i) (l i) j ≤ B i := by
  obtain ⟨M,b⟩ := hx.mass_bound
  have nn i := (hx.valid i).brightness_nonneg (k i) (l i)
  have one : 1 ≤ max 1 M := le_max_left ..
  refine ⟨_,(hx.light hk hl).mul (P2.Box.Slim.pow hx.leaves_card (max 1 M)),
    fun i => mul_nonneg (nn i) (by positivity),fun i j => ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (nn i)
  refine le_trans ?_ (pow_le_pow_right₀ one
    (Finset.card_le_card (Finset.erase_subset j _)))
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Spoke.mass_nonneg _)
    (fun _ h => le_max_of_le_right (b _ _ (Finset.mem_of_mem_erase h)))

variable {c : I → ℝ} {A : I → Finset ℝ} {s : I → Set (ℝ → ℝ)}

private lemma patches (hx : Skinny C u X) (hp : ∀ i, (X i).ShortAt (p i))
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (sub : ∀ i, A i ⊆ (X i).star.face) (hr : ∀ i, (X i).star.root ∈ A i)
    (hs : ∀ i, BoxSector (A i) (c i) (s i)) :
    ∃ n : I → ℕ, ExpLin u (fun i => n i) ∧
    ∀ i,
      let P := (hx.valid i).bandPrism (hp i) (k i) (l i)
      ∃ t : Fin (n i) → Set (ℝ → ℝ),
        (∀ j, BoxSector (A i) (X i).star.root (t j)) ∧
        rk (P.cut (s i) - ∑ j, P.cut (t j)) ≤ Real.exp (-8 * pace (u i)) := by
  obtain ⟨L,bL,nL,hL⟩ := hx.radii
  obtain ⟨B,bB,nB,hB⟩ := hx.flares (k:=k) (l:=l) hz.k hz.l
  obtain ⟨M,bM,nM,hM⟩ := hx.heights
  let q i := ((X i).star.face.card:ℝ) * 4 * (B i * M i)
  let v i := (q i + 1) * Real.exp (8 * pace (u i))
  have bv : ExpLin u v :=
    ((((hx.face_card.expLin.mul (.const _ 4)).mul (bB.mul bM)).add (.const _ 1))).mul
      (((Lin.refl _).pace.const_mul 8).exp)
  have nv i : 0 < v i := by
    have := nB i; have := nM i
    unfold v q
    positivity
  refine ⟨fun i => ⌈2 * L i / (v i)⁻¹⌉₊+1, ?_, fun i => ?_⟩
  · refine ((((ExpLin.const _ 2).mul bL).mul bv).add (.const _ 2)).of_le' fun i => ?_
    have := nL i; have := nv i
    rw [Nat.abs_cast,Nat.cast_add,Nat.cast_one,div_inv_eq_mul]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * L i * v i by positivity)]
  obtain ⟨t,bt,a⟩ := recenter (hx.valid i) (hp i) (k i) (l i)
    (sub i) (hr i) (hs i)
    (fun z h => hL _ _ h _ (sub i (hs i).mem))
    (fun j _ => hB i j) (hM i)
    (mul_nonneg (nB i) (nM i)) (inv_pos.mpr (nv i))
  refine ⟨t,bt,a.trans ?_⟩
  change q i * (v i)⁻¹ ≤ _
  rw [← div_eq_mul_inv,div_le_iff₀ (nv i),mul_comm]
  rw [show v i = (q i + 1) * _ from rfl,mul_assoc,← Real.exp_add,
    neg_mul, add_neg_cancel,Real.exp_zero,mul_one]
  exact le_add_of_nonneg_right zero_le_one


/-- Reduce pricing a box cut to pricing cuts of boxes at the root.
A smaller set of axes can be used throughout. -/
lemma tilt {r : Rate} (hx : Skinny C u X) (hp : ∀ i, (X i).ShortAt (p i))
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (sub : ∀ i, A i ⊆ (X i).star.face) (hr : ∀ i, (X i).star.root ∈ A i)
    (hs : ∀ i, BoxSector (A i) (c i) (s i))
    (root : ∀ {J : Type} (f : J → I) (v : J → ℝ) (t : J → Set (ℝ → ℝ)),
      Lin v (u ∘ f) →
      (∀ j, BoxSector (A (f j)) (X (f j)).star.root (t j)) →
      Affordable r v (fun j =>
        ((hx.valid (f j)).bandPrism (hp (f j)) (k (f j)) (l (f j))).cut (t j))) :
    Affordable r u (fun i => ((hx.valid i).bandPrism (hp i) (k i) (l i)).cut (s i)) := by
  have b := lin_boostedScale u
  obtain ⟨n,cn,h⟩ := ((hx.comp Prod.fst).mono b).patches
    (fun _ => hp _) ((hz.comp _).mono b)
    (fun _ => sub _) (fun _ => hr _) (fun _ => hs _)
  choose t bt g using h
  refine .bootstrapA _ ⟨_,.sum ?_ ?_,.of_forall g⟩
  · simpa using cn
  exact root (fun z : Σ i, Fin (n i) => z.1.1) _ (fun z => t z.1 z.2)
    (b.comp Sigma.fst) (fun z => bt _ _)

end Skinny
end Ribbon
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
