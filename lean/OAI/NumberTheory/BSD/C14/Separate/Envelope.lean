module

public import OAI.NumberTheory.BSD.C14.Separate.PeakFlag

import OAI.NumberTheory.BSD.C03.Place.Tensor
import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Upper envelope for marker pricing

Local construction: at each illuminated block, install the corresponding
budget lattice. Its fuel in the width-two window (i.e., its primal cut
there after shifting lattice down by one) tensors with that block in
the local reductions. Degree multiplies (with local normalization)
because the block is free. The resulting lattice on marker times register
maps integrally along each generator arrow tensored with the register,
for any input dominated on near blocks. Far blocks are annihilated.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness Stage Obj AC HeckeWeil.AR OrderDual Finset
open scoped HeckeWeil.AR.DualLen

variable {A : AC}

section Blocks
variable {ι : Type} {X : A.C.Obj} (p : ι → X ⟶ₒ X)

variable [Fintype ι]

private lemma partition_dlen
    (ort : Pairwise fun i j => (p i) ∘ₒ (p j) = 0) (tot : ∑ i, p i = X.id)
    (u : ι → X.Cut) (hu : ∀ i, u i ≤ (p i).range) (s : Finset ι) :
    A.dlen (s.sup u) = ∑ i ∈ s, A.dlen (u i) := by
  have ker {i j} (h : i ≠ j) : u j ≤ (p i).ker := by
    intro x hx
    obtain ⟨y,rfl⟩ := Hom.mem_range.mp (hu j hx)
    rw [Hom.mem_ker, ← Hom.comp_apply, ort h]
    rfl
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    have e : u i ⊓ s.sup u = ⊥ := by
      apply bot_unique
      intro x hx
      have xi := Cut.mem_inf.mp hx
      rw [Cut.mem_bot, ← id_apply x, ← tot, Hom.sum_apply]
      refine sum_eq_zero fun j _ => ?_
      by_cases he : j = i
      · subst j
        have : s.sup u ≤ (p i).ker :=
          Finset.sup_le fun j hj => ker (ne_of_mem_of_not_mem hj hi).symm
        exact this xi.2
      · exact ker he xi.1
    rw [sup_cons, sum_cons, ← ih, ← A.dlen_mod, e, AC.dlen_bot, add_zero]

private lemma total_dlen
    (ort : Pairwise fun i j => (p i) ∘ₒ (p j) = 0) (tot : ∑ i, p i = X.id) :
    ∑ i, A.dlen (p i).range = A.degree X := by
  have top : univ.sup (fun i => (p i).range) = ⊤ := by
    apply top_unique
    intro x _
    rw [← id_apply x, ← tot, Hom.sum_apply]
    exact sum_mem fun i hi => Finset.le_sup (f := fun i => (p i).range) hi
      (Hom.mem_range.mpr ⟨_,rfl⟩)
  rw [← AC.dlen_top, ← top]
  exact (partition_dlen p ort tot _ (fun _ => le_rfl) _).symm

variable [A.Tensor]

private lemma partition_tensor
    (ort : Pairwise fun i j => (p i) ∘ₒ (p j) = 0) (tot : ∑ i, p i = X.id)
    {Y : A.C.Obj} (U : ι → Y.Cut) :
    A.dlen (univ.sup fun i => (p i).range ⊗ₛ U i) = ∑ i, A.dlen ((p i).range ⊗ₛ U i) := by
  apply partition_dlen (fun i => p i ⊗ₕ Y.id)
  · intro i j hij
    rw [Hom.tens_comp_tens, ort hij, Hom.zero_tens]
  · rw [← Hom.sum_tens, tot, id_tens_id]
  · intro i
    rw [Hom.range_tens]
    exact Cut.tens_mono le_rfl (by simp)

end Blocks

variable [A.Tensor] {B K T : A.Bundle}

private lemma block_low (w : A.Place) (P : w.R 2 B ⟶ₒ w.R 2 B) (h : Free w B P)
    {U : (w.R 2 K).Cut} {c : ℝ} (hu : w.n * c ≤ A.dlen U) :
    A.dlen P.range * (c / 2) ≤ A.dlen (P.range ⊗ₛ U) := by
  obtain ⟨D,f,g,rfl,spl⟩ := h
  have sur : Function.Surjective g := fun x => ⟨f x, by rw [← Hom.comp_apply, spl]; rfl⟩
  have inj : Function.Injective f := Function.LeftInverse.injective
    (g := g) fun x => by rw [← Hom.comp_apply, spl]; rfl
  have spl' : (g ⊗ₕ (w.R 2 K).id) ∘ₒ (f ⊗ₕ (w.R 2 K).id) = (w.R 2 D ⊗ₒ w.R 2 K).id := by
    rw [Hom.tens_comp_tens, spl]; simp
  have inj' : Function.Injective (f ⊗ₕ (w.R 2 K).id) := Function.LeftInverse.injective
    (g := g ⊗ₕ (w.R 2 K).id) fun x => by rw [← Hom.comp_apply, spl']; rfl
  rw [Hom.range_comp, Hom.range_eq_top.mpr sur, A.dlen_map_of_injective inj,
    AC.dlen_top, w.degree_R]
  have deq := A.dlen_iso_map (w.redTens 2 D.obj K.obj) (w.cyl' 2 D K U)
  rw [w.redTens_cyl', tensLeft_cut, w.dlen_cyl'] at deq
  have meq := A.dlen_map_of_injective inj' (⊤ ⊗ₛ U)
  rw [Hom.map_tens, Hom.id_map] at meq
  rw [meq, deq, max_eq_left (by norm_num)]
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left hu D.rank_nonneg)

section Fuel
variable (w : A.Place) (K : A.Bundle)

private def fuel (x : F K.DCut) : (w.R 2 K).Cut :=
  w.cut 2 K (shift (mist w K x) (-1))

private lemma fuel_anti {x y : F K.DCut} (hx : Simple x) (hy : Simple y) (h : x ≤ y) :
    fuel w K y ≤ fuel w K x :=
  w.cut_mono _ _ (shift_mono _ (mist_anti w K hx hy h))

private lemma embed_fuel {x : F K.DCut} (hx : Simple x) (hb : Boxed x) :
    w.embed 2 K (fuel w K x) = shift (mist w K x) (-1) := by
  have h := mist_bounds w K hx hb
  apply w.embed_cut_of_bounds
  · refine le_trans ?_ (shift_mono _ h.1)
    dsimp only [anchor]
    rw [shift_shift]
    norm_num
  · refine (shift_mono _ h.2).trans ?_
    simp [anchor,shift_shift]

private lemma fuel_low {x : F K.DCut} (hx : Simple x) (hb : Boxed x)
    {err : ℝ} (hl : len x ≤ err * K.rank) :
    w.n * ((1-err) * K.rank) ≤ A.dlen (fuel w K x) := by
  have eq := w.len_embed 2 K (fuel w K x)
  rw [embed_fuel _ _ hx hb, len_shift, mist_len _ _ hx, BarePlace.Lat.rate_eq,
    max_eq_left (by norm_num)] at eq
  rw [mul_comm, ← le_div_iff₀ w.n_pos]
  linarith only [hl,eq]

end Fuel

variable {V : Type} [Fintype V] {s : StageLights A V} {u : Param} {d : ℕ} {r : ℝ}
  (l : Lighting s B u d r) (q : V → l.Block → F K.DCut)

private def blockSum (i : V) :
    ((s.place i).R 2 B ⊗ₒ (s.place i).R 2 K).Cut :=
  univ.sup fun b => (l.proj i b).range ⊗ₛ fuel (s.place i) K (q i b)

private def panel (i : V) : (s.place i).Lat (B ⊗ᵦ K) :=
  (s.place i).embed 2 _ (((s.place i).redTens 2 B.obj K.obj).symm.map (blockSum l q i))

private def sky : s.root.Lat (B ⊗ᵦ K) :=
  s.splits.merge _ (panel l q)

private lemma sky_bounds :
    anchor (-2) ≤ sky l q ∧ sky l q ≤ 0 := by
  rw [sky, ← s.splits.merge_anchor, ← s.splits.merge_zero,
    s.splits.merge_le_merge, s.splits.merge_le_merge]
  refine ⟨fun i => ?_, fun i => (s.place i).embed_nonpos ..⟩
  refine le_trans ?_ ((s.place i).anchor_le_embed 2 ..)
  norm_num

variable {err : ℝ} (hq : ∀ i b, Simple (q i b))

include hq

private lemma panel_low (hb : ∀ i b, Boxed (q i b)) (hl : ∀ i b, len (q i b) ≤ err * K.rank)
    (i : V) :
    -(1 + err) * (B ⊗ᵦ K).rank ≤ len (panel l q i) := by
  rw [panel, BarePlace.len_embed, dlen_iso_map, max_eq_left (by norm_num), le_sub_iff_add_le,
    le_div_iff₀ (s.place i).n_pos, blockSum,
    partition_tensor (l.proj i) (l.orth i) (l.total i)]
  refine le_trans ?_ (sum_le_sum fun b _ => block_low (s.place i) _ (l.free i b)
    (fuel_low _ _ (hq i b) (hb i b) (hl i b)))
  rw [← sum_mul, total_dlen (l.proj i) (l.orth i) (l.total i), BarePlace.degree_R,
    max_eq_left (by norm_num), Bundle.rank_tens]
  exact le_of_eq (by ring)

private lemma sky_low (hb : ∀ i b, Boxed (q i b)) (hl : ∀ i b, len (q i b) ≤ err * K.rank) :
    -(1 + err) * (B ⊗ᵦ K).rank ≤ s.root.n * len (sky l q) := by
  rw [sky, s.splits.len_merge]
  refine le_trans ?_ (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (panel_low l q hq hb hl i) (s.place i).n_pos.le)
  rw [← sum_mul, s.weight, one_mul]

omit hq in
private lemma reflect_le {C : Stage} {X Y : C.Obj}
    (e : X ≅ₒ Y) {U W : X.Cut} (h : e.map U ≤ e.map W) : U ≤ W := by
  have := e.symm.map_mono h
  rwa [← Hom.comp_map, ← Hom.comp_map, e.symm_hom_comp, Hom.id_map, Hom.id_map] at this

private lemma panel_integral (i : V) (f : B ⟶ᵦ T)
    {x : F K.DCut} (hx : Simple x) (hb : Boxed x)
    (he : ∀ b, x ≤ q i b ∨
      ((s.place i).red 2).map f.obj ∘ₒ l.proj i b = 0) :
    let target := (0 : (s.place i).Lat T).tens (shift (mist (s.place i) K x) (-1))
    (panel l q i).Integral target (f ⊗ₕᵦ K.id).fiber := by
  dsimp only
  rw [← embed_fuel (s.place i) _ hx hb, ← BarePlace.embed_cyl',
    panel, BarePlace.integral_embed_iff]
  apply reflect_le ((s.place i).redTens 2 T.obj K.obj)
  rw [Bundle.Hom.tens_obj, Bundle.id_obj,
    ← Hom.comp_map, BarePlace.redTens_natural, Hom.comp_map,
    ← Hom.comp_map ((s.place i).redTens 2 B.obj K.obj).hom,
    BarePlace.redTens_cyl', tensLeft_cut]
  simp
  rw [blockSum]
  apply Hom.gc _ _ _ |>.mpr
  refine Finset.sup_le fun b _ => (Hom.gc _ _ _).mp ?_
  rw [Hom.map_tens, Hom.id_map]
  rcases he b with h | h
  · exact Cut.tens_mono le_top (fuel_anti _ _ hx (hq i b) h)
  · rw [← Hom.range_comp, h]
    simp

private lemma sky_integral (f : B ⟶ᵦ T)
    {p : V → F K.DCut} (hp : Offer K p) (hb : ∀ i, Boxed (p i))
    (he : ∀ i b, p i ≤ q i b ∨
      ((s.place i).red 2).map f.obj ∘ₒ l.proj i b = 0) :
    (sky l q).form.Integral (T.form.tens (shift (weather s K p) (-1)).form)
      (f.fiber ⊗ₕ K.fiber.id) := by
  change (sky l q).Integral
    ((0 : s.root.Lat T).tens (shift (weather s K p) (-1))) (f ⊗ₕᵦ K.id).fiber
  rw [weather, ← s.splits.merge_shift, ← s.splits.merge_zero, ← s.splits.merge_tens,
    sky, s.splits.integral_merge_iff]
  exact fun i => panel_integral l q hq i f (hp.simple i) (hb i) (he i)

public lemma envelope [A.Conv]
    (hB : B.Neutral) (hK : K.Neutral)
    (lo : 0 ≤ err) (hi : err ≤ 1)
    (box : ∀ i b, Boxed (q i b))
    (bound : ∀ i b, len (q i b) ≤ err * K.rank) :
    ∃ y : F (B ⊗ᵦ K).DCut, anchor (-3) ≤ y ∧ y ≤ anchor 3 ∧
      len y ≤ (err + err) * (B ⊗ᵦ K).rank ∧
      ∀ g p, Offer K p → (∀ i, Boxed (p i)) →
        (∀ i b, l.near i b g → p i ≤ q i b) →
        ∀ J, l.Generator err g J →
          ∀ x, J ⊗ᵈ cut (forecast s K p) x ≤ cut y x := by
  have h := hB.tens hK
  refine ⟨shift (tally (sky l q)) (err-1), ?_, ?_, ?_, ?_⟩
  · have le : sky l q ≤ anchor 0 := by rw [anchor_zero]; exact (sky_bounds l q).2
    refine le_trans ?_ (shift_mono _ (tally_anti h le))
    dsimp only
    rw [tally_anchor h s.n, shift_anchor]
    apply anchor_mono
    linarith only [lo]
  · refine le_trans (shift_mono _ (tally_anti h (sky_bounds l q).1)) ?_
    dsimp only
    rw [tally_anchor h s.n, shift_anchor]
    apply anchor_mono
    linarith only [hi]
  · rw [len_shift, tally_len h]
    have rt : rate (F (B ⊗ᵦ K).DCut) = (B ⊗ᵦ K).rank := by
      rw [rate_F, total, DCut.len_top]; rfl
    rw [rt]
    linarith only [sky_low l q hq box bound]
  · intro g p hp hb hnear J gen x
    obtain ⟨T,f,c,hc,ht,rfl,far⟩ := gen
    have arr := sky_integral l q hq f hp hb fun i b =>
      (em (l.near i b g)).imp (hnear i b) (far i b)
    rw [← forecast_pair s hp f ht (-1), cut_shift, tally_cut h]
    exact (hlevel_map arr _).trans (hlevel_antitone _ (by linarith only [hc]))

end OAI.NumberTheory.BSD.C14.Separate
