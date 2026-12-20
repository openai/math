module
public import OAI.NumberTheory.BSD.C02.Entropy.ActiveAPI
public import OAI.NumberTheory.BSD.C02.Model.SlotFacts
import OAI.NumberTheory.BSD.C02.Tape.Operations
public import OAI.NumberTheory.BSD.C02.Tape.ReadAPI
import OAI.NumberTheory.BSD.C02.Entropy.SlotRadix
import OAI.NumberTheory.BSD.C02.Entropy.Shape
import OAI.NumberTheory.BSD.C02.Entropy.FullOps
import OAI.NumberTheory.BSD.C02.Entropy.BookOps
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
import OAI.NumberTheory.HeckeWeil.AR.GapSum

/-!
# Active-slot readout

A slot shortens exactly on passing to an initial subduration or the remaining suffix.
For a joint family of slots, the prefix at least lies below the cut for the family;
suffix is still exact. The same holds for readout. This gives superadditivity of the
length read out as duration varies.

To get the lower bound on length, it thus suffices to check small durations. There use
slightly thinner slots, so thickness times log p is *strictly* less than label width.
The slot family is independent (by assumption at the original duration/thickness),
and is killed by a radix scalar of width strictly less than label width. Together with
this scalar the read map is onto; thus, dually, readout preserves length on this family.
-/

namespace OAI.NumberTheory.BSD.C02

noncomputable section

open Filter Topology HeckeWeil.AR

section Row
open ShaFiniteness ShaFiniteness.Stage.Obj HeckeWeil.Ent

private theorem row_len {s : HeckeWeil.Ent.Scale} (P : Book s)
    {A B C : Reg s} {f : Value A C} {g : Value B C}
    (hf : Quasi f) (hg : Quasi g) (ho : Onto (f.row g))
    (X : P.Cut C) (h : (P.map g).map X = ⊥) :
    len ((P.map f).map X) = len X := by
  have h0 : (P.map f).ker ⊓ (P.map g).ker = ⊥ := by
    rw [Hom.ker, Hom.ker, ← P.row_comap_prod hf hg, Book.prod_bot, Hom.map_bot]
    exact Hom.ker_eq_bot.mpr (P.map_injective ho)
  have hle : X ≤ (P.map g).ker := ((P.map g).gc _ _).mp h.le
  have e : X ⊓ (P.map f).ker = ⊥ :=
    le_bot_iff.mp ((le_inf inf_le_right (inf_le_left.trans hle)).trans h0.le)
  rw [Hom.len_map, gap, e, len_bot, sub_zero]

end Row

namespace Active

variable {s : Scale} {K : NF} {P : FullPages s.ent K} {v : K.Pl} {t : Tower v}
variable (S : Stencil P t) {F : NF} (hF : F ≤ K) (X : Coord s) (N : Modulus)
variable {D : ℝ} {k : ℕ} {ι : Type} (s₀ : Finset ι)

private theorem shape [SlotFacts] (A : Finset F.Gal)
    {B : Box} (he : Enough v.1 k B D) :
    P.Shape D (fun u ↦ S.cut D (t.slot hF X k B A u)) where
  bound {u} hu huD := by
    have h := t.anchor_le_slot hF X k B A u
    rw [S.loc_cut ((t.anchor_anti _ _ huD).trans h), ← S.display_anchor (X.base F) k hu]
    exact S.display_anti h
  mono _ htu _ :=
    S.cut_antitone D (t.slot_anti hF X k le_rfl (Finset.Subset.refl _) htu)
  suffix_eq {u d} hu hud hdD := by
    have es : u + (d-u) = d := by ring
    have h := (t.slot_cut hF X A hu (sub_nonneg.mpr hud)
      (he.duration (le_trans es.le hdD))).2
    rw [es] at h
    have loc {y} (hy : y ≤ D) := S.loc_cut
      ((t.anchor_anti _ _ hy).trans (t.anchor_le_slot hF X k B A y))
    rw [loc hdD, loc ((sub_le_self _ hu).trans hdD),
      ← S.display_anchor (X.base F) k hu, ← S.display_inf, h, S.display_shift _ hu]

private def thin (B : Box) (c : Set.Ioo (0 : ℝ) 1) : Box :=
  { B with h := c * B.h, pos := mul_pos c.property.1 B.pos }

private theorem thin_le (B : Box) (c : Set.Ioo (0 : ℝ) 1) : thin B c ≤ B :=
  ⟨le_rfl, mul_le_of_le_one_left B.pos.le c.property.2.le⟩

private theorem thin_m (B : Box) (c : Set.Ioo (0 : ℝ) 1) :
    (thin B c).m = c * B.m := mul_assoc ..

open ShaFiniteness.Stage.Obj

private theorem map_len_small [SlotFacts] [ReadAPI] (B : ι → Box) (A : ι → Finset F.Gal)
    (hD : 0 ≤ D) (ha : ∀ i ∈ s₀, (B i).h * Real.log v.1.val < N.w) (k : ℕ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), u ≤ D →
      let Y := s₀.sup (fun i ↦ S.cut D (t.slot hF X k (B i) (A i) u))
      len (((P.L v D).map ((X.base F).read N _)).map Y) = len Y := by
  have h : ∀ᶠ r in 𝓝[<] N.w, ∀ i ∈ s₀, (B i).h * Real.log v.1.val < r :=
    (eventually_all_finset _).mpr fun i hi ↦
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (ha i hi))
  obtain ⟨r,hra,hr⟩ := (h.and self_mem_nhdsWithin).exists
  have h : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ i ∈ s₀,
      u < (r - (B i).h * Real.log v.1.val) * (B i).band.lower :=
    (eventually_all_finset _).mpr fun i hi ↦
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
        (mul_pos (sub_pos.mpr (hra i hi)) (B i).band.lower_pos))
  filter_upwards [h] with u hu huD
  refine row_len (P.L v D) (ReadAPI.quasi_read (X.base F) N (.digit v.1 k)) ?_
    (ReadAPI.onto_row_radix _ _ v.1 hr) _ ?_
  · exact Tbl.quasi_dmap ..
  · apply le_bot_iff.mp
    rw [Hom.gc]
    refine Finset.sup_le fun i hi ↦ ?_
    have g := t.anchor_le_slot hF X k (B i) (A i) u
    rw [← Hom.gc, S.map_cut hD _ _ ((t.anchor_anti _ _ huD).trans g),
      t.comap_radix_slot_short hF X k (B i) (A i) (hu i hi), S.cut_top]

variable [SlotFacts] [ReadAPI]

private theorem family (hD : 0 ≤ D)
    (B : ι → Box) (A : ι → Finset F.Gal)
    (he : ∀ i ∈ s₀, Enough v.1 k (B i) D)
    (ha : ∀ i ∈ s₀, (B i).h * Real.log v.1.val ≤ N.w)
    (hi : (s₀.inf (fun i ↦ t.slot hF X k (B i) (A i) D)).col =
      ∑ i ∈ s₀, (t.slot hF X k (B i) (A i) D).col) :
    len (s₀.sup (fun i ↦ S.send D N (t.slot hF X k (B i) (A i) D))) =
      ∑ i ∈ s₀, D * X.mult * (A i).card * (B i).m := by
  let rate (i : ι) := X.mult * (A i).card * (B i).m
  let U (u : ℝ) (i : ι) := S.cut D (t.slot hF X k (B i) (A i) u)
  let f := (P.L v D).map ((X.base F).read N (.digit v.1 k))
  suffices len (f.map (s₀.sup (U D))) = D * ∑ i ∈ s₀, rate i by
    simp only [Finset.sup_eq_iSup, Hom.map_iSup, Finset.mul_sum, rate,
      ← mul_assoc] at this
    rw [Finset.sup_eq_iSup]; exact this
  have anc (i) := t.anchor_le_slot hF X k (B i) (A i) D
  have indep : redundancy s₀ (U D) = 0 := by
    have h := S.len_cut (Finset.le_inf (s := s₀) fun i _ ↦ anc i)
    rw [S.cut_finset_inf _ (fun i _ ↦ anc i), hi] at h
    rw [redundancy, sub_eq_zero]
    exact (Finset.sum_congr rfl (fun i _ ↦ S.len_cut (anc i))).trans h.symm
  apply le_antisymm
  · apply (f.len_map_le _).trans
    rw [len_sum_eq, indep, sub_zero, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i hi ↦ by
      rw [show len (U D i) = _ from S.len_cut (anc i),
        t.col_slot hF X (A i) hD (he i hi)]
      unfold rate; ring)
  have sh : P.Shape D (fun u ↦ f.map (s₀.sup (U u))) :=
    (FullPages.Shape.finset_sup s₀
      (fun i hi ↦ shape S hF X (A i) (he i hi))).map _
  have lim : Tendsto (fun c : ℝ ↦ D * (c * ∑ i ∈ s₀, rate i))
      (𝓝[<] 1) (𝓝 (D * ∑ i ∈ s₀, rate i)) := by
    have g : Tendsto (fun c : ℝ ↦ c) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [one_mul] using (g.mul_const (∑ i ∈ s₀, rate i)).const_mul D
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
  apply sh.lower hD
  let b i := thin (B i) ⟨c,hc⟩
  have hw : ∀ i ∈ s₀, (b i).h * Real.log v.1.val < N.w := by
    intro i hi
    apply lt_of_lt_of_le _ (ha i hi)
    exact mul_lt_mul_of_pos_right
      (mul_lt_of_lt_one_left (B i).pos hc.2) (logp_pos v.1)
  filter_upwards [map_len_small S hF X N s₀ b A hD hw k, self_mem_nhdsWithin]
    with u hm hu huD
  change 0 < u at hu
  let W i := S.cut D (t.slot hF X k (b i) (A i) u)
  have hW (d : ℝ) (hud : u ≤ d) (i) : W i ≤ U d i :=
    S.cut_antitone D (t.slot_anti hF X k (thin_le ..) (Finset.Subset.refl _) hud)
  have ind : redundancy s₀ W = 0 := le_antisymm
    ((redundancy_mono (fun i _ ↦ hW D huD i)).trans_eq indep) (redundancy_nonneg ..)
  calc
    _ = len (f.map (s₀.sup W)) := by
      rw [show len (f.map (s₀.sup W)) = len (s₀.sup W) from hm huD,
        len_sum_eq, ind, sub_zero, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have he' : Enough v.1 k (b i) u := (he i hi).mono (thin_le ..) huD hD
      have h := S.len_cut ((t.anchor_anti _ _ huD).trans
        (t.anchor_le_slot hF X k (b i) (A i) u))
      change len (W i) = _ at h
      rw [h, t.col_slot hF X (A i) hu.le he',
        show (b i).m = c * (B i).m from thin_m ..]
      unfold rate; ring
    _ ≤ _ := len_mono (f.map_mono (Finset.sup_mono_fun fun i _ ↦ hW _ le_rfl i))

variable (hD : 0 ≤ D) (B : Box) (A : Finset F.Gal)
  (he : Enough v.1 k B D)
  (ha : B.h * Real.log v.1.val ≤ N.w)
include hD he ha

private theorem single :
    len (S.send D N (t.slot hF X k B A D)) = D * X.mult * A.card * B.m := by
  simpa only [Finset.sup_singleton, Finset.sum_singleton] using
    family S hF X N {()} hD (fun _ ↦ B) (fun _ ↦ A)
      (fun _ _ ↦ he) (fun _ _ ↦ ha) (by simp)

private theorem size_sq :
    size (P.loc (S.send D N (t.slot hF X k B A D))) ^ 2 =
      D ^ 2 * X.mult * A.card * B.m := by
  have sh := (shape S hF X A he).map ((X.base F).read N (.digit v.1 k))
  rw [mul_assoc _ X.mult, mul_assoc (D^2)]
  refine sh.size_sq hD _ (fun u hu huD ↦ ?_)
  have h := t.anchor_le_slot hF X k B A u
  have hh := (S.loc_cut ((t.anchor_anti _ _ huD).trans h)).trans (S.loc_cut h).symm
  rw [← P.len_loc, P.loc_map_congr _ hh, P.len_loc]
  exact (single S hF X N hu B A (he.duration huD) ha).trans (by ring)

end Active

public theorem activeAPI [SlotFacts] [ReadAPI] : ActiveAPI where
  active := fun {_ _ _ _ _} S {_} hF X N {_} hD {_} B ↦ Active.single S hF X N hD B
  active_size_sq := fun {_ _ _ _ _} S {_} hF X N {_} hD {_} B ↦ Active.size_sq S hF X N hD B
  active_family := fun {_ _ _ _ _} S {_} hF X N {_} hD {_ _} s₀ ↦ Active.family S hF X N s₀ hD

end
end OAI.NumberTheory.BSD.C02
