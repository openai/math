module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Cubes

/-!
# Completing a family of targets to a partition

Also `reach` for the transfer step by trimming targets and lifting at corners.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open Classical
variable {d : Type} {D : Finset d} {B C T : Box d}

/-- Partition (in active coordinates) with a subfamily of targets. -/
structure Targets (D : Finset d) (T : Box d) where
  all : Finset (Box d)
  sub (B : Box d) : B ∈ all → B ≤ T
  pos (B : Box d) : B ∈ all → 0 < B.volOn D
  apart : (all : Set (Box d)).Pairwise (Apart D)
  mass : ∑ B ∈ all, B.volOn D = T.volOn D
  get : Finset (Box d)
  gets : get ⊆ all

namespace Targets
variable (p : Targets D T)

def error := p.all \ p.get

def gross := ∑ B ∈ p.get, B.volOn D

lemma target_sub (h : B ∈ p.get) : B ≤ T := p.sub B (p.gets h)
lemma errors : p.error ⊆ p.all := Finset.sdiff_subset
lemma separated (h : B ∈ p.get) (h' : C ∈ p.error) : Apart D B C :=
  p.apart (p.gets h) (p.errors h') (ne_of_mem_of_not_mem h (Finset.mem_sdiff.mp h').2)

end Targets

private def Avoids (Z : Box d) (cuts : Finset (d × ℝ)) : Prop :=
  ∀ i r, (i,r) ∈ cuts → (Z i).snd ≤ r ∨ r ≤ (Z i).fst

private lemma subdivide (cuts : Finset (d × ℝ)) (hc : ∀ ir ∈ cuts, ir.1 ∈ D) (T : Box d) :
    ∃ G : Finset (Box d),
      (∀ B ∈ G, B ≤ T ∧ 0 < B.volOn D ∧ Avoids B cuts) ∧
      (G : Set (Box d)).Pairwise (Apart D) ∧
      ∑ B ∈ G, B.volOn D = T.volOn D := by
  induction cuts using Finset.induction_on generalizing T with
  | empty =>
    rcases (T.volOn_nonneg D).eq_or_lt with h | h
    · exact ⟨∅,by simp,by simp,by simpa⟩
    · exact ⟨{T},by simp [Avoids,h],by simp,by simp⟩
  | @insert ir cuts _ ih =>
    obtain ⟨i,r⟩ := ir
    have hi : i ∈ D := hc _ (Finset.mem_insert_self ..)
    specialize ih fun _ h => hc _ (Finset.mem_insert_of_mem h)
    obtain ⟨L,hl,hd,hm⟩ := ih (T.low i r)
    obtain ⟨R,hr,hd',hm'⟩ := ih (T.high i r)

    have left (B) (h : B ∈ L) : (B i).snd ≤ r := by
      have := (hl B h).1 i
      rw [Box.low,Box.put_same] at this
      exact this.2.trans lePart_snd
    have right (B) (h : B ∈ R) : r ≤ (B i).fst := by
      have := (hr B h).1 i
      rw [Box.high,Box.put_same] at this
      exact gePart_fst.trans this.1
    have dis : Disjoint L R := Finset.disjoint_left.mpr fun B h h' =>
      (sub_pos.mp (Box.volOn_pos.mp (hl B h).2.1 i hi)).not_ge ((left B h).trans (right B h'))
    refine ⟨L ∪ R,?_,?_,by rw [Finset.sum_union dis,hm,hm',Box.volOn_parts hi]⟩
    · intro B h
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨hs,hp,ha⟩ := hl B h
        refine ⟨hs.trans ?_,hp,fun j t ht => ?_⟩
        · have hpi := (Box.volOn_pos.mp hp i hi).trans_le (length_mono (hs i))
          rw [Box.low,Box.put_same] at hpi
          simpa [Box.low] using Box.put_mono (i:=i) (le_refl T) (lePart_or.resolve_right hpi.ne')
        · rcases Finset.mem_insert.mp ht with h'|h'
          · cases h'; exact Or.inl (left _ h)
          · exact ha _ _ h'
      · obtain ⟨hs,hp,ha⟩ := hr B h
        refine ⟨hs.trans ?_,hp,fun j t ht => ?_⟩
        · have hpi := (Box.volOn_pos.mp hp i hi).trans_le (length_mono (hs i))
          rw [Box.high,Box.put_same] at hpi
          simpa [Box.high] using Box.put_mono (i:=i) (le_refl T) (gePart_or.resolve_right hpi.ne')
        · rcases Finset.mem_insert.mp ht with h'|h'
          · cases h'; exact Or.inr (right _ h)
          · exact ha _ _ h'
    · intro B hb C hc hne
      rcases Finset.mem_union.mp hb with b|b <;> rcases Finset.mem_union.mp hc with c|c
      · exact hd b c hne
      · exact ⟨i,hi, Or.inl ((left _ b).trans (right _ c))⟩
      · exact ⟨i,hi, Or.inr ((left _ c).trans (right _ b))⟩
      · exact hd' b c hne

namespace Board

variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L] (b : Board D A L)

lemma split_target (p : Targets D T) : b.W T = p.all.sup b.W :=
  b.W_cover_volume p.all id
    (fun _ h => b.W_mono (p.sub _ h))
    (fun _ h _ k e => b.W_apart (p.apart h k e)) p.mass.ge

lemma target_cut_le (p : Targets D T) {Z : L} (hc : C ≤ T)
    (h : ∀ B ∈ p.all, Apart D B C ∨ b.W B ≤ Z) :
    b.W C ≤ Z := by
  rw [← inf_eq_left.mpr (b.W_mono hc), b.split_target p]
  refine (b.W_inf_sup_distrib p.all _ id).trans_le ?_
  refine Finset.sup_le fun B hb => ?_
  rcases h B hb with h|h
  · exact (inf_comm ..).trans_le ((b.W_apart h).trans_le bot_le)
  · exact inf_le_of_right_le h

lemma miss_get (p : Targets D T) {O} (ho : O ≤ T)
    (h : ∀ B ∈ p.get, Apart D B O ∨ Apart D B C) :
    b.W O ⊓ b.W C ≤ p.error.sup b.W := by
  let V := p.all.filter fun B => ¬ Apart D B O
  have hov : b.W O ≤ V.sup b.W := b.target_cut_le p ho fun B hb =>
    or_iff_not_imp_left.mpr fun hn => Finset.le_sup (Finset.mem_filter.mpr ⟨hb,hn⟩)
  rw [inf_comm]
  refine (inf_le_inf le_rfl hov).trans ((b.W_inf_sup_distrib V C id).trans_le ?_)
  refine Finset.sup_le fun B hb => ?_
  obtain ⟨hb,hn⟩ := Finset.mem_filter.mp hb
  by_cases hg : B ∈ p.get
  · exact (b.W_apart (((h _ hg).resolve_left hn).symm)).trans_le bot_le
  · exact inf_le_of_right_le (Finset.le_sup (f:=b.W) (Finset.mem_sdiff.mpr ⟨hb,hg⟩))

end Board

open Filter Topology

variable {z : d → ℝ}

/-- Target point (zero off D) and interior membership. -/
structure Targets.Interior (p : Targets D T) (z : d → ℝ) : Prop where
  off : ∀ i ∉ D, z i = 0
  inside : ∃ B ∈ p.get, ∀ i ∈ D, (B i).fst < z i ∧ z i < (B i).snd

lemma Targets.Interior.fits {r : ℝ} {p : Targets D (patch D r)} (h : p.Interior z) :
    ∃ B ∈ p.get, ∃ e, 0 < e ∧ pointBox z + patch D e ≤ B := by
  obtain ⟨B,hb,hz⟩ := h.inside
  have : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i ∈ D, e ≤ (B i).snd - z i :=
    (Filter.eventually_all_finset D).mpr fun i hi =>
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const (sub_pos.mpr (hz i hi).2)
  obtain ⟨e,he,hpos : 0 < e⟩ := (this.and eventually_mem_nhdsWithin).exists
  refine ⟨B,hb,e,hpos,fun i => ?_⟩
  by_cases hi : i ∈ D
  · simp [hi,NonemptyInterval.le_def,hpos.le]
    exact ⟨(hz i hi).1.le,le_sub_iff_add_le'.mp (he i hi)⟩
  · have h0 := p.target_sub hb i
    rw [patch_off hi] at h0
    simp [hi,h.off i hi]
    exact ⟨(B i).fst_le_snd.trans h0.2, h0.1.trans (B i).fst_le_snd⟩

namespace Board

variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L] (b : Board D A L)

private lemma split_mass {ι : Type*} (F : Finset (Box d)) (s : Finset ι) (t : ι → Box d)
    (hd : (s : Set ι).Pairwise fun i j => Apart D (t i) (t j))
    (hf : ∀ i ∈ s, ∀ C ∈ F, Apart D (t i) C) :
    b.size (s.sup (fun i => b.W (t i)) ⊔ F.sup b.W) =
    b.density * (∑ i ∈ s, (t i).volOn D) + b.size (F.sup b.W) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsep : b.W (t i) ⊓ (s.sup (fun i => b.W (t i)) ⊔ F.sup b.W) = ⊥ := by
      simpa only [Finset.sup_union,Finset.sup_image,Function.comp_def,id_eq] using
        (b.W_disjoint_sup (s.image t ∪ F) (C:=id) (B:=t i) (by
          intro C hc
          apply b.W_apart
          rcases Finset.mem_union.mp hc with h|h
          · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
            exact hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj)
              (ne_of_mem_of_not_mem hj hi).symm
          · exact hf i (Finset.mem_insert_self ..) C h))
    rw [Finset.sup_insert,sup_assoc,b.size_disjoint (b.fin_W _)
        (b.fin_sup (b.fin_sup₀ fun _ _ => b.fin_W _) (b.fin_sup₀ fun _ _ => b.fin_W _)) hsep,
      b.size_W,ih (hd.mono (by simp)) (fun _ h => hf _ (Finset.mem_insert_of_mem h)),
      Finset.sum_insert hi,mul_add,add_assoc]

lemma complete_targets {r : ℝ} (hd : b.density = 1) (marks : Finset (Box d))
    (hm : ∀ C ∈ marks, C ≤ patch D r)
    (hp : ∀ C ∈ marks, 0 < C.volOn D)
    (ha : (marks : Set (Box d)).Pairwise (Apart D)) :
    ∃ p : Targets D (patch D r), p.get = marks := by
  let cuts := marks.biUnion fun C => D.biUnion fun i => {(i,(C i).fst), (i,(C i).snd)}
  obtain ⟨G,hG,dis,mass⟩ := subdivide cuts (D:=D)
    (by
      intro ir hir
      obtain ⟨C,_,hc⟩ := Finset.mem_biUnion.mp hir
      obtain ⟨i,hi,hc⟩ := Finset.mem_biUnion.mp hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl|rfl <;> exact hi)
    (patch D r)
  have inside {B C} (hb : B ∈ G) (hc : C ∈ marks) (hn : ¬ Apart D B C) : B ≤ C := by
    intro i
    by_cases hi : i ∈ D
    · have add : ∀ z, z = (C i).fst ∨ z = (C i).snd → (i,z) ∈ cuts :=
        fun z hz => Finset.mem_biUnion.mpr ⟨C,hc,Finset.mem_biUnion.mpr ⟨i,hi,by simpa⟩⟩
      have ha := (hG _ hb).2.2 i
      exact ⟨(ha _ (add _ (Or.inl rfl))).resolve_left fun e => hn ⟨i,hi,Or.inl e⟩,
             (ha _ (add _ (Or.inr rfl))).resolve_right fun e => hn ⟨i,hi,Or.inr e⟩⟩
    · have ht : C ≤ patch D r :=
        hm _ hc
      refine ((hG _ hb).1 i).trans ?_
      have hci := ht i
      rw [patch_off hi] at hci ⊢
      exact ⟨(C i).fst_le_snd.trans hci.2, hci.1.trans (C i).fst_le_snd⟩
  let E := G.filter fun B => ∀ C ∈ marks, Apart D B C
  let A := marks ∪ E
  have hall : ∀ B ∈ A, B ≤ patch D r := by
    intro B h
    rcases Finset.mem_union.mp h with h|h
    · exact hm B h
    · exact (hG _ (Finset.mem_filter.mp h).1).1
  have hpos : ∀ B ∈ A, 0 < B.volOn D := by
    intro B h
    rcases Finset.mem_union.mp h with h|h
    · exact hp B h
    · exact (hG _ (Finset.mem_filter.mp h).1).2.1
  have hap : (A : Set (Box d)).Pairwise (Apart D) := by
    intro B hb C hc hne
    rcases Finset.mem_union.mp hb with hb|hb <;> rcases Finset.mem_union.mp hc with hc|hc
    · exact ha hb hc hne
    · exact ((Finset.mem_filter.mp hc).2 _ hb).symm
    · exact (Finset.mem_filter.mp hb).2 _ hc
    · exact dis (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 hne
  have cov : A.sup b.W = b.W (patch D r) := by
    refine le_antisymm (Finset.sup_le fun _ h => b.W_mono (hall _ h)) ?_
    rw [b.W_cover_volume G id (fun _ h => b.W_mono (hG _ h).1)
      (fun _ h _ k e => b.W_apart (dis h k e)) mass.ge]
    refine Finset.sup_le fun B hb => ?_
    by_cases hg : ∀ C ∈ marks, Apart D B C
    · exact Finset.le_sup (f:=b.W)
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,hg⟩))
    · push Not at hg
      obtain ⟨C,hc,hn⟩ := hg
      exact Finset.le_sup_of_le (Finset.mem_union_left _ hc) (b.W_mono (inside hb hc hn))
  refine ⟨⟨A,hall,hpos,hap,?_,marks,Finset.subset_union_left⟩,rfl⟩
  simpa only [id_eq, Finset.sup_empty, sup_bot_eq, cov, b.size_W, hd, one_mul, b.size_bot,
    add_zero] using (b.split_mass ∅ A id hap (by simp)).symm

/-- For each interior point, a lift modulo complementary cells after small padding
implies the receiving cut has length at least the total target volume, scaled by density.

Indeed, trim the targets by η on all sides. They lie in Y plus padded complementary
cells (test against a small-cube partition, use lifts at lower corners). Length counts as those
complementary cells miss even after padding. Now η→0. -/
theorem reach {Y : L} (hf : b.fin Y) {r e : ℝ} (hr : 0 < r) (he : 0 < e)
    (p : Targets D (patch D r))
    (lift : ∀ z, p.Interior z → ∀ η, 0 < η → η ≤ e →
      b.W (pointBox z + patch D η) ≤ Y ⊔
        p.error.sup (fun C => b.W (C + patch D η))) :
    b.density * p.gross ≤ b.size Y := by
  have hi : ∀ᶠ η in 𝓝[>] 0, ∀ B ∈ p.get, Inside D η (trimBox D η B) B :=
    (eventually_all_finset _).mpr fun B h => inside_trimBox (p.pos B (p.gets h))
  refine le_of_tendsto ((tendsto_finsetSum p.get (fun B _ => tends_trimBox D B)).const_mul
    b.density) ?_
  have small : ∀ᶠ η in 𝓝[>] 0, η ≤ e :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const he
  refine ((eventually_mem_nhdsWithin.and small).and hi).mono ?_
  rintro η ⟨⟨hη : 0 < η,hηe⟩,inside⟩
  let f B := trimBox D η B
  let F := p.error.image fun C => C + patch D η

  apply le_of_add_le_add_right (a := b.size (F.sup b.W))
  have hd : (p.get : Set (Box d)).Pairwise fun B C => Apart D (f B) (f C) :=
    fun B hb C hc hn => (p.apart (p.gets hb) (p.gets hc) hn).mono
      (inside B hb).sub (inside C hc).sub
  have hsep : ∀ B ∈ p.get, ∀ C ∈ F, Apart D (f B) C := by
    intro B h C hc
    obtain ⟨C,hc',rfl⟩ := Finset.mem_image.mp hc
    exact (inside _ h).apart hη.le (p.separated h hc')
  have hf' : b.fin (F.sup b.W) := b.fin_sup₀ fun _ _ => b.fin_W _
  change b.density * (∑ B ∈ p.get, (f B).volOn D) + _ ≤ _
  rw [← b.split_mass F p.get f hd hsep]
  refine (b.size_mono (sup_le (Finset.sup_le fun B hb => ?_) le_sup_right) (b.fin_sup hf hf')).trans
    (b.size_sup_le hf hf')
  obtain ⟨s,hs,hs',n,hn⟩ := tile_width hη hr
  have htiles := b.W_tiled n hs.le
  rw [hn] at htiles
  refine ((inf_eq_left.mpr (b.W_mono ((inside B hb).sub.trans (p.target_sub hb)))).symm).trans_le ?_
  rw [htiles]
  refine (b.W_inf_sup_distrib Finset.univ _ _).trans_le (Finset.sup_le fun v _ => ?_)
  have le : patch D s + pointBox (corner s v) ≤ pointBox (corner s v) + patch D η :=
    (add_le_add (patch_mono hs') le_rfl).trans_eq (add_comm ..)
  refine (inf_le_inf le_rfl (b.W_mono le)).trans ?_
  by_cases ha : Apart D (trimBox D η B) (pointBox (corner s v) + patch D η)
  · exact (b.W_apart ha).trans_le bot_le
  · have hz : p.Interior (corner s v) :=
      ⟨fun _ h => _root_.dite_eq_right h,B,hb,(inside _ hb).interior hη ha⟩
    exact inf_le_of_right_le (by simpa [F,Function.comp_def] using lift _ hz η hη hηe)

end Board

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
