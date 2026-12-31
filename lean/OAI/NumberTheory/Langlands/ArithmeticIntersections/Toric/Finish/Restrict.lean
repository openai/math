module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish.Mds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site.SiteDictionary
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon.Mesh
import OAI.NumberTheory.Langlands.RankMonoHom

/-!
# Restriction of packets
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish
open Mixed Filter
open scoped Ac
open Arith

/-- In a commuting diagram decomposed on both sides, pulling one component. -/
lemma pull_pair {C : Ac} [Abel C] {X Y : C} {g : Mor X Y} (hg : g.Monic)
    {a b : Sb X} {a' b' : Sb Y} (ab : a ⊔ b = ⊤) (sep : a' ⊓ b' = ⊥)
    (ha : g.push a ≤ a') (hb : g.push b ≤ b') :
    g.pull a' = a := by
  rw [Mor.push_le_iff] at ha hb
  have sep' : b ⊓ g.pull a' = ⊥ := by
    apply bot_unique
    refine (inf_le_inf hb le_rfl).trans ?_
    rw [inf_comm, ← Mor.pull_inf, sep, Mor.pull_bot,hg.ker]
  calc
    _ = (a ⊔ b) ⊓ g.pull a' := by rw [ab, top_inf_eq]
    _ = a := by rw [sup_inf_assoc_of_le b ha,sep',sup_bot_eq]

lemma Lens.peer (l : Lens) {p} (hp : l.ok p) : ∃ q, l.ok q ∧ l.sep p q := by
  have norm := (Site.dictionary.cols hp).2.2.2.1 l.v
  rcases max_choice (l.v.toPlace.abv (p.num' l.F.toLField)) (l.v.toPlace.abv (p.den' l.F.toLField)) with e|e
  · refine ⟨.origin, Site.over_origin, ?_⟩
    simp only [Lens.sep, Site.dist, Site.det', Site.den', Site.num',mul_one,zero_mul,sub_zero]
    exact e.symm.trans norm
  refine ⟨.infinity, Site.over_infinity, ?_⟩
  rw [Lens.sep,Site.dist_comm]
  simp only [Site.dist, Site.det', Site.den', Site.num',one_mul,mul_zero,sub_zero]
  exact e.symm.trans norm

namespace Stock

open Langlands
open Jets.Colophon

variable {B : Base} [B.Valid] (s : Stock B)
variable {a b : Shape} {I K : Box 0.54} {i : ℕ} {P Q : Site} {k d u w : ℝ}
variable [Arith.HaveCanSpec] [B.R.GroupingKit]

lemma pair (a : Shape) (I w i d) (ne : P ≠ Q) :
    s.M a I i P d w ⊓ s.M a I i Q (a i - d) w = ⊥ ∧
    s.M a I i P d w ⊔ s.M a I i Q (a i - d) w = ⊤ := by
  classical
  let D (t : Site) := if t = P then d else a i - d
  have eq : (∑ t ∈ ({P,Q} : Finset Site), a.frac i (D t)) = 1 := by
    simp [ne,D,Ne.symm ne,frac_dual]
  constructor
  · have h := s.indep a I w i {P,Q} D eq.le
      (show ({Q} : Finset Site) ⊆ {P,Q} by simp) (show P ∈ ({P,Q} : Finset Site) by simp)
      (by simpa using ne)
    simpa [disjoint_iff,D,Ne.symm ne] using h
  apply eq_of_le_of_rk_ge le_top
  rw [Sb.rk_top]
  have h := s.mds a I w i {P,Q} D eq.le
  rw [eq,mul_one] at h
  simpa [D,Ne.symm ne] using! h.ge

lemma restriction (a i P d) (le : K ≤ I) (w) :
    (s.res a I K w).pull (s.M a I i P d w) = s.M a K i P d w := by
  obtain ⟨Q,h⟩ := exists_ne P
  exact pull_pair ((s.laws a).resG_monic le w)
    (s.pair a K w i d h.symm).2 (s.pair a I w i d h.symm).1
    (s.M_res_le _ _ _ _ le _) (s.M_res_le _ _ _ _ le _)

variable (l : Lens) {x y : ℝ}

/-- Specialized packet. -/
abbrev δ (x y a I w i P d) := sp (l.loc B) x y (s.M a I i P d w)

lemma pair_local (h : x ≤ y) (a : Shape) (I w i d)
    (hp : l.ok P) (hq : l.ok Q) (sep : l.sep P Q) :
    s.δ l x y a I w i P d ⊓ s.δ l x y a I w i Q (a i - d) = ⊥ ∧
    s.δ l x y a I w i P d ⊔ s.δ l x y a I w i Q (a i - d) = ⊤ := by
  classical
  have ne : P ≠ Q := by rintro rfl; simp [Lens.sep] at sep
  let D (t : Site) := if t = P then d else a i - d
  have e := s.lens_indep l h a I w i {P,Q} D (by simp [hp,hq])
    (by
      intro p hp q hq n
      simp at hp hq
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> try contradiction
      · exact sep
      rw [Lens.sep, Site.dist_comm]; exact sep)
    (by simp [ne,D,Ne.symm ne,frac_dual])
    (show ({Q} : Finset Site) ⊆ {P,Q} by simp) (show P ∈ ({P,Q} : Finset Site) by simp)
    (by simpa using ne)
  simp only [disjoint_iff,D,ite_eq_left, ite_eq_right (Ne.symm ne),Finset.sup_singleton] at e
  refine ⟨e,?_⟩
  obtain ⟨inf,sup⟩ := s.pair a I w i d ne
  have r := ((l.loc B).canSpec.spMono x y (s.S a I w)).map_sup_iff_map_inf
    (s.M a I i P d w) (s.M a I i Q (a i - d) w)
  rw [inf,sup,RankMono.map_top,RankMono.map_bot] at r
  exact (r.mpr e.symm).symm

lemma restriction_local (h : x ≤ y) (a i d)
    (hp : l.ok P) (le : K ≤ I) (w) :
    (s.rRes (l.loc B) x y a I K w).pull (s.δ l x y a I w i P d) = s.δ l x y a K w i P d := by
  obtain ⟨Q,hq,sep⟩ := l.peer hp
  exact pull_pair (s.res_monic _ _ _ a le w)
    (s.pair_local l h a K w i d hp hq sep).2 (s.pair_local l h a I w i d hp hq sep).1
    ((l.loc B).canSpec.push_sp_le x y _ _ _ (s.M_res_le _ _ _ _ le _))
    ((l.loc B).canSpec.push_sp_le x y _ _ _ (s.M_res_le _ _ _ _ le _))

lemma exact_range (h : x ≤ y) (a i d) (hp : l.ok P) (le : K ≤ I) (w) :
    sp (l.loc B) x y (s.M a I i P d w ⊔ (s.res a I K w).range) =
    s.δ l x y a I w i P d ⊔ sp (l.loc B) x y (A := s.S a I w) (s.res a I K w).range := by
  apply (((l.loc B).canSpec.spMono x y _).map_sup_iff_map_inf _ _).mpr
  have r : sp (l.loc B) x y (A := s.S a I w) (s.res a I K w).range =
      (s.rRes (l.loc B) x y a I K w).range := by
    rw [← Mor.push_top, ← s.res_sp _ _ a le, sp, Specialization.sp_top, Mor.push_top]
  change sp (l.loc B) x y _ =
    s.δ l x y a I w i P d ⊓ sp (l.loc B) x y (A := s.S a I w) (s.res a I K w).range
  rw [← Mor.push_pull,s.restriction _ _ _ _ le,r,← Mor.push_pull,
    s.restriction_local l h _ _ _ hp le,s.res_sp _ _ a le]

lemma exact_age (h : x ≤ y) (a i d) (hp : l.ok P) {t} (le : t ≤ I.age) (w) :
    sp (l.loc B) x y (s.M a I i P d w ⊔ s.age a I t w) =
    s.δ l x y a I w i P d ⊔ sp (l.loc B) x y (s.age a I t w) := by
  simp only [age]
  split
  · refine s.exact_range l h _ _ _ hp ?_ _
    exact ⟨le_rfl,le⟩
  · simp [sp,δ]

omit [B.R.GroupingKit] [HaveCanSpec] in
lemma age_res (a) (K : Box 0.54) {u} (hu : K.age ≤ u) {t} (le : t ≤ K.age) (w) :
    let I : Box 0.54 := ⟨K.band,u,K.pos.trans_le hu⟩
    (s.res a I K w).push (s.age a K t w) = s.age a I t w := by
  intro I
  simp only [age]
  split
  · have ge : K ≤ I := ⟨le_rfl,hu⟩
    rw [← Mor.range_seq,(s.laws a).res_resG _ ge]
    exact ⟨le_rfl,le⟩
  exact Mor.push_bot _

lemma shorter (h : x ≤ y) (a i d) (hp : l.ok P) (K : Box 0.54)
    {u} (hu : K.age ≤ u) {t} (le : t ≤ K.age) (w) :
    let I : Box 0.54 := ⟨K.band,u,K.pos.trans_le hu⟩
    (s.rRes (l.loc B) x y a I K w).pull
      (sp (l.loc B) x y (s.M a I i P d w ⊔ s.age a I t w)) =
    s.δ l x y a K w i P d ⊔ sp (l.loc B) x y (s.age a K t w) := by
  intro I
  have sub : K ≤ I := ⟨le_rfl,hu⟩
  have lo : t ≤ I.age := le.trans hu
  rw [s.exact_age l h _ _ _ hp lo, ← s.age_res a K hu le,
    ← s.res_sp _ _ _ sub,sup_comm,Mor.pull_sup_push,
    s.restriction_local l h _ _ _ hp sub,sup_comm]


/-! ## Exact projection -/

section
omit [HaveCanSpec]

lemma frac_unit (a : Shape) (i) (hd : 0 ≤ d) (le : d ≤ a i) :
    a.frac i d = d / a i := by
  rw [Shape.frac,min_eq_right ((div_le_one (a.cast_pos _)).mpr le),
    max_eq_right (div_nonneg hd (a.cast_pos _).le)]

lemma portion (a : Shape) (i) {D : Site → ℝ} {t : Finset Site}
    (nn : ∀ P, 0 ≤ D P) (full : (∑ P ∈ t, D P) = a i) :
    (∑ P ∈ t, a.frac i (D P)) = 1 := by
  calc
    _ = ∑ P ∈ t, D P / a i := Finset.sum_congr rfl fun P h =>
      frac_unit a i (nn P) ((Finset.single_le_sum (fun Q _ => nn Q) h).trans full.le)
    _ = 1 := by rw [← Finset.sum_div,full,div_self (a.cast_pos _).ne']

lemma fill (f : Slice a b) (i P) (hd : 0 ≤ d) (le : d ≤ b i) :
    ∃ (t : Finset Site) (D : Site → ℝ), P ∈ t ∧ D P = d ∧
      (∑ Q ∈ t, b.frac i (D Q)) = 1 ∧
      (∑ Q ∈ t, a.frac i (D Q + f.dropAt i Q)) = 1 := by
  classical
  obtain ⟨Q,n⟩ := exists_ne P
  let t : Finset Site := {P,Q,.origin,.infinity}
  let D (z : Site) := (if z = P then d else 0) + if z = Q then (b i - d) else 0
  have nn (z) : 0 ≤ D z := add_nonneg (by split <;> simp [hd]) (by split <;> simp [le])
  have full : (∑ z ∈ t, D z) = b i := by simp [D,Finset.sum_add_distrib,t]
  refine ⟨t,D,by simp [t],by simp [D,n.symm], portion b i nn full,
    portion a i (D := fun z => D z + f.dropAt i z) ?_ ?_⟩
  · intro z
    refine add_nonneg (nn _) ?_
    cases z <;> simp [Slice.dropAt,f.nonneg,f.hi_nonneg]
  · have e (z : Site) : f.dropAt i z =
        (if z = .origin then (f.lo i : ℝ) else 0) + (if z = .infinity then (f.hi i : ℝ) else 0) := by
      cases z <;> simp [Slice.dropAt]
    rw [Finset.sum_add_distrib,full]
    simp [e,Finset.sum_add_distrib,t,Slice.hi]
    ring

end

lemma span (a : Shape) (I w i) {t : Finset Site} {D : Site → ℝ}
    (full : (∑ Q ∈ t, a.frac i (D Q)) = 1) :
    t.sup (fun Q => s.M a I i Q (D Q) w) = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [s.mds a I w i t D full.le,full,mul_one,Sb.rk_top]
  exact le_rfl

lemma proj_unit (f : Slice a b) (I w i P) (hd : 0 ≤ d) (le : d ≤ b i) :
    (s.map f I w).push (s.M a I i P (d + f.dropAt i P) w) = s.M b I i P d w := by
  obtain ⟨t,D,h,rfl,u,v⟩ := fill f i P hd le
  let z (Q) := s.M b I i Q (D Q) w
  let r (Q) := (s.map f I w).push (s.M a I i Q (D Q + f.dropAt i Q) w)
  have order (Q) : r Q ≤ z Q := by
    simpa using s.M_proj_le f I i Q (D Q + f.dropAt i Q) w
  have er : t.sup r = ⊤ := by
    unfold r
    rw [← push_sum, s.span _ _ _ _ (D := fun Q => D Q + f.dropAt i Q) v, Mor.push_top,s.range_map]
  have ind : t.SupIndep z := s.indep _ _ _ _ _ _ u.le
  refine eq_of_le_of_rk_ge (order P) ?_
  by_contra! lt
  have g : (∑ Q ∈ t, rk (r Q)) < ∑ Q ∈ t, rk (z Q) :=
    Finset.sum_lt_sum (fun Q _ => rk_mono (order Q)) ⟨P,h,lt⟩
  rw [← ind.rk_sup (Sb.rk_bot _),
    ← (ind.antitone_fun (fun Q _ => order Q)).rk_sup (Sb.rk_bot _), er] at g
  exact g.not_ge (rk_mono le_top)

omit [HaveCanSpec] [B.R.GroupingKit] in
lemma zero (a I i P w) : s.M a I i P 0 w = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [s.rank_M,Sb.rk_bot]
  simp [Shape.frac]

omit [HaveCanSpec] [B.R.GroupingKit] in
lemma top (a : Shape) (I i P w) : s.M a I i P (a i) w = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [s.rank_M,Sb.rk_top,frac_unit a i (a.cast_pos _).le le_rfl,
    div_self (a.cast_pos _).ne',mul_one]
  exact le_rfl

lemma projection (f : Slice a b) (I w i P d) :
    (s.map f I w).push (s.M a I i P d w) = s.M b I i P (d - f.dropAt i P) w := by
  refine le_antisymm (s.M_proj_le ..) ?_
  rcases le_total (d - f.dropAt i P) 0 with h|h
  · exact (s.mono _ _ _ _ h _).trans (by rw [s.zero]; exact bot_le)
  rcases le_total (d - f.dropAt i P) (b i) with g|g
  · rw [← s.proj_unit f I w i P h g,sub_add_cancel]
  refine le_trans (le_top.trans (s.top b I i P w).ge) ?_
  rw [← s.proj_unit f I w i P (b.cast_pos _).le le_rfl]
  exact Mor.push_mono _ (s.mono _ _ _ _ (le_sub_iff_add_le.mp g) _)


omit [HaveCanSpec] [B.R.GroupingKit] in
lemma slot_rank (a I w) : (s.S a I w).rank = a.mult * I.mass := (s.laws a).rankS ..

omit [HaveCanSpec] [B.R.GroupingKit] in
lemma kernel (f : Slice a b) (i P) (rest : ∀ j, j ≠ i → b j = a j)
    (drop : d = f.dropAt i P) (dif : d + b i = a i) (I w) :
    s.M a I i P d w = (s.map f I w).ker := by
  apply eq_of_le_of_rk_ge
  · rw [← Mor.pull_bot, ← Mor.push_le_iff]
    exact (s.M_proj_le ..).trans (by rw [drop,sub_self,s.zero])
  · have z : rk (s.map f I w).ker + rk (s.map f I w).range = (s.S a I w).rank :=
      (len _).ker_add_rk _
    rw [s.range_map,Sb.rk_top] at z
    have z' : rk (s.map f I w).ker = (s.S a I w).rank - (s.S b I w).rank :=
      eq_sub_of_add_eq z
    have le : (b i : ℝ) ≤ a i := by exact_mod_cast f.len_le i
    rw [z',s.rank_M,s.slot_rank,s.slot_rank,
      frac_unit a i (by linarith) (by linarith [b.cast_pos i])]
    have e := Shape.mult_ratio rest
    apply le_of_eq
    rw [← div_mul_cancel₀ b.mult (b.cast_pos i).ne',e, eq_sub_of_add_eq dif]
    field_simp [(a.cast_pos i).ne']

end Stock
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish
