module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Cover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Boost


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat Adapt Finset

variable {ι : Type} [Fintype ι] [LinearOrder ι] {p : Problem ι} {C : ι → ℝ}

open FreqBox

/-! ## Jet -/

private def tip (B : FreqBox) {s : ℝ} (hs : 0 < s) :=
  B.resize (s*B.h) (mul_pos hs B.pos)

private lemma tip_le (B : FreqBox) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    tip B hs ≤ B :=
  (resize_le_self ..).mpr (mul_le_of_le_one_left B.pos.le hs')

private lemma tip_frac (B : FreqBox) {s : ℝ} (hs : 0 < s) :
    (tip B hs).h / B.h = s :=
  mul_div_cancel_right₀ s B.pos.ne'

private lemma fill (V : ℝ) {W s : ℝ} (hw : 0 < W) (hs : 0 < s) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (B : J → FreqBox),
      (∀ j, (B j).μ ≤ W) ∧ Pairwise (fun i j ↦ Disjoint (B i).band (B j).band) ∧
      V ≤ ∑ i, (tip (B i) hs).μ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (V / (s*W))
  let B (i : Fin (n+1)) := FreqBox.ofLen i.val 0.5 (2*W)
    (by norm_num) (by norm_num) (by positivity)
  refine ⟨Fin (n+1),inferInstance,inferInstance,B,?_,?_,?_⟩
  · intro i; apply le_of_eq; simp [μ,B]; ring
  · have sep {i j : Fin (n+1)} (h : i < j) : (B i).y ≤ (B j).x := by
      have : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
      change (i.val : ℝ)+0.5 ≤ j.val
      linarith only [this]
    intro i j ne
    rw [band_disjoint]
    exact (lt_or_gt_of_ne ne).imp sep sep
  · have cost (i) : (tip (B i) hs).μ = s*W := by
      simp [μ,tip,B]; ring
    simp only [cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← div_le_iff₀ (by positivity)]
    push_cast
    linarith only [hn]


private lemma jet_flat (i : ι) {s : ℝ} (hs : 0 < s) :
    ∃ k : ι → ℝ, (∀ j, 0 < k j) ∧ k i = 1 ∧
      ∀ y : ι → ℝ, Cube y → (∑ j, k j * y j) < y i + s := by
  obtain ⟨k,pos,sum⟩ := exists_flat (ι := ι) hs
  refine ⟨fun j ↦ if j=i then 1 else k j,
    fun j ↦ by beta_reduce; split; exact zero_lt_one; exact pos _, _root_.ite_eq_left rfl, fun y hy ↦ ?_⟩
  calc
    _ ≤ ∑ j, ((if j=i then y i else 0) + k j) := by
      apply sum_le_sum
      intro j _
      beta_reduce
      split
      · subst j; simpa using (pos i).le
      · rw [zero_add]; exact mul_le_of_le_one_right (pos _).le (hy.2 _)
    _ < _ := by simpa [sum_add_distrib]

omit [Fintype ι] in
private lemma ray (i : ι) {y : ℝ} (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    ∃ z : ι → ℝ, z i = y ∧ Cube z ∧ ∀ j, j ≠ i → z j = 1 := by
  refine ⟨fun j ↦ if j=i then y else 1,_root_.ite_eq_left rfl,⟨fun j ↦ ?_,fun j ↦ ?_⟩,fun _ h ↦ _root_.ite_eq_right h⟩
  · beta_reduce; split; exact hy.1.le; exact zero_le_one
  · beta_reduce; split; exact hy.2; exact le_rfl


namespace Scene

private lemma jet_batch (D : Scene p C)
    (i : ι) [(p.P i).IsArith] (x : ∀ i, (p.P i).Point)
    (hx : (p.P i).GoodPoint (x i) D.F) (ht : D.Tests i (x i))
    {ε : ℝ} (he : 0 < ε) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hs'' : s+s ≤ ε / p.a i)
    {k : ι → ℝ} (hk : ∀ j, 0 < k j) (hki : k i = 1)
    (flat : ∀ y : ι → ℝ, Cube y → (∑ j, k j * y j) < y i + s)
    {J : Type} [Fintype J] [Nonempty J]
    (B : J → FreqBox) (hB : ∀ j, (B j).μ ≤ p.W)
    (hd : Pairwise (fun i j ↦ Disjoint (B i).band (B j).band))
    (sum : p.W + rate (x i) (p.a i) (C i) 1 ≤ ∑ j, (tip (B j) hs).μ) :
    let f := D.reg.jet i (x i)
    let g := univ.inf' univ_nonempty
      (fun j ↦ D.flash (p.a i) (D.blot (B j) .all k x))
    f ≤ g.shift ε ∧ g ≤ f.shift ε := by
  let a (j) := D.blot (B j) .all k x
  have ha (j) : (a j).OK p.W := D.blot_OK (hB j) _ hk x
  let ℓ := D.dye i (x i)
  have eq : x i = ℓ.val := (D.dye_spec i _ ht).1.symm
  rw [eq] at hx sum ⊢
  have hA : (0:ℝ) < p.a i := by exact_mod_cast p.a_pos i
  apply D.approx hA (D.reg.jet_nonneg hx) (D.reg.jet_le hx) a ha he
  · intro y hy j q hq
    change 1-y < 1 - q.B.h / (B j).h - ∑ t, k t * q.y t at hq
    have qi : q.y i < y := by
      have h : k i * q.y i ≤ ∑ t, k t * q.y t :=
        single_le_sum (fun t _ ↦ mul_nonneg (hk t).le (q.cube.1 t)) (mem_univ i)
      rw [hki,one_mul] at h
      linarith only [hq,h,div_pos q.B.pos (B j).pos]
    obtain ⟨z,hz,cube,full⟩ := ray i hy
    rw [← hz]
    have le : q.y ≤ z := by
      intro t
      by_cases h : t = i
      · subst t; exact qi.le.trans hz.ge
      · exact (q.cube.2 t).trans (full _ h).ge
    have hb := q.usable (ha j)
    refine le_trans (D.thread.jet_le D.reg i ℓ hx cube full
      (b := (a j).labels q.c) rfl q.c hb) ?_
    exact D.thread.good.rect_le q.c le_rfl hb q.cube.1 le cube.2 (fun _ _ ↦ rfl)
  · intro y hy U hU
    obtain ⟨z,hz,cube,full⟩ := ray i hy
    rw [← hz]
    refine D.thread.le_jet D.reg i ℓ hx (fun j ↦ tip (B j) hs)
      (fun j ↦ (μ_mono (tip_le _ hs hs')).trans (hB j)) hd sum cube full ?_
    intro j c
    let q : (a j).Piece := ⟨c,tip (B j) hs,z,Tint.mem_fiber_all c,tip_le _ hs hs',cube⟩
    refine ⟨(a j).labels c,rfl,hU j q ?_⟩
    change _ < 1 - (tip (B j) hs).h / (B j).h - ∑ t, k t * z t
    rw [tip_frac]
    linarith only [flat z cube,hz,hs'']

end Scene

variable {D : ℕ → Scene p C} {u : Ultrafilter ℕ} {Y : Type} [CompleteLattice Y]
  [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
  {tr : Transport u (fun n ↦ (D n).L) Y}

lemma Yields.jet_all (h : Yields D tr) (i) [(p.P i).IsArith]
    (x : ∀ i, (p.P i).Point) : tr.Rec (fun n ↦ (D n).reg.jet i (x i)) := by
  have hx : ∀ᶠ n in u, (p.P i).GoodPoint (x i) (D n).F :=
    h.le (h.cover.grows.eventually ((p.P i).eventually_goodPoint _))
  have ht : ∀ᶠ n in u, (D n).Tests i (x i) := h.le (h.cover.tests i _)
  refine Transport.Rec.of_approx ⟨0,p.a i,?_⟩
    (.of_forall fun _ ↦ Register.jet_split _ _ _) (fun ε he ↦ ?_)
  · filter_upwards [hx] with n hn
    exact ⟨(D n).reg.jet_nonneg hn,(D n).reg.jet_le hn⟩
  have hA : (0:ℝ) < p.a i := by exact_mod_cast p.a_pos i
  obtain ⟨s,hs,hss⟩ := exists_between (show (0:ℝ) < min 1 (ε / p.a i / 2) by positivity)
  obtain ⟨hs',hs''⟩ := le_min_iff.mp hss.le
  replace hs'' : s+s ≤ ε / p.a i := by linarith only [hs'']
  obtain ⟨k,hk,hki,flat⟩ := jet_flat i hs
  obtain ⟨J,_,_,B,hB,hd,sum⟩ := fill (p.W + rate (x i) (p.a i) (C i) 1) p.W_pos hs
  refine ⟨_,h.rec_batch (p.a i) B hB (fun _ ↦ .all) hk x,?_⟩
  filter_upwards [hx,ht] with n hn hm
  exact (D n).jet_batch i x hn hm he hs hs' hs'' hk hki flat B hB hd sum

lemma Yields.jet (h : Yields D tr) (i) [(p.P i).IsArith] (x) :
    tr.Rec (fun n ↦ (D n).reg.jet i x) := by
  simpa using h.jet_all i (Function.update (fun _ ↦ Classical.ofNonempty) i x)

/-! ## Anchor -/





namespace Register
variable (r : Register p) {E : Level}
  {s : Finset (Tile E)}

private lemma tileEq (he : E ≤ r.F) {y : ℝ} (hy : 0 ≤ y) (hs : s.Nonempty) :
    let D := y • s.sup' hs Tile.pole
    0 ≤ D ∧ D.AtLevel r.F ∧ r.cut D = ⨅ i ∈ s, r.cut (y • i.pole) := by
  have h0 (i : Tile E) : 0 ≤ y • i.pole := smul_nonneg hy i.pole_nonneg
  have hf (i : Tile E) := (i.atLevel_pole.mono he).smul y
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
      simp only [sup'_singleton]
      exact ⟨h0 i,hf i,by simp⟩
  | cons i s hi hs ih =>
      have sm (A B : Pole) : y • (A ⊔ B) = y • A ⊔ y • B := by
        ext x
        exact mul_max_of_nonneg _ _ hy
      dsimp only
      simp_rw [cons_eq_insert,sup'_insert hs,sm]
      refine ⟨(h0 i).trans le_sup_left,(hf i).sup ih.2.1,?_⟩
      rw [r.cut_sup (h0 i) (hf i) ih.1 ih.2.1,ih.2.2]
      apply eq_of_forall_le_iff; simp [or_imp,forall_and]



private def shade {E : Level} (i : Tile E) := Tint.single E i.g

private lemma depth_tile (he : E ≤ r.F)
    {d : Pole} (hd : 0 < d) (hf : d.AtLevel r.F)
    {A : ℝ} (hA : 0 < A) (hs : s.Nonempty) (ht : Tiling s (A • d))
    {y : ℝ} (hy : 0 < y) (U : r.L) :
    U ≤ (r.depth d).level (A*y) ↔ ∀ i : s, ∀ c ∈ (shade i.val).fiber r.F,
      U ≤ r.world.box r.coords p.W (tip i.val.slot hy) c := by
  rw [r.depth_level hd hf, posPart_eq_self.mpr (mul_pos hA hy).le,mul_comm A,
    ← smul_smul, ht.eq_sup' hs, (r.tileEq he hy.le hs).2.2, le_iInf₂_iff,
    Subtype.forall]
  refine forall₂_congr fun i _ ↦ ?_
  rw [Tile.pole,smul_pole _ _ hy,cut,
    r.world.cut_dye _ p.W_pos.le _ (show (Tint.single E i.g).Good r.F from he),
    World.dye,le_iInf₂_iff]
  rfl

end Register

open Register (shade)

lemma Yields.anchor (h : Yields D tr)
    {d : Pole} (hanc : d.IsAnchor) (hd : 0 < d) :
    tr.Rec (fun n ↦ (D n).reg.depth d) := by
  let A := p.W / d.width
  have hA : 0 < A := div_pos p.W_pos (Pole.width_pos hd)
  obtain ⟨E,hE⟩ := d.exists_atLevel
  have hi : ∀ᶠ n in u, E ≤ (D n).F :=
    h.le (h.cover.grows.eventually (eventually_ge_atTop E))
  refine Transport.Rec.of_approx ⟨0,A,?_⟩ ?_ (fun ε hε ↦ ?_)
  · filter_upwards [hi] with n hn
    exact ⟨(D n).reg.depth_nonneg hd (hE.mono hn),(D n).reg.depth_le hd (hE.mono hn)⟩
  · filter_upwards [hi] with n hn
    exact (D n).reg.depth_split hd (hE.mono hn)
  have hpos : 0 < A • d :=
    lt_of_le_of_ne' (smul_nonneg hA.le hd.le) (smul_ne_zero hA.ne' hd.ne')
  obtain ⟨s,ht,hB⟩ := exists_tiling_small hpos.le (hanc.smul A) (hE.smul A) p.W_pos
  have hs := ht.nonempty hpos.ne'
  have : Nonempty (↥s) := hs.to_subtype
  obtain ⟨k,hk,sum⟩ := exists_flat (ι := ι) (div_pos hε hA)
  let x (i) : (p.P i).Point := Classical.ofNonempty
  refine ⟨_,h.rec_batch A (fun i : s ↦ i.val.slot) (fun i ↦ hB _ i.property)
    (fun i ↦ shade i.val) hk x,?_⟩
  filter_upwards [hi] with n hn
  let a (i : s) := (D n).blot i.val.slot (shade i.val) k x
  have ha (i) : (a i).OK p.W := (D n).blot_OK (hB _ i.property) _ hk _
  have hf := hE.mono hn
  apply (D n).approx hA ((D n).reg.depth_nonneg hd hf) ((D n).reg.depth_le hd hf) a ha hε
  · intro y hy i q hq
    have sub : q.B ≤ tip i.val.slot hy.1 := by
      refine ⟨q.sub.1,?_⟩
      change _ ≤ y * i.val.slot.h
      rw [← div_le_iff₀ i.val.slot.pos]
      have nn : 0 ≤ ∑ j, k j * q.y j :=
        sum_nonneg (fun j _ ↦ mul_nonneg (hk j).le (q.cube.1 j))
      change 1-y < 1 - q.B.h / i.val.slot.h - ∑ j, k j * q.y j at hq
      linarith only [hq,nn]
    have us := (μ_mono (tip_le _ hy.1 hy.2)).trans (hB _ i.property)
    have le := ((D n).reg.depth_tile hn hd hf hA hs ht hy.1 _).mp le_rfl i _ q.mem
    rw [← (D n).thread.col _ us] at le
    exact le.trans ((D n).thread.good.rect_le_col q.c sub us _ q.cube)
  · intro y hy U hU
    refine ((D n).reg.depth_tile hn hd hf hA hs ht hy.1 _).mpr fun i c hc ↦ ?_
    let q : (a i).Piece := ⟨c,tip i.val.slot hy.1,1,hc,tip_le _ hy.1 hy.2,cube_one⟩
    have us := (μ_mono (tip_le _ hy.1 hy.2)).trans (hB _ i.property)
    rw [← (D n).thread.col c us, ← (D n).thread.good.rect_one c us ((a i).labels c)]
    apply hU i q
    change _ < 1 - (tip i.val.slot hy.1).h / i.val.slot.h - ∑ j, k j * 1
    simpa [tip_frac]

end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
