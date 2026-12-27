module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Filter


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
namespace BSD.P2.Edges.Opp.Stage
open SharedCat Film

namespace Grid

def dy (n : ℕ) : Mesh where
  d := (1/2:ℝ) ^ (n+1)
  pos := by positivity
  le := by
    have h : (1/2:ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_succ]
    linarith only [h]

lemma lim : Tendsto (fun n => (dy n).d) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).comp
    (tendsto_add_atTop_nat 1)

variable {F : Level} {n m : ℕ} {z z' : TimeAxis}

lemma coarsen (h : n ≤ m)
    (e : (dy m).index F z = (dy m).index F z') :
    (dy n).index F z = (dy n).index F z' := by
  induction m, h using Nat.le_induction with
  | base => exact e
  | succ m _ ih =>
    apply ih
    have q : (dy m).d = (dy (m+1)).d * (↑(2:ℕ) : ℝ) := by
      simp only [dy,Nat.cast_ofNat]
      rw [pow_succ _ (m+1)]
      ring
    rw [Mesh.index,Mesh.index,Prod.mk.injEq] at e ⊢
    rw [q, ← div_div, ← div_div]
    simp only [Int.floor_div_natCast,e.1,e.2,true_and]

variable {p : Profile}

lemma inner_lower (hp : p.Basic) (A : Step F (dy n)) (ha : A.prof ≤ p)
    (h : n ≤ m) : A.prof ≤ (hp.inner F (dy m)).prof := by
  intro z
  rw [Step.prof_apply (hp.inner ..)]
  refine le_csInf (Stripe.nonempty_set _ |>.image p) ?_
  rintro _ ⟨y,hy,rfl⟩
  exact le_trans (le_of_eq (by
    rw [A.prof_apply z,A.prof_apply y,coarsen h (((dy m).index_eq ..).mpr hy)])) (ha y)

lemma mono_inner (hp : p.Basic) (F : Level) : Monotone (fun n => (hp.inner F (dy n)).prof) :=
  fun _ _ h => inner_lower hp _ (hp.inner_le _ _) h

def sub (A : Step F (dy n)) (j : ℕ) : Step F (dy (n+j)) :=
  A.prof_basic.inner _ _

lemma prof_sub (A : Step F (dy n)) (j : ℕ) : (sub A j).prof = A.prof :=
  le_antisymm (A.prof_basic.inner_le _ _) (inner_lower _ _ le_rfl (Nat.le_add_right ..))

end Grid

namespace Patch

variable {O : H.Arith} {S : Stage O} {m : Mesh} (P : S.Patch)
variable (A : Step S.F m)

def rate (i) (τ : ℝ) := cost (P.grade A τ i) / τ

def charge (i) := liminf (P.rate A i) (𝓝[>] 0)

/-- Cell liminf per unit mass multiplied by the lower step function. -/
def density : Profile :=
  ∑ i ∈ A.supp, (m.stripe i).packet (P.charge A i / (m.stripe i).κ)

def Often (k : Profile) (C : ℝ) :=
  ∃ᶠ τ in 𝓝[>] (0 : ℝ), cost (P.J (τ • k)) / τ ≤ C

variable {k : Profile} {C : ℝ} [S.Laws] [S.Local]

lemma rate_nn (i) {τ} (h : 0 < τ) : 0 ≤ P.rate A i τ :=
  div_nonneg (P.grade_rat _ h.le _).nonneg h.le

namespace Often
variable {P A} (h : P.Often k C) (ha : A.prof ≤ k)
include h ha

lemma rates : ∃ᶠ τ in 𝓝[>] (0 : ℝ), ∑ i ∈ A.supp, P.rate A i τ ≤ C := by
  unfold Often at h
  refine (h.and_eventually self_mem_nhdsWithin).mono ?_
  rintro τ ⟨b,(ht : 0 < τ)⟩
  simp only [rate,← Finset.sum_div]
  exact (div_le_div_of_nonneg_right (P.graded_cost _ ht.le ha) ht.le).trans b

lemma cob {i} (hi : i ∈ A.supp) : IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) (P.rate A i) := by
  refine ⟨C,fun x (hx : ∀ᶠ τ in 𝓝[>] 0, x ≤ P.rate A i τ) => ?_⟩
  obtain ⟨τ,b,l,ht⟩ := ((h.rates ha).and_eventually (hx.and self_mem_nhdsWithin)).exists
  exact (l.trans (Finset.single_le_sum (fun j _ => P.rate_nn A j ht) hi)).trans b

lemma nonneg : 0 ≤ P.density A := by
  refine Finset.sum_nonneg (fun i hi => Stripe.packet_nonneg _ (div_nonneg ?_ (Stripe.κ_pos _).le))
  exact le_liminf_of_le (h.cob ha hi)
    (Eventually.mono self_mem_nhdsWithin fun τ => P.rate_nn A i)

lemma integral : (P.density A).mu ≤ C := by
  have t (i) : Tendsto (fun ε => P.charge A i - ε) (𝓝[>] 0) (𝓝 (P.charge A i)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id (α := ℝ) (x := 𝓝 0))).const_sub (P.charge A i)
  simp only [density,Profile.mu_sum,Stripe.mu_packet, div_mul_cancel₀ _ (Stripe.κ_pos _).ne']
  refine le_of_tendsto (tendsto_finsetSum _ (fun i _ => t i)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have lo : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i ∈ A.supp, P.charge A i - ε < P.rate A i τ :=
    A.supp.eventually_all.mpr (fun i _ => eventually_lt_of_lt_liminf (sub_lt_self _ he)
      ⟨0, show ∀ᶠ τ in 𝓝[>] 0, 0 ≤ P.rate A i τ from
        Eventually.mono self_mem_nhdsWithin fun _ => P.rate_nn A i⟩)
  obtain ⟨τ,b,l⟩ := ((h.rates ha).and_eventually lo).exists
  exact (Finset.sum_le_sum (fun i hi => (l i hi).le)).trans b

end Often

variable {z : TimeAxis} {a : ℝ}

omit [S.Laws] [S.Local] in
lemma at_cell (ha : 0 < a) (e : A.prof z = a) :
    let i := m.index S.F z
    i ∈ A.supp ∧ P.density A z = P.charge A i / (m.stripe i).κ := by
  intro i
  have hi : i ∈ A.supp := (A.mem_supp i).mpr (by simpa [← e,A.prof_apply] using ha)
  have hz := m.mem_stripe S.F z
  refine ⟨hi,?_⟩
  rw [density,Profile.sum_apply, Finset.sum_eq_single_of_mem i hi, Stripe.packet_of_mem _ hz]
  exact fun j _ h => Stripe.packet_of_notMem _ (Set.disjoint_right.mp (m.disjoint h) hz) _

omit [S.Laws] [S.Local] in
private theorem p_le {F : Level} (I : Stripe F) {τ a : ℝ} (h : 0 < τ*a) :
    (I.box h).pulse F I.g ≤ τ • I.packet a := by
  rw [Stripe.packet, smul_smul]
  change _ ≤ I.packet _
  intro z
  rw [FreqBox.pulse_apply]
  split
  · next hz =>
      exact (I.packet_of_mem (z := z) ((I.mem_set _).mpr
        ⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩) _).ge
  · exact I.packet_nonneg h.le z

/-- From a low-density cell, choose a pulse within all the necessary
tolerances for the pointwise comparison. -/
lemma Often.ping {P : S.Patch} {A : Step S.F m} (h : P.Often k C) (ha : A.prof ≤ k)
    (pos : 0 < a) (e : A.prof z = a)
    {r : ℝ} (low : P.density A z < a*r) :
    ∃ B : FreqBox, ∃ Y : Cut P.Room, let l := B.pulse S.F (S.F.res z.g)
      dist B.x z.t ≤ m.d ∧ B.len = m.d ∧ B.h/B.len ≤ m.d ∧
      P.J l ≤ Y ∧ dirDist Y (P.J l) / l.mu ≤ m.d ∧ Ratl Y ∧ cost Y / l.mu ≤ r := by
  let i := m.index S.F z
  let I := m.stripe i
  let b := a * I.κ
  have pb : 0 < b := mul_pos pos I.κ_pos
  obtain ⟨hi,eq⟩ := P.at_cell A pos e
  have fr : ∃ᶠ τ in 𝓝[>] (0 : ℝ), P.rate A i τ < r*b := by
    rw [eq,div_lt_iff₀ I.κ_pos] at low
    apply frequently_lt_of_liminf_lt (h.cob ha hi)
    rw [show r*b = a*r*I.κ by unfold b; ring]
    exact low
  obtain ⟨τ,t,(ht : 0 < τ),thin,lack⟩ := (fr.and_eventually
    (Eventually.and self_mem_nhdsWithin
      (Eventually.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (div_pos (mul_pos m.pos m.pos) pos)))
        ((P.deficit_lim A hi).eventually (ge_mem_nhds (mul_pos m.pos pb)))))).exists
  let B := I.box (mul_pos ht pos)
  let l := B.pulse S.F (S.F.res z.g)
  have hl : 0 ≤ l := FreqBox.pulse_nonneg _ _ _
  have val : A.h i = a := (A.prof_apply z).symm.trans e
  have le : l ≤ τ • A.tile i := by
    rw [Step.tile,val]
    exact p_le I _
  have mass : l.mu = τ*b := by
    simp only [l,B,FreqBox.mu_pulse,Stripe.box_μ,b,Stripe.κ]
    ring
  have jl : P.J l = P.J (τ • A.tile i) := by
    have hn := hl.trans le
    refine congrArg (· ⊓ _) (S.tri_congr_slot _ _ hl hn (cod_eq_of_le (S.slot_mono _ hl le) ?_))
    rw [S.cod_slot _ hl,S.cod_slot _ hn,mass,Profile.mu_smul,Step.tile,val,Stripe.mu_packet]
  have len : B.len = m.d := m.stripe_len _
  refine ⟨B,P.grade A τ i, ?_,len,?_,jl.symm ▸ P.in_grade A τ i, ?_, P.grade_rat A ht.le i,?_⟩
  · have hh : B.x ≤ z.t ∧ z.t < B.y := (m.mem_stripe S.F z).1
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hh.1),neg_sub,← len]
    exact sub_le_sub hh.2.le le_rfl
  · rw [len,div_le_iff₀ m.pos]
    exact (le_div_iff₀ pos).mp thin
  · rw [mass,jl,← div_div]
    exact (div_le_iff₀ pb).mpr lack
  · rw [mass,← div_div]
    exact (div_le_iff₀ pb).mpr t.le

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Grid

theorem Often.pointwise {P : S.Patch} [Gigs O] (h : P.Often k C)
    {n : ℕ} {A : Step S.F (dy n)} (ha : A.prof ≤ k) {r}
    (hr : r < A.prof z * cost (P.merged z)) :
    ∀ᶠ j in atTop, r < P.density (sub A j) z := by
  have je j : (sub A j).prof ≤ k := by rw [prof_sub]; exact ha
  rcases (show 0 ≤ A.prof z from A.prof_nonneg z).eq_or_lt with e|hp
  · rw [← e,zero_mul] at hr
    exact Eventually.of_forall fun j => hr.trans_le (h.nonneg (je j) z)
  by_contra! bad
  obtain ⟨b,lo,hi⟩ := exists_between ((div_lt_iff₀' hp).mpr hr)
  obtain ⟨q,qm,low⟩ := extraction_of_frequently_atTop bad
  choose B Y left len thin contains small rat price using fun j =>
    h.ping (je (q j)) hp (z := z) (by rw [prof_sub])
      ((low j).trans_lt ((div_lt_iff₀' hp).mp lo))
  have t : Tendsto (fun j => (dy (n+q j)).d) atTop (𝓝 0) :=
    Grid.lim.comp (tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) qm.tendsto_atTop)
  have needle : ThinBox z.t B := by
    refine ⟨tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) left t),
      t.congr (fun j => (len j).symm), squeeze_zero (fun j => ?_) thin t⟩
    exact div_nonneg (B j).pos.le (B j).len_pos.le
  let N : S.Needle z := ⟨B,needle⟩
  refine hi.not_ge (P.lower_pulse N contains ?_ (fun j => ⟨rat j,price j⟩))
  exact squeeze_zero (fun j => div_nonneg (dirDist_nonneg ..) (N.m.pos j).le) small t

end Patch
end BSD.P2.Edges.Opp.Stage

end OAI.NumberTheory.BirchSwinnertonDyer
