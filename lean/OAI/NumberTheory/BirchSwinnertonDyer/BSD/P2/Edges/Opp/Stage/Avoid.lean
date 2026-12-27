module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Boundary


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Edges.Opp.Stage
open SharedCat

variable {O : H.Arith} {S : Stage O}


variable [S.Laws] [S.Local] [Gigs O]
namespace Stable

variable {Y Z : S.Family}

lemma mono (hy : S.Stable Y) (hz : S.Stable Z) (h : Y ≤ Z) :
    S.endSize Y ≤ S.endSize Z :=
  le_of_tendsto_of_tendsto' hy.tendsto hz.tendsto fun b => size_mono (h b)

lemma add (hy : S.Stable Y) (hz : S.Stable Z) :
    S.endSize (Y ⊔ Z) + S.endSize (Y ⊓ Z) = S.endSize Y + S.endSize Z :=
  tendsto_nhds_unique ((hy.sup hz).tendsto.add (hy.inf hz).tendsto)
    ((hy.tendsto.add hz.tendsto).congr fun _ => (size_mod ..).symm)

lemma bot : S.Stable ⊥ := by
  have e : S.slots 0 = ⊥ := funext fun w => S.slot_zero w
  exact e ▸ S.stable_slots .zero

lemma zero : S.endSize ⊥ = 0 :=
  tendsto_nhds_unique bot.tendsto (tendsto_const_nhds.congr fun _ => size_bot.symm)

variable {ι : Type} {X : ι → S.Family}

open Finset

lemma fin (hx : ∀ i, S.Stable (X i)) (s : Finset ι) :
    S.Stable (s.sup X) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sup_empty]; exact bot
  | insert _ _ _ ih => rw [sup_insert]; exact (hx _).sup ih

lemma fin_subadd (hy : S.Stable Y) (hx : ∀ i, S.Stable (X i)) (s : Finset ι) :
    S.endSize (Y ⊓ s.sup X) ≤ ∑ i ∈ s, S.endSize (Y ⊓ X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sup_empty,inf_bot_eq,sum_empty,zero]
  | insert _ _ h ih =>
    rw [sum_insert h,sup_insert]
    exact (hy.subadd (hx _) (fin hx _)).trans (add_le_add le_rfl ih)

variable [DecidableEq ι]

def cell (Z : S.Family) (X : ι → S.Family) (I : Finset ι) := Z ⊓ I.inf X

variable (hz : S.Stable Z) (hx : ∀ i, S.Stable (X i))
include hz hx

lemma cells (I : Finset ι) : S.Stable (cell Z X I) := by
  unfold cell
  induction I using Finset.induction_on with
  | empty => simpa
  | insert _ _ _ ih =>
    rw [inf_insert,inf_left_comm]
    exact (hx _).inf ih

omit hz hx [Gigs O] in
private lemma count (s : Finset ι) (k : ℕ) (r : Finset ι → ℝ) :
    ∑ I ∈ s.powersetCard k, ∑ j ∈ s \ I, r (insert j I) =
      (k+1 : ℝ) * ∑ J ∈ s.powersetCard (k+1), r J := by
  rw [mul_sum]
  trans ∑ J ∈ s.powersetCard (k+1), ∑ _j ∈ J, r J
  · rw [sum_sigma',sum_sigma']
    refine sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩)
      (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals
      rintro ⟨I,j⟩
      simp only [mem_sigma,mem_powersetCard]
      rintro ⟨⟨a,b⟩,c⟩
    · have c := Finset.mem_sdiff.mp c
      exact ⟨⟨insert_subset c.1 a,by rw [card_insert_of_notMem c.2,b]⟩,mem_insert_self ..⟩
    · exact ⟨⟨(erase_subset ..).trans a,by rw [card_erase_of_mem c,b]; rfl⟩,
        Finset.mem_sdiff.mpr ⟨a c,notMem_erase _ _⟩⟩
    · rw [erase_insert (Finset.mem_sdiff.mp c).2]
    · rw [insert_erase c]
  · exact sum_congr rfl fun I h => by simp [(mem_powersetCard.mp h).2]

def tally (Z : S.Family) (X : ι → S.Family) (s : Finset ι) (k : ℕ) :=
  ∑ I ∈ s.powersetCard k, S.endSize (cell Z X I)

lemma recur (s : Finset ι) (k : ℕ) :
    tally Z X s k ≤ S.endSize Z + (k+1 : ℝ) * tally Z X s (k+1) := by
  let Y := cell Z X
  unfold tally
  rw [← count]
  apply le_trans _ (add_le_add ((fin (hz.cells hx) (s.powersetCard k)).mono hz
    (Finset.sup_le fun _ _ => inf_le_left)) le_rfl)
  generalize hp : powersetCard k s = p
  have sub : p ⊆ powersetCard k s := hp ▸ Subset.rfl
  clear hp
  induction p using Finset.induction_on with
  | empty => simp [zero]
  | insert I p hi ih =>
    obtain ⟨hm,hp⟩ := insert_subset_iff.mp sub
    rw [sum_insert hi,sup_insert,sum_insert hi]
    have d : p.sup Y ≤ (s \ I).sup X := by
      refine Finset.sup_le fun J hj => ?_
      obtain ⟨a,b⟩ := mem_powersetCard.mp (hp hj)
      have ne : ¬ J ⊆ I := fun h => hi ((eq_of_subset_of_card_le h
        (by rw [b,(mem_powersetCard.mp hm).2])) ▸ hj)
      obtain ⟨j,c,e⟩ := not_subset.mp ne
      exact le_trans (inf_le_right.trans (Finset.inf_le c))
        (Finset.le_sup (Finset.mem_sdiff.mpr ⟨a c,e⟩))
    have i := hz.cells hx I
    have o : S.endSize (Y I ⊓ p.sup Y) ≤
        ∑ j ∈ s \ I, S.endSize (Y (insert j I)) := by
      refine (((i.inf (fin (hz.cells hx) p)).mono (i.inf (fin hx _)) (inf_le_inf le_rfl d)).trans
        (i.fin_subadd hx _)).trans ?_
      exact le_of_eq (sum_congr rfl fun j _ => by
        simp only [Y,cell,inf_insert]; rw [inf_assoc,inf_comm _ (X j)])
    linear_combination ih hp + o - i.add (fin (hz.cells hx) p)

lemma uniform {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ I : Finset ι, I.card = n → S.endSize (cell Z X I) = 0) :
    ∃ M, ∀ s : Finset ι, ∑ i ∈ s, S.endSize (Z ⊓ X i) ≤ M := by
  suffices ∀ k ≤ n, ∃ M, ∀ s, tally Z X s k ≤ M by
    obtain ⟨M,g⟩ := this 1 hn
    exact ⟨M,fun s => by simpa [tally,powersetCard_one,cell] using g s⟩
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact ⟨0,fun s => sum_nonpos fun I hI => (h I (mem_powersetCard.mp hI).2).le⟩
  | of_succ k _ ih =>
    obtain ⟨M,g⟩ := ih
    exact ⟨_,fun s => (hz.recur hx s k).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (g s) (by positivity)))⟩

end Stable

def Lit (p : Profile) (v : ℝ) (X : S.Family) (f : Profile) (r : ℝ) : Prop :=
  ∃ L ≤ S.slot v f, r ≤ size L ∧ ∀ b, L ⊠ X b ≤ S.tri v b p

variable {p f : Profile} {v r : ℝ} {X : TimeAxis → S.Family}

/-- Hypotheses for avoidance from one focus slot with all its shifts. -/
structure Flare (p : Profile) (v : ℝ) (X : TimeAxis → S.Family) (f : Profile) (r : ℝ) :
    Prop where
  phase : p.Phase S.F
  focus : f.Phase S.F
  mass : 0 < f.mu
  wide : p.nu < v - f.mu
  stable (t) : S.Stable (X t)
  lit (t) : Lit p v (X t) (f.right t) r
  room : ∃ n : ℕ, 1 ≤ n ∧ n*f.mu ≤ v ∧ p.nu < n*r

namespace Flare

variable (H : Flare p v X f r)
include H

lemma hv : p.nu < v := by linarith only [H.mass,H.wide]

open Finset

private lemma vanish (g : ℕ → TimeAxis)
    (disj : ∀ i j, i < j → f.right (g i) ⊓ f.right (g j) = 0)
    (I : Finset ℕ) (hw : I.card*f.mu ≤ v) (hn : p.nu < I.card*r)
    {Y : S.Family} (hy : S.Stable Y) (sub : ∀ i ∈ I, Y ≤ X (g i)) :
    S.endSize Y = 0 := by
  choose L hl hsize hrect using fun i => H.lit (g i)
  obtain ⟨q,hq,m,-,pack⟩ := S.slot_pack _ (fun _ => (H.focus.right _).nonneg)
    (fun _ => Profile.mu_right ..) disj v I
  -- Independence inherited from the full slots.
  have ds : size (S.slot v q) - size (I.sup L) ≤ ∑ _i ∈ I, (f.mu - r) := by
    rw [← pack]
    refine (size_sub_le_dirDist ..).trans ((dirDist_fin_sup ..).trans (sum_le_sum fun i _ => ?_))
    rw [dirDist_of_ge (hl i),S.size_slot v (H.focus.right _).nonneg,Profile.mu_right]
    exact sub_le_sub (min_le_right ..) (hsize i)
  rw [S.size_slot_of_le hq (m.le.trans hw),m,sum_const,nsmul_eq_mul] at ds
  have a : p.nu < size (I.sup L) := by linarith only [hn,ds]
  have e : size (I.sup L) * S.endSize Y ≤ S.endSize Y * p.nu := by
    apply le_of_tendsto_of_tendsto' (hy.tendsto.const_mul _) (hy.edge_limit H.phase H.hv)
    intro b
    rw [← size_rect]
    refine size_mono (le_inf ?_ (rect_le_rc ..))
    rw [fin_sup_rect_left]
    exact Finset.sup_le fun i hi => (rect_mono le_rfl (sub i hi b)).trans (hrect i b)
  rw [mul_comm] at e
  exact hy.nonneg.eq_or_lt.elim Eq.symm fun h => (a.not_ge ((mul_le_mul_iff_right₀ h).mp e)).elim

lemma quiet {Z : S.Family} (hz : S.Stable Z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in far, S.endSize (Z ⊓ X t) < ε := by
  by_contra! h
  obtain ⟨g,hg,d⟩ := list_seq h _ fun t => apart (H.focus.right t) H.focus
  obtain ⟨n,hn,w,u⟩ := H.room
  have x i := H.stable (g i)
  obtain ⟨M,m⟩ := hz.uniform x hn (fun I e =>
    H.vanish g d I (by rwa [e]) (by rwa [e]) (hz.cells x I)
      (fun _ hi => inf_le_right.trans (Finset.inf_le hi)))
  obtain ⟨N,hN⟩ := exists_nat_gt (M / ε)
  have k := (sum_le_sum fun i _ => hg i).trans (m (range N))
  rw [sum_const,card_range,nsmul_eq_mul] at k
  exact ((div_lt_iff₀ hε).mp hN).not_ge k

/-- Avoidance with spectator, any cofinal ultralimit. -/
lemma avoid {P : Glass O} (B : (b : ℝ) → Cut (P ⧓ S.T b))
    {M : ℝ} (hb : ∀ᶠ b in atTop, size (B b) ≤ M)
    {u : Ultrafilter ℝ} (hu : ↑u ≤ (atTop : Filter ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in far, ∀ᶠ b in u, size (B b ⊓ rc P (X t b)) < ε := by
  by_contra! h
  obtain ⟨N,hN⟩ := exists_nat_gt ((M + dim P) / ε)
  rw [div_lt_iff₀ hε] at hN
  suffices ∀ n : ℕ, ∃ Z : S.Family, S.Stable Z ∧
      ∃ A : (b : ℝ) → Cut (P ⧓ S.T b), (∀ b, A b ≤ B b ⊓ rc P (Z b)) ∧
      ∀ᶠ b in u, n * ε - (1 - (1/2)^n)*dim P ≤ size (A b) by
    obtain ⟨_,_,A,a,e⟩ := this N
    obtain ⟨b,e,bnd⟩ := (e.and (hb.filter_mono hu)).exists
    have p : 0 ≤ (1/2)^N * dim P := mul_nonneg (by positivity) (dim_nonneg _)
    linarith only [e,hN,bnd,p,size_mono ((a b).trans inf_le_left)]
  intro n
  induction n with
  | zero => exact ⟨_,Stable.bot,fun _ => ⊥,fun _ => bot_le,by simp⟩
  | succ n ih =>
    obtain ⟨Z,hz,A,a,e⟩ := ih
    have pos : 0 < (1/2:ℝ)^(n+1) := by positivity
    obtain ⟨t,g,d⟩ := (h.and_eventually (H.quiet hz pos)).exists
    refine ⟨_,hz.sup (H.stable t),fun b => A b ⊔ (B b ⊓ rc P (X t b)),?_,?_⟩
    · intro b
      rw [Pi.sup_apply,rc_sup]
      exact sup_le ((a b).trans (inf_le_inf le_rfl le_sup_left)) (inf_le_inf le_rfl le_sup_right)
    filter_upwards [e,g,((hz.inf (H.stable t)).tendsto.mono_left hu).eventually (ge_mem_nhds d)]
      with b e g d
    have o : size (A b ⊓ (B b ⊓ rc P (X t b))) ≤ dim P * (1/2)^(n+1) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left d (dim_nonneg _))
      rw [Pi.inf_apply,← size_rc,rc_inf]
      exact size_mono (inf_le_inf ((a b).trans inf_le_right) inf_le_right)
    rw [Nat.cast_succ]
    rw [pow_succ] at o ⊢
    linarith only [size_mod (A b) (B b ⊓ rc P (X t b)),e,g,o]

private theorem ascent {x : ℝ} (hx : ∀ t, x = S.endSize (X t)) {w : ℝ} (hw : v < w) :
    r * x ≤ S.edgeNum w p - S.edgeNum (w - f.mu) p := by
  let g := ((w-v)/f.mu) • f
  have hg : g.Phase S.F := H.focus.smul (div_nonneg (sub_nonneg.mpr hw.le) H.mass.le)
  have mg : g.mu = w-v := by rw [Profile.mu_smul, div_mul_cancel₀ _ H.mass.ne']
  have vp : 0 < v-f.mu := H.phase.nu_nonneg.trans_lt H.wide
  have ha : p.nu ≤ w-f.mu := by linarith only [hw,H.wide]
  have sw : Split w v g.mu := by
    rw [mg]
    exact Split.make (add_sub_cancel ..).symm (H.phase.nu_nonneg.trans_lt H.hv) (sub_pos.mpr hw)
  have sa : Split (w-f.mu) (v-f.mu) g.mu := Split.make (by rw [mg]; ring) vp sw.right
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let u := Ultrafilter.of (atTop : Filter ℝ)
  have hu : ↑u ≤ (atTop : Filter ℝ) := Ultrafilter.of_le _
  have loss {w a} (s : Split w a g.mu) (ha : p.nu < a) :
      ∀ᶠ t in far, ∀ᶠ b in u, S.corner p g w (X t b) < ε/2 :=
    H.avoid _ ((stripe_limit H.phase hg s ha.le).eventually (ge_mem_nhds (lt_add_one _)))
      hu (half_pos hε)
  obtain ⟨t,d,o,u'⟩ := ((apart hg H.focus).and
    ((loss sw H.hv).and (loss sa H.wide))).exists
  rw [inf_comm] at d
  have hf := H.focus.right t
  have sf : Split w (w-f.mu) (f.right t).mu :=
    Split.make (by rw [Profile.mu_right,sub_add_cancel]) sa.pos (by rw [Profile.mu_right]; exact H.mass)
  have e {v} := (H.stable t).edge_limit H.phase (v := v)
  have lim := ((stripe_limit H.phase hf sf ha).add
    ((e H.hv).sub (e (H.hv.trans hw)))).add_const ε
  rw [sub_self,add_zero] at lim
  rw [hx t]
  apply le_of_tendsto_of_tendsto (((H.stable t).tendsto.const_mul r).mono_left hu) (lim.mono_left hu)
  obtain ⟨L,hL,s,rect⟩ := H.lit t
  filter_upwards [o,u',(eventually_gt_atTop 0).filter_mono hu] with b o u' hb
  have lo : r * size (X t b) ≤ S.corner p (f.right t) v (X t b) := by
    apply (mul_le_mul_of_nonneg_right s (size_nonneg _)).trans
    rw [← size_rect,corner,stripe,inf_assoc]
    exact size_mono (le_inf (rect b) (rect_mono hL le_rfl))
  linarith only [o,u',lo,square H.phase hf hg d sf sw hb (X t b)]

theorem bound {x : ℝ} (hx : ∀ t, x = S.endSize (X t)) : r * x ≤ f.mu * p.mu := by
  have h := S.edgeNum_tendsto H.phase
  have hw : Tendsto (fun w => w-f.mu) atTop atTop :=
    tendsto_atTop_add_const_right _ (-f.mu) tendsto_id
  have hl := h.sub (h.comp hw)
  rw [sub_self] at hl
  rw [← sub_nonpos]
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop v] with w hw
  simp only [Function.comp_apply]
  linear_combination H.ascent hx hw

end Flare
end BSD.P2.Edges.Opp.Stage

end OAI.NumberTheory.BirchSwinnertonDyer
