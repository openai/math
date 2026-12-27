module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig.Schedule

/-!
# Station construction

For each target B choose a threshold K(B). The preferred joins are
those with a small plan and all translations late relative to this
threshold. For comparison use an apex join with large collar and a
range starting before K(B), ending as late as desired. It can map
to any small join to B or a further target B', provided the latter
joins are late relative to K(B). The singleton-target rows of the
apex are extended on the left to give alignment in case B is
the original source.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig

open SharedCat Real Filter

variable {ι G : Type} [Group G]
variable {p : Aster ι G → Prop} {ℓ : ℝ} {bw : ι → ℝ} {A B B' : Sample p}


open Pattern (spill)

lemma spill_late (T : Sail A) (R H : ℝ) {g : ℝ} (p : 0 < g) :
    ∀ᶠ L in atTop, spill T R H L ≤ g := by
  have t : Tendsto (spill T R H) atTop (nhds 0) := by
    have t₁ := tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_left _ (R+T.bound) tendsto_neg_atTop_atBot)
    unfold spill
    simpa only [sub_eq_add_neg,Function.comp_def,zero_mul] using t₁.mul_const H
  exact t.eventually (ge_mem_nhds p)

namespace Plan

variable {T : Sail A}

structure Late (f : Plan T B) (K : ℝ) : Prop where
  small : f.ceiling + f.gap ≤ T.room / 4
  low : K ≤ f.L - f.R
  extra : f.extra = 0

lemma Late.mono {f : Plan T B} {K K' : ℝ} (h : f.Late K) (le : K' ≤ K) : f.Late K' :=
  ⟨h.small,le.trans h.low,h.extra⟩

lemma tower (T : Sail A) (B : Sample p) (K d : ℝ) (N : ℕ) :
    ∃ f : ℕ → Plan T B,
      (∀ i, (f i).Late K) ∧
      (∀ i, d ≤ -T.bound + (f i).L) ∧
      ∀ i < N,
        (∀ a, (f i).grid a = (f (i+1)).grid a) ∧
        (f i).gap = (f (i+1)).gap ∧
        (f (i+1)).seed + 3*(f i).rim ≤ (f i).seed := by
  let gap := (T.room / 4) / (N + (B.block.card : ℝ) + 2)
  have den : (0:ℝ) < N + (B.block.card : ℝ) + 2 := by positivity
  have pos := T.pos
  have gp : 0 < gap := by unfold gap; positivity
  have eq : (N + (B.block.card : ℝ) + 2) * gap = T.room / 4 := mul_div_cancel₀ _ den.ne'
  obtain ⟨R,r,b⟩ := ((eventually_ge_atTop 0).and (T.eventually_bounded B)).exists
  obtain ⟨L,pay,k,ld⟩ := ((spill_late T R R gp).and
    ((eventually_ge_atTop (K+R)).and (eventually_ge_atTop (d+T.bound)))).exists
  let seed (i : ℕ) := ((↑(N-i) : ℝ) + 1) * gap
  have small i : seed i + B.block.card * gap + gap ≤ T.room / 4 := by
    rw [← eq]
    unfold seed
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N i)) gp.le]
  let f (i : ℕ) : Plan T B := {
    R := R
    H := R
    Rp := r
    Hp := r
    bound := b
    L := L
    U := L
    le := le_rfl
    extra := 0
    extra_nonneg := le_rfl
    rim := gap / 3
    rim_pos := by positivity
    gap := gap
    margin := by linarith only
    pay := pay
    seed := seed i
    seed_least := by
      exact (show gap/3 ≤ gap by linarith only [gp]).trans
        (le_mul_of_one_le_left gp.le (le_add_of_nonneg_left (by positivity)))
    cap := by linarith only [small i,gp,pos]
  }
  refine ⟨f,fun i => ⟨small i,le_sub_iff_add_le.mpr k,rfl⟩,fun i =>
    (show d ≤ -T.bound + L by linarith only [ld]),fun i lt =>
    ⟨fun _ => rfl,rfl,?_⟩⟩
  change seed (i+1) + 3*(gap/3) ≤ seed i
  unfold seed
  rw [show N-i = N-(i+1)+1 by omega,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

lemma exists_late (T : Sail A) (B : Sample p) (K : ℝ) :
    ∃ f : Plan T B, f.Late K :=
  let ⟨_,h,_⟩ := tower T B K 0 0
  ⟨_,h 0⟩

/-- Choose threshold for each B by using a small schedule as template
for the apices. -/
lemma apices [LinearOrder ι] (T : Sail A) [T.Law] (B : Sample p) :
    ∃ K : ℝ, ∀ endTime : ℝ, ∃ f : Plan T B,
      f.endLo - f.extra ≤ -T.bound ∧ T.bound ≤ f.U ∧
      ∀ (B' : Sample p), B ≤ B' → ∀ g : Plan T B',
        g.Late K → g.endHi + g.R ≤ endTime → f.join.Arrow g.join := by
  obtain ⟨a,m⟩ := exists_late T B 0
  refine ⟨a.endLo,fun Z => ?_⟩
  have n : 0 ≤ a.seed := a.rim_pos.le.trans a.seed_least
  have gap : a.gap ≤ T.room / 4 :=
    (le_add_of_nonneg_left (n.trans a.seed_le)).trans m.small
  have rim : 3*a.rim ≤ T.room / 4 := a.margin.trans gap
  have pos := T.pos
  let f := { a with
    seed := 3*T.room/4
    seed_least := by linarith only [rim,pos]
    cap := by
      have := m.small
      unfold ceiling at this
      linarith only [this,n,a.gap_nonneg]
    extra := max 0 (a.endLo + T.bound)
    extra_nonneg := le_max_left ..
    U := max a.L (max T.bound Z)
    le := le_max_left ..
  }
  refine ⟨f,?_,le_max_of_le_right (le_max_left ..),?_⟩
  · change a.endLo - max 0 (a.endLo + T.bound) ≤ -T.bound
    linarith only [le_max_right 0 (a.endLo + T.bound)]
  intro B' h g late end_le
  refine f.arrow g (Sample.arrow h) late.extra late.low
    (end_le.trans (le_max_of_le_right (le_max_right ..))) ?_ (g.pay.trans ?_)
  · change g.ceiling + g.rim + 2*a.rim ≤ 3*T.room/4
    linarith only [late.small,rim,pos,g.margin,g.rim_pos]
  · change g.gap ≤ 3*T.room/4 - g.ceiling
    linarith only [late.small,pos]

end Plan

variable [LinearOrder ι]

lemma station_of_template (T : Template A ℓ bw) :
    ∃ s : Station A ℓ bw, ∀ B, ∃ K : ℝ, ∀ f : Plan T.sail B,
      f.Late K → s.likes f.join := by
  choose K apex using Plan.apices T.sail
  refine ⟨{
    likes := fun {B} j => ∃ f : Plan T.sail B, f.Late (K B) ∧ j = f.join
    large := ?_
    compare := ?_
    bridge := ?_
    aligned := ?_
    sent := ?_
  },fun B => ⟨K B,fun f h => ⟨f,h,rfl⟩⟩⟩
  · rintro _ _ ⟨f,_,rfl⟩
    exact f.large
  · rintro B _ _ ⟨f,m,rfl⟩ ⟨g,n,rfl⟩
    obtain ⟨w,_,_,map⟩ := apex B (max (f.endHi+f.R) (g.endHi+g.R))
    exact ⟨w.join,w.large,map B le_rfl f m (le_max_left ..),map B le_rfl g n (le_max_right ..)⟩
  · intro B B' h
    obtain ⟨f,m⟩ := Plan.exists_late T.sail B (K B)
    obtain ⟨g,n⟩ := Plan.exists_late T.sail B' (max (K B) (K B'))
    obtain ⟨w,_,_,map⟩ := apex B (max (f.endHi+f.R) (g.endHi+g.R))
    exact ⟨f.join,g.join,w.join,⟨f,m,rfl⟩,⟨g,n.mono (le_max_right ..),rfl⟩,w.large,
      map B le_rfl f m (le_max_left ..),map B' h g (n.mono (le_max_left ..)) (le_max_right ..)⟩
  · obtain ⟨f,m⟩ := Plan.exists_late T.sail A (K A)
    obtain ⟨w,l,u,map⟩ := apex A (f.endHi+f.R)
    exact ⟨f.join,w.join,⟨f,m,rfl⟩,w.large,map A le_rfl f m le_rfl,w.aligned l u⟩
  · intro B d N
    obtain ⟨f,m,ld,sep⟩ := Plan.tower T.sail B (K B) d N
    refine ⟨fun i => (f i).join,⟨f N,m N,rfl⟩,fun i => (f i).large,
      fun i => (f i).forward (m i).extra (ld i),fun i lt => ?_⟩
    obtain ⟨e,g,l⟩ := sep i lt
    exact (f i).fade _ e g l

theorem station {b : Base ι G} {ℓ'} (hp : Stage b ℓ' p) (le : ℓ ≤ ℓ')
    (A : Sample p) (firm : A.test.val.Firm ℓ bw) :
    Nonempty (Station A ℓ bw) := by
  obtain ⟨bar,tile⟩ := firm
  obtain ⟨T,_⟩ := Template.of_tile hp le (A:=A) bar tile
  exact ⟨(station_of_template T).choose⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig
