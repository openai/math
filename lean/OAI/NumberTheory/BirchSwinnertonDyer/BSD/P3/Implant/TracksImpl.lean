module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Implant.PacketExists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.FiniteDeck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl

/-!
# Guards for implanted seams

The decisive point is that reader blocks track *all* reader phases.
Given a finite cost test at a place under a nonzero reader stamp,
choose the living absolute reader phase over it. Its orbit projects onto
the whole right-deck orbit. Thus disjoint stamps have zero cost there,
and the folded bound is precisely the orbit-sum bound needed to pay for
a comparison of stamps (including fill).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter

namespace BSD.P3.Implant
open P2 Phase

variable {p : Nat.Primes} {n : ℕ} {B : PhaseBlock p n} {b : ℝ}

private abbrev Z (b : ℝ) (B : PhaseBlock p n) :=
  b • Pole.sector (.finite p) B.places

variable {x : Label}

private lemma reader (hx : Z b B x ≠ 0) :
    Z b B x = b ∧ ∃ q ∈ B.phases, x = .inl q.place.1 := by
  unfold Z at *
  induction x using PlaceOver.lab_cases (.finite p) with
  | onLab x =>
    rw [Pole.smul_apply, Pole.sector_lab] at *
    split at hx
    · rename_i h
      obtain ⟨⟨t,_⟩,ht,-⟩ := B.nonempty_event
      rw [_root_.ite_eq_left h,mul_one]
      exact ⟨rfl,_, PhaseBlock.read_mem (x := (t,x)) ⟨ht,h⟩,by rw [place_read]; rfl⟩
    · simp at hx
  | off x h =>
    exact False.elim (hx (by rw [Pole.smul_apply, Pole.sector_off _ _ h,mul_zero]))

variable {F : Level}

private lemma finite_phase (q : Phase p) (F : Level) :
    ∃ v, q.place.1.res F = .finite v := by
  cases h : q.place.1.res F with
  | finite v => exact ⟨_,rfl⟩
  | infinite v =>
    have : (q.place.1.res F).below ℚ = .finite p := by simpa using q.place.2
    rw [h] at this; cases this

private lemma reader_down {v : Place F} (hz : (Z b B).AtLevel F)
    (hx : (Z b B).down F v ≠ 0) :
    (Z b B).down F v = b ∧ ∃ q ∈ B.phases, q.place.1.res F = v := by
  rw [← Level.res_above v,hz.down_res] at hx ⊢
  obtain ⟨h,q,hq,e⟩ := reader hx
  exact ⟨h,q,hq,by rw [Sum.inl.inj e]⟩

variable {s t : Seam}

private lemma level (hs : s.AtLevel F) : (Rx.ofSeam s).AtLevel F :=
  ⟨hs, Pole.AtLevel.zero F, Pole.AtLevel.zero F⟩

private lemma disjoint_guard (b : ℝ) (sc : s.Compact) (tc : t.Compact)
    (sn : 0 ≤ s) (tn : 0 ≤ t)
    (hd : ∀ x ∈ tsupport s, ∀ y ∈ tsupport t, ∀ r ∈ B.phases, x • r ≠ y • r) :
    apart s t ∧ ∃ G, Guards (.ofSeam s) (.ofSeam t) G ∧ apart G (Z b B) := by
  have ha : apart s t := by
    obtain ⟨q,hq⟩ := B.nonempty_phases
    exact fun x => or_iff_not_and_not.mpr fun h =>
      hd _ (subset_tsupport _ h.1) _ (subset_tsupport _ h.2) _ hq rfl
  obtain ⟨F,sF,tF⟩ := (s.eventually_atLevel.and t.eventually_atLevel).exists
  refine ⟨ha,_, (finiteCosts_apart sn tn ha sc tc).guards (level sF) (level tF), ?_⟩
  intro x
  refine or_iff_not_imp_left.mpr ?_
  intro h; by_contra hx
  obtain ⟨-,q,hq,rfl⟩ := reader hx
  apply h
  obtain ⟨v,hv⟩ := finite_phase q F
  rw [← (leastGuard_level ..).down_res, hv]
  apply leastGuard_zero
  apply cost_fin_zero
  intro x y hx hy h
  obtain ⟨x,rfl⟩ := F.surjective_resTime x
  obtain ⟨y,rfl,e⟩ := ((covers hv).lift_iff x y).mp h
  rw [sF.down_resTime] at hx
  rw [tF.down_resTime] at hy
  exact hd _ (subset_tsupport _ hx.ne') _ (subset_tsupport _ hy.ne') _ hq e.symm

variable {f g : Duration p} {ε : ℝ}

theorem disjoint_pair (hf : 0 ≤ f) (hg : 0 ≤ g) (h : apart f g)
    (b : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B : PhaseBlock p n, ∃ s t : Seam,
      Tracks b B f 0 s ε ∧ Tracks b B g 0 t ε ∧ apart s t ∧
      ∃ G, Guards (.ofSeam s) (.ofSeam t) G ∧
        apart G (b • Pole.sector (.finite p) B.places) := by
  filter_upwards [disjoint_stamps density hf hg h b hε] with n hn
  intro B; obtain ⟨s,t,hs,ht,hd⟩ := hn B
  exact ⟨s,t,hs,ht,disjoint_guard b hs.compact ht.compact hs.nonneg ht.nonneg hd⟩

private lemma guards {G : Pole}
    (hc : s.Compact) (hs : 0 ≤ s) (hl : Late b s ε)
    (gn : 0 ≤ G) (gp : G.IsPin)
    (h : ∀ r ∈ B.phases, ∀ q : Phase p, foldAt s r q + ε ≤ G (.inl q.place.1)) :
    Guards (.ofSeam s.transpose) (.ofX (Z b B)) G := by
  obtain ⟨F,hF,hG,hZ⟩ := (s.eventually_atLevel.and
    (G.eventually_atLevel.and (Z b B).eventually_atLevel)).exists
  refine ⟨F,gn,gp,level (s := s.transpose) hF.transpose,
    ⟨Profile.AtLevel.zero,hZ,Pole.AtLevel.zero _⟩,hG,?_⟩
  rintro (w|w)
  · apply cost_fin_transpose_pin hs hc hF
    intro v hv x hw hx
    obtain ⟨e,r,hr,ev⟩ := reader_down hZ hv.ne'
    obtain ⟨x,rfl⟩ := F.surjective_resTime x
    have hi := DeckInt.continuous (p := p) s.smooth.continuous hc.hasCompactSupport
    have ew : (x • r).place.1.res F = .finite w := by
      rw [place_smul,PlaceOver.val_smul,AbsPlace.res_smul,ev,← hw]; rfl
    rw [e,← (covers ev).foldAt_eq _ _ hi hF.down_resTime x,← ew,hG.down_res,add_comm]
    refine le_trans (add_le_add le_rfl ?_) (h _ hr _)
    rw [mul_comm,← div_eq_mul_inv]
    rw [hF.down_resTime] at hx
    exact hl x hx.ne'
  · rw [cost_zero_pin]; exact bot_le
    intro x _ hv
    obtain ⟨-,r,-,ev⟩ := reader_down hZ hv.ne'
    obtain ⟨v,hv⟩ := finite_phase r F
    rw [hv] at ev
    cases ev

variable {P Q : Pole}

private lemma FitsCap.guards {u : ℝ}
    (h : FitsCap B ε P s u) (hp : RefinedPole.localPart p P = P)
    (hc : s.Compact) (hs : 0 ≤ s) (hl : Late b s ε) (he : 0 ≤ ε) :
    Guards (.ofSeam s.transpose) (.ofX (Z b B)) (u • Pole.atBase (.finite p) - P) := by
  let G := u • Pole.atBase (.finite p) - P
  have k (r) (hr : r ∈ B.phases) (q : Phase p) :
      foldAt s r q + ε ≤ G (.inl q.place.1) := by
    rw [show G = _ from rfl,Pole.sub_apply,Pole.smul_apply,Pole.atBase_inl,_root_.ite_eq_left q.place.2,
      mul_one,le_sub_iff_add_le',← add_assoc]
    exact h r hr q
  have away (x : Label) (hx : x ∉ Label.baseSet (.finite p)) : G x = 0 := by
    rw [show G = _ from rfl,Pole.sub_apply,Pole.smul_apply,← hp]
    simp [Pole.atBase_apply,RefinedPole.localPart_apply,hx]
  refine Implant.guards hc hs hl ?_ (fun z => away _ (by simp)) k
  intro x
  induction x using PlaceOver.lab_cases (.finite p) with
  | off x hx => exact ge_of_eq (away x hx)
  | onLab x =>
    obtain ⟨q,rfl⟩ := place_surjective x
    obtain ⟨r,hr⟩ := B.nonempty_phases
    exact (add_nonneg (foldAt_nonneg hs r q) he).trans (k _ hr q)

theorem compare_guard
    (hs : Tracks b B f P s ε) (ht : Tracks b B f Q t ε) (_hb : 0 ≤ b) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ C : PhaseBlock p m, C.phases ⊆ B.phases →
      ∃ c : Seam, ∃ u : ℝ,
        let U := u • Pole.atBase (.finite p)
        let Z := b • Pole.sector (.finite p) C.places
        c.Compact ∧ 0 ≤ c ∧ u - c.mu = mass f + 6*ε ∧
        Guards (.ofSeam (s+c).transpose) (.ofX Z) (U-P) ∧
        Guards (.ofSeam (t+c).transpose) (.ofX Z) (U-Q) := by
  filter_upwards [compare density hs ht hε] with m hm
  intro C hC; obtain ⟨c,u,hc,hn,hl,e,us,ut⟩ := hm C hC
  exact ⟨c,u,hc,hn,e,
    us.guards hs.pin (hs.compact.add hc) (add_nonneg hs.nonneg hn) (hs.late.add hl) hε.le,
    ut.guards ht.pin (ht.compact.add hc) (add_nonneg ht.nonneg hn) (ht.late.add hl) hε.le⟩

end BSD.P3.Implant

end OAI.NumberTheory.BirchSwinnertonDyer
