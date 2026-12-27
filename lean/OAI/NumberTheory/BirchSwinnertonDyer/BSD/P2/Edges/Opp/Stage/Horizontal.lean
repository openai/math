module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Watch

/-!
# Horizontal quotients

Apply transverse interpolation for a single seam or paired seams.
For one axis we also construct a quotient with prescribed entire
slot kernel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Edges.Opp.Stage

open SharedCat

variable {O : H.Arith}
variable (S : Stage O) [S.Laws] [S.Local] [Gigs O]

/-- Uniform horizontal projection data (single axis). -/
structure Horizontal (c : ℝ) where
  N : S.Needle 1
  k : Series (S.T c)
  fill (w) : (N.frame w c).LFill k

/-- Uniform horizontal projection data (pair of axes). -/
structure Two (c e : ℝ) where
  N : S.Needle 1
  k : Series (S.T c ⧓ S.T e)
  cheap : Cheap (N.m*N.m) k
  fill (w v) : (N.double w v c e).LFill k

variable {w v a b c e w' v' a' b' : ℝ} {S}

def Horizontal.Through (H : S.Horizontal c) (x : Cut (S.T c)) :=
  ∀ᶠ n in ultra, x ≤ H.k n

private theorem big_nat (w : ℝ) : ∀ᶠ n : ℕ in ultra, w ≤ n :=
  ultra_le (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop w))

variable {p q : Profile}

namespace Horizontal

theorem exists_through (hc : 0 < c) {x : Cut (S.T c)}
    (hx : S.Sync x) (hp : 0 < cod x) :
    ∃ H : S.Horizontal c, H.Through x := by
  obtain ⟨j,hj,k,hk,-,R⟩ := (S.tests hc).diagonal (S.horizSeq.small.mono_left ultra_le)
    S.ratio_test (fun n => S.fillers n c) (hx _) hp
    (fun _ => Flexible.trivial) (fun _ => isClosed_univ) (fun _ => trivial)
  let N := S.horizSeq.subseq hj
  refine ⟨⟨N,k,fun w => ?_⟩,Eventually.of_forall hk⟩
  apply R.fill (fun _ => rfl)
  filter_upwards [big_nat w] with n hn
  exact ⟨_, le_sup_left.trans (N.onto hn c n).ge⟩
theorem Through.mono {H : S.Horizontal c} {x x' : Cut (S.T c)}
    (h : H.Through x) (i : x' ≤ x) : H.Through x' :=
  Eventually.mono h fun _ => le_trans i

variable (H : S.Horizontal c) (s : Split w a c)

abbrev L := (H.N.dup s).link (H.fill a)

abbrev W (P : Glass O) := ((H.N.dup s).watch P).link ((H.fill a).watch P)

theorem spect (P : Glass O) : (H.L s).Spectator (H.W s P) :=
  (H.N.dup s).spectator (H.fill a) P
theorem sends_of {x y z} (h : S.Fan s x y z) (hz : H.Through z) : (H.L s).Sends x y :=
  (H.N.dup s).sends_of _ (h H.N) hz
theorem sends {x y} (h : S.Fan s x y ⊥) : (H.L s).Sends x y :=
  H.sends_of s h (Eventually.of_forall fun _ => bot_le)

theorem sends_slot (hp : p.Phase S.F) : (H.L s).Sends (S.slot w p) (S.slot a p) :=
  H.sends s (S.slot_left hp s)

theorem kill (hp : p.Phase S.F) (hz : H.Through (S.slot c p)) :
    (H.L s).Sends (S.slot w p) ⊥ :=
  H.sends_of s (S.slot_right hp s) hz

theorem square (s' : Split w' a' c) (hw : w ≤ w') (ha : a ≤ a') :
    (H.L s).Square (H.L s') (S.rad hw) (S.rad ha) :=
  (H.N.dup s).square _ (H.N.dup s') _ _ _ (by simp) (H.N.onto _ _)

theorem sends_tri {v} (hv : 0 < v) (hp : p.Phase S.F) :
    (H.W s (S.T v)).Sends (S.tri v w p) (S.tri v a p) := by
  rw [← S.panel_gen hp hv, ← S.panel_gen hp hv]
  exact Link.sends_iSup _ _ _ (fun i => (H.spect s _).rect_sends _ (H.sends_slot s i.hg))
/-- Quotient through a given slot of full kernel rank. -/
theorem slot_kernel (hp : p.Phase S.F) (he : p.mu = c) :
    ∃ H : S.Horizontal c, (H.L s).Back (S.slot w p) ⊥ := by
  let N := S.horizSeq
  let r : Modulator := ⟨fun n => (c - N.m n)⁺/c,
    fun _ => div_nonneg (posPart_nonneg _) s.right.le,
    by simpa [posPart_def,s.right.le,s.right.ne'] using
        ((N.small.const_sub c).max (tendsto_const_nhds (x := (0:ℝ)))).div_const c⟩
  let q n := r.r n • p
  let k n := S.slot c (q n)
  have mass : ∀ᶠ n in atTop, c - (q n).mu = N.m n := by
    filter_upwards [N.small.eventually (ge_mem_nhds s.right)] with n hn
    simp [q,r,he,posPart_of_nonneg (sub_nonneg.mpr hn),div_mul_cancel₀ _ s.right.ne']
  have phase n := hp.smul (r.nonneg n)
  have fill v : (N.frame v c).LFill k := by
    refine (N.frame v c).fill_of (N.m.goes_self.congr (ultra_le (mass.mono fun n h => ?_)))
      (N.m.goes_zero.congr (ultra_le (mass.mono fun n h => ?_)))
    · beta_reduce
      rw [show k n = S.slot c (q n) from rfl, S.cod_slot _ (phase n).nonneg,h,
        posPart_of_nonneg (N.m.pos n).le]
    · change 0 = cod (S.tri v c _ ⊔ ⊥ ⊞ₑ S.slot c _)
      rw [← S.slot_zero, S.delete _ _ (N.phase n)
        (Profile.Phase.zero (F := S.F)).basic (phase n).basic,h,
        S.tri_top_of_mu _ (N.phase n).nonneg (N.mass n).ge, cod_top]
  refine ⟨⟨N,k,fill⟩,?_⟩
  change (N.dup s).chart _ = (N.frame a c).Lc k ⊥
  simpa [Frame.Lc,k,q] using N.chart_scaled s .zero hp r (by simpa using s.left)
    he.le (mass.mono fun _ h => h.ge)

theorem joint_slot (hp : p.Phase S.F) (hq : q.Phase S.F)
    (he : p.mu = c) (g : (H.L s).Back (S.slot w p) ⊥) (hd : p ⊓ q = 0) :
    (H.L s).Back (S.slot w p ⊔ S.slot w q) (S.slot a q) := by
  apply Link.Sends.back
  · simpa using g.sends.sup (H.sends_slot s hq)
  have h := mu_mod p q
  rw [hd,Profile.mu_zero,add_zero,he] at h
  rw [← S.slot_sup _ hp.nonneg hq.nonneg, S.cod_slot _ (hp.sup hq).nonneg,
    S.cod_slot _ hq.nonneg,h]
  congr 1
  linarith only [s.eq]

/-- Triangle modulo the slot cylinder corresponds to the
small-width triangle. -/
theorem back_tri {f : Profile} (hf : f.Phase S.F) (he : f.mu = c)
    (g : (H.L s).Back (S.slot w f) ⊥)
    (hv : 0 < v) (hp : p.Phase S.F) :
    (H.W s (S.T v)).Back (S.tri v w p ⊔ rc _ (S.slot w f)) (S.tri v a p) := by
  apply Link.Sends.back
  · simpa using (H.sends_tri s hv hp).sup ((H.spect s _).rc_kernel g).sends
  · rw [rc,← S.slot_zero,
      S.delete v w hp (Profile.Phase.zero (F := S.F)).basic hf.basic,
      he,Profile.mu_zero,sub_zero,sub_eq_iff_eq_add.mpr s.eq]

theorem onto_tri_slot {f : Profile} (hf : f.Phase S.F) (he : f.mu = c)
    (g : (H.L s).Back (S.slot w f) ⊥)
    (hv : 0 < v) (hp : p.Phase S.F) :
    (H.W s (S.T v)).Onto (S.tri v w p) (S.tri v a p) := by
  rw [Link.Onto,Link.lift,Link.ker,← ((H.spect s _).rc_kernel g).eq, ← Lens.sup]
  exact H.back_tri s hf he g hv hp

end Horizontal

section PairBuild

variable (S)

def tests₂ (c e : ℝ) (n : ℕ) (t : ℝ × ℝ) :=
  S.testSlot c n t.1 ⊠ S.testSlot e n t.2

abbrev rows : Filter (ℝ × ℝ) := atBot.curry atBot

theorem pair_tests (hc : 0 < c) (he : 0 < e) :
    Tests (S.twinSeq.double c e c e) (S.twinSeq.rr c e) rows
      (S.testMass * S.testMass) (S.tests₂ c e) where
  twin := S.twinSeq.double_twin hc he
  small := by
    simpa only [Scale.mul_apply,mul_zero] using! (S.tests hc).small.mul (S.tests he).small
  enough := ⟨_,by norm_num,S.lim_test.mul S.lim_test⟩
  spans n := ((S.tests hc).spans n).pair ((S.tests he).spans n)
  compat n t := S.twinSeq.double_compat_rect hc he
    (S.test_sync hc _ _) (S.test_sync he _ _)
  valid := by
    filter_upwards [(S.tests hc).valid,(S.tests he).valid] with n h g t
    specialize h t.1
    specialize g t.2
    simp only [tests₂, Needle.rr, pairPlus]
    refine ⟨by rw [size_rect, h.1, g.1, Scale.mul_apply], ?_, Frame.pair_rect h.2.2 g.2.2⟩
    rw [rect_inf_plus, h.2.1, g.2.1, bot_rect, rect_bot, sup_idem]

omit [Gigs O] in
theorem pair_flexible (c e : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Flexible rows (S.tests₂ c e) (Light δ) := by
  apply Light.flexible hδ.le
  refine Eventually.of_forall fun n => eventually_curry_iff.mpr ?_
  have hp := half_pos (half_pos hδ)
  exact (S.light_test c hp n).mono fun _ h => (S.light_test e hp n).mono fun _ g => h.rect g

end PairBuild

namespace Two

/-- Two-axis horizontal family killing a triangle at the drop widths,
with negligible kernel cost. -/
theorem through_tri (hc : 0 < c) (he : 0 < e) (hp : p.Phase S.F)
    (hpos : 0 < cod (S.tri c e p)) :
    ∃ H : S.Two c e, ∀ n, S.tri c e p ≤ H.k n := by
  have free := S.free_tri c e hp.nonneg
  let m := S.horizSeq.m
  have spos n := pow_pos ((m*m).pos n) 2
  have : rows.NeBot := by
    refine ⟨fun heq => ?_⟩
    have h : ∀ᶠ _ in rows, False := by rw [heq]; simp
    obtain ⟨_,h⟩ := (eventually_curry_iff.mp h).exists
    exact h.exists.choose_spec
  have small (N : S.Needle 1) : Tendsto (N.m*N.m : Scale) ultra (𝓝 0) := by
    simpa only [mul_zero] using! (N.small.mul N.small).mono_left ultra_le
  obtain ⟨j,hj,k,hk,g,R⟩ := (S.pair_tests hc he).diagonal (small S.horizSeq)
    (by simpa only [one_mul] using! S.ratio_test.mul S.ratio_test)
    (fun n => (S.fillers n c).pair (S.fillers n e))
    (S.twinSeq.double_compat_tri hc he hp)
    hpos (fun n => S.pair_flexible c e (spos n))
    (fun _ => Light.closed) (fun n => free.light (spos n).le)
  let N := S.horizSeq.subseq hj
  have fill w v : (N.double w v c e).LFill k := by
    apply R.fill (fun _ => rfl)
    filter_upwards [big_nat w,big_nat v] with n h g
    exact ⟨_,le_sup_left.trans (((N.onto h c).pair (N.onto g e)) n).ge⟩
  exact ⟨⟨N,k,Light.negligible (small N) g,fill⟩, hk⟩

variable (H : S.Two c e) (s : Split w a c) (t : Split v b e)

abbrev L := ((H.N.dup s).pair (H.N.dup t)).link (H.fill a b)

theorem integral : (H.L s t).Integral :=
  Dup.integral _ _ H.cheap

theorem square (s' : Split w' a' c) (t' : Split v' b' e)
    (hw : w ≤ w') (hv : v ≤ v') (ha : a ≤ a') (hb : b ≤ b') :
    (H.L s t).Square (H.L s' t')
      (S.rad hw ⧓ₑ S.rad hv) (S.rad ha ⧓ₑ S.rad hb) :=
  ((H.N.dup s).pair (H.N.dup t)).square _ _ _ _ _ (by simp [chain_pair])
    ((H.N.onto _ _).pair (H.N.onto _ _))

private theorem sends_rect {x y f g} (hf : S.Fan s x f ⊥) (hg : S.Fan t y g ⊥) :
    (H.L s t).Sends (x ⊠ y) (f ⊠ g) := by
  have h := (H.N.dup s).pair_rect_le (H.N.dup t) (hf H.N) (hg H.N)
  refine Dup.sends_of _ _ (z := ⊥) ?_ (Eventually.of_forall fun _ => bot_le)
  rw [Frame.cap]
  refine le_trans h (le_of_eq ?_)
  simp only [← lc.eq_def, ← rect_top,zip_rect]
  simp [lc]

theorem left (hp : p.Phase S.F) :
    (H.L s t).Sends (lc (S.slot w p) _) (lc (S.slot a p) _) := by
  rw [← rect_top,← rect_top]
  exact H.sends_rect s t (S.slot_left hp s) (fun _ => by simp [Frame.cap,res_top])

theorem right (hp : p.Phase S.F) :
    (H.L s t).Sends (rc _ (S.slot v p)) (rc _ (S.slot b p)) := by
  rw [← top_rect,← top_rect]
  exact H.sends_rect s t (fun _ => by simp [Frame.cap,res_top]) (S.slot_left hp t)

theorem kill (hp : p.Phase S.F) (hk : ∀ n, S.tri c e p ≤ H.k n) :
    (H.L s t).Sends (S.tri w v p) ⊥ := by
  rw [← S.panel_gen hp s.pos]
  refine Link.sends_iSup_left _ _ (fun i => ?_)
  have h := (H.N.dup s).pair_rect_le (H.N.dup t)
    (H.N.chart_right s i.hf) (H.N.chart_right t i.hg)
  refine Dup.sends_of _ _ ?_ (Eventually.of_forall fun n => (i.le c e).trans (hk n))
  rw [Frame.cap]
  refine le_trans h (le_of_eq ?_)
  simp only [← rc.eq_def, ← top_rect,zip_rect]
  simp [rc]

end Two

end BSD.P2.Edges.Opp.Stage

end OAI.NumberTheory.BirchSwinnertonDyer
