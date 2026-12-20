module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Scaled
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Regular
public import OAI.NumberTheory.HeckeWeil.Information.Law

/-!
# Beacon seeds: profiles

Fix rounding mesh small compared with any chart distance to the 1/4.
For a reading of the group G out of any encoding, the `profile` is
a family of rounded scaled scores of binned readings; `image` the
folded profile. Prove naturality for permutation actions and padding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open OAI.NumberTheory.HeckeWeil.Information OAI.NumberTheory.ShaFiniteness Sheet Real

variable {W : Coh} [W.Metric] {G : Type} [AddCommGroup G] {D : ℕ}
  {σ : Type} {p : Polar W G D σ} {q : Param}
  {K : W.Book} {α α' : Type}

/-- Fine mesh choice. -/
structure Seed (p : Polar W G D σ) (q : Param) where
  valid : p.P.Valid
  grid : Levels
  lo : grid.lo = -(1/2)
  hi : grid.hi = 1/2
  tiny : grid.mesh ≤ 1e-27
  fine (v : σ) {g h : G} : g ≠ h →
    grid.mesh ≤ √√(dist ((p.c v).val g) ((p.c v).val h))

open Filter Topology in
lemma seed_exists [Fintype σ] [Fintype G] (q : Param) (valid : p.P.Valid) :
    Nonempty (Seed p q) := by
  classical
  have : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (v : σ) (g h : G), g ≠ h →
      ε ≤ √√(dist ((p.c v).val g) ((p.c v).val h)) := by
    simp only [eventually_all]
    intro v g h hne
    exact (eventually_le_nhds (sqrt_pos.mpr (sqrt_pos.mpr
      (dist_pos.mpr ((p.c v).inj.ne hne))))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,h,h'⟩ := (this.and self_mem_nhdsWithin).exists
  have hε : 0 < ε := h'
  obtain ⟨grid,lo,hi,mesh,-⟩ := Levels.exists_uniform (a := -(1/2)) (b := 1/2)
    (ε := min ε 1e-27) (by norm_num) (by positivity)
  rw [le_min_iff] at mesh
  exact ⟨⟨valid,grid,lo,hi,mesh.2,fun v _ _ ne => mesh.1.trans (h v _ _ ne)⟩⟩

namespace Seed
variable (s : Seed p q)

def label (_s : Seed p q) (v : σ) (g : G) : Dig (H q) :=
  bin (H q) ((p.c v).val g)

/-- Readings are usable when each chart's binned reading is uniform. -/
def Usable (r : α → G) : Prop := ∀ v, Uniform (s.label v ∘ r)

def profile (e : K.Enc α) (r : α → G) (v : σ) : Fl W :=
  (e.scaled q (s.label v ∘ r)).rnd s.grid

def image (e : K.Enc α) (r : α → G) : Fl W :=
  p.P e.box (s.profile e r)

variable [Coh.Book.Enc.Laws K] (e : K.Enc α) (e' : K.Enc α') {r : α → G}

@[wt] lemma host_profile (r : α → G) (v : σ) :
    (s.profile e r v).host = W.H e.box := by unfold profile; wt

variable [BackAPI]

lemma good_profile (hr : s.Usable r) : Good W e.box (s.profile e r) where
  reg := e.register
  test v := (e.freeF_scaled q (hr v)).rnd s.grid
  small v := NFlag.cap_rnd s.grid (e.scaled_pos q _) (by rw [s.hi,s.lo]; norm_num)
  mean v := NFlag.mean_rnd s.grid (e.scaled_pos q _)

lemma host_image (hr : s.Usable r) : (s.image e r).host = W.H e.box :=
  s.valid.host (s.good_profile e hr).toFamily

lemma act_profile (hr : s.Usable r) (g : α' ≃ α) (v : σ) :
    (W.Harr (e'.arrow e g)).act (s.profile e r v) = s.profile e' (r ∘ g) v := by
  unfold profile
  have i : (W.Harr (e'.arrow e g)).Iso := by wt
  rw [i.push.rnd (by wt), e'.act_scaled e q g (hr v)]
  rfl

lemma act_image (hr : s.Usable r) (g : α' ≃ α) :
    (W.Harr (e'.arrow e g)).act (s.image e r) = s.image e' (r ∘ g) := by
  unfold image
  rw [← s.valid.iso (s.good_profile e hr).toFamily e'.register (by wt) (by wt)]
  exact congrArg _ (funext (s.act_profile e e' hr g))

lemma ll_profile (hr : s.Usable r) (v : σ) :
    (s.profile e r v).ll (W.H e'.box) = s.profile (e'.prod e) (r ∘ Prod.snd) v := by
  unfold profile
  rw [(NFlag.push_ll_one e'.box_rk_pos _).rnd rfl, ← e'.scaled_snd e q (hr v)]
  rfl

lemma ll_image (hr : s.Usable r) :
    (s.image e r).ll (W.H e'.box) = s.image (e'.prod e) (r ∘ Prod.snd) := by
  unfold image
  rw [NFlag.ll_eq, ← s.valid.mul e'.register (e'.register.neutral.test_anchor _)
    (s.good_profile e hr).toFamily]
  simp only [← NFlag.ll_eq, s.ll_profile e e' hr]
  rfl

/-- Image separation is independent of recoding. -/
lemma dist_recode {r' : α → G} (hr : s.Usable r) (hr' : s.Usable r')
    (g : α' ≃ α) {t t' : α' → G} (ht : r ∘ g = t) (ht' : r' ∘ g = t') :
    (s.image e' t).d₁ (s.image e' t') = (s.image e r).d₁ (s.image e r') := by
  have i : (W.Harr (e'.arrow e g)).Iso := by wt
  subst t t'
  rw [← s.act_image _ _ hr, ← s.act_image _ _ hr']
  apply i.push.d₁
  · rw [s.host_image _ hr]; wt
  · rw [s.host_image _ hr']; wt

lemma dist_pad {r' : α → G} (hr : s.Usable r) (hr' : s.Usable r')
    {ι : Type} (a : K.Enc ι)
    (g : α' ≃ ι × α) {t t' : α' → G}
    (ht : (r ∘ Prod.snd) ∘ g = t) (ht' : (r' ∘ Prod.snd) ∘ g = t') :
    (s.image e' t).d₁ (s.image e' t') = (s.image e r).d₁ (s.image e r') := by
  have := e.finite
  have := e.nonempty
  have := a.finite
  have := a.nonempty
  rw [s.dist_recode (a.prod e) e' _ _ g ht ht']
  · rw [← s.ll_image e a hr, ← s.ll_image e a hr']
    exact (NFlag.push_ll_one a.box_rk_pos _).d₁ (s.host_image _ hr) (s.host_image _ hr')
  · exact fun v => (hr v).comp (uniform_snd _ _)
  · exact fun v => (hr' v).comp (uniform_snd _ _)

lemma tiny_error {γ : Type} {r : α → γ} (hr : Uniform r)
    (hv : (β q)⁻¹ ^ 2 * log (Nat.card γ) ≤ 1e-16) :
    (e.scaled q r).d₂ ((e.scaled q r).rnd s.grid) ≤ 1e-26 :=
  NFlag.rnd_tiny (e.scaled_pos q _) _ s.lo s.hi s.tiny (e.law_scaled q hr)
    (by rw [coe_toNNReal']; exact max_le hv (by norm_num))

lemma profile_error (hr : s.Usable r) (v : σ) :
    (e.scaled q (s.label v ∘ r)).d₂ (s.profile e r v) ≤ 1e-26 :=
  s.tiny_error e (hr v) (by rw [card_dig, Nat.cast_pow]; exact bin_var q)

end Seed
end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
