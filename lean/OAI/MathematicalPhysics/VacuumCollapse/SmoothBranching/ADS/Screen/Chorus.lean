module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ToneNotes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneSync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverMotion

/-!
# Wall and screen conditions on weighted fields

Proving Tone, continued (ADS qscreen). On any shell of the kind
we consider, we can apply the detuned equation calculus, including
conditions at the wall. Painting is compatible with the latter;
in fact we have agreement with the painted fields (on a whole band,
and including the germs we need). Thus we use the Echo solver
estimates there; for estimates over the whole domain we paste
with the direct methods of `Notes` in the center.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Chorus

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Setting
open ZoomCalc Wave Wave.Lab Echo Hear Scope

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R]
variable {S : Scope X} {m r : K} {j v w : ℝ}
variable (s : Setting S m j)
variable {g h f : X → LabTen} {n : ℕ} {a : X}

/-! ## Shells

A lyric is smooth through each shell: just restrict the
weighted field to it (we can divide out the weights since
we keep a positive inner radius).
-/

variable [HearTheory] [ArcTheory] [KmanTheory] [GenericTheory]
include s

theorem smooth_field {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
    {u : X → TField A} (hu : S.FieldOK m j v u) (ha : a ∈ S.F.dom)
    (hr : ToneSpan m r) :
    SmoothZ (Function.uncurry (u a)) (Set.univ ×ˢ shell r 1) := by
  have h := hu.eval s.valid s.mass a ha
  have hp := s.valid.range a ha
  rcases s.mass with rfl | rfl
  · refine ⟨_, (h.regularZ hp).mono ?_⟩
    intro x hx
    exact ⟨hx.1, HearWork.field_thru _ _ (hr.shell_subset hx.2)⟩
  · exact h.front_soft hp hr.radii.1

omit s [HearTheory] [ArcTheory] [KmanTheory] [GenericTheory] in
private theorem near_width (hr : ToneSpan m r) :
    ∃ d : ℝ, ∀ x ∈ shell r 1, ∃ q, ∀ y ∈ kBall d x, ExactPrice q (rhoDisk y) := by
  obtain ⟨d, hd⟩ := exists_exact hr.radii.1.ne'
  refine ⟨d, fun x hx => ?_⟩
  obtain ⟨q, hq⟩ := exists_exact (hr.shell_subset hx).1.ne'
  have le : q ≤ d := by
    refine Price.le (hq.price.of_le hr.radii.1.le ?_) hd.low
    unfold rhoDisk
    linarith only [hx.1, hr.radii.1]
  refine ⟨q, fun y hy => ?_⟩
  have h : High d (y - x) := hy
  rw [show rhoDisk y = rhoDisk x + (rhoDisk y - rhoDisk x) by abel]
  exact hq.add (high_iff_valZ.mpr ((high_iff_valZ.mp
    ((HearWork.space_high h).mono le)).trans_le (HearWork.radius_diff y x)))

private theorem lyric_smooth (hf : S.Lyric m j n v f) (hr : ToneSpan m r)
    (ha : a ∈ S.F.dom) :
    SmoothZ (Function.uncurry (f a)) (Set.univ ×ˢ shell r 1) := by
  have h := s.smooth_field (FieldOK.rho s.valid s.mass) ha hr
  obtain ⟨d, hd⟩ := near_width hr
  obtain ⟨p, le, hp⟩ := h.exists_regularZ_ge d
  have hi : SmoothZ (fun x : Phase × KV 4 => (rhoDisk x.2)⁻¹ ^ n) (Set.univ ×ˢ shell r 1) := by
    refine ⟨p, (hp.inv_of_ball ?_).pow n⟩
    intro x hx
    obtain ⟨q, hq⟩ := hd x.2 hx.2
    exact ⟨q, fun y hy => hq _ (High.mono (mem_kBall_prod.mp hy).2 le)⟩
  refine (hi.smul (s.smooth_field hf.field ha hr)).congr (r := d) ?_
  rintro y ⟨x, hx, hy⟩
  obtain ⟨q, hq⟩ := hd x.2 hx.2
  simp only [Function.uncurry, pitch, inv_pow]
  exact inv_smul_smul₀ (pow_ne_zero _ (hq _ (mem_kBall_prod.mp hy).2).ne_zero) _

theorem output (hf : S.Lyric m j n v f) (hr : ToneSpan m r)
    (a) (ha : a ∈ S.F.dom) :
    Output r (f a) := by
  have he := hf.field.eval s.valid s.mass a ha
  have hu := HearWork.closed_per (s.valid.range a ha) he
  have eq {x y θ ψ} (hx : x ∈ shell r 1) (hy : rhoDisk y = rhoDisk x)
      (h : pitch n f a θ y = pitch n f a ψ x) :
      f a θ y = f a ψ x := by
    simp only [pitch, hy] at h
    exact smul_right_injective _ (pow_ne_zero _ (hr.shell_subset hx).1.ne') h
  have t (y : KV 3) (u t) : rhoDisk (ktx u y) = rhoDisk (ktx t y) := by
    simp only [rhoDisk, HearWork.spatial]
  exact {
    smooth := s.lyric_smooth hf hr ha
    symm θ x hx := hf.symm a ha θ x (hr.shell_subset hx)
    invt θ u y hx := hf.invt a ha θ u y (hr.shell_subset hx)
    deck θ u y hx := eq hx (t ..) (he.deck θ u y (hr.shell_subset hx))
    phase x hx θ k hk := eq hx rfl (hu.phase x (hr.shell_subset hx) θ k hk)
    time θ u y hx k hk := eq hx (t ..) (hu.time θ u y (hr.shell_subset hx) k hk)
  }

/-! ### Radial collars -/

section
omit s [HearTheory] [ArcTheory] [KmanTheory] [GenericTheory] [Loom]
variable {x : KV 4}

theorem z_lower (x : KV 4) : 1 - krad (space x) ≤ kZ x := by
  have hp := krad_nonneg (space x)
  rw [kZ, KSph.factor, ← krad_sq]
  generalize krad (space x) = u at *
  have hi : 0 < 1 + u ^ 2 := by positivity
  rw [le_sub_iff_add_le, le_div_iff₀ hi]
  linarith only [mul_nonneg hp (sq_nonneg (1 - u))]

variable {t : Strip} {k : ℝ}

theorem shell_collar (ht : t.OK k) (hr : r < 1) :
    ∃ u ∈ Set.Ioo r 1, ∀ x ∈ shell u 1, t.Collar x := by
  have : lipRadius k < 1 := sub_lt_self _ (mon_pos _)
  obtain ⟨u, l, h⟩ := exists_between (max_lt hr this)
  exact ⟨u, ⟨(le_max_left ..).trans_lt l, h⟩, fun _ hx =>
    ht.lip_collar ⟨((le_max_right ..).trans l.le).trans hx.1, hx.2⟩⟩

theorem collar_radius (ht : t.OK k) (hc : t.Collar x) :
    1 ≤ rhoDisk x := by
  have h := High.mul_price hc (ht.price (x 0 - K.pi / 2))
  rw [div_mul_cancel₀ _ (ht.pos _).ne'] at h
  have hz := h.mono (show (0 : ℝ) ≤ 1.2 + 3 * Jj by positivity)
  have hz' := hz.mul_price (Price.ofNat 2)
  rw [zero_add] at hz'
  have hz'' := hz'.abs_lt ExactPrice.one.low
  rw [abs_one] at hz''
  unfold rhoDisk
  linarith only [(le_abs_self ..).trans_lt hz'', z_lower x]

end

omit s [HearTheory] [ArcTheory] [KmanTheory] [GenericTheory] in
theorem fit_shell {t : Strip} {k : ℝ} {σ : Speed} {u : LabTen}
    (ht : t.OK k) (hp : 0 < 1 + σ.d0) (hr : 0 ≤ r ∧ r < 1)
    (hu : Output r u)
    (rad : ∀ θ x, x ∈ shell r 1 → t.Collar x → FG.RadialVar (u θ) x)
    (co : coef 1 u = 0)
    (atf : ATFW (Lab.dDrive σ u))
    (odd : OddW (Lab.dDrive σ u)) :
    FitH σ r u := {
  hu with
  radii := hr
  pos := hp
  radial := by
    obtain ⟨v, hv, h⟩ := shell_collar ht hr.2
    exact ⟨v, hv, fun θ x hx => rad θ x ⟨hv.1.le.trans hx.1, hx.2⟩ (h x hx)⟩
  coef1 := co
  atf := atf
  odd := odd
}

omit [HearTheory] [ArcTheory] [KmanTheory] [GenericTheory] in
theorem strip_ok (ha : a ∈ S.F.dom) : (S.F.strip a).OK S.F.k :=
  (s.valid.family.plan a ha).strip

theorem fit_line (hf : S.Line m j n v f) (hr : ToneSpan m r)
    (a) (ha : a ∈ S.F.dom) :
    FitH (S.σ a) r (f a) :=
  fit_shell (s.strip_ok ha) (s.d0_pos a ha) ⟨hr.radii.1.le, hr.radii.2⟩
    (s.output hf.toLyric hr a ha)
    (fun θ x hx => hf.radial a ha θ x (hr.shell_subset hx))
    (hf.coef1 a ha) (hf.atf a ha) (hf.odd a ha)

theorem fit_gate (hf : S.Line m j n v f) (ha : a ∈ S.F.dom) :
    FitH (S.σ a) gate (f a) :=
  s.fit_line hf s.gate_span a ha

variable [LinearTheory]

theorem fit_song (hg : S.Song m j w g) (hk : S.OnKey m g) (hr : ToneSpan m r)
    (a) (ha : a ∈ S.F.dom) :
    FitG (S.σ a) r (g a) := by
  have hb : FitG (S.σ a) r (S.bg a) :=
    bg_fit (s.d0_pos a ha) hr.radii.1.le hr.radii.2
  have eq : S.bg a + (g - S.bg) a = g a := add_sub_cancel ..
  rw [← eq]
  refine hb.add_var (s.fit_line hg.line hr a ha) ?_ ?_
  · rw [eq]
    exact fun θ x hx => song_nonsing hg a ha θ x (hr.shell_subset hx)
  · rw [eq]
    exact hk r hr a ha

/-! ### Addition and scalar multiples -/

omit s [HearTheory] [ArcTheory] [KmanTheory] [GenericTheory] [LinearTheory] in
private theorem make_line (hf : S.Lyric m j n v f)
    (h : ∀ a ∈ S.F.dom, FitH (S.σ a) gate (f a))
    (rad : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → (S.F.strip a).Collar x →
      FG.RadialVar (f a θ) x) :
    S.Line m j n v f where
  toLyric := hf
  radial := rad
  coef1 a ha := (h a ha).coef1
  atf a ha := (h a ha).atf
  odd a ha := (h a ha).odd

theorem add_line (hf : S.Line m j n v f) (hh : S.Line m j n v h) :
    S.Line m j n v (f + h) := by
  refine make_line (s.add_lyric hf.toLyric hh.toLyric)
    (fun a ha => (s.fit_gate hf ha).add (s.fit_gate hh ha)) ?_
  intro a ha θ x hx hc
  simp only [FG.RadialVar, Pi.add_apply, Matrix.add_mulVec]
  rw [hf.radial a ha θ x hx hc, hh.radial a ha θ x hx hc, add_zero]

theorem smul_line {c : K} (hf : S.Line m j n v f) (hc : Price w c) :
    S.Line m j n (w + v) (c • f) := by
  refine make_line (s.smul_lyric hf.toLyric hc)
    (fun a ha => (s.fit_gate hf ha).smul c) ?_
  intro a ha θ x hx h
  simp only [FG.RadialVar, Pi.smul_apply, Matrix.smul_mulVec]
  rw [hf.radial a ha θ x hx h, smul_zero]

theorem add_hold (hf : S.Hold m j n v g f) (hh : S.Hold m j n v g h) :
    S.Hold m j n v g (f + h) where
  toLine := s.add_line hf.toLine hh.toLine
  clean a ha := (hf.clean a ha).add (hh.clean a ha)
    (s.fit_gate hf.toLine ha) (s.fit_gate hh.toLine ha)

theorem smul_hold {c : K} (hf : S.Hold m j n v g f) (hc : Price w c) :
    S.Hold m j n (w + v) g (c • f) where
  toLine := s.smul_line hf.toLine hc
  clean a ha := (hf.clean a ha).smul (s.fit_gate hf.toLine ha) c

end Setting
end

section

open ZoomCalc Wave Wave.Lab Echo Hear Scope

variable [Request] [Design] [Block] [Loom]

/-! ## Keeping the same wall jets -/

/-- Matching wall germs along sampled orbits for the speed σ. -/
def Unison (σ : Speed) (g g' : LabTen) : Prop :=
  ∀ θ t (v : KS2), MatchAt σ.ν θ (ktx t v.1) σ.ν θ (ktx t v.1) g g'

namespace Unison

variable {σ : Speed} {g g' h h' : LabTen}

theorem refl (σ g) : Unison σ g g := fun _ _ _ => match_refl ..

variable (u : Unison σ g g')
include u

theorem coef (n) : Lab.coef n g = Lab.coef n g' := by
  funext θ x
  exact (u θ x.1 x.2).coef n

theorem dDrive : Lab.dDrive σ g = Lab.dDrive σ g' := by
  simp only [Lab.dDrive, u.coef]

theorem drive : Lab.drive σ g = Lab.drive σ g' := by
  funext θ x
  simp only [Lab.drive, u.dDrive]

theorem mom : Lab.mom σ g = Lab.mom σ g' := by
  simp only [Lab.mom, u.dDrive, u.coef]

theorem dmom (l : Unison σ h h') : Lab.dmom σ g h = Lab.dmom σ g' h' := by
  simp only [Lab.dmom, u.dDrive, u.coef, l.dDrive, l.coef]

theorem slide (θ t) (v : KS2) :
    Slide (Collar.put t v.1) (Collar.put t v.1) (stamp σ.ν g θ) (stamp σ.ν g' θ) := by
  have h := (u (θ + t • σ.ν) t v).slide
  rw [ktx_zero, add_sub_cancel_right] at h
  exact h

variable [Cal.ZoomTheory] [Collar.Theory]

theorem clean : Clean σ.ν g ↔ Clean σ.ν g' :=
  forall₃_congr fun θ t v => (u.slide θ t v).clean v.2

theorem cleanVar (l : Unison σ h h') : CleanVar σ.ν g h ↔ CleanVar σ.ν g' h' :=
  forall₃_congr fun θ t v => (u.slide θ t v).cleanVar (l.slide ..) v.2

theorem snap (s) :
    Echo.snap s σ g - g = Echo.snap s σ g' - g' := by
  have h₂ : fix2 σ.ν g = fix2 σ.ν g' :=
    funext fun θ => funext fun x => (u.slide _ x.1 x.2).fix2 x.2.2
  have h₃ : fix3 σ.ν g = fix3 σ.ν g' :=
    funext fun θ => funext fun x => (u.slide _ x.1 x.2).fix3
  simp only [Echo.snap, h₂, h₃, add_assoc, add_sub_cancel_left]

theorem dsnap (l : Unison σ h h') (s) :
    Echo.dsnap s σ g h - h = Echo.dsnap s σ g' h' - h' := by
  have h₂ : dFix2 σ.ν g h = dFix2 σ.ν g' h' :=
    funext fun θ => funext fun x => (u.slide _ x.1 x.2).dFix2 (l.slide ..) x.2.2
  have h₃ : dFix3 σ.ν g h = dFix3 σ.ν g' h' :=
    funext fun θ => funext fun x => (u.slide _ x.1 x.2).dFix3 (l.slide ..)
  simp only [Echo.dsnap, h₂, h₃, add_assoc, add_sub_cancel_left]

end Unison

namespace Setting

variable {X R : Type} [Reps X R]
variable {S : Scope X} {m : K} {j : ℝ} {a : X} {s : Setting S m j}

/-- Agreement on the outer band, with sampled germs. -/
def Cover {A : Type} (_ : Setting S m j) (f h : X → TField A) : Prop :=
  ∀ a ∈ S.F.dom, Dry S j a (f a) (h a)

/-- Agreement on all good parameters. -/
abbrev Same {A : Type} (_ : Setting S m j) (f h : X → A) : Prop :=
  ∀ a ∈ S.F.dom, f a = h a

theorem one_band (s : Setting S m j) (ha : a ∈ S.F.dom) {x}
    (hx : 1 ≤ rhoDisk x) : 1 ≤ xRat (S.F.strip a) j x := by
  have hr := s.valid.range a ha
  have h := (HearWork.high_b hr (x 0)).abs_lt ExactPrice.one.low
  rw [abs_one] at h
  have hp : 0 < b (S.F.strip a) j (x 0) := HearWork.b_pos hr (x 0)
  rw [xRat, le_div_iff₀ hp, one_mul]
  exact ((le_abs_self _).trans h.le).trans hx

namespace Cover

variable {A : Type} {f f' g g' : X → TField A}

theorem of_same (h : s.Same f f') : s.Cover f f' := by
  intro a ha
  rw [h a ha]
  exact Dry.refl _

theorem refl (f : X → TField A) : s.Cover f f := of_same fun _ _ => rfl

theorem add [Add A] (hf : s.Cover f f') (hg : s.Cover g g') :
    s.Cover (f + g) (f' + g') :=
  fun a ha => Dry.add (hf a ha) (hg a ha)

theorem sub [Sub A] (hf : s.Cover f f') (hg : s.Cover g g') :
    s.Cover (f - g) (f' - g') :=
  fun a ha _ hx θ => (hf a ha hx θ).map₂ (hg a ha hx θ) (· - ·)

theorem margin [Prices A] {e} (hf : s.Cover f f')
    (hp : ∀ a ∈ S.F.dom, PriceT e (f a)) :
    S.Margin m j 1 e f' := by
  intro a ha θ x hx hX
  rw [← (hf a ha hX θ).eq]
  exact hp a ha θ x hx.2.2

private theorem also [AddGroup A] (hf : s.Cover f f')
    (hg : s.Same (g - f) (g' - f')) :
    s.Cover g g' := by
  simpa only [sub_add_cancel] using (of_same hg).add hf

variable {g g' h h' : X → LabTen} (u : s.Cover g g')
include u

theorem unison (ha : a ∈ S.F.dom) : Unison (S.σ a) (g a) (g' a) := by
  intro θ t v
  refine u a ha (s.one_band ha ?_) θ
  unfold rhoDisk
  linarith only [(shell_wall le_rfl t v).1]

theorem dDrive : s.Same (S.dDrive g) (S.dDrive g') :=
  fun _ ha => (u.unison ha).dDrive

theorem drive : s.Same (S.drive g) (S.drive g') :=
  fun _ ha => (u.unison ha).drive

theorem mom : s.Same (S.mom g) (S.mom g') :=
  fun _ ha => (u.unison ha).mom

theorem dmom (l : s.Cover h h') : s.Same (S.dmom g h) (S.dmom g' h') :=
  fun _ ha => (u.unison ha).dmom (l.unison ha)

theorem res : s.Cover (S.res g) (S.res g') :=
  fun a ha _ hx θ => (u a ha hx θ).res

theorem linRes (l : s.Cover h h') : s.Cover (S.linRes g h) (S.linRes g' h') :=
  fun a ha _ hx θ => (u a ha hx θ).linRes (l a ha hx θ)

theorem divB (l : s.Cover h h') : s.Cover (S.divB g h) (S.divB g' h') :=
  fun a ha _ hx θ => (u a ha hx θ).divB (l a ha hx θ)

variable [Cal.ZoomTheory] [Collar.Theory]

theorem onTune : S.OnTune g ↔ S.OnTune g' :=
  forall₂_congr fun _ ha => (u.unison ha).clean

theorem cleanVar (l : s.Cover h h') (ha : a ∈ S.F.dom) :
    CleanVar (S.σ a).ν (g a) (h a) ↔ CleanVar (S.σ a).ν (g' a) (h' a) :=
  (u.unison ha).cleanVar (l.unison ha)

theorem same_snap : s.Same (S.snap g - g) (S.snap g' - g') :=
  fun _ ha => (u.unison ha).snap _

theorem same_dsnap (l : s.Cover h h') :
    s.Same (S.dsnap g h - h) (S.dsnap g' h' - h') :=
  fun _ ha => (u.unison ha).dsnap (l.unison ha) _

theorem snap : s.Cover (S.snap g) (S.snap g') :=
  u.also u.same_snap

theorem dsnap (l : s.Cover h h') : s.Cover (S.dsnap g h) (S.dsnap g' h') :=
  l.also (u.same_dsnap l)

end Cover

variable (s)

theorem cover_paint (g : X → LabTen) : s.Cover (S.paint j g) g :=
  fun _ ha => s.dry_paint ha g

include s

theorem coef_paint (f : X → LabTen) : ∀ a ∈ S.F.dom, ∀ n,
    coef n (S.paint j f a) = coef n (f a) :=
  fun _ ha => ((s.cover_paint f).unison ha).coef

/-! ## Fields vanishing toward the wall -/

variable {g h : X → LabTen} {n : ℕ} {v : ℝ}
variable [HearTheory] [ArcTheory] [KmanTheory] [GenericTheory] [KShellTheory]

private theorem hush (hh : S.Lyric m j n v h) (ha : a ∈ S.F.dom)
    (hz : ∀ θ x, x ∈ fieldSet m → 1 ≤ rhoDisk x → h a θ x = 0) :
    Unison (S.σ a) (h a) 0 := by
  have hu := (s.output hh s.gate_span a ha).toSmoothT
  have hg := s.gate_span.radii
  let r := max gate (1 / 2)
  have e : gate ≤ r := le_max_left ..
  have l : r < 1 := max_lt hg.2 (by norm_num)
  have sub : shell r 1 ⊆ shell gate 1 := fun _ hx => ⟨e.trans hx.1, hx.2⟩
  have he : Synced Eq (h a) 0 r 1 := by
    refine synced_eq (hg.1.le.trans e) l (hu.mono sub) .zero ?_
    intro θ x hx
    refine hz θ x (s.gate_span.shell_subset (sub hx)) ?_
    unfold rhoDisk
    linarith only [(show _ ≤ r from le_max_right ..).trans hx.1]
  intro θ t v
  exact he.matchAt (Relation.eq _) rfl (shell_wall l.le t v)

variable [LinearTheory] [Cal.ZoomTheory] [Collar.Theory]

theorem child (hh : S.Lyric m j n v h)
    (hz : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → 1 ≤ rhoDisk x → h a θ x = 0)
    (g : X → LabTen) :
    S.Hold m j n v g h ∧ ∀ a ∈ S.F.dom, S.dmom g h a = 0 ∧ S.dDrive h a = 0 := by
  have u a ha := s.hush hh ha (hz a ha)
  have d a ha := (u a ha).dDrive.trans (dDrive_zero _)
  constructor
  · exact {
      hh with
      radial a ha θ x hx hc := by
        rw [FG.RadialVar, hz a ha θ x hx (collar_radius (s.strip_ok ha) hc),
          Matrix.zero_mulVec]
      coef1 a ha := ((u a ha).coef 1).trans (coef_linear 1).zero
      atf a ha := by rw [d a ha]; exact SignalW.zero.atf
      odd a ha := by rw [d a ha]; exact SignalW.zero.odd
      clean a ha :=
        ((Unison.refl _ _).cleanVar (u a ha)).mpr (clean_zero _ _)
    }
  · intro a ha
    exact ⟨((Unison.refl _ _).dmom (u a ha)).trans (dmom_linear _ _).zero, d a ha⟩

end Setting
end

section
namespace Setting
open ZoomCalc Wave Wave.Lab Echo Hear Scope

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R]
variable {S : Scope X} {m r : K} {j v w : ℝ}
variable {s : Setting S m j}
variable {g h f : X → LabTen} {n : ℕ} {a : X}

/-! ## Working with painted fields -/

/-- Keep orbit agreement for the Echo solver interface. -/
def Harmony (_ : Setting S m j) (f : X → LabTen) : Prop :=
  ∀ ⦃a b r⦄, S.sync a b r → AgreeT r (f a) (f b) kTube

structure Stem (s : Setting S m j) (v : ℝ) (f : X → LabTen) : Prop where
  variation : (S.hot j).Variation S.σ v f
  harmony : s.Harmony f

structure Tune (s : Setting S m j) (w : ℝ) (g : X → LabTen) : Prop where
  metric : (S.hot j).Metric S.σ w g
  harmony : s.Harmony g

theorem Harmony.synced (p : s.Harmony g)
    (smooth : ∀ a ∈ S.F.dom, SmoothT (g a) (shell 0 1))
    {a b r} (h : S.sync a b r) :
    Synced r (g a) (g b) 0 1 :=
  have t := s.valid.sync h
  ⟨⟨le_rfl, zero_lt_one⟩, smooth a t.left, smooth b t.right, Trim.shell_full.symm ▸ p h⟩

theorem Harmony.add (p : s.Harmony f) (q : s.Harmony g) :
    s.Harmony (f + g) := by
  intro a b r h θ φ e x hx
  exact congrArg₂ (· + ·) (p h e hx) (q h e hx)

theorem Harmony.sub (p : s.Harmony f) (q : s.Harmony g) :
    s.Harmony (f - g) := by
  intro a b r h θ φ e x hx
  exact congrArg₂ (· - ·) (p h e hx) (q h e hx)

section

variable {b : X} {r : Phase → Phase → Prop} (p : S.sync a b r)
include p

theorem Stem.synced (hf : s.Stem v f) : Synced r (f a) (f b) 0 1 :=
  hf.harmony.synced (fun a ha => (hf.variation.ready a ha).toSmoothT) p

theorem Tune.synced (hg : s.Tune w g) : Synced r (g a) (g b) 0 1 :=
  hg.harmony.synced (fun a ha => (hg.metric.ready a ha).toSmoothT) p

end

theorem Stem.eval (p : s.Stem v f) (ha : a ∈ S.F.dom) :
    ((S.hot j).plan a).Variation S.F.k (S.σ a) v (f a) :=
  p.variation.eval a ha

theorem Tune.eval (p : s.Tune w g) (ha : a ∈ S.F.dom) :
    ((S.hot j).plan a).Metric S.F.k (S.σ a) w (g a) :=
  p.metric.eval a ha

theorem Stem.mono (p : s.Stem v f) (le : w ≤ v) : s.Stem w f :=
  ⟨p.variation.mono le, p.harmony⟩

theorem Tune.mono (p : s.Tune w g) (le : v ≤ w) : s.Tune v g :=
  ⟨p.metric.mono le, p.harmony⟩

theorem Stem.line [HearTheory] (p : s.Stem v f) : S.Line m j 0 v f :=
  s.line_of_variation p.variation (fun h => p.harmony h)

theorem Stem.reprice (p : s.Stem v f) (hp : ∀ a ∈ S.F.dom, PriceT w (f a)) :
    s.Stem w f :=
  ⟨⟨p.variation.ready, p.variation.bulk.reprice hp⟩, p.harmony⟩

section

variable [LinearTheory] [PhasePaletteTheory]

theorem Stem.sub (p : s.Stem v f) (q : s.Stem v h) : s.Stem v (f - h) :=
  ⟨p.variation.sub q.variation, p.harmony.sub q.harmony⟩

theorem Tune.sub (p : s.Tune w g) (q : s.Tune w f) : s.Stem w (g - f) :=
  ⟨p.metric.sub q.metric, p.harmony.sub q.harmony⟩

end

/-- Regular representative of a metric: paint just the deviation from bg. -/
def track (_ : Setting S m j) (g : X → LabTen) : X → LabTen :=
  S.bg + S.paint j (g - S.bg)

theorem cover_track (s : Setting S m j) (g : X → LabTen) : s.Cover (s.track g) g := by
  simpa only [track, add_sub_cancel] using (Cover.refl S.bg).add (s.cover_paint (g - S.bg))

theorem paint_sub (S : Scope X) (j) (g f : X → LabTen) :
    S.paint j (g - f) = S.paint j g - S.paint j f := by
  funext a θ x
  simp only [paint, Pi.sub_apply, smul_sub]

theorem track_sub (s : Setting S m j) (g f : X → LabTen) :
    s.track g - s.track f = S.paint j (g - f) := by
  rw [track, track, add_sub_add_left_eq_sub, ← paint_sub, sub_sub_sub_cancel_right]

variable [HearTheory]

section
variable (s)
include s

theorem stem_paint (hf : S.Line m j n v f) (le : n ≤ 4) :
    s.Stem (v - whisper S) (S.paint j f) := by
  have le' : n ≤ 7 := le.trans (by decide)
  have b := s.paint_bulk hf.field le'
  refine ⟨⟨fun a ha => ?_, b.bulk⟩, ?_⟩
  · have r := (s.paint_source hf.toLyric le').ready a ha
    have o : Output 0 (S.paint j f a) :=
      ⟨Trim.shell_full.symm ▸ (b.bulk.bulk a ha).smoothT,
        Trim.shell_full.symm ▸ r.symm, Trim.shell_full.symm ▸ r.deck,
        Trim.shell_full.symm ▸ r.invt⟩
    have p := s.strip_ok ha
    have u := (s.cover_paint f).unison ha
    have rad (θ x) (hx : x ∈ kTube) (hc : (S.F.strip a).Collar x) :
        FG.RadialVar (S.paint j f a θ) x := by
      have high := s.one_band ha (collar_radius p hc)
      rw [FG.RadialVar, paint_eq _ _ high]
      exact hf.radial a ha θ x (s.painted_region ha hx (le_trans (by norm_num) high)) hc
    exact ⟨fit_shell p (s.d0_pos a ha) ⟨le_rfl, zero_lt_one⟩ o
      (Trim.shell_full.symm ▸ rad)
      ((u.coef 1).trans (hf.coef1 a ha))
      (u.dDrive.symm ▸ hf.atf a ha)
      (u.dDrive.symm ▸ hf.odd a ha), rad⟩
  · intro a b' r h
    exact b.agree h

theorem paint_line (hf : S.Line m j n v f) (le : n ≤ 4) :
    (S.hot j).Variation S.σ (v - S.bend) (S.paint j f) :=
  (s.stem_paint hf le).variation.mono (sub_le_sub_left s.whisper_le v)

end

variable [SecNorm] [SolverOps] [SolverTheory]

theorem hot_solver (s : Setting S m j) : (S.hot j).Protocol S.σ :=
  s.strike.run_hot.solver

theorem protocol (s : Setting S m j) (ha : a ∈ S.F.dom) :
    ((S.hot j).plan a).Protocol S.F.k (S.σ a) :=
  (s.strike.run_hot.eval a ha).solver

theorem tune_track (s : Setting S m j) (hg : S.Song m j w g) (hw : toll S.F.k ≤ w) :
    s.Tune w (s.track g) := by
  have p := (s.stem_paint hg.line (by decide)).reprice (s.paint_price hg.outer)
  have b : s.Harmony S.bg := by intro _ _ _ h; exact s.bg_agree h
  exact ⟨s.hot_solver.metric_add (s.hot_solver.bg_metric w) p.variation (s.toll_pos.trans_le hw),
    b.add p.harmony⟩

end Setting
end

section
namespace Setting
open ZoomCalc Wave Wave.Lab Echo Hear Scope

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R]
variable {S : Scope X} {m r : K} {j v w : ℝ}
variable (s : Setting S m j)
variable {g h f : X → LabTen} {n : ℕ} {a : X}
include s

/-! ## Wall signals -/

theorem whisper_cost : whisper S + toll S.F.k ≤ S.bend := by
  unfold whisper toll bend
  linarith only [s.kpos]

variable [PhasePaletteTheory]

theorem hymn {u u' : X → WallTen} (e : s.Same u u') (p : (S.hot j).Signal v u)
    (h : ∀ {a b r}, S.sync a b r → AgreeW r (u a) (u b)) :
    S.Hymn v u' := by
  have l : ∀ a ∈ S.F.dom, SignalW (u' a) :=
    fun a ha => e a ha ▸ p.signal a ha
  refine ⟨⟨?_, fun a ha => (l a ha).deck, ?_⟩, l⟩
  · exact (face_hot.mp p.face).congr s.valid.family (fun a ha θ x => by rw [e a ha])
  · intro a b r hr
    have t := s.valid.sync hr
    rw [← e a t.left, ← e b t.right]
    exact h hr

variable [KShellTheory] [SecNorm] [SolverOps] [SolverTheory] [HearTheory]

theorem drive (hg : S.Song m j w g) (hw : toll S.F.k ≤ w) :
    S.Hymn w (S.drive g) := by
  have p := s.tune_track hg hw
  exact s.hymn (s.cover_track g).drive (s.hot_solver.drive p.metric)
    (fun h => (p.synced h).drive (s.valid.sync h).rel)

theorem mom (hg : S.Song m j w g) (hw : toll S.F.k ≤ w) :
    S.Hymn (w - toll S.F.k) (S.mom g) := by
  have p := s.tune_track hg hw
  exact s.hymn (s.cover_track g).mom (s.hot_solver.mom hw p.metric)
    (fun h => (p.synced h).mom (s.valid.sync h).rel)

theorem dDrive (hh : S.Line m j n v h) (le : n ≤ 4) :
    S.Hymn (v - S.bend) (S.dDrive h) := by
  have p := s.stem_paint hh le
  exact (s.hymn (s.cover_paint h).dDrive (s.hot_solver.dDrive p.variation)
    (fun l => (p.synced l).dDrive (s.valid.sync l).rel)).mono (sub_le_sub_left s.whisper_le v)

theorem dmom (hh : S.Line m j n v h) (le : n ≤ 4)
    (hg : S.Song m j (toll S.F.k) g) :
    S.Hymn (v - S.bend) (S.dmom g h) := by
  have p := s.tune_track hg le_rfl
  have q := s.stem_paint hh le
  have t : (S.hot j).Signal (v - whisper S - toll S.F.k)
      (S.dmom (s.track g) (S.paint j h)) :=
    s.hot_solver.dmom p.metric q.variation
  exact (s.hymn ((s.cover_track g).dmom (s.cover_paint h)) t
    (fun l => (p.synced l).dmom (s.valid.sync l).rel (q.synced l))).mono
    (by linarith only [s.whisper_cost])

end Setting
end

namespace Setting
open ZoomCalc Wave Wave.Lab Echo Hear Scope

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R]
variable {S : Scope X} {m r : K} {j v w : ℝ}
variable (s : Setting S m j)
variable {g h f : X → LabTen} {n : ℕ} {a : X}
variable [HearTheory]
include s

/-! ## Einstein equations: pasting

On the outer band, use the painted fields (and the echo estimates).
On the mantle the wall depth stays a unit, so the residual has the
cost of the undivided equations (`Notes`).
-/

theorem lyric_source (hf : (S.hot j).Source v f) (hp : s.Harmony f) :
    S.Lyric m j 0 v f where
  field := by
    rw [pitch_zero]
    exact FieldOK.bulk s.valid s.mass
      ⟨hf.bulk, fun a ha => (hf.ready a ha).deck, fun t => hp t⟩
  symm a ha θ x hx := (hf.ready a ha).symm θ x hx.2.2
  invt a ha θ t y hx := (hf.ready a ha).invt θ t y hx.2.2

theorem paste (u : s.Cover f g) (hf : (S.hot j).Source v f)
    (hp : s.Harmony f) (hm : S.Mantle m j v (pitch n g))
    (ho : ∀ r, ToneSpan m r → ∀ a ∈ S.F.dom, Output r (g a)) :
    S.Lyric m j n v g where
  field := by
    have h := (s.lyric_source hf hp).raise s.valid s.mass (Nat.zero_le n)
    refine FieldOK.paste s.valid s.mass hm h.field.crop ?_
    intro a ha θ x _ hX
    rw [Hear.crop, HearWork.mask_one ((show (1 : K) ≤ 2 by norm_num).trans hX), one_smul]
    rw [pitch, pitch, (u a ha (le_trans (by norm_num) hX) θ).eq]
  symm a ha θ x hx := by
    obtain ⟨r, hr, hx⟩ := s.span hx
    exact (ho r hr a ha).symm θ x hx
  invt a ha θ t y hx := by
    obtain ⟨r, hr, hx⟩ := s.span hx
    exact (ho r hr a ha).invt θ t y hx

variable [ArcTheory] [KmanTheory] [GenericTheory] [KShellTheory]
variable [SecNorm] [SolverOps] [SolverTheory] [LinearTheory] [DetuneTheory]
variable [Cal.ZoomTheory] [Collar.Theory] {q : ℝ}

theorem res (hg : S.Song m j (toll S.F.k) g) (hk : S.OnKey m g) (hc : S.OnTune g)
    (hq : 0 ≤ q) (hd : m ≠ 0 → S.w ≤ q) :
    S.Lyric m j 2 (-S.bend - 2 * q) (S.res g) := by
  have p := s.tune_track hg le_rfl
  have u := s.cover_track g
  have hot : (S.hot j).Source (toll S.F.k - toll S.F.k) (S.res (s.track g)) :=
    s.hot_solver.res le_rfl p.metric (u.onTune.mpr hc)
  refine s.paste u.res ?_ ?_ ?_ ?_
  · exact hot.mono (by unfold bend; linarith only [s.kpos, hq])
  · intro a b r h
    rw [← Trim.shell_full]
    exact (p.synced h).res (s.valid.sync h).rel
  · exact ((s.rate hq hd).res_mantle hg).mono
      (by unfold bend; linarith only [s.kpos])
  · exact fun r hr a ha =>
      DetuneTheory.output_res (s.fit_song hg hk hr a ha) (hc a ha)

theorem linRes (hh : S.Hold m j n v g h) (le : n ≤ 4)
    (hg : S.Song m j (toll S.F.k) g) (hk : S.OnKey m g) (hc : S.OnTune g)
    (hq : 0 ≤ q) (hd : m ≠ 0 → S.w ≤ q) :
    S.Lyric m j (n + 2) (v - S.bend - 2 * q) (S.linRes g h) := by
  have p := s.tune_track hg le_rfl
  have u := s.cover_track g
  have l := s.stem_paint hh.toLine le
  have y := s.cover_paint h
  have hot : (S.hot j).Source (v - whisper S - toll S.F.k)
      (S.linRes (s.track g) (S.paint j h)) :=
    s.hot_solver.linRes p.metric (u.onTune.mpr hc) l.variation
      (fun a ha => (u.cleanVar y ha).mpr (hh.clean a ha))
  refine s.paste (u.linRes y) ?_ ?_ ?_ ?_
  · exact hot.mono (by linarith only [s.whisper_cost, hq])
  · intro a b r t
    rw [← Trim.shell_full]
    exact (p.synced t).linRes (s.valid.sync t).rel (l.synced t)
  · exact ((s.rate hq hd).linRes_mantle hg hh.toLyric).mono
      (by unfold bend; linarith only [s.kpos])
  · exact fun r hr a ha =>
      DetuneTheory.output_linRes (s.fit_song hg hk hr a ha)
        (s.fit_line hh.toLine hr a ha) (hc a ha) (hh.clean a ha)

end Setting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Chorus
