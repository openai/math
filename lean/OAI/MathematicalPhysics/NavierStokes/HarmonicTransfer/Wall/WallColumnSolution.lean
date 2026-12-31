module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.GreenBuild.ColumnGreenOperatorOnLowPackets
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IZ
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wall

open Analysis.AsymptoticField Packet Set
open scoped FastPack Pointwise

namespace GreenBuild

variable [Scale]

variable {s : Region} {r : ℝ} {w : Width} {f x : Skt}

lemma weaken {t} (h : Bound x s r) (hle : r ≤ t) : Bound x s t := h.mono ⟨hle, hle, hle⟩

lemma pale (h : Good w x) (hb : Bound x univ r) : Pale w x r := ⟨hb, h.macro, h.real⟩

section
variable [KPop] [DPop]

structure Answer (w : Width) (f x : Skt) : Prop extends Response w x where
  pane2 : Bound (dz (dz (pane x))) univ (hrad (-3.97))
  curve : Bound (bend x) univ (hrad 0.03)
  curve_far : Bound (bend x) Far (prad (-0.05))
  far : Bound (dt (dt x)) Far (prad (-0.01))
  residual : Bound (f - column x) univ (hrad (-2))
  residual_mid : Bound (f - column x) Mid 0

end

/-! ## High-label spatial inverse -/

def spatial (w : Width) := unred w ∘ iz w ∘ iz w ∘ unred w

section
open IZ (iz_macro unred_macro)

lemma spatial_good (h : Good w f) : Good w (spatial w f) :=
  IZ.unred_good w (IZ.iz_good w (IZ.iz_good w (IZ.unred_good w h)))

lemma spatial_rig : RigOn (spatial w) {f | Macro w f} := by
  refine (IZ.rig_unred w).comp ((IZ.rig_iz w).comp
    ((IZ.rig_iz w).comp (IZ.rig_unred w) ?_) ?_) ?_
  · exact fun _ h => unred_macro w h
  · exact fun _ h => iz_macro w (unred_macro w h)
  · exact fun _ h => iz_macro w (iz_macro w (unred_macro w h))

lemma spatial_bound (h : Macro w f) (hb : Bound f univ r) :
    Bound (spatial w f) univ r := by
  have h₁ := unred_macro w h
  have h₂ := iz_macro w h₁
  rintro ⟨t, z⟩ ha _ i
  exact IZ.line_unred (iz_macro w h₂) i ha.1 (IZ.line_iz h₂ i ha.1 (IZ.line_iz h₁ i ha.1
    (IZ.line_unred h i ha.1 (fun y => hb (t, y) ⟨ha.1, trivial⟩ trivial i)))) z

lemma part_high (h : ∀ i, w.κ i = 0 → f i = 0) :
    f.part (fun i => w.κ i ≠ 0) = f := by
  classical
  refine Pack.ext fun i => ?_
  by_cases hi : w.κ i = 0
  · simp [hi, h i hi]
  · simp [hi]

lemma spatial_eq (h : Macro w f) :
    red (dz (dz (red (spatial w f)))) = f.part (fun i => w.κ i ≠ 0) := by
  have h₁ := unred_macro w h
  have h₂ := iz_macro w h₁
  simp only [spatial, Function.comp_apply]
  rw [IZ.red_unred (iz_macro w h₂), part_high (fun _ => IZ.iz_zero _), IZ.dz_iz h₂,
    part_high (fun _ => IZ.iz_zero _), IZ.dz_iz h₁, part_high (fun _ => IZ.unred_zero _),
    IZ.red_unred h]

lemma spatial_mid (h : Good w f) :
    Bound (dt (dt (spatial w f))) Mid 0 := by
  intro a ha hm i
  rw [Cost.eval_const, mul_zero, norm_le_zero_iff]
  by_contra hn
  have hi := ((spatial_good h).macro.core.pd _ |>.pd _).κ_far ha
    (lt_trans (by tfast) hm) hn
  have hx : spatial w f i = 0 := IZ.unred_zero _ hi
  exact hn (by simp [dt, pd_apply, hx])

end

/-! ## Outer-region gain -/

lemma far_sub_mid : (Far : Region) ⊆ Mid :=
  fun _ h => lt_trans (by tfast : hrad 0.25 < prad 0.1) h

lemma outer_dz (h : Pale w x r) : Bound (dz x) Far (prad (-0.09) * r) := by
  intro a ha hf
  have hw : prad 0.1 ≤ w.zFar := by cases w <;> tfast
  have hl : prad 0.1 ≤ min w.zFar (max 1 ‖Frame.z a‖) :=
    le_min hw (le_max_of_le_right (le_of_lt hf))
  have hr : zRate w (Frame.z a) ≤ prad (-0.09) := by
    unfold zRate
    exact (min_le_right ..).trans ((div_le_div₀ (norm_nonneg _) (w.zNum_le _)
      (Real.exp_pos _) hl).trans (by tfast))
  exact (h.bound.restrict (subset_univ _)).dz_rate_far h.macro (lt_trans (by tfast) hf) hr
    a ha (mem_zPatch.mpr (.refl _ _))

lemma scale (c : 𝓡) (h : Bound x s r) : Bound (c • x) s (‖c‖ * r) := h.smul c

/-! ## Normalization -/

variable [KPop] [DPop] [BankPopBounds]

lemma mass_norm (x : Skt) : mass x = normalize (MW • 1) x := by
  rw [normalize, smul_mul_assoc, one_mul]
  refine Pack.ext fun i => ?_
  rw [mass_apply, symbol, Pack.sub_apply, Pack.smul_apply, Pack.smul_apply,
    mean_apply, am_apply]
  split
  · rw [Label.am_eq_zero.mpr ‹_›, zero_smul, smul_zero, sub_zero, algebraMap_smul]
  · rw [neg_smul, mul_smul, algebraMap_smul, smul_zero, zero_sub]

lemma mass_imass (x : Skt) : mass (imass x) = x :=
  Pack.ext fun i => smul_inv_smul₀
    (norm_ne_zero_iff.mp (by rw [norm_symbol]; exact one_ne_zero : ‖symbol i‖ ≠ 0)) (x i)

lemma mass_good (h : Good w x) : Good w (mass x) := h.scale _ star_symbol

lemma imass_good (h : Good w x) : Good w (imass x) :=
  h.scale _ (fun i => by simp only [star_inv₀, star_symbol])

lemma mass_iff : Bound (mass x) s r ↔ Bound x s r := by
  simp only [Bound, WOver, WAt, mass_apply,
    TrigonometricField.smul_apply, norm_smul, norm_symbol, one_mul]

lemma imass_bound (h : Bound x s r) : Bound (imass x) s r := mass_iff.mp (by rwa [mass_imass])

def bendL : Skt →L[𝓒] Skt :=
  coeff • (red.comp (dz.comp (dz.comp red)))

def col : Skt →L[𝓒] Skt :=
  dt.comp dt - mass.comp bendL

lemma col_eq (x : Skt) : col x = column x := by
  rw [column, ← mass_norm]
  rfl

/-! ## High solver -/

def rhs : Skt →L[𝓒] Skt := (-coeff⁻¹) • imass
def upper (w : Width) := spatial w ∘ rhs

lemma rhs_good (h : Good w f) : Good w (rhs f) := (imass_good h).smul _

lemma upper_rig : RigOn (upper w) {f | Input w f} :=
  spatial_rig.comp (rigOn_cclm rhs) fun _ h => (rhs_good h.good).macro

lemma upper_good (h : Good w f) : Good w (upper w f) := spatial_good (rhs_good h)

lemma upper_bound (h : Input w f) : Bound (upper w f) univ (hrad (-3.98)) :=
  spatial_bound (rhs_good h.good).macro
    (weaken (scale (-coeff⁻¹) (imass_bound h.size)) (by rw [norm_neg, norm_inv, norm_coeff]; tfast))

lemma bending_rhs (f : Skt) : mass (coeff • rhs f) = -f := by
  change mass (coeff • (-coeff⁻¹) • imass f) = -f
  rw [neg_smul, smul_neg, smul_inv_smul₀ coeff_ne, map_neg, mass_imass]

lemma upper_eq (h : Good w f) :
    mass (bend (upper w f)) = lowProj w f - f := by
  change mass (bend (spatial w (rhs f))) = _
  rw [bend, spatial_eq (rhs_good h).macro]
  classical
  refine Pack.ext fun i => ?_
  rw [mass_apply, Pack.smul_apply, Pack.part_apply, Pack.sub_apply]
  have q : lowProj w f i = if w.κ i = 0 then f i else 0 := Pack.part_apply ..
  simp only [q, Ne, ite_not]
  split
  · simp
  · rw [zero_sub]
    exact DFunLike.congr_fun (bending_rhs f) i

/-! ## Composite predictor -/

lemma bend_far (hx : Pale w x (hrad (-0.04))) :
    Bound (bend x) Far (prad (-0.05)) := by
  have h := outer_dz hx.red.dz.red
  rw [show dz (red (dz (red x))) = red (dz (dz (red x))) from pd_red ..] at h
  exact weaken (scale coeff h) (by rw [norm_coeff]; tfast)

lemma pane_dz2 (hb : Bound (bend x) univ (hrad 0.03)) :
    Bound (dz (dz (pane x))) univ (hrad (-3.97)) := by
  have e : dz (dz (pane x)) = coeff⁻¹ • pane (bend x) := by
    rw [bend, ContinuousLinearMap.map_smul_of_tower, inv_smul_smul₀ coeff_ne, pane_red]
    simp only [dz, ← pd_pane, pane_red]
  rw [e]
  exact weaken (scale _ hb.pane) (by rw [norm_inv, norm_coeff]; tfast)

/-- Combining low and high. The equation for bending force in terms of the
low acceleration is still exact. In Mid we can read this as an equation
for the full acceleration; in Far we can estimate that by direct bounds
on bending force and source. -/
lemma answer (hf : Input w f) :
    Answer w f (lower w f + upper w f) := by
  let l := lower w f
  have hl : Response w l := lower_response hf
  let u := upper w f
  have gu := upper_good hf.good
  have pl := pale hl.good hl.size
  have pu : Pale w u (hrad (-3.98)) := pale gu (upper_bound hf)
  have px : Pale w (l + u) (hrad (-0.04)) := (pl.add pu).mono (by tfast)

  have eq : mass (bend (l + u)) = dt (dt l) - f := by
    rw [show bend (l + u) = bend l + bend u from map_add bendL l u, map_add,
      lower_eq hf, upper_eq hf.good, sub_add_sub_cancel]
  have herr : f - column (l + u) = -dt (dt u) := by
    rw [column, ← mass_norm, map_add, map_add, eq]
    abel
  have hb : Bound (bend (l + u)) univ (hrad 0.03) := by
    rw [← mass_iff, eq]
    exact (weaken pl.dt.dt.bound (by tfast)).sub_same (weaken hf.size (by tfast))
  have hmid : Bound (dt (dt u)) Mid 0 := spatial_mid (rhs_good hf.good)
  have hm : w0 (l + u) = w0 l + w0 u := by simp only [w0, map_add]
  change Answer w f (l + u)
  refine
    { good := hl.good.add gu
      size := px.bound
      m0 := ?_
      m1 := ?_
      m2 := ?_
      pane_dry := ?_
      pane1 := ?_
      pane2 := pane_dz2 hb
      curve := hb
      curve_far := bend_far px
      far := ?_
      residual := ?_
      residual_mid := ?_ }
  · rw [hm]
    exact hl.m0.add_same (weaken pu.red.mean.bound (by tfast))
  · rw [hm, map_add]
    exact hl.m1.add_same (weaken pu.red.mean.dz.bound (by tfast))
  · rw [hm, map_add, map_add]
    exact hl.m2.add_same (weaken pu.red.mean.dz.dz.bound (by tfast))
  · intro hw
    rw [map_add]
    exact (hl.pane_dry hw).add_same (weaken pu.pane.bound (by tfast))
  · rw [map_add, map_add]
    exact hl.pane1.add_same (weaken pu.pane.dz.bound (by tfast))
  · rw [map_add, map_add, ← eq_sub_iff_add_eq.mp eq]
    exact ((weaken (mass_iff.mpr (bend_far px)) (by tfast)).add_same hf.far).add_same
      (weaken (hmid.restrict far_sub_mid) (by tfast))
  · rw [herr]
    exact weaken pu.dt.dt.bound.neg (by tfast)
  · rw [herr]
    exact hmid.neg

lemma single (w : Width) :
    ∃ G : Skt → Skt, RigOn G {f | Input w f} ∧ ∀ f, Input w f → Answer w f (G f) :=
  ⟨_, (rigOn_cclm (lower w)).add upper_rig, fun _ => answer⟩

/-! ## Assembling the two worlds -/

variable [Challenge]

/-- Assemble dry answer plus gap times difference answer. The latter is
ignored if wet and dry are actually the same world. -/
def blend (a d : Skt) : Duo Skt := fun i =>
  if i = .dry then a else a + duoGap • d

section
omit [KPop] [DPop] [BankPopBounds]
variable {a d : Skt}

def IsBlend (f : Duo Skt) (a d : Skt) := f = blend a d

lemma blend_self (f : Duo Skt) : IsBlend f (f .dry) (duoDiff f) := by
  funext i
  unfold blend
  split
  · subst i; rfl
  · rw [← wet_eq, i.dry_or_wet.resolve_left ‹_›]

variable {f₁ f₂ : Duo Skt}

lemma IsBlend.map (h : IsBlend f₁ a d) (L : Skt →L[𝓒] Skt) :
    IsBlend (fun i => L (f₁ i)) (L a) (L d) := by
  cases h
  funext i
  unfold blend
  split
  · rfl
  · rw [map_add, ContinuousLinearMap.map_smul_of_tower]

lemma IsBlend.sub (h : IsBlend f₁ a d) {b e} (k : IsBlend f₂ b e) :
    IsBlend (fun i => f₁ i - f₂ i) (a - b) (d - e) := by
  cases h
  cases k
  funext i
  unfold blend
  split
  · rfl
  · rw [smul_sub, add_sub_add_comm]

lemma blend_bound (ha : Bound a s r) (hd : Bound d s r) : DO (blend a d) s r where
  all i := by
    unfold blend
    split
    · exact ha
    · have h : Bound (duoGap • d) s r := by
        exact weaken (hd.smul_bound norm_duoGap_le) (one_mul r).le
      exact ha.add_same h
  diff := by
    simp only [duoDiff, blend, ↓reduceIte]
    split
    · rw [sub_self, smul_zero, ← sub_self a]
      exact ha.sub_same ha
    · rw [add_sub_cancel_left, inv_smul_smul₀ duoGap_ne]
      exact hd

lemma blend_good (ha : Good .narrow a) (hd : Good Challenge.goal d) (i : World) :
    Good i.width (blend a d i) := by
  unfold blend
  split
  · subst i; exact ha
  · rw [i.dry_or_wet.resolve_left ‹_›]
    exact ha.widen.add (hd.smul _)

lemma IsBlend.bound (h : IsBlend f₁ a d) (ha : Bound a s r) (hd : Bound d s r) :
    DO f₁ s r := h.symm ▸ blend_bound ha hd

end

omit [Challenge] [BankPopBounds] in
lemma bend_good (h : Good w x) : Good w (bend x) :=
  ((h.red.pd _).pd _).red.smul _

omit [Challenge] in
lemma column_good (h : Good w x) : Good w (column x) := by
  rw [column, ← mass_norm]
  exact ((h.pd _).pd _).sub (mass_good (bend_good h))

lemma assembled {a d : Skt} {f : Duo Skt} (hf : ForceOK f)
    (ha : Answer .narrow (f .dry) a) (hd : Answer Challenge.goal (duoDiff f) d) :
    Solution f (blend a d) := by
  have hg := blend_good ha.good hd.good
  have hm (i) := (hg i).red.mean
  have y : IsBlend (blend a d) a d := rfl
  have m := (y.map red).map mean
  have p := (y.map pane).map dz
  have b := y.map bendL
  have u : IsBlend (fun i => column (blend a d i)) (column a) (column d) := by
    simp only [← col_eq]
    exact y.map col
  have res := (blend_self f).sub u
  refine
    { size := ⟨blend_bound ha.size hd.size, hg⟩
      m0 := ⟨m.bound ha.m0 hd.m0, hm⟩
      m1 := ⟨(m.map dz).bound ha.m1 hd.m1, fun i => (hm i).pd _⟩
      m2 := ⟨((m.map dz).map dz).bound ha.m2 hd.m2, fun i => ((hm i).pd _).pd _⟩
      paneDry := by simpa [blend] using ha.pane_dry rfl
      pane1 := ⟨p.bound ha.pane1 hd.pane1, fun i => (hg i).pane.pd _⟩
      pane2 := ⟨(p.map dz).bound ha.pane2 hd.pane2,
        fun i => ((hg i).pane.pd _).pd _⟩
      bend := ⟨b.bound ha.curve hd.curve, fun i => bend_good (hg i)⟩
      bend_far := b.bound ha.curve_far hd.curve_far
      far := ((y.map dt).map dt).bound ha.far hd.far
      residual := ?_ }
  have mid := res.bound ha.residual_mid hd.residual_mid
  exact ⟨⟨res.bound ha.residual hd.residual,
    fun i => (hf.fits.good i).sub (column_good (hg i))⟩, mid, mid.restrict far_sub_mid⟩

-- Generalize `Skt` to keep the RigOn proof inexpensive.
omit [KPop] [DPop] [BankPopBounds] in
lemma blend_rig {V : Type} [NormedAddCommGroup V] [NormedSpace 𝓡 V]
    {a d : V → V} {A D : Set V} {S : Set (Duo V)}
    (ha : RigOn a A) (hd : RigOn d D)
    (hm : MapsTo (fun f => f .dry) S A) (hn : MapsTo duoDiff S D) :
    RigOn (fun f i => if i = World.dry then a (f .dry)
      else a (f .dry) + duoGap • d (duoDiff f)) S := by
  have ga : RigOn (fun f => a (f .dry)) S :=
    ha.comp (RigOn.id.apply World.dry) hm
  have gd : RigOn (fun f => d (duoDiff f)) S :=
    hd.comp (rigOn_clm (duoDiffL (X := V))) hn
  refine RigOn.pi fun i => ?_
  by_cases he : i = .dry
  · simpa [he] using ga
  · simpa [he] using ga.add ((RigOn.const duoGap).smul gd)

theorem exists_green : ∃ _ : Green, GreenLaw := by
  obtain ⟨G, gr, gs⟩ := single .narrow
  obtain ⟨H, hr, hs⟩ := single Challenge.goal
  have a {f : Duo Skt} (h : ForceOK f) : Input .narrow (f .dry) :=
    ⟨h.fits.good .dry, h.fits.bound.all _, h.mid.all _, h.far.all _⟩
  have d {f : Duo Skt} (h : ForceOK f) : Input Challenge.goal (duoDiff f) :=
    ⟨h.fits.good_diff, h.fits.bound.diff, h.mid.diff, h.far.diff⟩
  let : Green := ⟨fun f => blend (G (f .dry)) (H (duoDiff f))⟩
  refine ⟨inferInstance, ?_, fun {_} h =>
    assembled h (gs _ (a h)) (hs _ (d h))⟩
  exact blend_rig gr hr (fun _ => a) (fun _ => d)

end GreenBuild

public theorem greenStep :
    WStep (Challenge BankPopBounds)
      (Green : GreenLaw) := by
  filter_upwards
  intros
  exact GreenBuild.exists_green

end HarmonicTransfer.Wall

end

end OAI.MathematicalPhysics.NavierStokes
