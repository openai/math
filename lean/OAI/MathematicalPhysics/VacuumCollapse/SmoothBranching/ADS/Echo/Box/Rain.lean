module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Displace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Localize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Rephase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Small displacements

Towards the displacement homotopy (ADS qecho). Here: choose the geometric
maps and show their regularity.

Composition of two steps:

* Cartesian, mask supported near poles;
* polar double null, complementary mask.

Thus we get a uniform global regular displacement (including analytic
dependence in the comoving frame). Redundant independent noises are useful
here — everywhere the map is onto from the noise tile to the patch, since
at least one step can do this by itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Rain

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Rays Set

variable [Request] [Design] [Block]

variable [ElemTheory] [KGeom] [KPolarAPI] [ArcTheory]
  [ChartTheory] [StepTheory] [LocalTheory]

-- Keep uniform background theories in these implementation lemmas.

set_option linter.unusedSectionVars false

open Box.Region Features

/-! ## Two steps -/

abbrev tier : ℝ := 0.9

lemma positive : 0 < tier := by unfold tier; norm_num

abbrev Drop := K × K × Vec

section
variable (s : Strip) (x : KESU)

def snow (u : Patch) :=
  if white s x = 0 then x else cartMap s.L tier x (white s x • u)

/-- Encode longitudinal and angular increments. -/
def encode (w : Drop) : Patch :=
  (w.1, (w.2.1 - n x ⬝ᵥ w.2.2) • n x + w.2.2)

def water (w : Drop) :=
  if blue s x = 0 then x else polarMap s.L tier x (encode x (blue s x • w))

def fall (v : Noise) := water s (snow s x v.1) v.2

end

lemma free {A : Type} [Prices A] [SMul K A] [PriceSMul K A] {q : ℝ} {c : K} {u : A}
    (h : Price 0 c) (e : Price q u) : Price q (c • u) :=
  (h.smul e).mono (zero_add _).ge

variable {s : Strip} {x y : KESU} {k p q a r : ℝ} {u : Patch} {w : Drop} {v : Noise}

lemma pw : Price 0 (white s x) := Price.one.of_le (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)

lemma pb : Price 0 (blue s x) := Price.one.sub pw

lemma encode_price (x) (hw : Price q w) : Price q (encode x w) :=
  let e : Price q (n x ⬝ᵥ w.2.2) := ((price_n x).kdot hw.2.2).mono (zero_add _).ge
  ⟨hw.1, (((hw.2.1.sub e).smul (price_n x)).mono (add_zero _).ge).add hw.2.2⟩

lemma encode_zero (x) : encode x 0 = 0 := by simp [encode]

lemma encode_dot (hx : ¬ Core s.L x) (w) : n x ⬝ᵥ (encode x w).2 = w.2.1 := by
  rw [encode, dotProduct_add, dotProduct_smul, dot_n (s_ne hx), smul_eq_mul, mul_one, sub_add_cancel]

lemma encode_move (x w) :
    moveN (n x) (mon tier • (encode x w).2) = moveN (n x) (mon tier • w.2.2) := by
  rw [encode, smul_add, smul_smul, moveN_add]

def decode (x : KESU) (u : Patch) : Drop := (u.1, n x ⬝ᵥ u.2, u.2)

lemma encode_decode (x u) : encode x (decode x u) = u := by simp [encode, decode]

lemma snow_eq (hx : Pole s.L x a) (u) :
    snow s x u = cartMap s.L tier x (white s x • u) := by
  rw [snow]
  split
  next h => rw [h, zero_smul, (hx.sharp positive).lens.zero]
  rfl

section
variable (h : s.OK k)
include h

lemma water_eq (hx : ¬ Core s.L x) (w) :
    water s x w = polarMap s.L tier x (encode x (blue s x • w)) := by
  rw [water]
  split
  next e => rw [e, zero_smul, encode_zero, (polar_lens h.width positive hx).zero]
  rfl

lemma snow_adj (x) (hp : 0 < p) (hu : Price (p-tier) u) : Adj s.L p x (snow s x u) := by
  rw [snow]; split
  · exact .refl _
  next hx =>
    obtain ⟨_, h'⟩ := white_pole h hx
    exact (h'.sharp positive).push hp (free pw hu)

lemma water_adj (x) (hp : 0 < p) (hw : Price (p-tier) w) : Adj s.L p x (water s x w) := by
  rw [water]; split
  · exact .refl _
  next hx =>
    exact (polar h.width positive (blue_not_core hx)).out hp (encode_price _ (free pb hw))

lemma fall_adj (x) (hp : 0 < p) (hv : Price (p-tier) v) : Adj s.L p x (fall s x v) :=
  (snow_adj h x hp hv.1).trans h.width hp (water_adj h _ hp hv.2)

lemma fall_near (x) (hv : v ∈ disc (-tier) 0) : fall s x v ∈ near s.L x :=
  let ⟨_, hp, hv⟩ := big.mp hv
  ⟨_, hp, fall_adj h x hp hv⟩

lemma snow_zero (x) : snow s x 0 = x := by
  rw [snow, smul_zero]; split
  · rfl
  next hx =>
    obtain ⟨_, h'⟩ := white_pole h hx
    exact (h'.sharp positive).lens.zero

lemma water_zero (x) : water s x 0 = x := by
  rw [water, smul_zero, encode_zero]; split
  · rfl
  next hx => exact (polar_lens h.width positive (blue_not_core hx)).zero

lemma fall_zero (x) : fall s x 0 = x := by
  simp [fall, water_zero h, snow_zero h]

lemma onto (hp : 0 < p) (hy : Adj s.L p x y) : ∃ v, Price (p-tier) v ∧ fall s x v = y := by
  by_cases hw : Low 0 (white s x)
  · have e : ExactPrice 0 (white s x) := ⟨pw, hw⟩
    obtain ⟨_, h'⟩ := white_pole h e.ne_zero
    refine ⟨(_, 0), ⟨free (by simpa using e.inv.price) ((h'.sharp positive).pop hp hy), .zero⟩, ?_⟩
    dsimp [fall]
    rw [water_zero h, snow_eq h', smul_inv_smul₀ e.ne_zero]
    exact (h'.sharp positive).right ⟨_, hp, hy⟩
  have e : ExactPrice 0 (blue s x) := ExactPrice.one.also (by
    rw [blue, sub_sub_cancel_left]
    exact (not_low_iff.mp hw).neg)
  have hx := blue_not_core e.ne_zero
  have g := (polar h.width positive hx).sharp
  have m : Price (p-tier) (polarIn s.L tier x y) := g.pop hp hy
  have d : Price (p-tier) (decode x (polarIn s.L tier x y)) :=
    ⟨m.1, ((price_n x).kdot m.2).mono (zero_add _).ge, m.2⟩
  refine ⟨(0, _), ⟨.zero, free (by simpa using e.inv.price) d⟩, ?_⟩
  dsimp [fall]
  rw [snow_zero h, water_eq h hx, smul_inv_smul₀ e.ne_zero, encode_decode]
  exact g.right ⟨_, hp, hy⟩

end

/-- More explicit polar formula in terms of the three increments. -/
def longitudinal (w : Drop) : Dir → K
  | .plus => w.1
  | .minus => w.2.1

def addCo (s : Strip) (x : KESU) (w : Drop) (σ : Dir) :=
  co x σ + spanAt s.L tier (co x σ) * longitudinal w σ

lemma step (hx : ¬ Core s.L x) (w) :
    Frame.step s.L tier x false (encode x w) = addCo s x w := by
  funext σ
  cases σ
  · rfl
  · rw [Frame.step, Frame.code, encode_dot hx]; rfl

lemma water_formula (hx : Rays.s x ≠ 0) (w) :
    water s x w = Frame.write false (addCo s x (blue s x • w))
      (moveN (angle x).1 (mon tier • (blue s x • w).2.2)) := by
  rw [water]; split
  next hh =>
    have z : addCo s x 0 = co x := by
      funext σ; cases σ <;> simp [addCo, longitudinal]
    rw [hh, zero_smul, z, Prod.snd_zero, Prod.snd_zero, smul_zero, moveN_zero]
    exact (Frame.made false x).symm
  next e =>
    rw [angle_val hx, ←step (blue_not_core e), ←encode_move]
    rfl

lemma xyz_side {b c : K} (e : b < 0 ↔ c < 0) (u) :
    fromXYZ b u = fromXYZ c u := by simp only [fromXYZ, e]

lemma snow_input (hx : Pole s.L x a) (hu : u ∈ disc (-tier) 0) :
    High 0 (KS3.xyz x.2 + spanAt s.L tier x.1 • (white s x • u).2) :=
  let ⟨_, hp, hu⟩ := big.mp hu; hx.input (big.mpr ⟨_, hp, free pw hu⟩)

/-! ## Liftability -/
section
variable {X R : Type} [Reps X R] {U : Set X}

lemma liftsXYZ {z : X → K} {u : X → Vec} (hz : LiftsOn z U) (hu : LiftsOn u U)
    (m : ∀ i ∈ U, z i ≠ 0 ∧ High 0 (u i)) : LiftsOn (fun i => fromXYZ (z i) (u i)) U :=
  .glue₂ (.lt hz (.const 0)) (.lt (.const 0) hz) (fun i hi => lt_or_gt_of_ne (m i hi).1)
    (((XYZ.lifts (-1) hu (fun i hi => (m i hi).2)).mono (fun _ h => h.1)).congr
      fun _ hi => xyz_side (iff_of_true (by norm_num) hi.2) _)
    (((XYZ.lifts 0 hu (fun i hi => (m i hi).2)).mono (fun _ h => h.1)).congr
      fun _ hi => xyz_side (iff_of_false (lt_irrefl _) hi.2.asymm) _)

variable {S : X → Strip} (h : ∀ i ∈ U, (S i).OK k) (j : Strip.Joint S U)
include h j

lemma lifts_snow {x : X → KESU} {u} (hx : LiftsOn x U) (hu : LiftsOn u U)
    (mu : MapsTo u U (disc (-tier) 0)) :
    LiftsOn (fun i => snow (S i) (x i) (u i)) U := by
  have l := j.L.comp (LiftsOn.id.pair hx.fst) fun _ hi => hi
  change LiftsOn (fun i => (S i).L (x i).1) U at l
  apply LiftsOn.glue₂ (.lt (lifts_s hx) (l.div (.const 4) (by norm_num)))
    (.lt (l.div (.const 8) (by norm_num)) (lifts_s hx))
  · intro i hi
    refine or_iff_not_imp_right.mpr fun e => ?_
    linarith [(h i hi).pos (x i).1]
  · have t := (lifts_white hx l (fun i hi => ((h i hi).pos _).ne')).smul hu
    have span := (LiftsOn.const (mon tier)).mul l
    have xyz := tightZ_xyz.lifts_univ.comp hx.snd fun _ _ => mem_univ _
    have z := tightZ_kesu_z.lifts_univ.comp hx fun _ _ => mem_univ _
    refine (LiftsOn.pair ((hx.fst.add (span.mul t.fst)).mono fun _ h => h.1)
      (liftsXYZ (z.mono fun _ h => h.1)
        ((xyz.add (span.smul t.snd)).mono fun _ h => h.1) ?_)).congr ?_
    · intro i hi
      obtain ⟨_, hp⟩ := window_pole (h i hi.1) hi.2
      exact ⟨hp.height.ne_zero, snow_input hp (mu hi.1)⟩
    · intro i hi
      obtain ⟨_, hp⟩ := window_pole (h i hi.1) hi.2
      exact (snow_eq hp _).symm
  · exact (hx.mono fun _ h => h.1).congr fun i hi =>
      (ite_eq_left (not_ne_iff.mp (mt (white_small (h i hi.1)) hi.2.asymm))).symm

lemma lifts_water {x : X → KESU} {w} (hx : LiftsOn x U) (hw : LiftsOn w U) :
    LiftsOn (fun i => water (S i) (x i) (w i)) U := by
  have l := j.L.comp (LiftsOn.id.pair hx.fst) fun _ hi => hi
  change LiftsOn (fun i => (S i).L (x i).1) U at l
  have nz := fun i hi => ((h i hi).pos (x i).1).ne'
  apply LiftsOn.glue₂ (.ne (lifts_s hx) (.const 0)) (.highK ((lifts_s hx).div l nz) 0)
  · intro i _
    by_cases hi : Rays.s (x i) = 0
    · rw [hi, zero_div]; exact .inr .zero
    exact .inl hi
  · have d := ((LiftsOn.const 1).sub (lifts_white hx l nz)).smul hw
    have c (σ) : LiftsOn (fun i => addCo (S i) (x i) (blue (S i) (x i) • w i) σ) U := by
      have a := Frame.lifts_coord false hx σ
      refine a.add (((LiftsOn.const _).mul (j.L.comp (LiftsOn.id.pair a) fun _ hi => hi)).mul ?_)
      cases σ
      · exact d.fst
      · exact d.snd.fst
    refine (Frame.lifts_write false (b := fun i => addCo (S i) (x i) _)
      (fun σ => (c σ).mono fun _ h => h.1)
      (push_lifts (lifts_angle (hx.mono fun _ h => h.1) (fun _ h => h.2))
        (((LiftsOn.const (mon tier)).smul d.snd.snd).mono fun _ h => h.1))).congr ?_
    exact fun _ hi => (water_formula hi.2 _).symm
  · exact (hx.mono fun _ h => h.1).congr fun _ hi =>
      (ite_eq_left (Classical.byContradiction fun e => blue_not_core e hi.2)).symm

lemma lifts_fall {x : X → KESU} {v} (hx : LiftsOn x U) (hv : LiftsOn v U)
    (mv : MapsTo v U (disc (-tier) 0)) : LiftsOn (fun i => fall (S i) (x i) (v i)) U :=
  lifts_water h j (lifts_snow h j hx hv.fst fun _ hi =>
    let ⟨_, hp, hv⟩ := big.mp (mv hi)
    big.mpr ⟨_, hp, hv.1⟩) hv.snd

end

/-! ## Analytic dependence along a moving box -/

open Function (invFun)

lemma pole_move {f} (h : Step f) {L M} (m : Width M)
    (e : ∀ t, ExactPrice 0 (M (f t) / L t)) (hx : Pole L x a) : Pole M (turn f x) a :=
  ⟨m, hx.axis.also ((h.price_s_turn hx.axis.price).high (by norm_num)),
    hx.radius.also ((h.price_s_turn hx.radius).mono (by linarith)),
    Rephase.scale h m e hx.center hx.radius,
    fun σ => by rw [h.co_turn]; exact (hx.ray σ).div_exact_zero_iff.mp (e _)⟩

structure Breeze (S : K → Strip) (k : ℝ) (f : K → K → K) : Prop where
  ok (t) : t ∈ delta → (S t).OK k
  slide : Strip.Slide S k f

lemma still (h : s.OK k) : Breeze (fun _ => s) k (fun _ => id) := ⟨fun _ _ => h, h.slide⟩

variable {S : K → Strip} {f : K → K → K}

namespace Breeze
variable (h : Breeze S k f) {t : K}
include h

lemma step (ht : t ∈ delta) : Step (f t) := h.slide.step.ok ht

lemma wid (ht : t ∈ delta) : Width (S t).L := (h.ok t ht).width

lemma w0 : Width (S 0).L := h.wid zero_mem_delta

lemma ratio (ht : t ∈ delta) (u) : ExactPrice 0 ((S t).L (f t u) / (S 0).L u) :=
  h.slide.width_exact ht u

lemma pole (hx : Pole (S 0).L x a) (ht : t ∈ delta) :
    Pole (S t).L (turn (f t) x) a :=
  pole_move (h.step ht) (h.wid ht) (h.ratio ht) hx

lemma no_snow (hx : ¬ ∃ a, Pole (S 0).L x a) (ht : t ∈ delta)
    (hy : y ∈ near (S t).L (turn (f t) x)) : white (S t) y = 0 := by
  by_contra hw
  obtain ⟨_, hp⟩ := white_pole (h.ok t ht) hw
  have hp' := hp.stable (near_symm (h.wid ht) hy)
  have g := pole_move (h.step ht).inv h.w0 (Rephase.inv_w (h.step ht) (h.ratio ht)) hp'
  rw [(h.step ht).inv_turn] at g
  exact hx ⟨_, g⟩

lemma core (ht : t ∈ delta) (hy : y ∈ near (S t).L (turn (f t) x)) :
    Core (S t).L y ↔ Core (S 0).L x :=
  let ⟨_, hp, hy⟩ := hy
  (hy.core_iff (h.wid ht) hp).symm.trans ((h.step ht).core_turn h.w0 (h.wid ht) (h.ratio ht) x)

section
variable {y : K → KESU} (hy : Arc y) (m : ∀ t ∈ delta, y t ∈ near (S t).L (turn (f t) x))
include hy m

lemma clock (hx : Pole (S 0).L x a) : Arc (fun t => (S t).L (y t).1) :=
  h.slide.arcL_small h.ok (fun t ht =>
    let ⟨_, hp, hy'⟩ := m t ht
    hx.center.div_high_zero_iff.mpr
      ((Price.high ((h.pole hx ht).close.mp hy').1 (by linarith)).sub_trans
        (((h.step ht).price_time_turn hx.radius).high (by linarith)))) hy.fst

lemma mask : Arc (fun t => white (S t) (y t)) := by
  by_cases hx : ∃ a, Pole (S 0).L x a
  · obtain ⟨_, hx⟩ := hx
    exact arc_white hy (h.clock hy m hx) fun t ht => (h.pole hx ht).stable (m t ht)
  exact (Arc.const 0).congr fun t ht => (h.no_snow hx ht (m t ht)).symm

lemma arc_snow {u} (hu : Arc u) (mu : MapsTo u delta (disc (-tier) 0)) :
    Arc (fun t => snow (S t) (y t) (u t)) := by
  by_cases hx : ∃ a, Pole (S 0).L x a
  · obtain ⟨_, hx⟩ := hx
    have hp t ht := (h.pole hx ht).stable (m t ht)
    have span := (Arc.const (mon tier)).mul (h.clock hy m hx)
    have d := (h.mask hy m).smul hu
    have xyz := tightZ_xyz.hol_univ hy.snd fun _ _ => mem_univ _
    refine ((hy.fst.add (span.mul d.fst)).pair (XYZ.arc x.z (xyz.add (span.smul d.snd))
      (fun t ht => snow_input (hp t ht) (mu ht)))).congr ?_
    intro t ht
    dsimp only
    rw [snow_eq (hp t ht)]
    refine Prod.ext rfl (xyz_side ?_ _)
    rw [(h.pole hx ht).side (m t ht), ←not_le, ←not_le, (h.step ht).z_turn_nonneg]
  exact hy.congr fun t ht => (ite_eq_left (h.no_snow hx ht (m t ht))).symm

lemma arc_water {w} (hw : Arc w) (mw : MapsTo w delta (disc (-tier) 0)) :
    Arc (fun t => water (S t) (y t) (w t)) := by
  by_cases hx : Core (S 0).L x
  · refine hy.congr fun t ht => (ite_eq_left ?_).symm
    exact not_ne_iff.mp fun e => blue_not_core e ((h.core ht (m t ht)).mpr hx)
  obtain ⟨_, hs⟩ := exists_exact (s_ne hx)
  have nc t ht := (h.core ht (m t ht)).not.mpr hx
  have hs' t ht := on_polar (h.wid ht)
    ((h.core ht (mem_near ..)).not.mpr hx)
    (Rephase.exact_s (h.step ht) hs) (m t ht)
  let b t := blue (S t) (y t) • w t
  have d : Arc b := ((Arc.const 1).sub (h.mask hy m)).smul hw
  have c (σ) : Arc (fun t => addCo (S t) (y t) (b t) σ) := by
    have a : Arc (fun t => co (y t) σ) := Frame.arc_coord false hy hs' σ
    have l : Arc (fun t => (S t).L (co (y t) σ)) := by
      apply h.slide.arcL_small h.ok (x := co x σ) _ a
      intro t ht
      obtain ⟨_, hp, hy'⟩ := m t ht
      obtain ⟨_, e⟩ := h.w0.exactAt (co x σ)
      have e' := (e.div_exact_zero_iff.mp (h.ratio ht _)).price
      rw [←(h.step ht).co_turn] at e' ⊢
      exact e.div_high_zero_iff.mpr ((hy'.price_co (h.wid ht) e').high (by linarith))
    refine a.add (((Arc.const _).mul l).mul ?_)
    cases σ
    · exact d.fst
    · exact d.snd.fst
  refine (Frame.arc_write (i := false) (b := fun t => addCo (S t) (y t) (b t)) c
    (push_arc (arc_angle hy hs') ((Arc.const (mon tier)).smul d.snd.snd) ?_) ?_).congr ?_
  · intro t ht
    obtain ⟨_, hp, hw'⟩ := big.mp (mw ht)
    exact ((Price.mon tier).smul (free pb hw').2.2).mono (by linarith)
  · intro t ht
    obtain ⟨_, hp, hw'⟩ := big.mp (mw ht)
    rw [←Rain.step (nc t ht)]
    exact (polar (h.wid ht) positive (nc t ht)).range
      (big.mpr ⟨_, hp, encode_price _ (free pb hw')⟩)
  · exact fun t ht => (water_formula (s_ne (nc t ht)) _).symm

lemma arc_fall {v} (hv : Arc v) (mv : MapsTo v delta (disc (-tier) 0)) :
    Arc (fun t => fall (S t) (y t) (v t)) :=
  h.arc_water
    (h.arc_snow hy m hv.fst fun _ ht =>
      let ⟨_, hp, hv⟩ := big.mp (mv ht); big.mpr ⟨_, hp, hv.1⟩)
    (fun t ht =>
      let ⟨_, hp, hv⟩ := big.mp (mv ht)
      near_trans (h.wid ht) (m t ht) ⟨_, hp, snow_adj (h.ok t ht) _ hp hv.1⟩)
    hv.snd (fun _ ht => let ⟨_, hp, hv⟩ := big.mp (mv ht); big.mpr ⟨_, hp, hv.2⟩)

end
end Breeze

/-! ## Room and Lipschitz bounds -/

lemma scaled {c : K} (hc : Price (p-tier) c) (hv : v ∈ disc (-p) 0) :
    c • v ∈ disc (-tier) 0 :=
  let ⟨_, hp, hv⟩ := big.mp hv
  big.mpr ⟨_, hp, (hc.smul hv).mono (by linarith)⟩

/-- Expression of the displacement in lens coordinates, at noise scale `c`. -/
def inBox (s : Strip) (F : Patch → KESU) (B : KESU → Patch) (c : K) (z : Patch × Noise) :=
  B (fall s (F z.1) (c • z.2))

section
variable (h : s.OK k)
include h

lemma hol_fall (x) :
    Hol (fun z : KESU × Noise => fall s z.1 z.2) (near s.L x ×ˢ disc (-tier) 0) :=
  fun _ hz m => (still h).arc_fall hz.fst (fun _ ht => by rw [turn_id]; exact (m ht).1)
    hz.snd (fun _ ht => (m ht).2)

variable {F : Patch → KESU} {B : KESU → Patch} (l : Lens s.L p x F B) {c : K}
include l

lemma box_zero (c) (hu : u ∈ tile Patch) : inBox s F B c (u, 0) = u := by
  rw [inBox, smul_zero, fall_zero h, l.left_tile hu]

lemma box_surj (hc : ExactPrice (p-tier) c) :
    SurjOn (fun v => inBox s F B c (0, v)) (tile Noise) (tile Patch) := by
  intro u hu
  obtain ⟨v, hv, e⟩ := onto h l.pos (l.maps_tile hu)
  refine ⟨c⁻¹ • v, hc.inv_smul_price_iff.mpr (by rwa [zero_add]), ?_⟩
  dsimp only
  rw [inBox, l.zero, smul_inv_smul₀ hc.ne_zero, e, l.left_tile hu]

lemma box_room (hc : Price (p-tier) c) : Room p (inBox s F B c) := by
  have m : MapsTo (fun z => fall s (F z.1) (c • z.2))
      (disc (-p) 0 ×ˢ disc (-p) 0) (near s.L x) :=
    fun _ hz => near_trans h.width (l.maps hz.1) (fall_near h _ (scaled hc hz.2))
  refine ⟨l.pos, ?_, ?_, ?_⟩ <;> rw [disc_prod]
  · exact l.maps'.comp m
  · exact l.lifts'.comp (lifts_fall (fun _ _ => h) (h.joint _)
      (l.lifts.comp LiftsOn.id.fst fun _ hz => hz.1) ((LiftsOn.const c).smul LiftsOn.id.snd)
      (fun _ hz => scaled hc hz.2)) m
  · intro z hz hz'
    have f := l.hol hz.fst fun _ ht => (hz' ht).1
    have d := hol_fall h x (f.pair ((Arc.const c).smul hz.snd))
      (fun _ ht => ⟨l.maps (hz' ht).1, scaled hc (hz' ht).2⟩)
    exact l.hol' d (fun _ ht => m (hz' ht))

end

variable {v' : Noise}

lemma fall_lip (h : s.OK k) (hv : Price 0 v) (hv' : Price 0 v') (hq : 0 < q)
    (hy : Adj s.L q x y) (hd : Price (q-tier) (v'-v)) :
    Adj s.L q (fall s x v) (fall s y v') := by
  have l := chart_lens h.width positive x
  have dv := tile_large positive (mem_tile.mpr hv)
  have dv' := tile_large positive (mem_tile.mpr hv')
  have hx := mem_near s.L x
  have hy' := patch_subset hq hy
  rw [l.adj_iff hq (fall_near h x dv) (near_trans h.width hy' (fall_near h y dv'))]
  have g := box_room h l (c := 1) (by rw [sub_self]; exact .one)
  have m z w (hz : z ∈ near s.L x) (hw : w ∈ disc (-tier) 0) :
      (inChart s.L tier x z, w) ∈ disc (-tier) (0 : Patch × Noise) := by
    rw [disc_prod]; exact ⟨l.maps' hz, hw⟩
  have d := g.lip (m y _ hy' dv') (m x _ hx dv) ⟨(l.adj_iff hq hx hy').mp hy, hd⟩
  simpa only [inBox, one_smul, l.right hy', l.right hx] using d

lemma norm_lip {u v : Vec} (hu : Low 0 u) (hd : Price q (v-u)) :
    Price q ((KSph.toSph v).1-(KSph.toSph u).1) := by
  have t := scalar (KSph.toSph v) hd.krad_sub
  rw [sub_smul, KSph.krad_smul_toSph] at t
  have g := t.sub_symm.sub_trans hd
  have e : Price q (krad u • ((KSph.toSph v).1-(KSph.toSph u).1)) := by
    rw [smul_sub, KSph.krad_smul_toSph]; exact g
  have d := hu.krad.inv.smul e
  rwa [inv_smul_smul₀ hu.krad.ne_zero, neg_zero, zero_add] at d

lemma move_lip {a b : KS2} {u v} (hb : Price q (b.1-a.1)) (hu : Price 0 u) (hd : Price q (v-u)) :
    Price q ((moveN b.1 v).1-(moveN a.1 u).1) := by
  refine norm_lip (tilt_low a u) (v := tilt b v) ?_
  have g := hd.kcross3 (unit b)
  have e := hu.kcross3 hb
  rw [sub_kcross3, add_zero] at g
  rw [kcross3_sub, zero_add] at e
  rw [tilt, add_sub_add_comm]
  exact hb.add (g.sub_trans e)

lemma product_lip {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    [PriceGroup A] [PriceSMul K A] {a a' : K} {b b' : A}
    (ha : Price 0 a') (hb : Price 0 b) (da : Price q (a'-a)) (db : Price q (b'-b)) :
    Price q (a' • b' - a • b) := by
  have g := free ha db
  have e := da.smul hb
  rw [smul_sub] at g
  rw [sub_smul, add_zero] at e
  exact g.sub_trans e

lemma long {w} (h : Price q w) (σ) : Price q (longitudinal w σ) := by
  cases σ; exact h.1; exact h.2.1

lemma pure_step (h : s.OK k) (hw : white s x = 0) (hv : Price 0 v) :
    ¬ Core s.L x ∧
    co (fall s x v) = addCo s x v.2 ∧
    n (fall s x v) = (moveN (angle x).1 (mon tier • v.2.2.2)).1 := by
  have b : blue s x = 1 := by rw [blue, hw, sub_zero]
  have hx := blue_not_core (b ▸ one_ne_zero : blue s x ≠ 0)
  rw [fall, snow, ite_eq_left hw, water_eq h hx, b, one_smul]
  have f := polar h.width positive hx
  have u := tile_large positive (mem_tile.mpr (encode_price x hv.2))
  refine ⟨hx, (f.coord_push u).trans (step hx _), (f.n_push u).trans ?_⟩
  rw [encode_move, f.angle]

lemma pure_close (h : s.OK k) (hv : Price 0 v) (hv' : Price 0 v') (hd : Price r (v'-v))
    (hy : kClose r y x) (wx : white s x = 0) (wy : white s y = 0) :
    kClose r (fall s y v') (fall s x v) := by
  obtain ⟨nx, cx, mx⟩ := pure_step h wx hv
  obtain ⟨ny, cy, my⟩ := pure_step h wy hv'
  have pm := (Price.mon tier).mono positive.le
  apply Rephase.close_of_co
  · intro σ
    have g := price_co_sub hy.1 (Price.chi_sub hy.2) σ
    rw [cx, cy, addCo, addCo, add_sub_add_comm]
    refine g.add (product_lip (free pm (h.width.price _)) (long hv.2 σ) ?_ ?_)
    · rw [spanAt, spanAt, ←mul_sub]; exact free pm (h.width.price_sub g)
    · cases σ; exact hd.2.1; exact hd.2.2.1
  · rw [my, mx]
    obtain ⟨a, hs⟩ := exists_exact (s_ne nx)
    have b := on_polar h.width nx hs (fall_near h x (tile_large positive (mem_tile.mpr hv)))
    have ha := (price_s x).le hs.low
    refine (b.price.smul (move_lip (q := r-a) ?_ (free pm hv.2.2.2) ?_)).mono (by linarith)
    · rw [angle_val (s_ne nx), angle_val (s_ne ny)]
      exact priced_angle hs (by rw [sub_add_cancel]; exact hy.2)
    · rw [←smul_sub]
      exact (free pm hd.2.2.2).mono (by linarith)

lemma near_of_close (h : s.OK k) (hr : k < r) (hy : kClose r y x) :
    y ∈ near s.L x :=
  ⟨_, sub_pos.mpr hr, close_adj h.width (sub_pos.mpr hr) h.floor (by rw [sub_add_cancel]; exact ⟨Price.sub_symm hy.1, Price.sub_symm hy.2⟩)⟩

lemma fall_close (h : s.OK k) (hv : Price 0 v) (hv' : Price 0 v') (hr : k < r)
    (hd : Price r (v'-v)) (hy : kClose r y x) :
    kClose r (fall s y v') (fall s x v) := by
  by_cases hx : ∃ a, Pole s.L x a
  · obtain ⟨a, hx⟩ := hx
    have ha := (h.width.price _).le hx.center.low
    have hp := sub_pos.mpr ((hx.center.price.le (h.low _)).trans_lt hr)
    have hz := hx.stable (fall_near h x (tile_large positive (mem_tile.mpr hv)))
    have d := fall_lip h hv hv' hp (hx.close.mpr (by rw [sub_add_cancel]; exact hy))
      (hd.mono (by linarith [positive]))
    simpa only [sub_add_cancel] using hz.close.mp d
  apply pure_close h hv hv' hd hy
  · exact not_ne_iff.mp fun e => hx (white_pole h e)
  · by_contra e
    obtain ⟨_, hy'⟩ := white_pole h e
    exact hx ⟨_, hy'.stable (near_symm h.width (near_of_close h hr hy))⟩

lemma fall_base (h : s.OK k) (hv : Price 0 v) (x) : Adj s.L tier x (fall s x v) :=
  fall_adj h x positive (by rwa [sub_self])

lemma fall_shift (h : s.OK k) {t} (ht : K.sin t = 0) (x v) :
    fall s (KESU.shift t x) v = KESU.shift t (fall s x v) := by
  have span u : spanAt s.L tier (u+t) = spanAt s.L tier u := by
    rw [spanAt, h.width.add_of_sin_zero _ ht];rfl
  have w x : white s (KESU.shift t x) = white s x := by
    unfold white; rw [show (KESU.shift t x).1 = x.1+t by rfl, h.width.add_of_sin_zero _ ht]; rfl
  have sn x u : snow s (KESU.shift t x) u = KESU.shift t (snow s x u) := by
    rw [snow, snow, w]; split
    · rfl
    · dsimp [cartMap, KESU.shift]
      rw [span, add_right_comm]; rfl
  have pl x u :
      polarMap s.L tier (KESU.shift t x) u = KESU.shift t (polarMap s.L tier x u) := by
    have f (a b : K) (n) : fromCo (a+t) (b+t) n = KESU.shift t (fromCo a b n) := by
      dsimp [fromCo, KESU.shift]
      rw [add_sub_add_right_eq_sub]
      exact Prod.ext (by dsimp; ring) rfl
    rw [polarMap, co_shift, co_shift, span, span, add_right_comm, add_right_comm _ t, f]
    rfl
  rw [fall, sn, fall, water, water, blue, w]
  unfold blue
  split
  · rfl
  · rw [pl];rfl

/-! ## Wall bias -/

def Edge (s : Strip) (x : KESU) := High 1.2 (x.z / s.L (mid x))

lemma z_mono (hp : co x .plus ≤ co y .plus) (hm : co y .minus ≤ co x .minus) :
    x.z ≤ y.z := by
  rw [←cos_χ, ←cos_χ]
  apply K.strictAntiOn_cos.antitoneOn ⟨χ_nonneg _, χ_le_pi _⟩ ⟨χ_nonneg _, χ_le_pi _⟩
  rw [co_plus, co_plus] at hp; rw [co_minus, co_minus] at hm
  linarith

def Sign : Bias → Noise → Prop
  | .inward, v => 0 ≤ v.2.1 ∧ v.2.2.1 ≤ 0
  | .outward, v => v.2.1 ≤ 0 ∧ 0 ≤ v.2.2.1

lemma sign_scale {b c} (hc : 0 ≤ c) (hv : Sign b v) : Sign b ((c:K) • v) := by
  cases b
  · exact ⟨mul_nonneg hc hv.1, mul_nonpos_of_nonneg_of_nonpos hc hv.2⟩
  · exact ⟨mul_nonpos_of_nonneg_of_nonpos hc hv.1, mul_nonneg hc hv.2⟩

section
variable (h : s.OK k) (hv : Price 0 v)
include h

lemma span_nn (u) : 0 ≤ spanAt s.L tier u := (mul_pos (mon_pos _) (h.pos _)).le

include hv

lemma wall (hx : Rim s.L tier x) :
    co (fall s x v) = addCo s x v.2 := by
  have hw : white s x = 0 := by
    by_contra e
    obtain ⟨_, hp⟩ := white_pole h e
    exact (hx.exact_s h.width positive).low hp.axis
  exact (pure_step h hw hv).2.1

lemma north (hx : 0 ≤ x.z) (he : Sign .inward v) : 0 ≤ (fall s x v).z := by
  by_cases hr : Rim s.L tier x
  · refine hx.trans (z_mono ?_ ?_) <;> rw [wall h hv hr]
    · exact le_add_of_nonneg_right (mul_nonneg (span_nn h _) he.1)
    · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (span_nn h _) he.2)
  exact ((fall_base h hv x).z_nonneg_iff h.width positive hr).mp hx

lemma edge (hx : Edge s x) (he : Sign .outward v)
    (hz : 0 ≤ (fall s x v).z) : Edge s (fall s x v) := by
  have hr : Rim s.L tier x := (rim_iff_z h.width).mpr
    ((High.price hx).mono (by unfold tier; norm_num))
  have g : (fall s x v).z ≤ x.z := by
    apply z_mono <;> rw [wall h hv hr]
    · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (span_nn h _) he.1)
    · exact le_add_of_nonneg_right (mul_nonneg (span_nn h _) he.2)
  obtain ⟨_, e⟩ := h.width.exactAt (mid x)
  exact ((fall_base h hv x).exact_mid h.width positive hr e).div_high_iff.mpr
    ((e.div_high_iff.mp hx).of_abs_le (by rwa [abs_of_nonneg hz, abs_of_nonneg (hz.trans g)]))

end

/-! ## A unit mass of smooth noise -/

def center : Bias → Noise
  | .inward => (0, 1, -1, 0)
  | .outward => (0, -1, 1, 0)

lemma center_price (b) : Price 0 (center b) := by
  cases b
  · exact ⟨.zero, .one, Price.one.neg, .zero⟩
  · exact ⟨.zero, Price.one.neg, .one, .zero⟩

abbrev cloud (b) := boxZ (center b - Cart.one) (center b + Cart.one)
def puff (b) (v : Noise) := OnTile.bump 1 (v - center b)
def mass (b) := integralZ (cloud b) (puff b)
def density (b) (v) := (mass b)⁻¹ * puff b v

/-- The proposed displacement data. -/
def D : Displacement where
  μ b := (cloud b).withDensity (density b)
  go s c v z := KESU.stereo (fall s (KESU.unstereo z) (c • v))

variable {b : Bias}

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

lemma cube_lt (m : A) (i) : Cart.coord (m-Cart.one) i < Cart.coord (m+Cart.one) i := by
  rw [map_sub, map_add, Pi.add_apply, Pi.sub_apply, Cart.coord_one]
  linarith

lemma cube_mem (m u : A) (i) :
    Cart.coord u i ∈ uIcc (Cart.coord (m-Cart.one) i) (Cart.coord (m+Cart.one) i) ↔
    |Cart.coord (u-m) i| ≤ 1 := by
  rw [uIcc_of_le (cube_lt m i).le, map_sub, map_add, map_sub, mem_Icc,
    Pi.sub_apply, Pi.sub_apply, Pi.add_apply, Cart.coord_one, abs_le]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

end

lemma bounds (b) : Cart.LE (center b - Cart.one) (center b + Cart.one) :=
  fun i => (cube_lt (center b) i).le

lemma noise : v ∈ (D.μ b).set ↔ ∀ i, |Cart.coord (v - center b) i| ≤ 1 :=
  forall_congr' (cube_mem (center b) v)

lemma noise_price (hv : v ∈ (D.μ b).set) : Price 0 v :=
  (center_price b).also (Cart.price_iff.mpr fun i => Price.one.of_abs_le (by
    rw [abs_one]; exact noise.mp hv i))

lemma noise_sign (hv : v ∈ (D.μ b).set) : Sign b v := by
  have h : |v.2.1 - (center b).2.1| ≤ 1 := noise.mp hv (Sum.inr (Sum.inl ()))
  have g : |v.2.2.1 - (center b).2.2.1| ≤ 1 := noise.mp hv (Sum.inr (Sum.inr (Sum.inl ())))
  cases b <;> dsimp [center] at h g <;> rw [abs_le] at h g <;> constructor <;> linarith

lemma puff_lifts (b) : Lifts (puff b) :=
  (OnTile.lifts_bump _).comp (LiftsOn.id.sub (.const _)) fun _ _ => mem_univ _

lemma puff_supp (h : puff b v ≠ 0) : v ∈ (D.μ b).set :=
  noise.mpr fun i => by
    have g := (mul_self_le_pairZ _ i).trans (OnTile.bump_support h)
    rw [abs_le]; constructor <;> nlinarith

lemma density_lifts (b) : Lifts (density b) := (LiftsOn.const _).mul (puff_lifts _)

lemma density_supp (h : density b v ≠ 0) : v ∈ (D.μ b).set :=
  puff_supp (right_ne_zero_of_mul h)

lemma density_hol (b) : Hol (density b) (tile Noise) :=
  (Hol.const _).mul ((OnTile.hol_bump _).comp (Hol.id.sub (.const _))
    fun _ hv => Price.sub hv (center_price _))

section
variable [IntegrationTheory]

lemma mass_pos (b) : 0 < mass b := by
  apply boxZ_pos ((puff_lifts b).mono (subset_univ _)) _ (fun _ _ => K.smoothTransition.nonneg _)
    (show center b ∈ (D.μ b).set from noise.mpr (by simp))
  · rw [puff, sub_self, OnTile.bump, pairZ_zero_left, sub_zero, K.smoothTransition.one_of_one_le le_rfl]
    exact zero_lt_one
  · refine Finset.prod_pos fun i _ => ?_
    exact sub_pos.mpr (cube_lt (center b) i)

lemma density_nn (b v) : 0 ≤ density b v :=
  mul_nonneg (inv_pos.mpr (mass_pos b)).le (K.smoothTransition.nonneg _)

lemma finite (b) : (D.μ b).Finite :=
  MeasureZ.finite_withDensity ((density_lifts b).mono (subset_univ _)) fun v _ => density_nn b v

lemma unit_mass (b) : (D.μ b).mass = 1 := by
  dsimp only [D]
  rw [MeasureZ.withDensity_mass]
  unfold density
  rw [integralZ_const_mul]
  exact inv_mul_cancel₀ (mass_pos b).ne'

lemma pos [GenericTheory] (b) : (D.μ b).Pos :=
  letI : (cloud b).Pos := boxZ_pos_of_le (bounds b)
  MeasureZ.pos_withDensity ((density_lifts b).mono (subset_univ _)) fun v _ => density_nn b v

end

/-! ## The actual displacement -/

open Wave

abbrev sky := kThick 0 KESU.half
abbrev sea := kThick 0 kTube

lemma left (hx : x ∈ sky) : KESU.unstereo x.stereo = x :=
  KESU.unstereo_stereo_thick le_rfl hx

lemma down : MapsTo KESU.stereo sky sea :=
  tightZ_kesu_stereo.thick_maps le_rfl KESU.mapsTo_stereo

lemma up : MapsTo KESU.unstereo sea sky := Rephase.to_half le_rfl

lemma near_sky {L} (w : Width L) (hx : x ∈ sky) : near L x ⊆ sky :=
  fun _ ⟨_, hp, hy⟩ => kThick_idem.subset
    ⟨_, hx, _, hp, hy.price_time_base w, hy.price_val_base w⟩

abbrev I := Icc (0:K) 1

variable {c : K} {z : Vec4}

lemma cheap (hc : c ∈ I) : Price 0 c := Price.one.of_le hc.1 hc.2

lemma tube (z) : z ∈ kTube ↔ 0 ≤ (KESU.unstereo z).z := by
  rw [kTube_iff, KESU.z_unstereo]

lemma atEdge_iff (s z) : atEdge s z ↔ Edge s (KESU.unstereo z) := by
  rw [Edge, KESU.z_unstereo]; rfl

section
variable (h : s.OK k)
include h

lemma go_sky (hc : Price 0 c) (hv : Price 0 v) (hz : z ∈ sea) :
    fall s (KESU.unstereo z) (c • v) ∈ sky :=
  near_sky h.width (up hz) ⟨_, positive, fall_base h (free hc hv) _⟩

lemma start (v z) : D.go s 0 v z = z := by
  dsimp [D]; rw [zero_smul, fall_zero h, KESU.stereo_unstereo]

variable (hc : c ∈ I) (hv : v ∈ (D.μ b).set)
include hc hv

lemma un_go (hz : z ∈ kTube) :
    KESU.unstereo (D.go s c v z) = fall s (KESU.unstereo z) (c • v) :=
  left (go_sky h (cheap hc) (noise_price hv) (subset_kThick hz))

lemma maps : MapsTo (D.go s c v) kTube b.zone := by
  intro z hz
  cases b
  · apply (tube _).mpr
    rw [un_go h hc hv hz]
    exact north h (free (cheap hc) (noise_price hv)) ((tube _).mp hz)
      (sign_scale hc.1 (noise_sign hv))
  · exact mem_univ _

lemma edge_maps (hb : b = .outward) (hz : z ∈ kTube) (he : atEdge s z)
    (mg : D.go s c v z ∈ kTube) : atEdge s (D.go s c v z) := by
  subst b
  rw [tube, un_go h hc hv hz] at mg
  rw [atEdge_iff, un_go h hc hv hz]
  exact edge h (free (cheap hc) (noise_price hv)) ((atEdge_iff _ _).mp he)
    (sign_scale hc.1 (noise_sign hv)) mg

end

/-- Joint arguments. -/
abbrev In := K × Noise × Vec4

abbrev pool : Set In := tile K ×ˢ tile Noise ×ˢ sea

abbrev go (s : Strip) (z : In) := D.go s z.1 z.2.1 z.2.2

lemma deep : kThick 0 pool ⊆ pool := by
  rintro _ ⟨_, hp, _, hq, h⟩
  exact ⟨Price.also hp.1 (Price.mono h.1 hq.le), Price.also (mem_tile.mp hp.2.1) (Price.mono h.2.1 hq.le),
    kThick_idem.subset ⟨_, hp.2.2, _, hq, h.2.2⟩⟩

lemma deep_ball {i} (hr : 0 ≤ r) (hi : i ∈ pool) : kBall r i ⊆ pool :=
  fun _ hj => deep ⟨_, hi, kBall_anti hr hj⟩

lemma big_k (h : s.OK k) : 0 < k := by
  have hp : 0 < Jj := by unfold Jj; exact_mod_cast c_pos (q := 80) (by decide)
  linarith [h.cap_le]

lemma close (h : s.OK k) {i j} (hi : i ∈ pool) (hr : k < r) (hc : kClose r j i) :
    kClose r (go s j) (go s i) := by
  have hj := deep ⟨_, hi, _, (big_k h).trans hr, hc⟩
  exact Rephase.st_close (go_sky h hj.1 hj.2.1 hj.2.2) (go_sky h hi.1 hi.2.1 hi.2.2)
    (fall_close h (free hi.1 hi.2.1) (free hj.1 hj.2.1) hr
      (product_lip hj.1 hi.2.1 hc.1 hc.2.1) (Rephase.un_close hi.2.2 hc.2.2))

section
variable {X R : Type} [Reps X R] {U : Set X} {S : X → Strip}

lemma joint {Y T : Type} [Reps Y T] (h : Strip.Joint S U)
    {f : Y → X} {V} (hf : LiftsOn f V) (mf : MapsTo f V U) :
    Strip.Joint (S ∘ f) V :=
  ⟨h.L.comp ((hf.comp LiftsOn.id.fst fun _ hp => hp).pair LiftsOn.id.snd) fun _ hp => mf hp,
   h.r.comp ((hf.comp LiftsOn.id.fst fun _ hp => hp).pair LiftsOn.id.snd) fun _ hp => mf hp⟩

lemma lifts_go (h : ∀ t ∈ U, (S t).OK k) (j : Strip.Joint S U) {i}
    (hi : LiftsOn i U) (mi : MapsTo i U pool) :
    LiftsOn (fun t => go (S t) (i t)) U :=
  tightZ_kesu_stereo.lifts.comp
    (lifts_fall h j
      (tightZ_kesu_unstereo.lifts.comp hi.snd.snd fun _ ht => (mi ht).2.2)
      (hi.fst.smul hi.snd.fst)
      (fun _ ht => tile_large positive (free (mi ht).1 (mem_tile.mp (mi ht).2.1))))
    fun t ht => go_sky (h t ht) (mi ht).1 (mi ht).2.1 (mi ht).2.2

end

def follows (S : K → Strip) (f : K → K → K) (x : KESU) (i : K → In) : Prop :=
  ∀ t ∈ delta, KESU.unstereo (i t).2.2 ∈ near (S t).L (turn (f t) x)

lemma Breeze.arc_go (h : Breeze S k f) {i} (hi : Arc i) (mi : MapsTo i delta pool)
    (e : follows S f x i) : Arc (fun t => go (S t) (i t)) :=
  tightZ_kesu_stereo.hol
    (h.arc_fall (tightZ_kesu_unstereo.hol hi.snd.snd fun _ ht => (mi ht).2.2) e
      (hi.fst.smul hi.snd.fst)
      (fun _ ht => tile_large positive (free (mi ht).1 (mem_tile.mp (mi ht).2.1))))
    fun t ht => go_sky (h.ok t ht) (mi ht).1 (mi ht).2.1 (mi ht).2.2

lemma follow_ball (h : s.OK k) {i j} (hi : i ∈ pool) (hj : j ∈ kBall k i) :
    KESU.unstereo j.2.2 ∈ near s.L (KESU.unstereo i.2.2) :=
  let ⟨_, hr, hc⟩ := hj
  near_of_close h hr (Rephase.un_close hi.2.2 hc.2.2)

lemma regular (h : s.OK k) : RegularZ k (go s) pool where
  lifts := (lifts_go (fun _ _ => h) (h.joint _) .id (fun _ hi => hi)).mono
    ((kThick_anti (big_k h).le).trans deep)
  hol i hi := fun _ a m => (still h).arc_go a (fun _ ht => deep_ball (big_k h).le hi (m ht))
    (fun _ ht => by rw [turn_id]; exact follow_ball h hi (m ht))

/-! ## Jacobian weights -/

def direction : Option (Fin 4) → In
  | none => (1, 0, 0)
  | some j => (0, 0, Pi.single j 1)

abbrev col (s : Strip) (i : In) := D.col s i.1 i.2.1 i.2.2
abbrev jac (s : Strip) (i : In) := D.jac s i.1 i.2.1 i.2.2

lemma dir_price (j) : Price 0 (direction j) := by
  cases j
  · exact ⟨.one, .zero, .zero⟩
  · refine ⟨.zero, .zero, fun i => ?_⟩
    simp only [direction, Pi.single_apply]
    split
    · exact .one
    · exact .zero

lemma col_eq (h : s.OK k) {i} (hi : i ∈ pool) (j) :
    col s i j = difZ (go s) i (direction j) := by
  have d := (((regular h).hol _ hi).at_disc mem_kBall).hasDifZ (direction j)
  cases j <;> dsimp [col, Displacement.col, kDderiv] <;> apply HasDifZ.difZ <;>
    simpa only [HasDifZ, go, direction, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_zero, add_zero] using d

lemma col_dif (h : s.OK k) {i} (hi : i ∈ pool) (j) :
    HasDifZ (go s) i (direction j) (col s i j) := by
  rw [col_eq h hi]
  exact (((regular h).hol _ hi).at_disc mem_kBall).hasDifZ _

lemma dir_ball (j) {t : K} (ht : Price r t) (i : In) : kClose r (i + t • direction j) i := by
  change Price _ (i + t • direction j - i)
  rw [add_sub_cancel_left]; exact (ht.smul (dir_price j)).mono (add_zero _).ge

lemma price_col (h : s.OK k) {i} (hi : i ∈ pool) (j) : Price 0 (col s i j) := by
  apply (col_dif h hi j).limZ.price
  filter_upwards [eventually_ne_puncturedZ,
    (eventually_high_nhdsZ k).filter_mono puncturedZ_le] with t ht ht'
  rw [sub_zero] at ht'
  obtain ⟨_, e⟩ := exists_exact ht
  have g : k < _ := ht'.lt e.low
  exact (e.inv.price.smul (close h hi g (dir_ball j e.price i))).mono (by linarith)

lemma Breeze.arc_col (h : Breeze S k f) {i} (hi : Arc i) (mi : MapsTo i delta pool)
    (e : follows S f x i) (j) : Arc (fun t => col (S t) (i t) j) := by
  apply arc_of_hasDifZ (fun t ht => col_dif (h.ok t ht) (mi ht) j)
  filter_upwards [eventually_high_nhdsZ k] with u hu
  rw [sub_zero] at hu
  obtain ⟨_, hr, hu⟩ := hu
  have b t : i t + u • direction j ∈ kBall k (i t) := ⟨_, hr, dir_ball j hu _⟩
  exact h.arc_go (hi.add (.const _))
    (fun t ht => deep_ball (big_k (h.ok t ht)).le (mi ht) (b t))
    (fun t ht => near_trans (h.wid ht) (e t ht) (follow_ball (h.ok t ht) (mi ht) (b t)))

section
variable [TransferTheory] [FilterTheory]
variable {X R : Type} [Reps X R] {U : Set X} {S : X → Strip}
    (h : ∀ t ∈ U, (S t).OK k) (g : Strip.Joint S U)
    {i : X → In} (hi : LiftsOn i U) (mi : MapsTo i U pool)
include h g hi mi

lemma lifts_col (j) : LiftsOn (fun t => col (S t) (i t) j) U :=
  (LiftsOn.difZ_family (f := fun t => go (S t))
    (lifts_go (fun _ hp => h _ hp.1) (joint g LiftsOn.id.fst (fun _ hp => hp.1))
      LiftsOn.id.snd (fun _ hp => deep_ball (big_k (h _ hp.1)).le (mi hp.1) hp.2))
    (fun t ht => (regular (h t ht)).hol _ (mi ht)) hi (.const (direction j))).congr
      fun t ht => (col_eq (h t ht) (mi ht) j).symm

lemma lifts_jac (l) : LiftsOn (fun t => jac (S t) (i t) l) U := by
  induction l with
  | nil => exact .const _
  | cons p l ih =>
    exact ((lifts_col h g hi mi p.2).apply p.1).mul ih

end

lemma price_jac (h : s.OK k) {i} (hi : i ∈ pool) (l) : Price 0 (jac s i l) := by
  induction l with
  | nil => exact .one
  | cons p l ih => exact ((price_col h hi p.2 p.1).mul ih).mono (zero_add _).ge

lemma Breeze.arc_jac (h : Breeze S k f) {i} (hi : Arc i) (mi : MapsTo i delta pool)
    (e : follows S f x i) (l) : Arc (fun t => jac (S t) (i t) l) := by
  induction l with
  | nil => exact .const _
  | cons p l ih => exact ((h.arc_col hi mi e p.2).apply p.1).mul ih

/-! ## Time translations -/

def shift (t : K) (z : Vec4) := z + Pi.single 0 t

lemma shift_ktx (t t' : K) (x : Vec) : shift t (ktx t' x) = ktx (t'+t) x := by
  funext i; cases i using Fin.cases <;> simp [shift, ktx]

lemma ktx_space (z : Vec4) : ktx (z 0) (space z) = z := by
  funext i; cases i using Fin.cases <;> rfl

lemma un_shift (t z) : KESU.unstereo (shift t z) = KESU.shift t (KESU.unstereo z) := by
  rw [←ktx_space z, shift_ktx]; rfl

lemma shift_tube (t z) : shift t z ∈ kTube ↔ z ∈ kTube := by rw [tube, un_shift, tube]; rfl

lemma go_shift (h : s.OK k) {t:K} (ht : K.sin t = 0) (c v z) :
    D.go s c v (shift t z) = shift t (D.go s c v z) := by
  dsimp only [D]
  rw [un_shift, fall_shift h ht]
  funext i
  cases i using Fin.cases <;> simp [shift, KESU.stereo, KESU.shift, vecT]
  rename_i i' ; fin_cases i' <;> rfl

section
variable (h : s.OK k) {t:K} (ht : K.sin t = 0)
    (hc : Price 0 c) (hv : Price 0 v) (hz : z ∈ kTube)
include h ht hc hv hz

lemma col_shift (j) :
    D.col s c v (shift t z) j = D.col s c v z j := by
  let i : In := (c, v, z)
  have hi : i ∈ pool := ⟨hc, hv, subset_kThick hz⟩
  let i' : In := (c, v, shift t z)
  have hi' : i' ∈ pool := ⟨hc, hv, subset_kThick ((shift_tube ..).mpr hz)⟩
  change col s i' j = col s i j
  rw [col_eq h hi']
  apply HasDifZ.difZ
  have eqn (d : In) : go s (i'+d) - go s i' = go s (i+d) - go s i := by
    dsimp [go, i, i']
    rw [show shift t z + d.2.2 = shift t (z+d.2.2) from add_right_comm ..,
      go_shift h ht, go_shift h ht, shift, shift, add_sub_add_right_eq_sub]
  simpa only [HasDifZ, eqn] using col_dif h hi j

lemma jac_shift (l) : D.jac s c v (shift t z) l = D.jac s c v z l := by
  simp only [Displacement.jac, col_shift h ht hc hv hz]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Rain
