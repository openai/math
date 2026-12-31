module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Recipe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel

/-!
# Stencil comparisons and geometry

Work file for the one-packet analysis of ADS bchirp; see `Recipe`.

We introduce a two-sided version of the cyan price, suitable to run
the polynomial machine `EE.Rel`. In addition to the cyan price we get
a cyan comparison at a (typically) much better price.

We pay dimensional fees here, not trying to optimize them. Later
we will run similar comparisons on the interaction tree.

We meter geometry itself, providing `FineTheory`. Then use two-sided
comparisons to evaluate linear costs to leading and subleading order:
`Scene.Good.linear_major`, `.linear_minor`.

We strip the symbol steps, getting algebraic consequences of a given
fixed point. This also gives the virtual transfer (`Warm.virtual`) that
will be used to bootstrap and recover leading terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc
open scoped Matrix

section
variable [Zoom]

section

variable {ι A : Type} [Fintype ι] [AddCommGroup A] [Module K A] [Prices A]

/-- Two-sided stencil comparison. Both families have cyan price p;
their difference has a bonus b (which needn't be positive). -/
structure Twin (s : Swatch ι) (b p : ℝ) (f g : ι → A) : Prop where
  left : Cyan s p f
  right : Cyan s p g
  diff : Cyan s (b + p) (fun t => f t - g t)

namespace Twin

variable {s : Swatch ι} {b p q : ℝ} {f g f' g' : ι → A}

theorem mono (h : Twin s b p f g) (e : q ≤ p) : Twin s b q f g :=
  ⟨h.left.mono e, h.right.mono e, h.diff.mono (by gcongr)⟩

theorem congr (h : Twin s b p f g) (e : ∀ t, f t = f' t) (e' : ∀ t, g t = g' t) :
    Twin s b p f' g' :=
  funext e ▸ funext e' ▸ h

theorem swap [PriceGroup A] (h : Twin s b p f g) : Twin s b p g f :=
  ⟨h.right, h.left, h.diff.neg.congr fun _ => neg_sub ..⟩

section

variable [PriceGroup A]

theorem refl (h : Cyan s p f) : Twin s b p f f :=
  ⟨h, h, .congr .zero fun _ => (sub_self _).symm⟩

theorem zero : Twin s b p (fun _ => (0 : A)) (fun _ => 0) :=
  refl .zero

theorem of_diff (hb : 0 ≤ b) (h : Cyan s p f)
    (d : Cyan s (b + p) (fun t => f t - g t)) : Twin s b p f g :=
  ⟨h, (h.sub (d.mono (le_add_of_nonneg_left hb))).congr (fun _ => sub_sub_cancel ..), d⟩

theorem neg (h : Twin s b p f g) : Twin s b p (fun t => -f t) (fun t => -g t) :=
  ⟨h.left.neg, h.right.neg, h.diff.neg.congr fun _ => neg_sub' ..⟩

theorem add (h : Twin s b p f g) (h' : Twin s b p f' g') :
    Twin s b p (fun t => f t + f' t) (fun t => g t + g' t) :=
  ⟨h.left.add h'.left, h.right.add h'.right,
    (h.diff.add h'.diff).congr fun _ => sub_add_sub_comm ..⟩

end

theorem smul [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]
    [PriceGroup A] [PriceSMul K A] [PriceSMul KC A]
    {u v : ι → KC} (h : Twin s b p u v) (k : Twin s b q f g) :
    Twin s b (p + q) (fun t => u t • f t) (fun t => v t • g t) where
  left := h.left.smul k.left
  right := h.right.smul k.right
  diff := by
    refine (((h.diff.smul k.left).mono ?_).add ((h.right.smul k.diff).mono ?_)).congr fun t => ?_
    · rarith
    · rarith
    rw [sub_smul, smul_sub, sub_add_sub_cancel]

theorem mul {u v u' v' : ι → KC} (h : Twin s b p u v) (h' : Twin s b q u' v') :
    Twin s b (p + q) (fun t => u t * u' t) (fun t => v t * v' t) :=
  h.smul h'

variable {κ σ : Type}

theorem apply {u v : ι → κ → A} (h : Twin s b p u v) (i : κ) :
    Twin s b p (fun t => u t i) (fun t => v t i) :=
  ⟨h.left.apply i, h.right.apply i, h.diff.apply i⟩

theorem pi {u v : ι → κ → A} (h : ∀ i, Twin s b p (fun t => u t i) (fun t => v t i)) :
    Twin s b p u v :=
  ⟨Cyan.pi_iff.mpr fun i => (h i).left,
    Cyan.pi_iff.mpr fun i => (h i).right,
    Cyan.pi_iff.mpr fun i => (h i).diff⟩

theorem entry {u v : ι → Matrix κ σ A} (h : Twin s b p u v) (i : κ) (j : σ) :
    Twin s b p (fun t => u t i j) (fun t => v t i j) :=
  ⟨h.left.entry i j, h.right.entry i j, h.diff.entry i j⟩

theorem matrix {u v : ι → Matrix κ σ A}
    (h : ∀ i j, Twin s b p (fun t => u t i j) (fun t => v t i j)) :
    Twin s b p u v :=
  ⟨Cyan.matrix_iff.mpr fun i j => (h i j).left,
    Cyan.matrix_iff.mpr fun i j => (h i j).right,
    Cyan.matrix_iff.mpr fun i j => (h i j).diff⟩

/-- Use unit price d to set up a generic ring relation. -/
def rel (s : Swatch ι) (b d : ℝ) (hd : d ≤ 0) :
    EE.Rel (ι → KC) (ι → KC) where
  r n := Twin s b (n * d)
  mono h e := h.mono (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr e) hd)
  add := add
  neg := neg
  mul h k := by rw [Nat.cast_add, add_mul]; exact h.mul k
  zero := zero
  one := by rw [Nat.cast_zero, zero_mul]; exact refl Cyan.one
  half := by
    rw [Nat.cast_zero, zero_mul]
    exact refl (Cyan.const Meter.price_half)

variable {d : ℝ}

theorem rel_one {u v : ι → KC}
    (h : Twin s b d u v) (hd : d ≤ 0) :
    (rel s b d hd).r 1 u v :=
  h.mono (by simp)

theorem rel_vec {u v : ι → κ → KC}
    (h : Twin s b d u v) (hd : d ≤ 0) :
    (rel s b d hd).vec 1 (fun i t => u t i) (fun i t => v t i) :=
  fun i => (h.apply i).rel_one hd

theorem rel_mat {u v : ι → Matrix κ σ KC}
    (h : Twin s b d u v) (hd : d ≤ 0) :
    (rel s b d hd).mat 1 (Matrix.of fun i j t => u t i j) (Matrix.of fun i j t => v t i j) :=
  fun i j => (h.entry i j).rel_one hd

private theorem pointwise {hd : d ≤ 0} {n : ℕ} {u v u' v' : ι → KC}
    (h : (rel s b d hd).r n u v) (e : p ≤ n * d)
    (hu : ∀ t, (EE.Rel.eval t).r n u (u' t)) (hv : ∀ t, (EE.Rel.eval t).r n v (v' t)) :
    Twin s b p u' v' :=
  (Twin.mono h e).congr hu hv

theorem det [Fintype κ] [DecidableEq κ] {u v : ι → Matrix κ κ KC}
    (h : Twin s b d u v) (hd : d ≤ 0) :
    Twin s b (Fintype.card κ * d) (fun t => (u t).det) (fun t => (v t).det) := by
  refine pointwise ((rel s b d hd).det (h.rel_mat hd)) (by simp) (fun t => ?_) (fun t => ?_)
  all_goals
    apply (EE.Rel.eval t).det (p := 1)
    intro _ _; rfl

variable {g g' u u' y y' : ι → KM} {k k' : ι → SW.Vec KC}

theorem symbol (hd : d ≤ 0) (hg : Twin s b d g g') (hu : Twin s b d u u')
    (hk : Twin s b d k k') (hy : Twin s b d y y') :
    Twin s b (8 * d)
      (fun t => EE.symbol (g t) (u t) (k t) (y t))
      (fun t => EE.symbol (g' t) (u' t) (k' t) (y' t)) := by
  have h := (rel s b d hd).symbol (hg.rel_mat hd) (hu.rel_mat hd) (hk.rel_vec hd) (hy.rel_mat hd)
  refine matrix fun i j => pointwise (h i j) (by norm_num) (fun t => ?_) (fun t => ?_)
  all_goals
    apply (EE.Rel.eval t).symbol (p := 1) (q := 1) (r := 1) <;> (repeat' intro) <;> rfl

variable {dg dg' dy dy' : ι → Fin 4 → KM}

theorem linDensity (hd : d ≤ 0)
    {Λ Λ' μ μ' : ι → KC} {ddg ddg' ddy ddy' : ι → Fin 4 → Fin 4 → KM}
    (hΛ : Twin s b d Λ Λ') (hμ : Twin s b d μ μ')
    (hg : Twin s b d g g') (hu : Twin s b d u u')
    (hdg : Twin s b d dg dg') (hddg : Twin s b d ddg ddg')
    (hy : Twin s b d y y') (hdy : Twin s b d dy dy') (hddy : Twin s b d ddy ddy') :
    Twin s b (11 * d)
      (fun t => EE.linDensity (Λ t) (μ t) (g t) (u t) (dg t) (ddg t) (y t) (dy t) (ddy t))
      (fun t => EE.linDensity (Λ' t) (μ' t) (g' t) (u' t) (dg' t) (ddg' t) (y' t) (dy' t)
        (ddy' t)) := by
  have h := (rel s b d hd).linDensity (hΛ.rel_one hd) (hμ.rel_one hd)
    (hg.rel_mat hd) (hu.rel_mat hd)
    (fun i => (hdg.apply i).rel_mat hd) (fun i j => ((hddg.apply i).apply j).rel_mat hd)
    (hy.rel_mat hd) (fun i => (hdy.apply i).rel_mat hd)
    (fun i j => ((hddy.apply i).apply j).rel_mat hd)
  refine matrix fun i j => pointwise (h i j) (by norm_num) (fun t => ?_) (fun t => ?_)
  all_goals
    apply (EE.Rel.eval t).linDensity (p := 1) <;> (repeat' intro) <;> rfl

theorem mid (hd : d ≤ 0) {dk dk' : ι → Fin 4 → SW.Vec KC}
    (hg : Twin s b d g g') (hu : Twin s b d u u')
    (hdg : Twin s b d dg dg') (hk : Twin s b d k k') (hdk : Twin s b d dk dk')
    (hy : Twin s b d y y') (hdy : Twin s b d dy dy') :
    Twin s b (22 * d)
      (fun t => SW.mid (g t) (u t) (dg t) (k t) (dk t) (y t) (dy t))
      (fun t => SW.mid (g' t) (u' t) (dg' t) (k' t) (dk' t) (y' t) (dy' t)) := by
  have d0 := add_nonpos hd hd
  have d1 := add_le_of_nonpos_right (a := d) hd
  rw [show 22 * d = 11 * (d + d) by rarith]
  unfold SW.mid
  exact linDensity d0 zero (refl (Cyan.one.mono d0))
    (hg.mono d1) (hu.mono d1) (hdg.mono d1) zero zero
    (pi fun i => (hk.apply i).smul hy)
    (pi fun i => pi fun j =>
      ((((hdk.apply j).apply i).smul hy).add ((hk.apply i).smul (hdy.apply j))).add
        ((hk.apply j).smul (hdy.apply i)))

end Twin
end

/-! ## Fine geometry -/

variable {c : Scene} {z : K4}
open SW.Rosen (Vec2)

private theorem di_eq (x : KM) : x.det⁻¹ = x⁻¹.det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]

private theorem quality_det {f : MF} (h : c.Gold f) :
    Quality c.D c.R c.g (-4 * c.g) (fun z => (f z).det) := by
  simp only [Matrix.det_apply']
  refine .sum fun σ _ => ?_
  have b := Quality.prod (s := Finset.univ) (fun i _ => h.entry (σ i) i)
  refine ((Quality.const (Price.intCast _)).mul b).mono ?_
  simp

section Geometry

variable [SW.Theory]

private theorem model (h : c.Good) (hz : z ∈ c.D) : c.Model z := by
  have a := h.ready hz
  have g := h.tariff.g_pos
  have setup (v) {w} (e : w ≠ 0) :
      SW.Setup (c.m z) (c.u z) (c.mom v w z) (SW.Rosen.gauge w⁻¹) :=
    SW.Theory.setup_rosen a.symm a.inv (inv_mul_cancel₀ e) v
  have r := setup 0 one_ne_zero
  have inv := Matrix.inv_eq_right_inv r.inv
  have pb := h.bg_inv.price hz
  have pu := Quality.price h.room.u hz
  have near : Price (2 * c.N - 2 * c.g) ((c.bg z)⁻¹ - c.u z) := by
    have e := pb.mul (a.bg.sub_symm.mul pu)
    rw [sub_mul, r.inv, mul_sub, mul_one, ← mul_assoc, Matrix.nonsing_inv_mul _ a.det.isUnit,
      one_mul] at e
    exact e.mono (by rarith)
  have sq (v w) : SW.sq (c.u z) (c.mom v w z) = 0 := SW.Theory.sq_rosen ..
  refine {
    symm := r.g_symm
    inv := inv
    det := Matrix.det_ne_zero_of_right_inverse r.inv
    near := near.mono (by rarith [g])
    di := ?_
    ν_ne := inv_ne_zero (pow_ne_zero _ a.amp_ne)
    setup := setup
    sq := sq
    frame := fun v w e => SW.Theory.frame_pols (setup v e) (sq ..)
      (SW.Theory.coframe_rosen a.symm a.inv a.pol (inv_mul_cancel₀ e) v)
  }
  rw [di_eq, di_eq (c.m z), inv]
  have t : Twin Swatch.dot (2 * c.N - c.g) (-c.g) (fun _ => (c.bg z)⁻¹) (fun _ => c.u z) :=
    ⟨.const pb, .const pu, .const (near.mono (by rarith))⟩
  exact ((t.det (neg_nonpos.mpr g.le)).diff.price ()).mono (by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rarith [g])

private theorem fine_scene (h : c.Good) : c.Fine where
  m := h.room.m
  u := h.room.u
  di := (quality_det h.room.u).congr h.slab.stable fun z hz =>
    ((di_eq _).trans (congrArg Matrix.det (model h hz).inv)).symm
  di_bg := by
    simp only [di_eq]
    exact quality_det h.bg_inv
  ν := h.room.ν
  ν_inv := h.room.ν_inv
  pols hv := Quality.mono (h.room.pols (Quality.const hv)) (by rarith [h.tariff.g_pos])
  mom hv hw := Quality.mono (h.room.mom (Quality.const hv) (Quality.const hw))
    (by rarith [h.tariff.g_pos])
  model _ hz := model h hz

end Geometry

/-! ## Zeroth-order stencil helpers -/

theorem Scene.mom_sub (c : Scene) (v : Vec2 KC) (a b : KC) (z : K4) :
    c.mom v (a - b) z = c.mom v a z - c.mom v b z :=
  sub_smul ..

theorem Scene.mom_neg (c : Scene) (v : Vec2 KC) (a : KC) (z : K4) :
    c.mom v (-a) z = - c.mom v a z :=
  neg_smul ..

variable {ι : Type} [Fintype ι] {s : Swatch ι} {p : ℝ}

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    {f g k : ι → A}

theorem Cyan.sub_symm (h : Cyan s p (fun t => f t - g t)) :
    Cyan s p (fun t => g t - f t) :=
  h.neg.congr fun _ => neg_sub ..

theorem Cyan.sub_trans (h : Cyan s p (fun t => f t - g t))
    (u : Cyan s p (fun t => g t - k t)) : Cyan s p (fun t => f t - k t) :=
  (h.add u).congr fun _ => sub_add_sub_cancel ..

theorem Cyan.of_sub (h : Cyan s p (fun t => f t - g t)) (u : Cyan s p g) :
    Cyan s p f :=
  (h.add u).congr fun _ => sub_add_cancel ..

end

variable {σ : Type} [Fintype σ]

namespace Inked

variable {b : ι → Band σ} {l : ι → Line σ}

theorem scene [Nonempty ι] (h : Inked s c b l) : c.Good :=
  (h.good (Classical.arbitrary ι)).scene

section

variable [Nonempty ι]

theorem hz_price (h : Inked s c b l) (i : σ) :
    Cyan s (-c.g) (fun t => (l t).hz i) :=
  ((h.hz i).mono (by sfee h.scene.tariff)).of_sub (h.refHz i)

theorem tune_price (h : Inked s c b l) (i : σ) :
    Cyan s (-c.g) (fun t => (l t).tune i) :=
  ((h.tune i).mono (by sfee h.scene.tariff)).of_sub (h.refHz i)

theorem k_near (h : Inked s c b l) (hz : z ∈ c.D) (i : σ) :
    Cyan s (c.N - 2 * c.p) (fun t => (l t).k i z - (b t).mom c z i) := by
  have r := (h.scene.room_cyan s hz).mom (h.v i) (h.hz i)
  simp only [Scene.mom_sub] at r
  exact ((h.detune i hz).mono (by sfee h.scene.tariff)).sub_trans
    (Cyan.mono r (by sfee h.scene.tariff))

end

private theorem tone_all (h : Inked s c b l) (hz : z ∈ c.D) : Tone s c b l z := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    constructor <;> intro <;> exact .empty
  | inr _ =>
    have r := h.scene.room_cyan s hz
    have g := r.g
    have u (i) : Cyan s (-10 * c.g) (fun t => (b t).mom c z i) :=
      Cyan.mono (r.mom (h.v i) (h.refHz i)) (by rarith [g])
    have k (i) : Cyan s (-10 * c.g) (fun t => (l t).k i z) :=
      ((h.k_near hz i).mono (by sfee h.scene.tariff)).of_sub (u i)
    exact {
      pols := fun i => Cyan.mono (r.pols (h.v i)) (by rarith [g])
      mom := u
      total := fun _ => .sum fun i _ => u i
      k := k
      kSum := fun _ => .sum fun i _ => k i
      near := fun I => by
        simp only [Line.kSum, Band.total, Tree.mom, ← Finset.sum_sub_distrib]
        exact .sum fun i _ => h.k_near hz i
    }

end Inked

private theorem fine_line {b : Band σ} {l : Line σ} (h : l.Good c b) : l.Fine c :=
  have k (i) : Quality c.D c.R c.w (-10 * c.g) (l.k i) :=
    ⟨h.pitch.k i, h.pitch.k_lifts i, fun _ hz =>
      (((h.inked Swatch.dot).tone_all hz).k i).price ()⟩
  ⟨k, fun _ => .sum fun i _ => k i⟩

end

theorem provide_fine [SW.Theory] : FineTheory where
  scene := fine_scene
  line := fine_line
  tone h _ hz := h.tone_all hz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Solo.provide_fine

/-! ## Comparing linear costs

A low frequency remainder, a mid and a principal part. We pass to
Rosen geometry in both mid and principal; and there we can use just
longitudinal derivatives.

* `linear_major`: coarse, compare to principal part alone at
  approximately the momentum.
* `linear_minor`: precise principal part (at a *very* good
  approximation) with longitudinal correction (allowing cruder
  approximations).
-/

section
variable [Zoom] {ι : Type} [Fintype ι] {s : Swatch ι} {c : Scene} {z : K4}
open SW.Rosen (atS)
open EE.Spot (dm dv)

/-- Field assumptions for the linear comparison. Not trying to
optimize: can lose two derivative costs even on undifferentiated inputs. -/
structure Mild {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    (s : Swatch ι) (c : Scene) (f : ι → K4 → A) : Prop where
  width (t) : Width c.D c.R c.w (f t)
  cyan : ∀ ⦃z⦄, z ∈ c.D → Cyan s (-2 * c.w) (fun t => f t z)

def Scene.major (c : Scene) (z : K4) (p : SW.Vec KC) (y : KM) : KM :=
  c.ν z • EE.symbol (c.m z) (c.u z) p y

def Scene.minor (c : Scene) (k : K4 → SW.Vec KC) (y : MF) (z : K4) : KM :=
  (KC.I * c.ν z) • SW.mid (c.m z) (c.u z) (atS (Cal.D 3 c.m z))
    (k z) (atS (Cal.D 3 k z))
    (y z) (atS (Cal.D 3 y z))

namespace Scene

variable (c : Scene) (k : K4 → SW.Vec KC) (y : MF) (z : K4)

private def lo : KM :=
  (c.n ^ 2)⁻¹ • EE.Spot.linDensity c.Λ c.μ c.bg y z

private def mezzo : KM :=
  (KC.I * c.μ z) • SW.mid (c.bg z) (c.bg z)⁻¹ (dm c.bg z)
    (k z) (dv k z) (y z) (dm y z)

private def hi : KM :=
  c.μ z • EE.symbol (c.bg z) (c.bg z)⁻¹ (k z) (y z)

private theorem linear_eq :
    c.linearCost k y z = c.lo y z + c.n⁻¹ • c.mezzo k y z + c.hi k y z := by
  rw [linearCost, mezzo, smul_smul, div_eq_mul_inv, mul_comm _ c.n⁻¹]
  rfl

end Scene

variable {k K' : ι → K4 → SW.Vec KC} {y Y : ι → MF} {p : ι → SW.Vec KC}

namespace Scene.Good

theorem cyan_n (h : c.Good) (s : Swatch ι) : Cyan s (-c.N) (fun _ => c.n) :=
  .const h.n.price

theorem cyan_n_inv (h : c.Good) (s : Swatch ι) : Cyan s c.N (fun _ => c.n⁻¹) :=
  .const (by simpa only [neg_neg] using h.n.low.inv)

variable [ArcTheory]

private theorem low_est (h : c.Good) (hy : Mild s c y) (hz : z ∈ c.D) :
    Cyan s (3 * c.N / 2) (fun t => c.lo (y t) z) := by
  have t := h.tariff
  have d : -5 * c.w ≤ 0 := by sfee t
  have gw := t.g_lt_w.le
  have e := t.R_neg.le.trans t.g_pos.le
  have dy := cyan_dm h.stable_w (e.trans gw) hy.width hy.cyan hz
  have ddy := cyan_ddm h.stable_w (e.trans gw) hy.width hy.cyan hz
  have dg := (h.bg.dm h.slab.stable e).price hz
  have ddg := (h.bg.ddm h.slab.stable e).price hz
  have g : -5 * c.w ≤ -c.g := by sfee t
  have lin := (Twin.linDensity (b := 0) d
    (.refl (.const (h.Λ.mono (by sfee t))))
    (.refl (.const ((h.μ.price hz).mono g)))
    (.refl (.const ((h.bg.price hz).mono g)))
    (.refl (.const ((h.bg_inv.price hz).mono g)))
    (.refl (.const (dg.mono (by sfee t))))
    (.refl (.const (ddg.mono (by sfee t))))
    (.refl ((hy.cyan hz).mono (by sfee t)))
    (.refl (dy.mono (by sfee t)))
    (.refl (ddy.mono (by sfee t)))).left
  simp only [lo, pow_two, mul_inv]
  exact (((h.cyan_n_inv s).mul (h.cyan_n_inv s)).smul lin).mono (by sfee t)

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f F : ι → K4 → A}

/-- Compare actual and longitudinal derivatives of nearby fields. -/
private theorem longitudinal (h : c.Good) (hf : Mild s c f)
    (hF : ∀ t, Width c.D c.R c.w (F t))
    (e : ∀ ⦃z⦄, z ∈ c.D → Cyan s (2 * c.h) (fun t => f t z - F t z))
    (hz : z ∈ c.D) :
    Twin s (2 * c.h) (-5 * c.w) (fun t => f t z) (fun t => F t z) ∧
      Twin s (2 * c.h) (-5 * c.w) (fun t i => Cal.D i (f t) z)
        (fun t => atS (Cal.D 3 (F t) z)) := by
  have r := h.tariff
  have b : 0 ≤ 2 * c.h := by sfee r
  refine ⟨.of_diff b ((hf.cyan hz).mono (by sfee r)) ((e hz).mono (by sfee r)), Twin.pi ?_⟩
  intro i
  have dy := cyan_D h.stable_w hf.width hf.cyan hz i
  refine .of_diff b (dy.mono (by unfold rate; split <;> sfee r)) ?_
  by_cases hi : i = 3
  · subst i
    have hd := cyan_D h.stable_w (fun t => (hf.width t).sub (hF t)) e hz 3
    refine (hd.mono (by simp only [rate, ↓reduceIte]; sfee r)).congr fun t => ?_
    rw [atS, ite_eq_left rfl]
    exact (((hf.width t).atZ hz).hasDifZ _ |>.sub (((hF t).atZ hz).hasDifZ _)).difZ
  simp only [atS, ite_eq_right hi, sub_zero]
  exact dy.mono (by simp only [rate, ite_eq_right hi]; sfee r)

end

variable [FineTheory]

omit [ArcTheory] in
/-- Geometry comparison elements. -/
private theorem geom (h : c.Good) {b : ℝ} (hb : 0 ≤ b) (bN : b ≤ 2 * c.N)
    (s : Swatch ι) (hz : z ∈ c.D) :
    Twin s b (-5 * c.w) (fun _ => c.bg z) (fun _ => c.m z) ∧
    Twin s b (-5 * c.w) (fun _ => (c.bg z)⁻¹) (fun _ => c.u z) ∧
    Twin s b (-5 * c.w) (fun _ => c.μ z) (fun _ => c.ν z) := by
  have g : -5 * c.w ≤ -c.g := by sfee h.tariff
  have fee : b + -5 * c.w ≤ 2 * c.N := by sfee h.tariff [bN]
  exact ⟨.of_diff hb (.const ((h.bg.price hz).mono g)) (.const ((h.ready hz).bg.mono fee)),
    .of_diff hb (.const ((h.bg_inv.price hz).mono g))
      (.const ((h.model hz).near.mono (by sfee h.tariff [bN]))),
    .of_diff hb (.const ((h.μ.price hz).mono g)) (.const ((h.ready hz).μ.mono fee))⟩

omit [ArcTheory] in
private theorem high_cmp (h : c.Good) (hk : Mild s c k) (hy : Mild s c y)
    {b : ℝ} (hb : 0 ≤ b) (bN : b ≤ 2 * c.N) (hz : z ∈ c.D)
    (e : Cyan s b (fun t => k t z - p t)) :
    Cyan s (b - 100 * c.w) (fun t =>
      c.hi (k t) (y t) z - c.major z (p t) (y t z)) := by
  have r := h.tariff
  have g : -5 * c.w ≤ -2 * c.w := by sfee r
  obtain ⟨bg, u, μ⟩ := h.geom hb bN s hz
  exact (μ.smul (Twin.symbol (by sfee r) bg u
    (.of_diff hb ((hk.cyan hz).mono g) (e.mono (by sfee r)))
    (.refl ((hy.cyan hz).mono g)))).diff.mono (by sfee r)

private theorem mezzo_cmp (h : c.Good) (hk : Mild s c k) (hy : Mild s c y)
    (hK : ∀ t, Width c.D c.R c.w (K' t))
    (hY : ∀ t, Width c.D c.R c.w (Y t))
    (ek : ∀ ⦃z⦄, z ∈ c.D → Cyan s (2 * c.h) (fun t => k t z - K' t z))
    (ey : ∀ ⦃z⦄, z ∈ c.D → Cyan s (2 * c.h) (fun t => y t z - Y t z))
    (hz : z ∈ c.D) :
    Twin s (2 * c.h) (-200 * c.w)
      (fun t => c.mezzo (k t) (y t) z) (fun t => c.minor (K' t) (Y t) z) := by
  have r := h.tariff
  have g := r.g_lt_w.le
  have mg : Mild s c (fun _ => c.bg) :=
    ⟨fun _ => h.bg.width.mono le_rfl g,
      fun _ hx => .const ((h.bg.price hx).mono (by sfee r))⟩
  obtain ⟨-, u, μ⟩ := h.geom (b := 2 * c.h) (by sfee r) (by sfee r) s hz
  obtain ⟨bg, dg⟩ := h.longitudinal mg (fun _ => h.fine.m.width.mono le_rfl g)
    (fun _ hx => .const ((h.ready hx).bg.mono (by sfee r))) hz
  obtain ⟨tk, dk⟩ := h.longitudinal hk hK ek hz
  obtain ⟨ty, dy⟩ := h.longitudinal hy hY ey hz
  have e := ((Twin.mul (.refl (.const Price.I)) μ).smul
    (Twin.mid (by sfee r) bg u dg tk dk ty dy))
  refine (e.mono (by sfee r)).congr (fun t => ?_) (fun _ => rfl)
  rw [mezzo, funext (dm_D (h.bg.width.atZ hz)), funext (dv_D ((hk.width t).atZ hz)),
    funext (dm_D ((hy.width t).atZ hz))]

/-- To first order, only the principal part matters. -/
theorem linear_major (h : c.Good) (hk : Mild s c k) (hy : Mild s c y)
    (hz : z ∈ c.D) (e : Cyan s (9 * c.N / 10) (fun t => k t z - p t)) :
    Cyan s (4 * c.N / 5) (fun t =>
      c.linearCost (k t) (y t) z - c.major z (p t) (y t z)) := by
  have r := h.tariff
  have mezzo := (h.mezzo_cmp hk hy hk.width hy.width
    (by intro _ _; simp only [sub_self]; exact .zero)
    (by intro _ _; simp only [sub_self]; exact .zero) hz).left
  simp only [linear_eq]
  simp_rw [add_sub_assoc (_ + _)]
  exact (((h.low_est hy hz).mono (by sfee r)).add
      (((h.cyan_n_inv s).smul mezzo).mono (by sfee r))).add
    ((h.high_cmp hk hy (by sfee r) (by sfee r) hz e).mono (by sfee r))

/-- After a more precise principal subtraction, we can read a
longitudinal mid. -/
theorem linear_minor (h : c.Good) (hk : Mild s c k) (hy : Mild s c y)
    (hK : ∀ t, Width c.D c.R c.w (K' t))
    (hY : ∀ t, Width c.D c.R c.w (Y t))
    (ek : ∀ ⦃z⦄, z ∈ c.D → Cyan s (2 * c.h) (fun t => k t z - K' t z))
    (ey : ∀ ⦃z⦄, z ∈ c.D → Cyan s (2 * c.h) (fun t => y t z - Y t z))
    (hz : z ∈ c.D) (e : Cyan s (2 * c.N) (fun t => k t z - p t)) :
    Cyan s (3 * c.h / 2) (fun t =>
      c.n • (c.linearCost (k t) (y t) z - c.major z (p t) (y t z)) -
        c.minor (K' t) (Y t) z) := by
  have r := h.tariff
  have lo := (h.cyan_n s).smul (h.low_est hy hz)
  have hi := (h.cyan_n s).smul (h.high_cmp hk hy (by sfee r) le_rfl hz e)
  have mezzo := (h.mezzo_cmp hk hy hK hY ek ey hz).diff
  refine ((lo.mono (by sfee r)).add
    ((mezzo.mono (by sfee r)).add (hi.mono (by sfee r)))).congr fun t => ?_
  rw [linear_eq, add_sub_assoc (_ + _), smul_add, smul_add,
    smul_inv_smul₀ h.n.ne_zero, sub_add_eq_add_sub, ← add_sub_assoc, add_assoc]

end Scene.Good
end

/-! ## Stripping the steps

Some purely algebraic consequences of a fixed-point equation, i.e.
looking at one step and using no analytic information. In particular,
if the taper equals one we can read off some of the exact tests.
-/

section

variable [Zoom]
open SW.Rosen (Vec2 gauge)

namespace Scene

section
variable (c : Scene)

theorem lin_render (v : Vec2 KC) (z : K4) :
    IsLinearMap KC (c.render v z) where
  map_add a b := by rw [render, render, render, (SW.lin_writeTT _).map_add, smul_add]
  map_smul d a := by rw [render, render, (SW.lin_writeTT _).map_smul, smul_comm]

theorem lin_label (v : Vec2 KC) (z : K4) :
    IsLinearMap KC (c.label v z) where
  map_add a b := by rw [label, label, label, (SW.lin_readTT ..).map_add, smul_add]
  map_smul d a := by rw [label, label, (SW.lin_readTT ..).map_smul, smul_comm]

theorem lin_omega (v : Vec2 KC) (w : KC) (z : K4) :
    IsLinearMap KC (c.omega v w z) where
  map_add a b := by
    funext j
    rw [Pi.add_apply]
    unfold omega
    rw [(SW.lin_pair _).map_add, mul_add]
  map_smul d a := by
    funext j
    rw [Pi.smul_apply]
    unfold omega
    rw [(SW.lin_pair _).map_smul, mul_smul_comm]

/-- Drive plus chord correction, in the fixed-point equation. -/
def token (v : Vec2 KC) (w : KC) (y f : MF) (z : K4) : SW.Lane KC :=
  c.average (fun x => c.label v x (y x)) z + c.take (c.drive v w f) z

structure SoloNull (v : Vec2 KC) (w : KC) (y f : MF) (z : K4) (a : SW.Lane KC) : Prop where
  slice : SW.Slice (gauge w⁻¹) (y z)
  label : c.label v z (y z) =
    a + c.taper z • (c.label v z (y z) - c.token v w y f z)
  rem : y z - c.render v z (c.label v z (y z)) =
    -(c.taper z • (c.ν z)⁻¹ • SW.complement (c.m z) (c.mom v w z) (gauge w⁻¹)
      (f z - c.major z (c.mom v w z) (y z)))
  token : c.taper z = 1 → a = c.token v w y f z
  test : c.taper z = 1 → c.drive v w f z = 0 →
    SW.test (c.mom v w z) (gauge w⁻¹) (f z) = 0

structure SoloVirtual (z : K4) (p v : SW.Vec KC) (iq : KC) (y f : KM) : Prop where
  slice : SW.Slice v y
  rem : y = -(c.taper z • (c.ν z)⁻¹ •
    SW.virtual (c.m z) p v iq (f - c.major z p y))
  test : c.taper z = 1 → SW.test p v f = 0

end

variable {c : Scene} {z : K4}
variable [FineTheory]

namespace Good

theorem render_tt (h : c.Good) (hz : z ∈ c.D)
    (v : Vec2 KC) {w : KC} (hw : w ≠ 0) (a : SW.Lane KC) :
    SW.TT (c.u z) (c.mom v w z) (gauge w⁻¹) (c.render v z a) :=
  (((h.model hz).frame v hw).tt_writeTT a).smul _

theorem label_render (h : c.Good) (hz : z ∈ c.D) (v : Vec2 KC) (a : SW.Lane KC) :
    c.label v z (c.render v z a) = a := by
  rw [Scene.label, render, (SW.lin_readTT ..).map_smul,
    inv_smul_smul₀ (h.ready hz).amp_ne,
    ((h.model hz).frame v one_ne_zero).read_write]

omit [FineTheory] in
theorem render_label (h : c.Good) (hz : z ∈ c.D) (v : Vec2 KC) (y : KM) :
    c.render v z (c.label v z y) =
      SW.writeTT (c.pols v z) (SW.readTT (c.u z) (c.pols v z) y) := by
  rw [render, Scene.label, (SW.lin_writeTT _).map_smul, smul_inv_smul₀ (h.ready hz).amp_ne]

variable [SW.Theory]

theorem solo_virtual (h : c.Good) (hz : z ∈ c.D)
    {p v : SW.Vec KC} {iq : KC} {y f : KM}
    (hs : SW.Setup (c.m z) (c.u z) p v) (hi : iq * SW.sq (c.u z) p = 1)
    (e : y = c.virtualStep z p v iq y f) :
    c.SoloVirtual z p v iq y f := by
  unfold virtualStep at e
  have hn := (h.model hz).ν_ne
  have L := SW.lin_virtual (c.m z) p v iq
  have slice : SW.Slice v y := by
    rw [e]
    exact ((SW.Theory.slice_cut hs.gauge y).sub
      ((SW.Theory.slice_virtual hs.gauge _ _ f).smul _)).smul _
  refine ⟨slice, ?_, fun t => ?_⟩
  · rw [L.map_sub, major, L.map_smul, smul_sub (c.ν z)⁻¹,
      inv_smul_smul₀ hn, SW.Theory.virtual_symbol hs hi slice.1,
      ← smul_neg, neg_sub]
    exact e
  · rw [t, one_smul, SW.Theory.cut_slice p slice] at e
    have zf : SW.virtual (c.m z) p v iq f = 0 :=
      (smul_eq_zero.mp (sub_eq_self.mp e.symm)).resolve_left (inv_ne_zero hn)
    rw [← SW.Theory.symbol_virtual hs hi f, zf.trans L.map_zero.symm,
      SW.Theory.symbol_virtual hs hi, (SW.lin_test ..).map_zero]

theorem label_complement (h : c.Good) (hz : z ∈ c.D)
    (v : Vec2 KC) {w : KC} (hw : w ≠ 0) (f : KM) :
    c.label v z (SW.complement (c.m z) (c.mom v w z) (gauge w⁻¹) f) = 0 := by
  have r := h.model hz
  funext j
  rw [Scene.label, Pi.smul_apply, SW.readTT,
    SW.Theory.pair_tt_complement (r.setup v hw) (r.sq ..) ((r.frame v hw).tt j),
    mul_zero, smul_zero, Pi.zero_apply]

theorem omega_major (h : c.Good) (hz : z ∈ c.D)
    (v : Vec2 KC) {w : KC} (hw : w ≠ 0) (w' : KC) {y : KM} (hy : y.IsSymm) :
    c.omega v w' z (c.major z (c.mom v w z) y) = 0 := by
  have r := h.model hz
  funext j
  rw [omega, major, (SW.lin_pair _).map_smul,
    SW.Theory.pair_tt_symbol (r.setup v hw) (r.sq ..) ((r.frame v hw).tt j) hy,
    smul_zero, mul_zero, Pi.zero_apply]

private theorem null_test (h : c.Good) (hz : z ∈ c.D)
    {v : Vec2 KC} {w : KC} (hw : w ≠ 0) {f : MF}
    (hf : SW.complement (c.m z) (c.mom v w z) (gauge w⁻¹) (f z) = 0)
    (hd : c.drive v w f z = 0) :
    SW.test (c.mom v w z) (gauge w⁻¹) (f z) = 0 := by
  have r := h.model hz
  have ne := div_ne_zero (neg_ne_zero.mpr KC.I_ne_zero)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (show (4 : KC) ≠ 0 by norm_num)
      (h.ready hz).amp_ne) hw) r.ν_ne)
  have u := (smul_eq_zero.mp hd).resolve_left h.n.ne_zero
  have pair (j) : EE.pair (c.pols v z j) (f z) = 0 :=
    (mul_eq_zero.mp (congrFun u j)).resolve_left ne
  have hs := r.setup v hw
  have m := SW.Theory.symbol_complement hs (r.sq ..) (r.frame v hw) (f z)
  rw [hf, (SW.Theory.symbol_eq_zero hs (r.sq ..) (SW.slice_zero _)).mpr (SW.tt_zero ..)] at m
  simpa only [pair, mul_zero, zero_smul, Finset.sum_const_zero, sub_zero] using m.symm

theorem solo_null (h : c.Good) (hz : z ∈ c.D)
    {v : Vec2 KC} {w : KC} (hw : w ≠ 0) {y f : MF} {a : SW.Lane KC}
    (e : y z = c.nullStep v w y f z a) :
    c.SoloNull v w y f z a := by
  have r := h.model hz
  have hs := r.setup v hw
  let p := c.mom v w z
  let tok := c.token v w y f z
  change y z = c.render v z a + c.taper z •
    (SW.cut p (gauge w⁻¹) (y z) -
      (c.ν z)⁻¹ • SW.complement (c.m z) p (gauge w⁻¹) (f z) - c.render v z tok) at e
  have slice : SW.Slice (gauge w⁻¹) (y z) := by
    rw [e]
    exact (h.render_tt hz v hw a).slice.add
      ((((SW.Theory.slice_cut hs.gauge (y z)).sub
        ((SW.Theory.slice_complement hs.gauge _ _).smul _)).sub
          (h.render_tt hz v hw tok).slice).smul _)
  rw [SW.Theory.cut_slice p slice] at e
  have l := congrArg (c.label v z) e
  have L := c.lin_label v z
  rw [L.map_add, L.map_smul, L.map_sub, L.map_sub, L.map_smul,
    h.label_complement hz v hw, smul_zero, sub_zero, h.label_render hz, h.label_render hz] at l
  have token (t : c.taper z = 1) : a = tok := by
    rw [t, one_smul, add_comm, sub_add_eq_add_sub, add_sub_assoc] at l
    exact sub_eq_zero.mp (add_eq_left.mp l.symm)
  refine ⟨slice, l, ?_, token, fun t hd => ?_⟩
  · have s := congrArg (c.render v z) l
    have R := c.lin_render v z
    rw [R.map_add, R.map_smul, R.map_sub] at s
    refine (congrArg₂ (· - ·) e s).trans ?_
    have J := SW.lin_complement (c.m z) p (gauge w⁻¹)
    rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right,
      sub_right_comm, h.render_label hz, J.map_sub, major, J.map_smul,
      smul_sub (c.ν z)⁻¹, inv_smul_smul₀ r.ν_ne,
      SW.Theory.complement_symbol hs (r.sq ..) (r.frame v hw) slice.1,
      SW.Theory.cut_slice p slice, ← smul_neg, neg_sub]
  · apply h.null_test hz hw _ hd
    rw [t, one_smul, token t, add_comm, sub_add_cancel] at e
    exact (smul_eq_zero.mp (sub_eq_self.mp e.symm)).resolve_left (inv_ne_zero r.ν_ne)

end Good
end Scene

variable {σ : Type} [Fintype σ] {c : Scene} {z : K4} {b : Band σ} {I : Finset σ}

theorem Band.Good.setup [FineTheory] (h : b.Good c) (hv : Virtual I) (hz : z ∈ c.D) :
    SW.Setup (c.m z) (c.u z) (b.total c I z) (b.gauge I z) :=
  let g := h.scene.model hz
  ⟨g.symm, (g.setup 0 one_ne_zero).inv, h.gauge_pair hv hz⟩

theorem Band.Good.iq_mul (h : b.Good c) (hv : Virtual I) (hz : z ∈ c.D) :
    b.iq c I z * SW.sq (c.u z) (b.total c I z) = 1 :=
  inv_mul_cancel₀ (h.sq_ne hv hz)

namespace Line.Good

variable {l : Line σ}

theorem tune_ne (h : l.Good c b) (i : σ) : l.tune i ≠ 0 :=
  (h.pitch.tune_low i).ne_zero

variable [FineTheory] [SW.Theory]

theorem virt (h : l.Good c b) (hv : Virtual I) (hz : z ∈ c.D) :
    c.SoloVirtual z (b.total c I z) (b.gauge I z) (b.iq c I z) (l.y c I z) (l.f c I z) :=
  h.scene.solo_virtual hz (h.band.setup hv hz) (h.band.iq_mul hv hz) (h.virtual hv hz)

theorem single_null (h : l.Good c b) (hz : z ∈ c.D) (i : σ) :
    c.SoloNull (b.v i) (l.tune i) (l.y c {i}) (l.f c {i}) z (l.input i z) :=
  h.scene.solo_null hz (h.tune_ne i) (h.single i hz)

theorem opp_null (h : l.Good c b) (size : Fintype.card σ = 24)
    (hz : z ∈ c.D) (i : σ) :
    c.SoloNull (b.v i) (-l.tune i) (l.yOpp c i) (l.fOpp c i) z 0 :=
  h.scene.solo_null hz (neg_ne_zero.mpr (h.tune_ne i)) (h.opp size i hz)

end Line.Good
end

/-! ## Comparisons for cheap lines -/

section

variable [Zoom] {σ : Type} [Fintype σ] {c : Scene} {z : K4} {I : Finset σ}
    {ι : Type} [Fintype ι]

structure Warm (s : Swatch ι) (c : Scene)
    (b : ι → Band σ) (l : ι → Line σ) : Prop where
  ink : Inked s c b l
  cheap : CheapSet s c l

theorem Line.Good.dot {b : Band σ} {l : Line σ} (h : l.Good c b) (hc : l.Cheap c) :
    Warm Swatch.dot c (fun _ => b) (fun _ => l) :=
  ⟨h.inked _, fun _ hI _ hz => .const (hc hI hz)⟩

def Band.prev (b : Band σ) (c : Scene) (I : Finset σ) (z : K4) (x : KM) : KM :=
  -(c.taper z • SW.virtual (c.m z) (b.total c I z) (b.gauge I z) (b.iq c I z) x)

omit [Fintype σ] in
theorem Band.prev_zero (b : Band σ) (c : Scene) (I : Finset σ) (z : K4) :
    b.prev c I z 0 = 0 := by
  rw [Band.prev, (SW.lin_virtual ..).map_zero, smul_zero, neg_zero]

variable {s : Swatch ι} {b : ι → Band σ} {l : ι → Line σ}

namespace Warm

theorem good (h : Warm s c b l) (t : ι) : (l t).Good c (b t) :=
  h.ink.good t

theorem split [RecipeTheory] (h : Warm s c b l) : Split s c b l :=
  RecipeTheory.split h.ink h.cheap

theorem receipt [RecipeTheory] (h : Warm s c b l) (t : ι) : (l t).Receipt c (b t) :=
  RecipeTheory.receipt (h.good t) (h.cheap.get t)

variable [Nonempty ι]

theorem scene (h : Warm s c b l) : c.Good := h.ink.scene

theorem size (h : Warm s c b l) : Fintype.card σ = 24 ∨ Fintype.card σ = 2 :=
  (h.good (Classical.arbitrary ι)).band.size

theorem singleton (h : Warm s c b l) (i : σ) : Proper {i} :=
  (h.good (Classical.arbitrary ι)).band.singleton i

theorem proper_rest (h : Warm s c b l) (i : σ) : Proper (rest i) :=
  (h.good (Classical.arbitrary ι)).band.proper_rest i

theorem mild_y (h : Warm s c b l) (hI : Proper I) : Mild s c (fun t => (l t).y c I) where
  width t := ((h.good t).y hI).choose_spec.width
  cyan _ hz := (h.cheap hI hz).mono (by sfee h.scene.tariff)

variable [FineTheory]

theorem mild_k (h : Warm s c b l) (i : σ) : Mild s c (fun t => (l t).k i) where
  width t := (h.good t).pitch.k i
  cyan _ hz := ((h.ink.tone hz).k i).mono (by sfee h.scene.tariff)

theorem mild_kSum (h : Warm s c b l) (I : Finset σ) : Mild s c (fun t => (l t).kSum I) where
  width t := ((h.good t).fine.kSum I).width
  cyan _ hz := ((h.ink.tone hz).kSum I).mono (by sfee h.scene.tariff)

variable [RecipeTheory] [ArcTheory] [SW.Theory]

/-- Transfer an approximation for the interaction into an
approximation for the wave, in virtual channels. -/
theorem virtual (h : Warm s c b l) (hv : Virtual I) (hz : z ∈ c.D)
    {q : ℝ} (hq : q ≤ c.h) {x : ι → KM}
    (he : Cyan s q (fun t => (l t).current c (b t) I z - x t)) :
    Cyan s (q - 1000 * c.g) (fun t => (l t).y c I z - (b t).prev c I z (x t)) := by
  have g := h.scene.tariff
  have room := h.scene.room_cyan s hz
  have tn := h.ink.tone hz
  have cmp := h.scene.linear_major (h.mild_kSum I) (h.mild_y hv.proper) hz
    ((tn.near I).mono (by sfee g))
  have split := h.split.rem hv.proper hz
  have small : I.card ≠ 23 := by unfold Virtual at hv; have := h.size; omega
  simp only [Line.rem, Scene.enh, ite_eq_right small, one_smul] at split
  have err : Cyan s (q - 2 * c.g) (fun t =>
      ((l t).f c I z - c.major z ((b t).total c I z) ((l t).y c I z)) - c.ν z • x t) := by
    refine (((split.mono (by sfee g [hq])).add (cmp.mono (by sfee g [hq]))).add
      ((Cyan.smul room.ν he).mono (by rarith))).congr fun t => ?_
    rw [sub_add_eq_add_sub, sub_add_sub_cancel, smul_sub, sub_add_sub_cancel]
  have fee : -10 * c.g ≤ -c.g := by sfee g
  have v := (Meter.cyan s).virtual (by sfee g) (Cyan.mono room.m fee) (tn.total I)
    ((h.ink.gauge hv hz).mono fee) ((h.ink.iq hv hz).mono fee) err
  have τ := Cyan.const (s := s) (h.scene.ready hz).taper
  refine ((τ.smul (Cyan.smul room.ν_inv v)).neg.mono (by sfee g)).congr fun t => ?_
  have a := (h.good t).virt hv hz
  have L := SW.lin_virtual (c.m z) ((b t).total c I z) ((b t).gauge I z) ((b t).iq c I z)
  rw [L.map_sub, L.map_smul, smul_sub, inv_smul_smul₀ (h.scene.model hz).ν_ne,
    smul_sub, neg_sub', ← a.rem, Band.prev]

end Warm
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
