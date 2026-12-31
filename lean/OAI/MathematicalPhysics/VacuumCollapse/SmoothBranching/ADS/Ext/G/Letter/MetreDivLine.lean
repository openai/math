module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.EdgeLetter

/-!
# The compact divergence as a bundle map

The divergence is linear in the residual, so we can display it
as a table of coefficients depending only on metric jets. This
is useful in differentiating a residual equation to high order,
since terms killed by smallness can be recognized before doing
any symbolic expansion of differentiated coefficients.

We expose the sleeve property for the table near the background
(bundle holomorphy jointly with the base point). We include the
complex version for debts with phases.

Main API:

* `resDiv_eq` writes the residual as a contraction with `drope`.
* The contraction `applyDiv` is bilinear; see also
  `price_applyDiv`, `applyDiv_smul`, `applyDiv_smul_left`.
* `drope_tube`, `drope_tube_KC` give the regularity and estimates
  on the day's aperture, in the form of `Tube` as for `ein`.
* `resDiv_wash`, `resDiv_re_im` give the extension of scalars compatibility.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith
open ZoomCalc
open scoped Matrix

local notation "I" => Fin 4
variable {E : Type}

/-- Table of bundle map coefficients (not optimized for size).
The slots stand for:
* ω times dual metric;
* ω times dual metric times Christoffels (one slot shared);
* dual metric times dω.
-/
abbrev DivTable (E : Type) :=
  (I → I → E) × (I → I → I → I → E) × (I → I → I → E)

def contractDiv [CommRing E] (t : DivTable E) (h : Bundle (Sq 4 E)) : Col 4 E :=
  fun i =>
    ∑ a, ∑ b,
      ((t.1 a b * h.2.1 a b i -
        ∑ j, (t.2.1 a b j b * h.1 j i + t.2.1 a b j i * h.1 b j)) +
      t.2.2 a b i * h.1 a b -
      t.2.2 a b b * h.1 i a * 4)

section
variable [CommRing E]

theorem contractDiv_bilinear (R : Type) [CommRing R] [Algebra R E] :
    IsBilinearMap R (contractDiv (E := E)) := by
  constructor <;> intro _ _ _ <;> funext i <;> dsimp [contractDiv]
  case add_left | add_right =>
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    abel
  case smul_left | smul_right =>
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_add, ← Finset.smul_sum]

end

section

variable [Field E] [Algebra ℚ E]

def fillDiv (z : E) (dz : Col 4 E) (g : Bundle (Sq 4 E)) : DivTable E :=
  let u := g.1⁻¹
  (fun a b => z * u a b,
   fun a b j i => z * u a b * EE.christ u g.2.1 j a i,
   fun a b i => u a b * dz i)

theorem contractDiv_fillDiv (z : E) (dz : Col 4 E) (g h : Bundle (Sq 4 E)) :
    contractDiv (fillDiv z dz g) h =
      z • EE.divCov g.1⁻¹ (EE.christ g.1⁻¹ g.2.1) h.1 h.2.1 +
      EE.pair g.1⁻¹ h.1 • dz - (4 : E) • (h.1 *ᵥ (g.1⁻¹ *ᵥ dz)) := by
  funext i
  dsimp [contractDiv, fillDiv, EE.divCov, EE.nabla, EE.pair, Matrix.mulVec, dotProduct]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [mul_sub, Finset.mul_sum, mul_add, mul_assoc]
  rw [mul_comm (dz i), ← mul_assoc _ (dz b), mul_comm (h.1 i a), mul_comm _ (4 * _), mul_assoc]

end

variable [Zoom]

/-- Contraction of the table with the residual jet. -/
def applyDiv [Field E] [Algebra K E] :
    DivTable E →ₗ[K] Bundle (Sq 4 E) →ₗ[K] Col 4 E :=
  (contractDiv_bilinear K).toLinearMap

section
variable [Field E] [Algebra K E]

theorem applyDiv_smul (t : DivTable E) (c : E) (h : Bundle (Sq 4 E)) :
    applyDiv t (c • h) = c • applyDiv t h :=
  (contractDiv_bilinear E).smul_right c t h

theorem applyDiv_smul_left (c : E) (t : DivTable E) (h : Bundle (Sq 4 E)) :
    applyDiv (c • t) h = c • applyDiv t h :=
  (contractDiv_bilinear E).smul_left c t h

theorem price_applyDiv [Prices E] [PriceGroup E] [PriceMul E] [PriceOne E]
    {t : DivTable E} {h : Bundle (Sq 4 E)} {p q : ℝ}
    (ht : Price p t) (hh : Price q h) : Price (p+q) (applyDiv t h) := by
  intro i
  change Price _ (contractDiv t h i)
  refine .sum fun a _ => .sum fun b _ => ?_
  refine .sub (.add (.sub ?_ (.sum fun j _ => .add ?_ ?_)) ?_) ?_
  · exact (ht.1 a b).mul (hh.2.1 a b i)
  · exact (ht.2.1 a b j b).mul (hh.1 j i)
  · exact (ht.2.1 a b j i).mul (hh.1 b j)
  · exact (ht.2.2 a b i).mul (hh.1 a b)
  · exact (((ht.2.2 a b b).mul (hh.1 i a)).mul (.ofNat 4)).mono (by rarith)

end

/-! ## Compatibility of the table with extension of scalars -/

open Tint (re im wash)

theorem wash_K (x : K) : wash x = algebraMap K KC x := by
  apply KC.ext <;> simp
  · exact Tint.re_wash x
  · exact Tint.im_wash x

/-- The algebra map, with application definitionally `Tint.wash`. -/
def washHom : K →+* KC :=
  (algebraMap K KC).copy wash (funext wash_K)

theorem applyDiv_wash (t : DivTable K) (h : Bundle (Sq 4 K)) :
    applyDiv (wash t) (wash h) = wash (applyDiv t h) := by
  funext i
  change contractDiv _ _ _ = washHom (contractDiv _ _ _)
  simp only [contractDiv, map_mul, map_add, map_sub, map_sum, map_ofNat]
  rfl

theorem applyDiv_tint (t : DivTable K) (h : Bundle (Sq 4 KC)) :
    applyDiv (wash t) h = tint (applyDiv t) h := by
  have eh : h = wash (re h) + KC.I • wash (im h) := by
    apply Tint.ext <;> simp [Tint.re_cmul, Tint.im_cmul]
  conv => lhs; rw [eh]
  rw [map_add, applyDiv_smul, applyDiv_wash, applyDiv_wash]
  apply Tint.ext <;> simp [Tint.re_cmul, Tint.im_cmul, tint]

theorem fillDiv_wash (z : K) (dz : Col 4 K) (g : Bundle (Sq 4 K)) :
    fillDiv (wash z) (wash dz) (wash g) = wash (fillDiv z dz g) := by
  -- Inverse commutes (same proof as EE.Spot.inv_map_field).
  have eu : (wash g).1⁻¹ = (g.1⁻¹).map washHom := by
    change (g.1.map washHom)⁻¹ = _
    rw [← RingHom.mapMatrix_apply, Matrix.inv_def, Matrix.inv_def,
      ← RingHom.map_det, ← RingHom.map_adjugate]
    ext i j : 1
    simp
  dsimp only [fillDiv]
  rw [eu]
  refine Prod.ext (funext fun a => funext fun b => ?_)
    (Prod.ext (funext fun a => funext fun b => funext fun j => funext fun i => ?_)
      (funext fun a => funext fun b => funext fun i => ?_))
  · exact (map_mul washHom z (g.1⁻¹ a b)).symm
  · change _ = washHom (z * g.1⁻¹ a b * EE.christ g.1⁻¹ g.2.1 j a i)
    rw [map_mul, map_mul, EE.map_christ]
    rfl
  · exact (map_mul washHom (g.1⁻¹ a b) (dz i)).symm

/-! ## Regularity on the space of jets

We can perturb at any jet whose value is of price zero with
unit-scale determinant, even if derivatives have somewhat lower prices.
The only denominator to control for regularity is the determinant,
handled in `low_det_near`.
-/

section
variable {A A₀ E₀ : Type} [Reps A A₀] [Field E] [Algebra K E] [Algebra ℚ E]
  [Prices E] [Arcs E] [Cart E] [PriceMul E] [PriceInv E] [PriceOne E]
  [Reps E E₀] [AddCommGroup E₀] [Module ℝ E₀] [RepsCart E E₀] [Inv E₀] [RepsInv E E₀]
  [ArcTheory] {P : Pad A} {z : A → E} {dz : A → Col 4 E} {g : A → Bundle (Sq 4 E)}

theorem fringe_fillDiv (hh : Price 0 (EE.half : E)) (hz : Fringe P 0 z)
    (hdz : Fringe P (-1000) dz) (hg : Fringe P (-1000) g)
    (hv : ∀ a ∈ P.s, Price 0 (g a).1)
    (hd : ∀ a ∈ P.s, Low 0 (g a).1.det) :
    Fringe P (-1000) (fun a => fillDiv (z a) (dz a) (g a)) := by
  have u := ((hg.fst.reprice hv).invMatrix hd).entry
  have d i := (hg.snd.fst.apply i).entry
  have Γ (i j k : I) :
      Fringe P (-1000) (fun a => EE.christ (g a).1⁻¹ (g a).2.1 i j k) :=
    ((Fringe.const hh).mul (.sum fun b _ =>
      (u i b).mul (((d j k b).add (d k j b)).sub (d b j k)))).mono (by rarith)
  have v i j := hz.mul (u i j)
  exact .pair (.pi fun i => .pi fun j => (v i j).mono (by rarith))
    (.pair (.pi fun a => .pi fun b => .pi fun j => .pi fun i =>
      ((v a b).mul (Γ j a i)).mono (by rarith))
      (.pi fun a => .pi fun b => .pi fun i => ((u a b).mul (hdz.apply i)).mono (by rarith)))

omit [Algebra ℚ E] [PriceInv E] [Inv E₀] [RepsInv E E₀] in
include E₀ in
theorem low_det_near {n : ℕ} {g h : Sq n E}
    (hv : Price 0 g) (hl : Low 0 g.det) (hg : High 0 (h - g)) : Low 0 h.det := by
  have i : Fringe (.whole (disc 0 g)) 0 (fun x => x) := by
    refine .whole .id (fun x hx => ?_) .id
    simpa using (mem_disc.mp hx).price.add hv
  have d : Fringe (.whole (disc 0 g)) 0 Matrix.det := by simpa using i.det
  have o : Hol Matrix.det (disc 0 g) := fun _ k t => d.arc ⟨k, t⟩
  have j : High 0 (h.det - g.det) := by
    simpa using o.high_sub_disc (fun _ p => d.price p) hg mem_disc_self hg
  exact fun e => hl (by simpa using e.sub j)

theorem tube_fillDiv (hh : Price 0 (EE.half : E)) (hz : Fringe P 0 z)
    (hdz : Fringe P (-1000) dz) (hg : Fringe P (-1000) g)
    (hv : ∀ a ∈ P.s, Price 0 (g a).1)
    (hd : ∀ a ∈ P.s, Low 0 (g a).1.det) :
    Tube P g (fun a => fillDiv (z a) (dz a)) := by
  let Q : Pad (Bundle (Sq 4 E)) := .whole (disc 1000 0)
  have b x (hx : x ∈ Q.s) : Price 1000 x := by simpa using (mem_disc.mp hx).price
  have i : Fringe Q (-1000) (fun x => x) :=
    .whole .id (fun x hx => (b x hx).mono (by rarith)) .id
  refine ⟨hg, fringe_fillDiv hh hz.left hdz.left (hg.left.add i.right) ?_ ?_⟩
  · exact fun j hj => (hv _ hj.1).add ((b _ hj.2).1.mono (by rarith))
  · intro j hj
    refine low_det_near (hv _ hj.1) (hd _ hj.1) ?_
    simpa using (b _ hj.2).1.high (by rarith)

end

/-! ## Jet formula and extension of scalars -/

section

variable [Field E] [Algebra K E] [Algebra ℚ E] [Prices E] [Arcs E]

/-- Bundle coefficients for `resDiv omega`. -/
def drope (x : KV 4) : Bundle (Sq 4 E) → DivTable E :=
  fillDiv (algebraMap K E (omega x)) (WAction.dz E omega x)

theorem resDiv_eq [Cart E] [ArcTheory] {x : KV 4} {g h : KV 4 → Sq 4 E}
    (hg : HolAt g x) (hh : HolAt h x) :
    resDiv omega g h x = applyDiv (drope x (bundle x g)) (bundle x h) := by
  rw [bundle_eq_jet hg, bundle_eq_jet hh, drope]
  change _ = contractDiv _ _
  rw [contractDiv_fillDiv, algebraMap_smul]
  rfl

end

variable [ArcTheory]

section

variable {x : KV 4}

theorem drope_wash (ho : HolAt omega x) (g : Bundle (Sq 4 K)) :
    drope x (wash g) = wash (drope x g) := by
  have dz : WAction.dz KC omega x = wash (WAction.dz K omega x) := by
    funext i
    rw [WAction.dz]
    change _ = wash (WAction.dz K omega x i)
    rw [wash_K, WAction.dz]
    exact ho.difZ_linear (Algebra.linearMap K KC) (Pi.single i 1)
  rw [drope, drope, dz, ← wash_K, fillDiv_wash]
  rfl

variable {g h : KV 4 → Sq 4 K} {h' : KV 4 → Sq 4 KC}

omit [ArcTheory] in
private theorem hol_wash (hg : HolAt g x) : HolAt (wash g) x :=
  hg.linear ((Tint.axes K (Sq 4 KC)).symm.toLinearMap.comp (LinearMap.inl ..))

theorem resDiv_wash (ho : HolAt omega x) (hg : HolAt g x) (hh : HolAt h x) :
    resDiv omega (wash g) (wash h) x = wash (resDiv omega g h x) := by
  rw [resDiv_eq (hol_wash hg) (hol_wash hh), resDiv_eq hg hh,
    bundle_wash hg, bundle_wash hh, drope_wash ho, applyDiv_wash]

theorem resDiv_re_im (ho : HolAt omega x) (hg : HolAt g x) (hh : HolAt h' x) :
    resDiv omega g (re h') x = re (resDiv omega (wash g) h' x) ∧
    resDiv omega g (im h') x = im (resDiv omega (wash g) h' x) := by
  have hr : HolAt (re h') x :=
    hh.linear ((LinearMap.fst ..).comp (Tint.axes K _).toLinearMap)
  have hi : HolAt (im h') x :=
    hh.linear ((LinearMap.snd ..).comp (Tint.axes K _).toLinearMap)
  rw [resDiv_eq hg hr, resDiv_eq hg hi, resDiv_eq (hol_wash hg) hh,
    bundle_re hh, bundle_im hh, bundle_wash hg, drope_wash ho, applyDiv_tint, tint]
  exact ⟨(Tint.re_pack ..).symm, (Tint.im_pack ..).symm⟩

end

/-! ## Tubes on the aperture -/

omit [Zoom] [ArcTheory] in
private theorem price_wash {A Z : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    [Prices Z] [Hue A Z] [Tint Z A] [Tint.Priced Z A] {p} {v : A}
    (hv : Price p v) : Price p (wash v) := by
  rw [Tint.price_iff (A := A), Tint.re_wash, Tint.im_wash]
  exact ⟨hv, .zero⟩

omit [ArcTheory] in
private theorem low_wash_det {m : Sq 4 K} (hm : Low 0 m.det) :
    Low 0 (wash m).det := by
  change Low 0 (washHom.mapMatrix m).det
  rw [← RingHom.map_det]
  rintro ⟨p, hp, h⟩
  apply hm
  change Price _ (wash _) at h
  rw [Tint.price_iff (A := K), Tint.re_wash] at h
  exact ⟨p, hp, h.1⟩

theorem drope_tubes {M : Mesh (KV 4)} (hc : M.Cozy) (cost : M.cost ≤ 1)
    (ho : Fringe M.pad 0 omega) {g : KV 4 → Sq 4 K} (hg : Fringe M.pad 0 g)
    (hd : ∀ x ∈ M.s, Low 0 (g x).det) :
    Tube M.pad (fun x => bundle x g) drope ∧
    Tube M.pad (fun x => wash (bundle x g)) drope := by
  have hh : Price 0 (EE.half : K) := by
    rw [EE.half, map_inv₀, map_ofNat]
    exact Price.one.of_le (by norm_num) (by norm_num)
  have v (i : I) : Price 0 (Pi.single i 1 : KV 4) := by
    intro j
    by_cases h : j = i
    · subst j; rw [Pi.single_eq_same]; exact .one
    · rw [Pi.single_eq_of_ne h]; exact .zero
  have j : Fringe M.pad (-1000) (fun x => bundle x g) := by
    have d i := hg.diff hc (v i)
    exact .pair (hg.mono (by rarith)) (.pair
      (.pi fun i => (d i).mono (by rarith [cost]))
      (.pi fun a => .pi fun b => ((d b).diff hc (v a)).mono (by rarith [cost])))
  constructor
  · exact tube_fillDiv hh ho (.pi fun i => (ho.diff hc (v i)).mono (by rarith [cost]))
      j (fun _ hx => hg.price hx) hd
  · have zh : Price 0 (EE.half : KC) := by
      rw [← EE.map_half washHom]
      exact price_wash hh
    have o : Fringe M.pad 0 (fun x => algebraMap K KC (omega x)) := by
      simp only [Algebra.algebraMap_eq_smul_one]
      exact (ho.smul (.const .one)).mono (by rarith)
    refine tube_fillDiv zh o (.pi fun i => (o.diff hc (v i)).mono (by rarith [cost])) ?_
      (fun _ hx => price_wash (hg.price hx)) (fun _ hx => low_wash_det (hd _ hx))
    let L := (Tint.axes K (Bundle (Sq 4 KC))).symm.toLinearMap.comp (LinearMap.inl ..)
    exact ⟨j.lift.linear L, fun hx => price_wash (j.price hx), fun k => (j.arc k).linear L⟩

variable [SpoolTheory] [ElemTheory] [PorchTheory] {d : Day}

private theorem drope_day (h : d.Sound) :
    let M := Mesh.wall σG (d.booth.Ice d.ret)
    Tube M.pad (gJet d) drope ∧ Tube M.pad (wash (gJet d)) drope := by
  have b := h.ground
  have e : d.ret ∈ Set.Icc (-1) 1 := ⟨(by norm_num : (-1 : K) ≤ 0).trans b.mem.1, b.mem.2⟩
  have w := belt_ice b.ticks b.frugal (r := σG) ⟨by rarith, by unfold wallFee; rarith⟩ e
  have t := b.report
  apply drope_tubes w.cozy _ w.fringe_omega (t.ice (by rarith) ⟨le_rfl, e.2⟩).metric
  · intro x hx
    exact (t.metric (ice_disc_dom b.ticks b.frugal e hx e.2 mem_disc_self)).det.low
  · change wallFee ≤ 1
    unfold wallFee
    rarith

/-- The real table is controlled on the same aperture as `Stamps.ein`. -/
theorem drope_tube (h : d.Sound) :
    Tube (Mesh.wall σG (d.booth.Ice d.ret)).pad (gJet d) drope :=
  (drope_day h).1

/-- Complex companion of `drope_tube`. -/
theorem drope_tube_KC (h : d.Sound) :
    Tube (Mesh.wall σG (d.booth.Ice d.ret)).pad (wash (gJet d)) drope :=
  (drope_day h).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter
