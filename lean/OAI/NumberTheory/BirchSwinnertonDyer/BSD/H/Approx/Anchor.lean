module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Closure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RecordPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Diagonal

/-!
# The anchoring ray

This is the generator made of two copies of the full label,
the second moving north with the time-parameter of the ray. The pressure
certificate is at charge zero, using these copies as the intermediate system
itself. To compare to Short we have a simple shortening inequality from
convexity, with normalization from the three-legged wire.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
namespace Anchor

open _root_.Filter Filter Reel

variable {I K Λ : Type} [NormedField K]

/-- Pair of anchored records under a common dilation. -/
def sail (a b : Base) (d : ℝ) : Reel I K Λ :=
  record (fun _ => (d • a).place) id * record (fun _ => (d • b).place) id

/-- Fee for the pair together with the reference record at zero. -/
def fee (Λ : Type) (a b : Base) : ℝ :=
  ((dist a b + dist a 0 + dist b 0) / 2) * Real.log (Nat.card Λ)

private lemma prod_record [DecidableEq Point] (x : Point) (s : Finset Point) :
    ∏ z ∈ insert x s, (Factor.record z id : Factor Point K Λ) =
      Factor.record x id * ∏ z ∈ s, Factor.record z id := by
  by_cases h : x ∈ s
  · rw [Finset.insert_eq_of_mem h,mul_comm]
    exact ((Factor.holds_record ..).dvd (Finset.dvd_prod_of_mem (fun z => Factor.record z id) h)).mul_record.symm
  · rw [Finset.prod_insert h]

private lemma width [DecidableEq Point] (p : Flat.TF Point K) {t} (hp : LocalTF t p)
    {d : ℝ} (hd : 0 ≤ d) (a b : Base) :
    p.width {(d • a).place,(d • b).place,0} * Real.log (Nat.card Λ) = d * fee Λ a b := by
  classical
  have iso : Isometry Base.place := Space.isometry_ofBase
  have z : (d • (0:Base)).place = 0 := by rw [smul_zero]; rfl
  rw [← z, ← Finset.image_singleton, ← Finset.image_insert, ← Finset.image_insert,
    p.width_image_eq hp.realizes hp.large iso,gwidth_three,fee,
    dist_smul₀,dist_smul₀,dist_smul₀,Real.norm_of_nonneg hd]
  ring

variable [Finite Λ]

lemma pin [Nonempty Λ] (l : Lens I K) (a b) {d : ℝ} (hd : 0 ≤ d) :
    l.pin (sail a b d : Reel I K Λ) = d * fee Λ a b := by
  classical
  refine (Lens.good_of_eq tendsto_const_nhds (Lens.each_of (.of_forall fun i p hp => ?_))).2
  rw [← width p hp hd, ← Factor.price_diag _ _ (by simp), prod_record,
    prod_record,Finset.prod_singleton, ← mul_assoc]
  rfl

private lemma cap (C : Factor Point K Λ) (p : Flat.TF Point K) {t} (hp : LocalTF t p)
    (a b : Base) {d : ℝ} (hd : 0 ≤ d) :
    (C * (Factor.record (d • a).place id * Factor.record (d • b).place id)).price p ≤
      (C * Factor.record 0 id).price p + (↑(d * fee Λ a b) : EReal) := by
  classical
  apply (Factor.le_price_record p _ 0 id).trans
  rw [mul_right_comm]
  have h := Factor.price_copy hp.large (A := C * Factor.record 0 id) (f:=id)
    {0} {(d • a).place,(d • b).place} (by simp) (by
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst x
      exact (Factor.holds_record ..).dvd (dvd_mul_left _ _))
  rw [prod_record,Finset.prod_singleton,Finset.insert_union,
    Finset.singleton_union,Set.range_id,Nat.card_congr (Equiv.Set.univ Λ)] at h
  rw [← width p hp hd]
  simpa using h

lemma stable (l : Lens I K) (a b d) : l.Stable (sail a b d : Reel I K Λ) := by
  intro C h
  rw [sail, ← mul_assoc]
  exact ((l.stable_record _ h).record ((l.toZoom.holds_record ..).mul_left C)
    (.of_forall fun _ => le_rfl)).good

omit [Finite Λ] in
private lemma blend (l : Lens I K) (a b : Base) {r x y z : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) (h : z = (1-r)*x+r*y) :
    l.Interp r (sail a b x : Reel I K Λ) (sail a b y) (sail a b z) := by
  have s (v : Base) : Step r (x • v).place (y • v).place (z • v).place :=
    (Step.affine hr (by rw [h,add_smul,mul_smul,mul_smul])).isometry Space.isometry_ofBase
  exact (Zoom.Interp.record (.of_forall fun _ => s a) id).mul
    (Zoom.Interp.record (.of_forall fun _ => s b) id)

private lemma upper (l : Lens I K) (a b : Base) {C : Reel I K Λ}
    (h : l.Good (C * record 0 id)) {d : ℝ} (hd : 0 ≤ d) :
    l.press (C * sail a b d) ≤ l.press (C * record 0 id) + d * fee Λ a b := by
  let g : I → ℝ := fun _ => d * fee Λ a b
  have r := h.cash (f:=g) tendsto_const_nhds
  rw [← r.eq,Lens.inc,add_sub_cancel]
  refine (stable l a b d h).mono r.good (Lens.each_of (.of_forall fun i p hp => ?_))
  rw [Pi.mul_apply _ (cash g),cash_apply,Factor.price_mul_cash]
  exact cap (C i) p hp a b hd

lemma shorter (l : Lens I K) (a b : Base) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    l.Depth (sail a b 1 : Reel I K Λ) (sail a b x) (x*fee Λ a b - fee Λ a b) := by
  intro C h
  have g (z) := stable l a b z h
  refine ⟨g 1,g x,?_⟩
  let P t := l.press (C * sail a b t)
  let A := l.press (C * record 0 id) - P x + x * fee Λ a b
  change P 1 + _ ≤ P x
  rw [← add_zero (P x)]
  apply ge_of_tendsto (tendsto_const_nhds.add
    ((tendsto_const_nhds (x:=A)).div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop 1] with y hy
  let z := x+(1-x)*y
  have yp : 0 < y := by linarith
  have z0 := add_nonneg hx.1 (mul_nonneg (sub_nonneg.mpr hx.2) yp.le)
  have hr : y⁻¹ ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ hy⟩
  have e : 1 = (1-y⁻¹)*x + y⁻¹*z := by dsimp [z]; field_simp; ring
  have step : P 1 ≤ (1-y⁻¹)*P x + y⁻¹*(l.press (C * record 0 id) + z * fee Λ a b) :=
    (Lens.press_interp hr ((Zoom.Interp.refl ..).mul (blend l a b hr e))
      (g x) (g z) (g 1)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (upper l a b h z0) hr.1))
  refine (add_le_add step le_rfl).trans_eq ?_
  dsimp [A,z]
  field_simp; ring

end Anchor

open _root_.Filter Filter Row
open BSD.P2.Count (Scale)
open scoped NumberField NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
  {s : Finset (FPlace F)} {Λ : Type}

namespace Anchor

def world (s : Finset (FPlace F)) (a b : Base) (d : ℝ≥0) : World s Λ :=
  fun _ => sail a b d

lemma cert [Finite Λ] [Nonempty Λ] (a b : Base) (c : ℝ≥0) {d : ℝ≥0} (hd : d ≤ 1) :
    World.Cert a c (world s a b c : World s Λ) (world s a b d) 0 := by
  apply World.Link.cert
  have paid : Config.Fixed ({Obs.record b.place id} : Config F Λ) 0 := .record ..
  refine ⟨.full paid, fee Λ a b, fee Λ a b, by simp, fun u hu => ?_⟩
  rw [Mid.run_full, Mid.run_full, Config.play_record,Config.play_record, Mid.base_full,
    world,world, pin _ _ _ c.coe_nonneg,pin _ _ _ d.coe_nonneg, zero_add,sub_self,sub_zero]
  exact ⟨(stable _ a b _).refl, shorter _ _ _ ⟨d.coe_nonneg,hd⟩⟩
end Anchor

variable {m : Menu Tick} {σ : Scale}
  {X : m.rig (𝓞 F)} {x : Trail σ s X}

theorem Families.anchor {b : Wagon s X.shape} (fit : Fit x b)
    (size : ∀ a t t', X.shape.card ⟨a,t⟩ = X.shape.card ⟨a,t'⟩)
    (tape : ∀ r > (0:ℝ), ∀ v (i : Tick), ∃ c, b r v i =
      Factor.record 0 id *
        Factor.record (Base.place ((σ.k i.n * r) • (north:Base))) id *
        Factor.cash c) :
    Families x 0 := by
  classical
  refine ⟨_,fit,.of_constant _ _ _ fun ξ hx c hc ε he => ?_⟩
  filter_upwards [eventually_ge_atTop 1] with j hj
  refine .of_forall fun k => ⟨0,by simpa using he.le, fun Q => ?_⟩
  let Λ := X.shape ⟨k,1⟩
  let e (t) : row k X.shape t ≃ Λ := Fintype.equivOfCardEq (size k t 1)
  let a := side σ k j Q
  let z := (σ.k k.n * (ξ * horizon j)) • Q north + a
  have jp : 0 < j := by linarith
  suffices g : ∀ d : ℝ≥0, 0 < (d:ℝ) →
      EmitsTape σ j Q d e (b.dil ξ) (Anchor.world s a z d) from
    .tape e (Anchor.cert a z c (short_small hj)) (g c hc) (g (short j) (tiny_pos jp))
  intro d hd v i
  let r := ξ*((d:ℝ) * horizon j)
  obtain ⟨p,h⟩ := tape r (mul_pos hx (mul_pos hd (horizon_pos jp))) v ⟨k,i.2⟩
  have l : place Q a d (Base.place ((σ.k k.n * r) • (north:Base))) =
      Base.place ((d:ℝ) • z) := by
    change Base.place (Q _ + _) = _
    dsimp [z]
    rw [map_smul,smul_add,smul_smul]
    dsimp [r]; ring_nf
  have recEq (p : Point) :
      Factor.pull (e i.2) (Factor.record p id : Factor Point (CPlus v.val.p) Λ) =
        Factor.record p id := by
    rw [Factor.pull_record]
    exact Factor.record_congr _ fun _ _ => (e i.2).injective.eq_iff
  refine ⟨p,?_⟩
  rw [Wagon.dil,h, map_mul, map_mul, Factor.map_cash, Factor.map_record, Factor.map_record,
    place_origin,l, Anchor.world,Anchor.sail,Pi.mul_apply, Reel.record_apply, Reel.record_apply,
    map_mul,recEq,recEq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
