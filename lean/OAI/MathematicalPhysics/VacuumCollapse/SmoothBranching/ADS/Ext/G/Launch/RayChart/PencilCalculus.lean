module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Grade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Calculus tools for constructing the optical pencil

Cf. ADS ggeo, gend, reflecting proof.

* `Cost`: pointwise second jet estimates at two prices (one at source,
  one at target). These will be handy on the pilot side of the leg.
* Characteristics: we follow Hamilton–Jacobi characteristics for the
  corrected wavefront. `wind` gives the characteristic RHS for an
  arbitrary Hamiltonian, `contact_dif` the transport identity for
  the contact form. `Calm` is the type of Hamiltonian estimates we'll
  use to justify our iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter
open scoped FastAdd

variable [Zoom] [ArcTheory]

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

lemma dif_fiber_left {F : A × B → C} {x y} (h : HolAt F (x,y)) (u) :
    difZ (fun x => F (x,y)) x u = difZ F (x,y) (u,0) :=
  ((HasDifZ.id.pair (.const _)).comp (f := fun x => (x,y)) h).difZ

lemma dif_fiber_right {F : A × B → C} {x y} (h : HolAt F (x,y)) (v) :
    difZ (fun y => F (x,y)) y v = difZ F (x,y) (0,v) :=
  (((HasDifZ.const _).pair .id).comp (f := fun y => (x,y)) h).difZ

lemma dif_split {f : A × B → C} {x y} (h : HolAt f (x, y)) (u v) :
    difZ f (x,y) (u,v) =
      difZ (fun x => f (x,y)) x u + difZ (fun y => f (x,y)) y v := by
  rw [dif_fiber_left h, dif_fiber_right h, ← h.difZ_dir_add]; simp

lemma dif_tangent {f : B → C} {x} (h : HolAt f x) (v w t) :
    difZ (fun z : B × B => difZ f z.1 z.2) (x, v) (w, t) =
      difZ (fun x => difZ f x v) x w + difZ f x t := by
  rw [dif_split (h.holAt_difZ _)]
  congr 1
  exact (HasDifZ.id.linear h.difZLinear).difZ

lemma dif_chain {f : B → C} {g : A → B} {x} (hf : HolAt f (g x)) (hg : HolAt g x) (v w) :
    difZ (fun x => difZ (fun x => f (g x)) x v) x w =
      difZ (fun z => difZ f z (difZ g x v)) (g x) (difZ g x w)
        + difZ f (g x) (difZ (fun x => difZ g x v) x w) := by
  let pair (x : A) := (g x, difZ g x v)
  have e := (((hg.hasDifZ w).pair ((hg.holAt_difZ_const v).hasDifZ _)).comp
    (f := pair) (hf.holAt_difZ _)).difZ
  rw [← dif_tangent hf, ← e]
  apply difZ_congr _ _
  filter_upwards [hg.eventually, hg.contAtZ.tendsto.eventually hf.eventually] with y g' f'
  exact f'.difZ_comp g' _

/-- Priced two-jet at one point: output price `p` when displacements
have price `r`. For example we can use the annular weight from the
compact hypotheses. -/
structure Cost (r p : ℝ) (f : A → B) (x : A) : Prop where
  reg : HolAt f x
  price (n) : n ≤ 2 → ∀ {v}, Price r v → Price p (iterZ n f x v)

namespace Cost
variable {r p q : ℝ} {x : A} {f : A → B}

-- Internal use with the same standing Cart assumptions.

set_option linter.unusedSectionVars false
lemma value (h : Cost r p f x) : Price p (f x) := by
  simpa only [iterZ_zero] using h.price 0 (by decide) (v := 0) .zero

lemma first (h : Cost r p f x) {v} (hv : Price r v) : Price p (difZ f x v) := by
  simpa only [iterZ_one] using h.price 1 (by decide) (v := fun _ => v) fun _ => hv

lemma second (h : Cost r p f x) {v w} (hv : Price r v) (hw : Price r w) :
    Price p (difZ (fun y => difZ f y v) x w) := by
  have t : Price r (fun i : Fin 2 => if i = 0 then w else v) := by
    intro i
    dsimp only
    split <;> assumption
  have := h.price 2 le_rfl t
  rw [iterZ_succ] at this
  simp only [iterZ_one] at this
  exact this

lemma comp {g : B → C} (hg : Cost p q g (f x)) (hf : Cost r p f x) :
    Cost r q (fun y => g (f y)) x where
  reg := hg.reg.comp hf.reg
  price n hn v hv := by
    match n with
    | 0 => rw [iterZ_zero]; exact hg.value
    | 1 => rw [iterZ_one, hg.reg.difZ_comp hf.reg]; exact hg.first (hf.first (hv _))
    | 2 =>
      rw [iterZ_succ]
      simp only [iterZ_one]
      rw [dif_chain hg.reg hf.reg]
      exact (hg.second (hf.first (hv _)) (hf.first (hv _))).add
        (hg.first (hf.second (hv _) (hv _)))
    | _+3 => omega

lemma mono (hf : Cost r p f x) (h : q ≤ p) : Cost r q f x :=
  ⟨hf.reg, fun n e _ v => (hf.price n e v).mono h⟩

lemma pair (hf : Cost r p f x) {g : A → C} (hg : Cost r p g x) :
    Cost r p (fun y => (f y, g y)) x where
  reg := hf.reg.pair hg.reg
  price n e v hv := by
    rw [hf.reg.iterZ_pair hg.reg]
    exact ⟨hf.price n e hv, hg.price n e hv⟩

lemma add (hf : Cost r p f x) {g : A → B} (hg : Cost r p g x) :
    Cost r p (fun y => f y + g y) x where
  reg := hf.reg.add hg.reg
  price n e v hv := by
    rw [hf.reg.iterZ_add hg.reg]
    exact (hf.price n e hv).add (hg.price n e hv)

lemma congr (hf : Cost r p f x) {g : A → B} (he : f =ᶠ[nhdsZ x] g) : Cost r p g x where
  reg := hf.reg.congr he
  price n e v hv := iterZ_congr he n v ▸ hf.price n e hv

lemma of_disc (hf : Hol f (disc r x)) (hp : ∀ y ∈ disc r x, Price p (f y)) :
    Cost r p f x where
  reg := ⟨_, hf⟩
  price n _ v hv := by
    simpa only [sub_self, mul_zero, add_zero] using hf.price_iterZ_disc' hp mem_disc_self n hv

lemma of_small_disc (hr : 0 ≤ r) (hf : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y)) :
    Cost 0 (p - 2*r) f x where
  reg := ⟨_, hf⟩
  price n e v hv := by
    have n' : (n : ℝ) ≤ 2 := by exact_mod_cast e
    refine (hf.price_iterZ_disc' hp mem_disc_self n hv).mono ?_
    rw [zero_sub, mul_neg, ← sub_eq_add_neg]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right n' hr) _

lemma of_scaled (hf : HolAt f x)
    (hp : ∀ n : ℕ, n ≤ 2 → ∀ v, Price 0 v → Price (p-n*r) (iterZ n f x v)) : Cost r p f x where
  reg := hf
  price n e v hv := by
    have t := hp n e (fun i => mon (-r) • v i) fun i => by
      simpa only [neg_add_cancel] using (Price.mon (-r)).smul (hv i)
    rw [hf.iterZ_dir_const_smul] at t
    have h := ((Price.mon r).pow n).smul t
    rw [mon_neg, inv_pow, smul_inv_smul₀ (pow_ne_zero _ (mon_pos _).ne'),
      add_sub_cancel] at h
    exact h

end Cost

lemma fiber_right_has {f : A → B → C} {x y} (h : HolAt (fun z => f z.1 z.2) (x,y)) (v u) :
    HasDifZ (fun x => difZ (f x) y v) x u
      (difZ (fun z => difZ (fun z => f z.1 z.2) z (0,v)) (x,y) (u,0)) := by
  have p : HolAt (fun x => (x,y)) x := .pair .id (.const _)
  have k := h.holAt_difZ_const (0,v)
  have d := (HasDifZ.id.pair (.const _)).comp (f := fun x => (x,y)) (v := u) k
  refine d.congr ?_
  filter_upwards [p.contAtZ.tendsto.eventually h.eventually] with x' h'
  exact (dif_fiber_right h' _).symm

lemma mixed {f : A → B → C} {x y} (h : HolAt (fun z => f z.1 z.2) (x,y)) (u v) :
    ∃ d, HasDifZ (fun x => difZ (f x) y v) x u d ∧
      HasDifZ (fun y => difZ (fun x => f x y) x u) y v d := by
  refine ⟨_,fiber_right_has h v u, ?_⟩
  rw [h.difZ_comm]
  have p : HolAt (fun y => (x,y)) y := .pair (.const _) .id
  have k := h.holAt_difZ_const (u,0)
  have d := ((HasDifZ.const _).pair .id).comp (f := fun y => (x,y)) (v := v) k
  refine d.congr ?_
  filter_upwards [p.contAtZ.tendsto.eventually h.eventually] with y' h'
  exact (dif_fiber_left h' _).symm

end

/-! ## Contact -/

/-- Characteristic state: direction (in ambient coordinates),
scaled momentum, corrected front value. -/
abbrev State := (Fin 3 → K) × (Fin 3 → K) × K

def contact (c : K) (p t : State) := t.2.2 - c * (p.2.1 ⬝ᵥ t.1)

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

omit [ArcTheory] [Prices A] [Arcs A] [Cart A] in
lemma contact_dif_aux {p t : A → State} {x u p' t'}
    (hp : HasDifZ p x u p') (ht : HasDifZ t x u t') (c : K) :
    difZ (fun x => contact c (p x) (t x)) x u =
      contact c (p x) t' - c * (p'.2.1 ⬝ᵥ (t x).1) := by
  unfold contact
  rw [sub_right_comm, sub_sub, ← mul_add]
  have k := hp.snd.fst.bilinear ht.fst (dotProductBilin K K)
  exact (ht.snd.snd.sub (k.const_smul c)).difZ

/-- Transport of the contact form along a characteristic. `u` varies the radial
parameter, `v` varies the ray label. We assume the characteristic system
in its dual form: identities for the contact and symplectic pairings. -/
lemma contact_dif {p : A → B → State} {x y} (h : HolAt (fun z => p z.1 z.2) (x,y))
    {F : State → K} (hF : HolAt F (p x y)) {c ell : K} {u}
    (he : ∀ᶠ y in nhdsZ y,
      contact c (p x y) (difZ (fun x => p x y) x u) = F (p x y))
    (hw : let t := difZ (fun x => p x y) x u
          ∀ s, difZ F (p x y) s =
            ell * contact c (p x y) s + c * (t.2.1 ⬝ᵥ s.1) - c * (s.2.1 ⬝ᵥ t.1))
    (v : B) :
    difZ (fun x => contact c (p x y) (difZ (p x) y v)) x u =
      ell * contact c (p x y) (difZ (p x) y v) := by
  obtain ⟨d,l,r⟩ := mixed h u v
  have hx := h.comp (f := fun x => (x,y)) (.pair .id (.const _))
  have hy := h.comp (f := fun y => (x,y)) (.pair (.const _) .id)
  have e := difZ_congr he v
  rw [contact_dif_aux (hy.hasDifZ v) r, hF.difZ_comp hy, hw] at e
  rw [contact_dif_aux (hx.hasDifZ u) l]
  exact sub_eq_iff_eq_add.mpr (sub_left_inj.mp e)

end

/-! ## Picard iteration -/

omit [Zoom] [ArcTheory] in
/-- A convenient version of the fixed point lemma.
Here `ev` can uncurry. -/
lemma picard {J A I : Type} [AddCommGroup A] [Prices A] [PriceGroup A] [PriceComplete A]
    (S : J → Prop) (D : Set I) (ev : J → I → A)
    (surj : Function.Surjective ev) (j : J) (φ : J → J)
    (closed : ∀ x, (∀ p, ∃ y, S y ∧ ∀ i ∈ D, Price p (ev x i - ev y i)) → S x)
    (init : S j) (maps : ∀ x, S x → S (φ x))
    (step : ∀ i ∈ D, Price 0 (ev (φ j) i - ev j i))
    (lip : ∀ p, 0 ≤ p → ∀ x y, S x → S y → (∀ i ∈ D, Price p (ev x i - ev y i)) →
      ∀ i ∈ D, Price (p+1) (ev (φ x) i - ev (φ y) i)) :
    ∃ x, S x ∧ ∀ i ∈ D, ev (φ x) i = ev x i := by
  classical
  let u : ℕ → J := Nat.rec j fun _ => φ
  have hu n : S (u n) := Nat.rec init (fun _ => maps _) n
  let v (n : ℕ) (i : D) := ev (u n) i
  obtain ⟨b,hb⟩ := Grade.priced_complete.series (u := v) _
    Nat.mono_cast tendsto_natCast_atTop_atTop (by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero]; exact fun i => step _ i.prop
      | succ n ih =>
        rw [Nat.cast_succ]
        exact fun i => lip _ (Nat.cast_nonneg n) _ _ (hu (n+1)) (hu n)
          (fun i hi => ih ⟨i,hi⟩) _ i.prop)
  obtain ⟨x,e⟩ := surj (fun i => if hi : i ∈ D then b ⟨i,hi⟩ else 0)
  have hx (n : ℕ) i (hi : i ∈ D) : Price n (ev x i - ev (u n) i) := by
    simp only [e, dite_eq_left hi]; exact hb n ⟨i,hi⟩
  have sx := closed x fun p =>
    let ⟨n,hn⟩ := exists_nat_gt p
    ⟨u n, hu n, fun i hi => (hx n i hi).mono hn.le⟩
  refine ⟨x, sx, fun i hi => eq_of_price fun p => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt p
  refine Price.mono ((lip _ (Nat.cast_nonneg n) _ _ sx (hu n) (hx n) i hi).sub_trans ?_)
    (le_trans hn.le (lt_add_one _).le)
  rw [← Nat.cast_succ]
  exact (hx _ i hi).sub_symm

/-! ## Contact Hamiltonian -/

local notation "Vec" => Fin 3 → K

/-- Scale the angular momentum by this factor. -/
abbrev charge : K := mon 4000

/-- Characteristic vector field. Sign convention: Hamilton–Jacobi would
read `V' = F(direction, gradient V / c, V)`. -/
def wind (F : State → K) (p : State) : State :=
  let dx : (Vec) := fun i => difZ F p (Pi.single i 1, 0, 0)
  let db : (Vec) := fun i => difZ F p (0, Pi.single i 1, 0)
  let dv := difZ F p (0,0,1)
  let v := (-charge⁻¹) • db
  (v, charge⁻¹ • dx + dv • p.2.1, F p + charge * (p.2.1 ⬝ᵥ v))

variable {F : State → K} {p : State}
omit [ArcTheory] in
lemma wind_contact : contact charge p (wind F p) = F p :=
  add_sub_cancel_right _ _

omit [ArcTheory] in
lemma cov_dot (L : (Vec) →ₗ[K] K) (v : Vec) :
    (fun i => L (Pi.single i 1)) ⬝ᵥ v = L v := by
  rw [dotProduct_comm, dotProduct]
  simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, ← Pi.single_smul]
  simp only [smul_eq_mul, mul_one, Finset.univ_sum_single]

lemma wind_x (h : HolAt F p) (v : Vec) :
    (wind F p).1 ⬝ᵥ v = (-charge⁻¹) * difZ F p (0,v,0) := by
  dsimp only [wind]
  rw [smul_dotProduct, smul_eq_mul]
  exact congrArg _ (cov_dot (h.difZLinear.comp
    ((LinearMap.inr ..).comp (LinearMap.inl ..))) v)

lemma wind_b (h : HolAt F p) (v : Vec) :
    (wind F p).2.1 ⬝ᵥ v =
      charge⁻¹ * difZ F p (v,0,0) + difZ F p (0,0,1) * (p.2.1 ⬝ᵥ v) := by
  dsimp only [wind]
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  exact congrArg (fun k => charge⁻¹ * k + _) (cov_dot
    (h.difZLinear.comp (LinearMap.inl ..)) v)

lemma wind_dual (h : HolAt F p) (s : State) :
    difZ F p s = difZ F p (0,0,1) * contact charge p s
      + charge * ((wind F p).2.1 ⬝ᵥ s.1) - charge * (s.2.1 ⬝ᵥ (wind F p).1) := by
  rw [wind_b h, dotProduct_comm s.2.1, wind_x h]
  unfold contact
  rw [mul_add charge, neg_mul, mul_neg, mul_inv_cancel_left₀ (mon_pos _).ne',
    mul_inv_cancel_left₀ (mon_pos _).ne']
  have e : s = s.2.2 • ((0,0,1) : State) + (s.1,0,0) + (0,s.2.1,0) := by simp
  conv_lhs => rw [e]
  rw [h.difZ_dir_add, h.difZ_dir_add, h.difZ_dir_smul, smul_eq_mul]
  ring

open scoped Matrix
local notation "Mat" => Matrix (Fin 3) (Fin 3) K

def act (R : Mat) : State →ₗ[K] State :=
  R.mulVecLin.prodMap (R.mulVecLin.prodMap .id)

omit [ArcTheory] in
lemma slide (R : Mat) (x y : Vec) :
    (R *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Rᵀ *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma wind_frame {R : Mat} (hR : Rᵀ * R = 1) (h : HolAt F (act R p)) :
    wind (fun q => F (act R q)) p = act Rᵀ (wind F (act R p)) := by
  let p' := act R p
  let w := wind F p'
  let G := fun q => F (act R q)
  have d (v) : difZ G p v = difZ F p' (act R v) :=
    ((HasDifZ.id.linear (act R)).comp h).difZ
  have g : HolAt G p := h.comp (.linear .id _)
  have ext {x y : Vec} (e : ∀ v, x ⬝ᵥ v = y ⬝ᵥ v) : x = y := by
    funext i
    simpa only [dotProduct_single, mul_one] using e (Pi.single i 1)
  have ac (x b t) : act R (x,b,t) = (R *ᵥ x, R *ᵥ b, t) := rfl
  have X : (wind G p).1 = Rᵀ *ᵥ w.1 := ext fun v => by
    rw [wind_x g, d, ac, Matrix.mulVec_zero, slide, Matrix.transpose_transpose]
    exact (wind_x h _).symm
  have B : (wind G p).2.1 = Rᵀ *ᵥ w.2.1 := ext fun v => by
    rw [wind_b g, d, d, ac, ac, Matrix.mulVec_zero, slide, Matrix.transpose_transpose,
      show w = wind F p' from rfl, wind_b h]
    rw [show p'.2.1 = R *ᵥ p.2.1 from rfl, slide, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  refine Prod.ext X (Prod.ext B ?_)
  change G p + charge * (p.2.1 ⬝ᵥ (wind G p).1) = G p + charge * (p'.2.1 ⬝ᵥ w.1)
  rw [X, ← slide]
  rfl

section
omit [ArcTheory]
lemma price_basis {ι : Type} [DecidableEq ι] (i : ι) : Price 0 (Pi.single i 1 : ι → K) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

lemma wind_est {a : ℝ} (hb : Price 0 p.2.1)
    (hd : ∀ v, Price 0 v → Price (a+4000) (difZ F p v)) :
    Price a (wind F p).1 ∧ Price a (wind F p).2.1 ∧
    Price (a+4000) ((wind F p).2.2 - F p) := by
  have x : Price a (wind F p).1 := by
    have hx : Price (a+4000) (fun i => difZ F p (0,Pi.single i 1,0)) :=
      fun i => hd _ ⟨.zero,price_basis i,.zero⟩
    dsimp only [wind]
    zprice [hx]
  refine ⟨x, ?_, ?_⟩
  · have hx : Price (a+4000) (fun i => difZ F p (Pi.single i 1,0,0)) :=
      fun i => hd _ ⟨price_basis i,.zero,.zero⟩
    dsimp only [wind]
    zprice [hx,hb,hd (0,0,1) ⟨.zero,.zero,.one⟩]
  · change Price _ (F p + charge * (p.2.1 ⬝ᵥ (wind F p).1) - F p)
    rw [add_sub_cancel_left]; zprice [hb,x]

lemma wind_compare {a : ℝ} {G : State → K} {q : State} (hb : Price 0 p.2.1)
    (hb' : Price 0 q.2.1) (eb : Price a (p.2.1 - q.2.1))
    (hd : ∀ v, Price 0 v → Price 8000 (difZ F p v))
    (ed : ∀ v, Price 0 v → Price (a+8000) (difZ F p v - difZ G q v)) :
    Price (a+4000) ((wind F p).1 - (wind G q).1) ∧
    Price (a+4000) ((wind F p).2.1 - (wind G q).2.1) ∧
    (Price (a+8000) (F p - G q) → Price (a+4000) (wind F p - wind G q)) := by
  have x : Price (a+4000) ((wind F p).1 - (wind G q).1) := by
    have hx : Price (a+8000) ((fun i => difZ F p (0,Pi.single i 1,0)) -
        (fun i => difZ G q (0,Pi.single i 1,0))) :=
      fun i => ed _ ⟨.zero,price_basis i,.zero⟩
    dsimp only [wind]
    rw [← smul_sub]
    zprice [hx]
  have b : Price (a+4000) ((wind F p).2.1 - (wind G q).2.1) := by
    have hx : Price (a+8000) ((fun i => difZ F p (Pi.single i 1,0,0)) -
        (fun i => difZ G q (Pi.single i 1,0,0))) :=
      fun i => ed _ ⟨price_basis i,.zero,.zero⟩
    dsimp only [wind]
    rw [add_sub_add_comm, ← smul_sub]
    refine .add (by zprice [hx]) ?_
    have I : Price 0 ((0,0,1) : State) := ⟨.zero,.zero,.one⟩
    apply Price.sub_trans (b := difZ F p (0,0,1) • q.2.1)
    · rw [← smul_sub]; zprice [hd _ I,eb]
    · rw [← sub_smul]; zprice [ed _ I,hb']
  refine ⟨x,b, fun h => ⟨x,b,?_⟩⟩
  change Price _ ((F p + charge * (p.2.1 ⬝ᵥ (wind F p).1)) -
    (G q + charge * (q.2.1 ⬝ᵥ (wind G q).1)))
  rw [add_sub_add_comm, ← mul_sub]
  have k : Price (a+4000) (p.2.1 ⬝ᵥ (wind F p).1 - q.2.1 ⬝ᵥ (wind G q).1) := by
    apply Price.sub_trans (b := q.2.1 ⬝ᵥ (wind F p).1)
    · have z := (wind_est (a := 4000) hb (fun v hv => (hd v hv).mono (by norm_num))).1
      rw [← sub_dotProduct]; zprice [eb,z]
    · rw [← dotProduct_sub]; zprice [hb',x]
  zprice [h,k]

end
/-! ## Wind regularity -/

variable [IntegrationTheory]

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-- Segment in parameter domain. -/
def walk (x y : A) (t : K) : A := y + t • (x-y)

lemma walk_bound {f : A → K} {D : Set A} {a b : ℝ} {x y : A}
    (hl : LiftsOn f D)
    (hf : ∀ z ∈ D, HolAt f z)
    (hw : ∀ t ∈ Set.Icc (0 : K) 1, walk x y t ∈ D)
    (hd : Price a (x-y))
    (hp : ∀ z ∈ D, ∀ v, Price 0 v → Price b (difZ f z v)) :
    Price (a+b) (f x - f y) := by
  have l : LiftsOn (fun t => f (walk x y t)) (Set.Icc 0 1) :=
    hl.comp (.add (.const _) (.smul .id (.const _))) fun _ ht => hw _ ht
  have dw (t) : HasDifZ (walk x y) t 1 (x-y) := by
    simpa only [one_smul, smul_zero, add_zero, zero_add] using! ((HasDifZ.const y).add
      (HasDifZ.id (x := t) (v := 1) |>.smul (.const (x-y))))
  obtain ⟨t,ht,e⟩ := mean_valueZ zero_lt_one l fun t ht =>
    (dw t).comp (hf _ (hw _ (Set.Ioo_subset_Icc_self ht)))
  have x1 : walk x y 1 = x := by simp [walk]
  have y0 : walk x y 0 = y := by simp [walk]
  rw [x1,y0,sub_zero,mul_one] at e
  rw [e]
  have hz := hw _ (Set.Ioo_subset_Icc_self ht)
  have h := hp _ hz (mon (-a) • (x-y)) (by zprice [hd])
  rw [(hf _ hz).difZ_dir_smul] at h
  zprice [h]

end

/-- Small gradient and Hessian. -/
structure Calm (D : Set State) (F : State → K) : Prop where
  lifts : LiftsOn F D
  lifts_dir (v : State) : LiftsOn (fun p => difZ F p v) D
  local_reg : ∀ p ∈ D, ∃ a : K, Cost 0 8000 (fun s => F s - a) p

namespace Calm
variable {D : Set State}

omit [ArcTheory] [IntegrationTheory] in
lemma regular (h : Calm D F) (hp : p ∈ D) : HolAt F p := by
  obtain ⟨a,h⟩ := h.local_reg _ hp
  simpa only [sub_add_cancel] using h.reg.add (.const a)

omit [IntegrationTheory] in
lemma grad (h : Calm D F) (hp : p ∈ D) (v) (hv : Price 0 v) :
    Price 8000 (difZ F p v) := by
  obtain ⟨a,c⟩ := h.local_reg _ hp
  have e := c.first hv
  rwa [(h.regular hp).difZ_sub (.const _), difZ_const, sub_zero] at e

lemma grad_lip {q : State} {r : ℝ} (h : Calm D F) (hw : ∀ t ∈ Set.Icc 0 1, walk p q t ∈ D)
    (hp : Price r (p-q)) (v) (hv : Price 0 v) :
    Price (r+8000) (difZ F p v - difZ F q v) := by
  apply walk_bound (h.lifts_dir v) (fun _ hz => (h.regular hz).holAt_difZ_const v) hw hp
  intro z hz u hu
  obtain ⟨a,c⟩ := h.local_reg _ hz
  refine (congrArg (Price 8000) (difZ_congr ?_ u)).mp (c.second hv hu)
  filter_upwards [(h.regular hz).eventually] with z hz
  rw [hz.difZ_sub (.const _), difZ_const, sub_zero]

lemma lip {q : State} {r : ℝ} (h : Calm D F) (hw : ∀ t ∈ Set.Icc 0 1, walk p q t ∈ D)
    (hp : Price 0 p.2.1) (hq : Price 0 q.2.1) (e : Price r (p-q)) :
    Price (r+4000) (wind F p - wind F q) := by
  have d : p ∈ D := by simpa [walk] using hw 1 (Set.right_mem_Icc.mpr zero_le_one)
  exact (wind_compare hp hq e.2.1 (h.grad d) (h.grad_lip hw e)).2.2
    (walk_bound h.lifts (fun _ => h.regular) hw e fun _ hz => h.grad hz)

end Calm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart
