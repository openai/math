module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Midpoint

/-!
# A barrier against local splitting

Here we assemble the contradiction abstractly. The interior packages
will later come from grids.

* A package of scale M with integral tensor x.
* Near a fixed boundary functional, x costs at least M(h−1).
* At each place (archimedean or finite in s) a local split saves:
  near cost bound M(h−10) up to a local log norm term; also a far cost bound.
* Weighted sum of log local allowances,
  per M, can be made arbitrarily large.

Switches let us convert this to an interior witness per precision; absurd.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open _root_.Filter Filter

open H NumberField Topology

variable {P Q K : Type} [Field K] [NumberField K] [Finite P] {w : ℝ}

/-! ### Bracket switches -/

variable {U : Set (TF P K)}

omit [NumberField K] [Finite P] in
lemma price_smul_eq {F : TF P K} (h : F.Triv) (t : Ten P K) {s : K} (hs : s ≠ 0) :
    F.real (s • t) = F.real t := by
  rw [TF.real, TF.real, F.apply_smul, h, LogVal.trivial_of_ne hs, zero_add]

omit [Finite P] in
lemma clear_price (t : Ten P K) (ht : t.NZ) :
    ∃ x : Ten P K, x.NZ ∧ x.Integral ∧ ∀ F : TF P K, F.Triv → F.real x = F.real t := by
  obtain ⟨s,hs,h⟩ := scalar_whole t.val
  exact ⟨s • t, smul_ne_zero hs ht, h, fun _ hf ↦ price_smul_eq hf _ hs⟩

def cap (U : Set (TF P K)) (near far : ℝ) (G : TF P K) :=
  open Classical in if G ∈ U then near else far

variable [Nonempty P]

lemma TestPoint.switch (F : TestPoint P K w) (hw : 0 < w)
    (hU : U ∈ 𝓝 F.F) (x y : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∃ c d : Ten P K, c.NZ ∧ d.NZ ∧ c.Integral ∧ d.Integral ∧
      k*(x-1) < F.F.real d - F.F.real c ∧ ∀ G : TestPoint P K w,
        G.F.real d - G.F.real c ≤ k * cap U x y G.F := by
  let g (G : TestPoint P K w) := G.F.scale w⁻¹ (by positivity)
  have norm G : (g G).Normalized :=
    ⟨G.mod.triv.scale _ _, by simp [g,G.width,hw.ne']⟩
  have back G : (g G).scale w hw = G.F := by simp [g, TF.scale_scale,hw.ne']
  let V := (fun H ↦ TF.scale H w hw) ⁻¹' U
  have hV : V ∈ 𝓝 (g F) := (TF.continuous_scale w hw).continuousAt (by rw [back]; exact hU)
  filter_upwards [(g F).switch_eventually (norm F) V hV (w⁻¹*x) (w⁻¹*y) (w⁻¹*1) (by positivity)]
    with k hk
  obtain ⟨c,d,hc,hd,p,b⟩ := hk
  obtain ⟨_,cn,ci,ce⟩ := clear_price c hc
  obtain ⟨_,dn,di,de⟩ := clear_price d hd
  refine ⟨_,_,cn,dn,ci,di,?_,fun G ↦ ?_⟩
  · rw [ce _ F.mod.triv,de _ F.mod.triv,
      ← mul_lt_mul_iff_right₀ (inv_pos.mpr hw), mul_left_comm, mul_sub, mul_sub w⁻¹,
      ← TF.scale_real _ _ (inv_pos.mpr hw), ← TF.scale_real]
    exact p
  · rw [ce _ G.mod.triv,de _ G.mod.triv,
      ← mul_le_mul_iff_right₀ (inv_pos.mpr hw), mul_sub, mul_left_comm _ (k:ℝ),
      ← TF.scale_real _ _ (inv_pos.mpr hw), ← TF.scale_real]
    unfold cap
    split
    · exact (b _ (norm G)).1
    · exact (b _ (norm G)).2 (by simpa [V,back])

/-- Price differences: for d below high; for y strictly above low.
Kept in the wrong order at F. -/
structure Bracket (F : TestPoint P K w) (hi lo : TF P K → ℝ) where
  k : ℕ
  hk : 0 < k
  c : Ten P K
  d : Ten P K
  y : Ten P K
  cn : c.NZ
  dn : d.NZ
  yn : y.NZ
  ci : c.Integral
  di : d.Integral
  yi : y.Integral
  cheap (G : TestPoint P K w) : G.F.real d ≤ G.F.real c + k * hi G.F
  expensive (G : TestPoint P K w) : G.F.real c + k * lo G.F + 3 ≤ G.F.real y
  wrong : F.F.real y < F.F.real d

lemma bracket (F : TestPoint P K w) (hw : 0 < w)
    (hU : U ∈ 𝓝 F.F) (h C : ℝ) :
    Nonempty (Bracket F (cap U (h-1) 0) (cap U (h-10) C)) := by
  obtain ⟨k,⟨hk,s⟩,t⟩ := (((eventually_gt_atTop 0).and (F.switch hw hU (h-1) 0)).and
    (F.switch hw hU (7-h) (-C-3))).exists
  obtain ⟨_,_,a,b,A,B,e,f⟩ := s
  obtain ⟨_,_,y,x,Y,X,f',g⟩ := t
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨⟨_,hk,_,_,_,a.mul x, b.mul x, a.mul y, A.mul X, B.mul X, A.mul Y,
    fun G ↦ ?_,fun G ↦ ?_,?_⟩⟩
  · rw [TF.real_mul _ b x,TF.real_mul _ a x]
    linarith only [f G]
  · rw [TF.real_mul _ a x,TF.real_mul _ a y]
    specialize g G
    unfold cap at g ⊢
    split_ifs at g ⊢ <;> linarith only [g,k1]
  · rw [TF.real_mul _ a y,TF.real_mul _ b x]
    linarith only [e,f',k1]

variable [Places K]

def gross (s : Finset (FPlace K)) : (Place K → ℝ) →ₗ[ℝ] ℝ where
  toFun a := (∑ v ∈ s, wf v * a (.finite v)) + arch (a ∘ Place.infinite)
  map_add' a b := by
    rw [show (a+b) ∘ Place.infinite = a ∘ Place.infinite + b ∘ Place.infinite from rfl,map_add]
    simp only [Pi.add_apply,mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    rw [show (c • a) ∘ Place.infinite = c • (a ∘ Place.infinite) from rfl,map_smul]
    simp [mul_left_comm (wf _) c, ← Finset.mul_sum,mul_add]

def active (s : Finset (FPlace K)) : Place K → Prop
  | .finite v => v ∈ s
  | .infinite _ => True

lemma uniform_bound {t : Ten Q K} (h : t.Integral) :
    ∃ r : ℝ, 0 < r ∧ ∀ v, VBound v t.val r := by
  obtain ⟨d,p,b⟩ := boxed_exists t.val
  have dp : (0:ℝ) < d := by positivity
  refine ⟨d,dp,?_⟩
  intro v
  cases v with
  | finite v => exact (vb_basic.mpr (basic_int.mpr h v)).mono dp.le
  | infinite v => exact (b.size v).trans (by linarith only [Real.add_one_le_exp (d:ℝ)])

structure Package (s : Finset (FPlace K)) (w : ℝ) (hi lo : TF P K → ℝ)
    (i : P → Q) (M : ℕ) (x : Ten Q K) (a : Place K → ℝ) : Prop where
  pos : 0 < M
  nz : x.NZ
  int : x.Integral
  high (G : TF Q K) : G.Modular → (G.pull i).width (full P) = w →
    M * hi (G.pull i) ≤ G.real x
  low (v) : active s v →
    ∃ (E : TestPoint P K w → TF Q K) (d : TestPoint P K w → ℝ),
      (∀ G, (E G).Triv ∧ (E G).pull i = G.F) ∧ (∀ G, 0 ≤ d G) ∧
      Split v E d x (fun G ↦ M * lo G.F - d G * a v)

def Packable (s : Finset (FPlace K)) (w : ℝ) (hi lo : TF P K → ℝ) :=
  ∀ B : ℝ, ∃ (Q : Type) (_ : Finite Q) (i : P → Q) (M : ℕ) (x : Ten Q K) (a : Place K → ℝ),
    Package s w hi lo i M x a ∧
    M * B < gross s a

variable {s : Finset (FPlace K)} {F : TestPoint P K w} {hi lo : TF P K → ℝ}

omit [Nonempty P] in
lemma Packable.bracket (h : Packable s w hi lo) (b : Bracket F hi lo) :
    Packable s w (fun G ↦ G.real b.d) (fun G ↦ G.real b.y - 3) := by
  have k : (0:ℝ) < b.k := by exact_mod_cast b.hk
  intro B
  obtain ⟨r,_,c⟩ := uniform_bound b.ci
  let r' : Place K → ℝ := fun _ ↦ r
  obtain ⟨Q,_,i,M,x,a,H,gap⟩ := h ((B + gross s r')/b.k)
  let y := (b.c^M).push i
  have yi : y.Integral := (b.ci.pow M).push i
  have yn : y.NZ := b.cn.pow M
  refine ⟨Q,‹_›,i,M,y*x^b.k,(b.k:ℝ) • a - (M:ℝ) • r',
    ⟨H.pos,yn.mul (H.nz.pow _), yi.mul (H.int.pow _),
      fun G m e ↦ ?_,fun v hv ↦ ?_⟩, ?_⟩
  · have g := b.cheap ⟨_,m.pull i,e⟩
    rw [TF.real_mul _ yn (H.nz.pow _), ← G.pull_real, TF.real_pow, TF.real_pow]
    change (G.pull i).real b.d ≤ (G.pull i).real b.c + _ at g
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) M),
      mul_le_mul_of_nonneg_left (H.high G m e) k.le]
  · obtain ⟨E,d,g,n,l⟩ := H.low v hv
    have vb : VBound v y.val (M*r) := (c v).pow M
    refine ⟨E,d,g,n, ((split_bound vb).mul (l.pow b.k)).mono (fun G ↦ ?_)⟩
    rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
    rw [← TF.pull_real,(g G).2,TF.real_pow]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,r']
    linarith only [mul_le_mul_of_nonneg_left (b.expensive G) (Nat.cast_nonneg (α := ℝ) M)]
  · rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rw [← mul_div_assoc, div_lt_iff₀ k] at gap
    linarith only [gap]

lemma Packable.interior (hw : 0 < w) {d y : Ten P K} (dn : d.NZ)
    (h : Packable s w (fun G ↦ G.real d) (fun G ↦ G.real y - 3))
    (R : ℝ) (hr : 0 < R) :
    Interior w d y R := by
  obtain ⟨C,m⟩ := multiplier s
  let q := min (Real.log R) 0 - 1
  have q0 : q < 0 := by unfold q; linarith [min_le_right (Real.log R) 0]
  have qR : Real.exp q < R :=
    (Real.exp_lt_exp.mpr (show q < Real.log R by
      unfold q; linarith [min_le_left (Real.log R) 0])).trans_eq (Real.exp_log hr)
  let u : Place K → ℝ := fun _ ↦ q-1
  obtain ⟨Q,_,i,M,x,a,H,gap⟩ := h (|C| - gross s u)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast H.pos
  let b := a + (M:ℝ) • u
  obtain ⟨z,zn,cost,outside,size⟩ := m (b ∘ Place.finite) (b ∘ Place.infinite) (by
    change C < gross s (a + (M:ℝ) • u)
    rw [map_add,map_smul,smul_eq_mul]
    linarith only [gap, (le_abs_self C).trans (le_mul_of_one_le_left (abs_nonneg C) hm)])
  have each (v : Place K) (hv : active s v) :
      ∃ D : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∃ t,
        Boxed (D^n) t ∧ VBound v (((z • x)^n).val - t) (n*(M*q)) ∧
          ∀ G : TestPoint P K w, Safe i G.F (((z • x)^n).tensor t)
            (n * (M * G.F.real y - 2)) := by
    obtain ⟨E,d,g,n,l⟩ := H.low v hv
    refine l.localize (r := a v) hw g n ?_ (fun G ↦ by linarith only [hm])
    have e : b v ≤ a v + M*q-1 := by
      change a v + M*(q-1) ≤ _
      linarith only [hm]
    refine le_trans ?_ (Real.exp_le_exp.mpr e)
    cases v with
    | finite v => exact cost v hv
    | infinite v => exact (Real.log_le_iff_le_exp (v.abs.pos zn)).mp (size v)
  have g : Real.exp (M*q) < R^M := by
    rw [Real.exp_nat_mul]
    exact pow_lt_pow_left₀ qR (by positivity) H.pos.ne'
  refine Interior.of_all_local (x := z • x) (i := i) s H.pos (Real.exp_pos _) g ?_
    (fun v hv j ↦ ?_) (fun v hv ↦ ?_) (fun v ↦ ?_)
  · have nz : (z • x).NZ := smul_ne_zero zn H.nz
    let : Nonempty Q := Nonempty.map i ‹_›
    refine MenuSupply.single (rel_menu (fun _ ↦ nz) (dn.pow _) hw
      (fun G m e ↦ ⟨(), ?_⟩)) nz
    rw [TF.real_pow, price_smul_eq m.triv x zn]
    exact H.high G m e
  · change v.abs (z * x.val j) ≤ 1
    rw [map_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (outside v hv)) (basic_int.mpr H.int v j)
  · obtain ⟨_,_,e⟩ := each (.finite v) hv
    filter_upwards [e] with n en
    obtain ⟨_,_,l,r⟩ := en
    refine ⟨_,vb_basic.mp (l.mono ?_),r⟩
    rw [←mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) q0.le
  · obtain ⟨_,p,e⟩ := each (.infinite v) trivial
    refine ⟨_,p,?_⟩
    filter_upwards [e] with n en
    obtain ⟨_,bx,l,r⟩ := en
    rw [← Real.exp_nat_mul]
    exact ⟨_,bx,l,r⟩

lemma barrier (F : TestPoint P K w) (hw : 0 < w)
    (hU : U ∈ 𝓝 F.F) {h C : ℝ}
    (p : Packable s w (cap U (h-1) 0) (cap U (h-10) C)) :
    False :=
  let ⟨b⟩ := bracket F hw hU h C
  b.wrong.not_ge (F.F.real_le b.dn (F.mod.mono (extract hw b.di b.yi b.yn
    ((p.bracket b).interior hw b.dn))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
