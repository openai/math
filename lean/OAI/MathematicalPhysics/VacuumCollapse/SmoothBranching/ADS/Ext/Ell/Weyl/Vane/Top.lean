module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Vane.Fan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Shoal

/-!
# Both circularizations on the pilot belt

Application of the circularization and path comparison lemmas, with
nondegeneracy and domain checks from Kerr geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Vane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Cal Orbit Filter
open scoped ZoomCalc.Fast ZoomCalc.Fast.Table Matrix
open scoped Reel

open scoped ZoomCalc.KGrow KArith

open Harbor Drum AxK
open scoped Harbor.Gear

variable [Request] [Design] [Block]

section Domains
open Harbor.Shoal Set
variable {u : Set Space} {x y : Space} {w : ℝ}

lemma rad_edge (x : Plane) : srad (edge x) = r x := by
  unfold srad r
  simp [edge, ksp, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]

lemma spike_geometry {x : Plane} {t} (hx : 0 < r x) (ht : t ∈ span01) :
    srad (edge (spike (x, t))) ∈ uIcc 4.2 (srad (edge x)) ∧
    sdir (edge (spike (x, t))) = sdir (edge x) := by
  let c := (1-t) * (4.2 / r x) + t
  have e : c * r x = (1-t) * 4.2 + t * r x := by
    unfold c
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hx.ne']
  have d : c * r x ∈ uIcc 4.2 (r x) := by
    rw [e]
    apply convex_Icc _ _ left_mem_uIcc right_mem_uIcc (sub_nonneg.mpr (span ht).2)
      (span ht).1 (sub_add_cancel 1 t)
  have h : 0 < c := pos_of_mul_pos_left (lt_of_lt_of_le (lt_min (by karith) hx) d.1) hx.le
  rw [show spike (x, t) = c • x by simp only [spike, mix, mark, scale, c, add_smul, mul_smul]]
  simp only [sdir, rad_edge, r_scale h.le]
  refine ⟨d, ?_⟩
  rw [show ksp (edge (c • x)) = c • ksp (edge x) by
    ext i; fin_cases i <;> simp [ksp, edge], mul_inv_rev, mul_smul, inv_smul_smul₀ h.ne']

variable [Gear]

lemma tent (hw : 0 ≤ w) (c : Cove w u) (l : Lagoon u)
    (hc : ∀ x : Space, srad x = 4.2 → x ∈ u)
    (hr : ∀ x ∈ u, ∀ y, srad y ∈ uIcc 4.2 (srad x) → sdir y = sdir x → y ∈ u) :
    Tent w u where
  nonneg := hw
  pad _ hx _ hy := c.thick hx (edge_disc hy)
  exact x hx := by
    rw [← rad_edge]
    exact ⟨l.upper hx, by kgrow [l.lower hx]⟩
  circle x hx := hc _ ((rad_edge x).trans hx)
  radial := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have p : 0 < r x := by rw [← rad_edge]; karith [l.lower hx]
    exact hr _ hx _ (spike_geometry p ht).1 (spike_geometry p ht).2
  patch := c.thick
  time := c.time
  axial := c.axial
  rev := c.reverse

omit [Gear] in
lemma wide_radial (hx : x ∈ wide 4.4) (hy : srad y ∈ uIcc 4.2 (srad x)) :
    y ∈ wide 4.4 := by
  rw [wide_mem] at *
  rcases mem_uIcc.mp hy with h|h
  · exact ⟨(Shore.of_le h.2).trans hx.1, .of_le (by karith [h.1, south_small])⟩
  · exact ⟨.of_le (by karith [h.2]), hx.2.trans (.of_le h.1)⟩

lemma wide_tent : Tent width (wide 4.4) := tent Crest.width_pos.le wide_cove wide_lagoon
  (fun x e => wide_of (by rw [e]; karith [south_small]) (by rw [e]; karith))
  (fun _ hx _ hy _ => wide_radial hx hy)

variable [Morn] [Morn.Ready]

lemma outer_tent : Tent width (outer 4.4) := by
  refine tent Crest.width_pos.le outer_cove outer_lagoon
    (fun x e => outer_of_far (by rw [e]; karith) (.inl (by rw [e]; karith))) ?_
  intro x hx y hy hd
  have hw := wide_radial (outer_wide hx) hy
  rcases mem_uIcc.mp hy with h|h
  · exact outer_of_far (by karith [h.1]) hw.1
  · refine outer_mem.mpr ⟨hw.1, hx.2.1.trans_le h.1,
      (outer_mem.mp hx).2.2.trans (.of_le ?_)⟩
    unfold level rise
    rw [hd]
    karith [h.1]

def Soft (a b : K) := a ≤ b ∨ High 0 (a - b)

omit [Gear] [Morn] [Morn.Ready] in
lemma Soft.trans {a b c} (ab : Soft a b) (bc : Soft b c) : Soft a c := by
  unfold Soft at *
  have he : a - c = a - b + (b - c) := (sub_add_sub_cancel _ _ _).symm
  zprice +sign [he, ab, bc]

def capeB : Set Space :=
  {x | Soft 3.98 (srad x) ∧ Soft (srad x) 4.38}

omit [Gear] [Morn] [Morn.Ready] in
lemma capeB_bounds (hx : x ∈ capeB) : 3.97 ≤ srad x ∧ srad x ≤ 4.39 := by
  constructor
  · rcases hx.1 with h|h
    · karith [h]
    · karith [(abs_le.mp (small h)).2]
  · rcases hx.2 with h|h
    · karith [h]
    · karith [(abs_le.mp (small h)).2]

lemma capeB_outer : capeB ⊆ outer 4.4 := fun _ hx => outer_of_far
  (by karith [(capeB_bounds hx).1]) (.inl (by karith [(capeB_bounds hx).2]))

omit [Morn] [Morn.Ready] in
lemma capeB_cove : Cove 0 capeB where
  thick x hx y hy := by
    have d := high_srad hy
    exact ⟨hx.1.trans (.inr d.sub_symm), Soft.trans (.inr d) hx.2⟩
  time t x hx := by simpa [capeB, srad_shiftT] using hx
  axial t x hx := by simpa [capeB, srad_rot] using hx
  flip x hx := by simpa [capeB, srad_parity] using hx

omit [Morn] [Morn.Ready] in
lemma capeB_tent : Tent 0 capeB := by
  let l : Lagoon capeB := {
    toCove := {
      capeB_cove with
      thick := fun _ hx _ hy => capeB_cove.thick hx (disc_anti Crest.width_pos.le hy)
    }
    lower := fun _ hx => by karith [(capeB_bounds hx).1]
    upper := fun _ hx => by kgrow [capeB_bounds hx]
  }
  refine tent le_rfl capeB_cove l
    (fun x e => ⟨.inl (by rw [e]; karith), .inl (by rw [e]; karith)⟩) ?_
  intro x hx y hy _
  rcases mem_uIcc.mp hy with h|h
  · exact ⟨.inl (by karith [h.1]), Soft.trans (.inl h.2) hx.2⟩
  · exact ⟨hx.1.trans (.inl h.1), .inl (by karith [h.2])⟩

end Domains

section Kerr

variable [Gear] {z : Space}

omit [Gear] in
lemma hol_spin {f : K → Pot} (h : Hol (Function.uncurry f) (disc 0 (0, z))) :
    Hol (fun s => f s z) (disc 0 0) :=
  h.comp (Hol.id.pair (Hol.const z)) (fun y hy =>
    high_prod_iff.mpr ⟨hy, show High 0 (z-z) by rw [sub_self]; exact .zero⟩)

lemma black_high (hz : 2.1 ≤ srad z) : High 0 (kerr z - KerrK.bl 0 z) := by
  have hs : High 0 spinRef := spin_price.price.high (by eprice [])
  have h0 : |(0:K)| ≤ 1 / 2 := by norm_num
  let f (s : K) := KerrK.bl s z
  have hh : Hol f (disc 0 0) :=
    hol_spin (KerrK.hol_bl h0 hz)
  have p : ∀ y ∈ disc 0 0, Price 0 (f y) := by
    intro y hy
    have hy : High 0 y := by simpa using mem_disc.mp hy
    exact KerrK.price_bl ((Shoal.small hy).trans (by karith)) hz
  have d : High 0 (spinRef - 0) := by simpa
  change High 0 (f spinRef - f 0)
  simpa only [add_zero, sub_zero] using hh.high_sub_disc p (mem_disc.mpr d) mem_disc_self d

variable {A : Ten K}

lemma det_black (hz : 2.1 ≤ srad z) : (KerrK.bl 0 z).det = -1 := by
  have h : ((0:K), z) ∈ KerrK.outer := ⟨by norm_num,
    by change KerrK.rplus 0 < srad z; rw [KerrK.rplus_zero]; karith [hz]⟩
  have d : srad z ≠ 0 := by karith [hz]
  rw [KerrK.det_bl h, KerrK.sigma]
  simp [d]

lemma signs (hz : 2.1 ≤ srad z) (h : High 0 (A - KerrK.bl 0 z)) :
    A.det < 0 ∧ A 0 0 ≤ -0.01 ∧ 0.9 ≤ A 2 2 ∧ 0.9 ≤ A 3 3 := by
  constructor
  · have p := KerrK.price_bl (a := 0) (by norm_num) hz
    have g : Hol Matrix.det (disc 0 (KerrK.bl 0 z)) := Hol.id.detZ
    have t := g.high_sub_disc (fun y hy => show Price 0 y.det by
      simpa using (price_of_diff (mem_disc.mp hy).price p).detZ)
      (mem_disc.mpr h) mem_disc_self h
    simp only [add_zero, sub_zero, det_black hz] at t
    karith [(abs_le.mp (Shoal.small t)).2]
  have b (i) := abs_le.mp (Shoal.small (h.entry i i))
  rw [KerrK.bl_zero (by karith [hz])] at b
  have t := (b 0).2
  have u := (b 2).1
  have v := (b 3).1
  simp [keta, KerrK.square, Matrix.vecMulVec_apply, dt, show dr z 0 = 0 from rfl] at t u v
  have p : 2 / srad z ≤ 0.98 := (div_le_iff₀ (by karith [hz])).mpr (by karith [hz])
  have q (i) : 0 ≤ 2 / (srad z - 2) * (dr z i * dr z i) :=
    mul_nonneg (div_nonneg (by karith) (by karith [hz])) (mul_self_nonneg _)
  exact ⟨by karith [t, p], by karith [u, q 2], by karith [v, q 3]⟩

omit [Gear] in
lemma sign_firm (hs : A.IsSymm) (hp : Price 0 A) (hm : Price (2*T.hVal) (mixed A))
    (hd : A.det < 0) (ht : A 0 0 ≤ -0.01) (hu : 0.9 ≤ A 1 1) (hv : 0.9 ≤ A 3 3) :
    Firm A ∧ Low 0 (gram A).det := by
  have d : (gram A).det ≤ -0.009 := by
    rw [Matrix.det_fin_two]
    change A 0 0 * A 1 1 - A 0 1 * A 1 0 ≤ _
    rw [hs.apply 0 1]
    have b := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ A 1 1 by karith [hu])
    karith [b, hu, mul_self_nonneg (A 0 1)]
  have dn : (gram A).det < 0 := by karith [d]
  have dl : Low 0 (gram A).det := by kgrow [d]
  refine ⟨⟨hs, by karith [ht], dn, ?_, ?_⟩, dl⟩
  · rw [det_blocks A hs dn.ne] at hd
    exact pos_of_mul_neg_right hd dn.le
  · have pg : Price 0 (gram A) := fun _ _ => hp _ _
    have pi : Price 0 (gram A)⁻¹ := by simpa using pg.matrix_invZ dl
    have h : High 0 ((mixed A)ᵀ * Orbit.slide A) :=
      ((show Price (2*T.hVal) (mixed A)ᵀ from fun _ _ => hm _ _).mul (pi.mul hm)).high (by eprice [])
    change 0 < A 3 3 - _
    karith [hv, (abs_le.mp (Shoal.small (h.entry 1 1))).2]

variable {x : Plane}

lemma kerr_cross (hz : 2.1 ≤ srad (edge x)) (i j : Fin 2) :
    kerr (edge x) (switch (fib i)) (switch (bas j)) = 0 := by
  have e := kerr_turn hz
  have b : turn *ᵥ edge x = edge x := by
    ext k; fin_cases k <;> simp [turn, edge, Matrix.mulVec_diagonal]
  rw [TurnAt, b] at e
  conv_rhs at e => unfold turn
  have h := congrArg (fun a => a (switch (fib i)) (switch (bas j))) e
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
    show vec4 (-1:K) 1 (-1) 1 (switch (fib i)) = -1 by fin_cases i <;> rfl,
    show vec4 (-1:K) 1 (-1) 1 (switch (bas j)) = 1 by fin_cases j <;> rfl] at h
  karith [h]

variable {g : Pot} {u : Set Space}

lemma cross_price (l : Lagoon u) (hg : Belt u g) (hx : edge x ∈ u) :
    Price (2*T.hVal) (mixed (slice g x)) := by
  intro i j
  have h := hg.close _ hx (switch (fib i)) (switch (bas j))
  change Price _ (slice g x (fib i) (bas j))
  rw [slice_entry]
  simpa only [Matrix.sub_apply, kerr_cross (l.lower hx), sub_zero] using h

lemma defended (l : Lagoon u) (hg : Belt u g) (hx : edge x ∈ u) :
    Firm (slice g x) ∧ Low 0 (gram (slice g x)).det := by
  obtain ⟨hd, ht, hu, hv⟩ := signs (A := g (edge x)) (l.lower hx)
    (by simpa using ((hg.close _ hx).high height_price_pos).add (black_high (l.lower hx)))
  refine sign_firm (pull_symm _ (hg.symm _ hx)) ?_ (cross_price l hg hx) ?_ ?_ ?_ ?_
  · intro i j
    rw [slice_entry]
    exact hg.cheap l hx _ _
  · rw [slice, EE.pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      mul_right_comm, ← Matrix.det_mul, swap_sq, Matrix.det_one, one_mul]
    exact hd
  · rw [slice_entry]; exact ht
  · rw [slice_entry]; exact hu
  · rw [slice_entry]; exact hv

lemma raise (l : Lagoon u) (t : Tent width u) (hg : Belt u g) :
    Gale width (2*T.hVal) u g where
  toTent := t
  lifts := hg.lifts
  hol := hg.hol
  toric := hg.toric
  odd := hg.rev
  price _ := hg.cheap l
  det _ hz := low_det_stable (kerr_price (l.lower hz)) (kerr_low (l.lower hz))
    ((hg.close _ hz).high height_price_pos)
  symm := hg.symm
  vacuum := hg.vacuum
  firm _ hx := (defended l hg hx).1
  low _ hx := (defended l hg hx).2
  tiny _ := cross_price l hg

end Kerr

variable [Gear]

lemma Gale.shift_good [IntegrationTheory] [GenericTheory] [AxisTwistTheory]
    {g : Pot} {u} (h : Gale width (2*T.hVal) u g) :
    ShiftGood u g (flag g) where
  sta _ _ t := by rw [flag, spoke_shiftT]; rfl
  axial _ _ t := by rw [flag, spoke_rot]; rfl
  odd _ := h.parity_flag
  lifts := h.sail_flag.lifts
  hol := h.sail_flag.hol
  small _ := h.price_flag
  polar _ hx he := h.price_sharp hx he.low
  circular _ := h.circular_flag
  schur _ hx := by rw [show 4*T.hVal = 2*(2*T.hVal) by ring]; exact h.schur hx

open Harbor.Morn Harbor.Shoal

variable [Morn] [Morn.Ready]

lemma early_gale : Gale width (2*T.hVal) (wide 4.4) early :=
  raise wide_lagoon wide_tent early_belt

lemma lit_gale : Gale width (2*T.hVal) (outer 4.4) lit :=
  raise outer_lagoon outer_tent lit_belt

lemma far_gale (ho : ∀ x ∈ capeB, Hol lit (disc 0 x)) : Gale 0 (2*T.hVal) capeB lit where
  toTent := capeB_tent
  lifts := lit_gale.lifts.mono capeB_outer
  hol := ho
  toric _ hx := lit_gale.toric (capeB_outer hx)
  odd _ hx := lit_gale.odd (capeB_outer hx)
  price _ hx := lit_gale.price (capeB_outer hx)
  det _ hx := lit_gale.det (capeB_outer hx)
  symm _ hx := lit_gale.symm (capeB_outer hx)
  vacuum _ hx := lit_gale.vacuum (capeB_outer hx)
  firm _ hx := lit_gale.firm (capeB_outer hx)
  low _ hx := lit_gale.low (capeB_outer hx)
  tiny _ hx := lit_gale.tiny (capeB_outer hx)

variable [IntegrationTheory] [GenericTheory] {x : Space}

lemma together (hx : x ∈ outer 4.4) (hc : ExactPrice 0 (cylrad x)) :
    Price toll (flag lit x - flag early x) :=
  lit_gale.compare_flag early_gale.toFan (fun _ => outer_wide) (fun _ hy =>
    Ready.opening _ (outer_mono (by karith) hy)) hx hc.low

variable [AxisTwistTheory]

lemma far (ho : ∀ x ∈ capeB, Hol lit (disc 0 x))
    (hx : srad x ∈ Set.Icc 3.98 4.38) :
    Hol (flag lit) (disc 0 x) ∧ Price (2*T.hVal) (flag lit x) :=
  let hb : x ∈ capeB := ⟨.inl hx.1, .inl hx.2⟩
  ⟨(far_gale ho).sail_flag.hol hb, by simpa using (far_gale ho).price_flag hb⟩

def reach : Set Space := {x | srad x ∈ Set.Icc 4.2 4.4}

omit [IntegrationTheory] [GenericTheory] [AxisTwistTheory] in
lemma reach_outer (hx : x ∈ reach) : x ∈ outer 4.4 :=
  outer_of_far (by karith [hx.1]) (.inl hx.2)

lemma match_lit (f : Pot) (ht : ∀ x ∈ reach, ToricAt f x)
    (h : ∀ y, edge y ∈ reach → slice f y = splitForm (slice lit y))
    (hx : x ∈ reach) : f x = shifted (flag lit) lit x := by
  obtain ⟨t, φ, e⟩ := seat_surj x
  have hb := lit_gale.on_sill (reach_outer hx)
  have hy : edge (spoke x) ∈ reach := by
    rw [← e] at hx; simpa [seat, reach, srad_rot, srad_shiftT] using hx
  rw [← e]
  apply helm_inj φ
  rw [load_seat t φ (ht _ hy) (ht _ (by simpa [reach, srad_shiftT])), h _ hy, lit_gale.split hb]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Vane
