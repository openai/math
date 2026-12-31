module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core

/-!
# Transport in Rosen coordinates

In a profile depending only on the affine parameter $s$, transverse
derivatives are neglected. We compute the screen connection and TT
transport exactly at a point using actual $s$ derivatives, by inserting
the differentiated identities into the algebra (`SW`). We also give a
simple estimate for reintroducing transverse derivatives.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Rosen

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc Filter EE
open scoped Matrix

variable [Zoom]

structure Profile where
  Γ : K → Mat2 KC
  G : K → Mat2 KC
  pol : K → Mat2 KC
  amp : K → KC

namespace Profile
variable (P : Profile)

/-- The model metric, inverse metric, momentum, screen frame, TT wave. -/
def m (s : K) := metric (P.Γ s)
def u (s : K) := metric (P.G s)
def p (v : Vec2 KC) (l : KC) (s : K) := mom (P.G s) v l
def h (v : Vec2 KC) (s : K) := pols (co (P.Γ s) (P.pol s) v)
def y (v : Vec2 KC) (t : K → Lane KC) (s : K) := P.amp s • writeTT (P.h v s) (t s)

structure Good (s : K) : Prop where
  symm : (P.Γ s).IsSymm
  inv : P.Γ s * P.G s = 1
  ortho : (P.pol s)ᵀ * P.Γ s * P.pol s = 1
  amp_ne : P.amp s ≠ 0

/-- Conditions for the leading propagation formula at a point.
The polarization dyad evolves parallel to the affine motion. -/
structure At (s : K) : Prop where
  good : ∀ᶠ s' in nhdsZ s, P.Good s'
  Γ : HasDifZ P.Γ s 1 (difZ P.Γ s 1)
  G : HasDifZ P.G s 1 (difZ P.G s 1)
  amp : HasDifZ P.amp s 1 (difZ P.amp s 1)
  pol : HasDifZ P.pol s 1 (evolve (P.G s) (difZ P.Γ s 1) (P.pol s))
  slope_amp : difZ P.amp s 1 = -slope (P.G s) (difZ P.Γ s 1) * P.amp s

variable {P} {s : K}

theorem At.here (h : P.At s) : P.Good s := of_eventually_nhdsZ h.good

section
variable [Theory] {l : KC}

theorem Good.setup (h : P.Good s) (v : Vec2 KC) (hl : l ≠ 0) :
    Setup (P.m s) (P.u s) (P.p v l s) (gauge l⁻¹) :=
  Theory.setup_rosen h.symm h.inv (inv_mul_cancel₀ hl) v

theorem sq (P : Profile) (s : K) (v : Vec2 KC) (l : KC) : SW.sq (P.u s) (P.p v l s) = 0 :=
  Theory.sq_rosen _ _ _

theorem Good.frame (h : P.Good s) (v : Vec2 KC) (hl : l ≠ 0) :
    Frame (P.u s) (P.p v l s) (gauge l⁻¹) (P.h v s) :=
  Theory.frame_pols (h.setup v hl) (P.sq s v l)
    (Theory.coframe_rosen h.symm h.inv h.ortho (inv_mul_cancel₀ hl) v)

theorem Good.tt (h : P.Good s) (v : Vec2 KC) (hl : l ≠ 0) (t : K → Lane KC) :
    TT (P.u s) (P.p v l s) (gauge l⁻¹) (P.y v t s) :=
  ((h.frame v hl).tt_writeTT _).smul _

end

theorem At.symm (h : P.At s) : (difZ P.Γ s 1).IsSymm :=
  h.Γ.isSymmM (h.good.mono fun _ e => e.symm)

private theorem half_val : (half : KC) = 2⁻¹ := by simp [half]

theorem At.of_norm (hg : ∀ᶠ s' in nhdsZ s, P.Good s')
    (hn : ∀ᶠ s' in nhdsZ s, P.amp s' ^ 4 * (P.Γ s').det = 1)
    (hΓ : HasDifZ P.Γ s 1 (difZ P.Γ s 1))
    (hG : HasDifZ P.G s 1 (difZ P.G s 1))
    (ha : HasDifZ P.amp s 1 (difZ P.amp s 1))
    (hp : HasDifZ P.pol s 1 (evolve (P.G s) (difZ P.Γ s 1) (P.pol s))) :
    P.At s := by
  refine ⟨hg, hΓ, hG, ha, hp, ?_⟩
  have hs := hΓ.isSymmM (hg.mono fun _ e => e.symm)
  have e := (((ha.pow 4).mul (hΓ.detM' (of_eventually_nhdsZ hg).inv)).congr (g := fun _ => 1)
    hn).difZ.symm
  have tr : (P.G s * difZ P.Γ s 1).trace = pair (P.G s) (difZ P.Γ s 1) :=
    Finset.sum_congr rfl fun i _ => by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => congrArg (P.G s i j * ·) (hs.apply i j)
  rw [difZ_const, tr] at e
  rw [slope, half_val]
  linear_combination P.amp s / 4 * e -
    (difZ P.amp s 1 + pair (P.G s) (difZ P.Γ s 1) * P.amp s / 4) * (of_eventually_nhdsZ hn)

private theorem dif_vec {f h : K → KC} {g : K → Vec2 KC} {a b c}
    (hf : HasDifZ f s 1 a) (hg : HasDifZ g s 1 b) (hh : HasDifZ h s 1 c) :
    HasDifZ (fun y => vec (f y) (g y) (h y)) s 1 (vec a b c) := by
  refine hasDifZ_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact hf
  · exact hg.apply 0
  · exact hg.apply 1
  · exact hh

private theorem dif_metric {f : K → Mat2 KC} {a}
    (hf : HasDifZ f s 1 a) :
    HasDifZ (fun y => metric (f y)) s 1 (block a) := by
  change HasDifZ (show K → Fin 4 → Fin 4 → KC from _) s 1 _
  refine hasDifZ_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact HasDifZ.const (vec 0 0 (-1))
  · exact dif_vec (.const _) (hf.rowM 0) (.const _)
  · exact dif_vec (.const _) (hf.rowM 1) (.const _)
  · exact HasDifZ.const (vec (-1) 0 0)

theorem At.dif_m (h : P.At s) : HasDifZ P.m s 1 (block (difZ P.Γ s 1)) :=
  dif_metric h.Γ

private theorem dif_omega {f : K → Mat2 KC} {a} (hf : HasDifZ f s 1 a) (v : Vec2 KC) :
    HasDifZ (fun y => omega (f y) v) s 1 (omega a v) := by
  refine ((HasDifZ.const (half : KC)).mul ((HasDifZ.const v).dotZ
    (hf.mulVecZ (.const v)))).congr_value ?_
  simp [omega]

theorem At.dif_p (h : P.At s) (v : Vec2 KC) (l : KC) :
    HasDifZ (P.p v l) s 1 (dMom (P.G s) (difZ P.Γ s 1) v l) := by
  have he : difZ P.G s 1 = linInv (P.G s) (difZ P.Γ s 1) :=
    h.Γ.inv_ruleM h.G (h.good.mono fun _ e => e.inv)
  refine ((HasDifZ.const l).smul' (dif_vec (.const _) (.const _) (dif_omega h.G v))).congr_value ?_
  rw [dMom, he, zero_smul, zero_add]

private theorem dif_co {f g : K → Mat2 KC} {a b}
    (hf : HasDifZ f s 1 a) (hg : HasDifZ g s 1 b) (v : Vec2 KC) :
    HasDifZ (fun y => co (f y) (g y) v) s 1 (dCo (f s) (g s) v a b) := by
  refine hasDifZ_pi_iff.mpr fun i => ?_
  refine dif_vec (.const 0) (hf.mulVecZ (hg.transposeZ.rowM i)) ?_
  refine ((hg.transposeZ.rowM i).dotZ (.const v)).congr_value ?_
  rw [dotProduct_zero, add_zero]

private theorem dif_pols {f : K → Fin 2 → Vec KC} {a} (hf : HasDifZ f s 1 a) :
    HasDifZ (fun y => pols (f y)) s 1 (dPols (f s) a) := by
  have eq (v w : Vec KC) : sym v w = Matrix.vecMulVec v w + Matrix.vecMulVec w v := rfl
  refine hasDifZ_pi_iff.mpr fun j => ?_
  unfold pols dPols
  by_cases e : j = 0
  · simp only [ite_eq_left e, eq]
    refine (((hf.apply 0).vecMulVecM (hf.apply 0)).sub
      ((hf.apply 1).vecMulVecM (hf.apply 1))).congr_value ?_
    exact congrArg₂ (· - ·) (add_comm ..) (add_comm ..)
  · simp only [ite_eq_right e, eq]
    refine (((hf.apply 0).vecMulVecM (hf.apply 1)).add
      ((hf.apply 1).vecMulVecM (hf.apply 0))).congr_value ?_
    rw [add_comm (Matrix.vecMulVec (a 1) _), add_add_add_comm]

theorem At.dif_h (h : P.At s) (v : Vec2 KC) :
    HasDifZ (P.h v) s 1 (dPols (co (P.Γ s) (P.pol s) v)
      (dCo (P.Γ s) (P.pol s) v (difZ P.Γ s 1) (evolve (P.G s) (difZ P.Γ s 1) (P.pol s)))) :=
  dif_pols (dif_co h.Γ h.pol v)

theorem At.conn_zero [Theory] (h : P.At s) (v : Vec2 KC) (l r b : KC) :
    conn (P.u s) (atS (difZ P.m s 1)) (P.p v l s) (atS (difZ (P.p v l) s 1))
      (P.h v s) (atS (difZ (P.h v) s 1)) (P.amp s) (atS (difZ P.amp s 1)) r b = 0 := by
  rw [h.dif_m.difZ, (h.dif_p _ _).difZ, (h.dif_h _).difZ, h.slope_amp]
  exact Theory.conn_rosen h.here.symm h.here.inv h.here.ortho h.symm ..

private theorem dif_writeTT {f : K → Fin 2 → Mat KC} {t : K → Lane KC} {a t'}
    (hf : HasDifZ f s 1 a) (ht : HasDifZ t s 1 t') :
    HasDifZ (fun y => writeTT (f y) (t y)) s 1 (writeTT a (t s) + writeTT (f s) t') := by
  unfold writeTT
  rw [← Finset.sum_add_distrib]
  exact HasDifZ.sum fun j _ => ((ht.apply j).smul' (hf.apply j)).congr_value (add_comm ..)

private theorem filled {A : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    {f : K → A} {a} (h : HasDifZ f s 1 a) : HasDifZ f s 1 (difZ f s 1) :=
  h.difZ.symm ▸ h

theorem At.dif_y (h : P.At s) (v : Vec2 KC) {t : K → Lane KC} {t'} (ht : HasDifZ t s 1 t') :
    HasDifZ (P.y v t) s 1 (difZ P.amp s 1 • writeTT (P.h v s) (t s) +
      P.amp s • (writeTT (difZ (P.h v) s 1) (t s) + writeTT (P.h v s) t')) :=
  h.amp.smul' (dif_writeTT (filled (h.dif_h v)) ht)

variable [Theory] {l : KC}

theorem At.dif_u (h : P.At s) :
    HasDifZ P.u s 1 (linInv (P.u s) (difZ P.m s 1)) := by
  have k : HasDifZ P.u s 1 _ := dif_metric h.G
  exact k.congr_value ((filled h.dif_m).inv_ruleM k
    (h.good.mono fun _ e => (e.setup 0 one_ne_zero).inv))

private theorem At.stays' (h : P.At s) (v : Vec2 KC) (hl : l ≠ 0)
    {t : K → Lane KC} {t'} (ht : HasDifZ t s 1 t') :
    stays (P.u s) (atS (difZ P.m s 1)) (P.p v l s) (atS (difZ (P.p v l) s 1))
      (P.y v t s) (atS (difZ (P.y v t) s 1)) := by
  intro i
  unfold dRay atS
  split
  · have k := (filled (h.dif_y v ht)).mulVecZ
      (h.dif_u.mulVecZ (filled (h.dif_p v l)))
    rw [← (k.congr (g := fun _ => 0) (h.good.mono fun _ e => (e.tt v hl t).2.1)).difZ,
      difZ_const]
  · simp [linInv, raise]

omit [Theory] in
theorem ray_s (P : Profile) (s : K) (v : Vec2 KC) (l : KC) :
    (P.u s *ᵥ P.p v l s) 3 = -l := by
  simp [u, metric, p, mom, Matrix.mulVec, vec, dotProduct, Fin.sum_univ_four]

theorem At.pair_mid (h : P.At s) (v : Vec2 KC) (hl : l ≠ 0)
    {t : K → Lane KC} {t'} (ht : HasDifZ t s 1 t') (j : Fin 2) :
    pair (P.h v s j) (mid (P.m s) (P.u s) (atS (difZ P.m s 1)) (P.p v l s)
      (atS (difZ (P.p v l) s 1)) (P.y v t s) (atS (difZ (P.y v t) s 1))) =
      4 * P.amp s * l * t' j := by
  have dm : ∀ i, (atS (difZ P.m s 1) i).IsSymm := by
    intro i
    unfold atS
    split
    · exact (filled h.dif_m).isSymmM (h.good.mono fun _ e => (e.setup v hl).g_symm)
    · simp [Matrix.IsSymm]
  have dy : ∀ i, (atS (difZ (P.y v t) s 1) i).IsSymm := by
    intro i
    unfold atS
    split
    · exact (filled (h.dif_y v ht)).isSymmM (h.good.mono fun _ e => (e.tt v hl t).1.1)
    · simp [Matrix.IsSymm]
  have he := Theory.mid_conn (h.here.setup v hl) (P.sq s v l) (h.here.frame v hl) dm
    (h.here.tt v hl t) dy (h.stays' v hl ht) (inv_mul_cancel₀ h.here.amp_ne)
    (atS (difZ P.amp s 1)) (atS (difZ (P.h v) s 1)) (t s) (atS t') rfl
    (by
      intro i
      unfold atS
      split
      · exact (h.dif_y v ht).difZ
      · simp [writeTT]) 1 j
  rw [h.conn_zero, Matrix.zero_mulVec, Pi.zero_apply, add_zero, one_mul, mul_one,
    Finset.sum_eq_single 3 (fun i _ h => by simp [atS, h]) (by simp),
    P.ray_s, atS, ite_eq_left rfl, half_val] at he
  apply mul_left_cancel₀ (show -((2:KC)⁻¹ * 2⁻¹) * (P.amp s)⁻¹ ≠ 0 by
    simp [h.here.amp_ne])
  rw [he]
  field_simp [h.here.amp_ne]
  ring

end Profile

/-! ## Reintroducing transverse derivatives -/

variable {q e : ℝ} {u : Mat KC} {p : Vec KC} {h : Fin 2 → Mat KC} {d r b : KC}
  {dg : Fin 4 → Mat KC} {dp : Fin 4 → Vec KC} {dh : Fin 4 → Fin 2 → Mat KC}
  {dd : Vec KC}

private theorem transport_add (u : Mat KC) (p dg dg' dp dp' y dy dy') :
    transport u (dg + dg') p (dp + dp') y (dy + dy') =
    transport u dg p dp y dy + transport u dg' p dp' y dy' := by
  have c : christ u (dg + dg') = christ u dg + christ u dg' := by
    funext i j k
    simp only [christ, Pi.add_apply, Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    congr 1
    abel
  have n (Γ Γ' : Fin 4 → Fin 4 → Fin 4 → KC) (i) :
      nabla (Γ + Γ') y (dy + dy') i = nabla Γ y dy i + nabla Γ' y dy' i := by
    ext j k : 1
    simp only [nabla, Matrix.of_apply, Pi.add_apply, Matrix.add_apply, add_mul]
    rw [sub_add_sub_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => add_add_add_comm ..
  have p' (Γ Γ' : Fin 4 → Fin 4 → Fin 4 → KC) (i j) :
      nablaCov (Γ + Γ') p (dp + dp') i j =
      nablaCov Γ p dp i j + nablaCov Γ' p dp' i j := by
    simp only [nablaCov, Pi.add_apply, add_mul]
    rw [sub_add_sub_comm, ← Finset.sum_add_distrib]
  simp only [transport, c, n, p', smul_add, mul_add, Finset.sum_add_distrib, add_smul]
  exact add_add_add_comm ..

private theorem conn_add (u : Mat KC) (p h d r b dg dg' dp dp' dh dh' dd dd') :
    conn u (dg + dg') p (dp + dp') h (dh + dh') d (dd + dd') r b =
    conn u dg p dp h dh d dd r b + conn u dg' p dp' h dh' d dd' r b := by
  ext i j : 1
  simp only [conn, Matrix.add_apply, Matrix.of_apply]
  have c : (fun k => (dd + dd') k • h j + d • (dh + dh') k j) =
      (fun k => dd k • h j + d • dh k j) + (fun k => dd' k • h j + d • dh' k j) := by
    funext k
    simp only [Pi.add_apply, add_smul, smul_add]
    exact add_add_add_comm ..
  rw [c, transport_add, (lin_readTT ..).map_add, Pi.add_apply, mul_add]

private theorem half_price : Price 0 (half : KC) := by
  rw [Profile.half_val]
  simpa only [map_inv₀, map_ofNat] using Price.complex (2:ℂ)⁻¹

private theorem price_transport (he : 0 ≤ e) (hu : Price (-e) u) (hp : Price (-e) p)
    (hdg : Price q dg) (hdp : Price q dp) {y dy}
    (hy : Price (-e + -e) (y : Mat KC)) (hdy : Price (q + -e) (dy : Fin 4 → Mat KC)) :
    Price (q - 5 * e) (transport u dg p dp y dy) := by
  have c (i j k) : Price (0 + (-e + q)) (christ u dg i j k) :=
    half_price.mul (Price.sum fun a _ =>
      (hu.entry i a).mul ((((hdg.apply j).entry k a).add
        ((hdg.apply k).entry j a)).sub ((hdg.apply a).entry j k)))
  have n (i) : Price (0 + (-e + q) + (-e + -e)) (nabla (christ u dg) y dy i) := by
    refine price_matrix_iff.mpr fun j k => ?_
    rw [nabla, Matrix.of_apply]
    refine (((hdy.apply i).entry j k).mono (by linarith only [he])).sub (Price.sum fun a _ => ?_)
    exact ((c a i j).mul (hy.entry a k)).add ((c a i k).mul (hy.entry j a))
  have f (i j) : Price (0 + (-e + q) + -e) (nablaCov (christ u dg) p dp i j) := by
    rw [nablaCov]
    refine (((hdp.apply i).apply j).mono (by linarith only [he])).sub (Price.sum fun a _ => ?_)
    exact (c a i j).mul (hp.apply a)
  refine Price.add (Price.sum fun i _ => ?_) ?_
  · exact (((Price.ofNat 2).mul ((hu.mulVec hp).apply i)).smul (n i)).mono (by linarith only)
  · exact ((Price.sum fun i _ => Price.sum fun j _ => (hu.entry i j).mul (f i j)).smul hy).mono
      (by linarith only)

private theorem price_pair {A B : Mat KC} (ha : Price q A) (hb : Price e B) :
    Price (q + e) (pair A B) :=
  Price.sum fun i _ => Price.sum fun j _ => (ha.entry i j).mul (hb.entry i j)

theorem price_conn_basic (he : 0 ≤ e) (hu : Price (-e) u) (hp : Price (-e) p)
    (hh : Price (-e) h) (hd : Price (-e) d) (hr : Price (-e) r) (hb : Price (-e) b)
    (hdg : Price q dg) (hdp : Price q dp) (hdh : Price q dh) (hdd : Price q dd) :
    Price (q - 100*e) (conn u dg p dp h dh d dd r b) := by
  refine price_matrix_iff.mpr fun i j => ?_
  have dy : Price (q + -e) (fun k => dd k • h j + d • dh k j) := by
    intro k
    exact ((hdd.apply k).smul (hh.apply j)).add
      ((hd.smul ((hdh.apply k).apply j)).mono (add_comm (-e) q).ge)
  have t := price_transport he hu hp hdg hdp (hd.smul (hh.apply j)) dy
  have s := half_price.mul (price_pair ((hu.mul (hh.apply i)).mul hu) t)
  exact (((hr.mul hb).mul half_price).mul s).mono (by linarith only [he])

omit [Zoom] in
private theorem price_sub_atS {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {a : Fin 4 → A} (ha : ∀ i, i ≠ 3 → Price q (a i)) : Price q (a - atS (a 3)) := by
  intro i
  rw [Pi.sub_apply, atS]
  split
  · subst i
    rw [sub_self]
    exact .zero
  · rw [sub_zero]
    exact ha i ‹_›

/-- Combined with `Profile.At.conn_zero`, estimates the actual connection
for a Rosen window by transverse derivatives alone. -/
theorem price_conn
    (hs : conn u (atS (dg 3)) p (atS (dp 3)) h (atS (dh 3)) d (atS (dd 3)) r b = 0)
    (he : 0 ≤ e) (hu : Price (-e) u) (hp : Price (-e) p)
    (hh : Price (-e) h) (hd : Price (-e) d) (hr : Price (-e) r) (hb : Price (-e) b)
    (hdg : ∀ i, i ≠ 3 → Price q (dg i)) (hdp : ∀ i, i ≠ 3 → Price q (dp i))
    (hdh : ∀ i, i ≠ 3 → Price q (dh i)) (hdd : ∀ i, i ≠ 3 → Price q (dd i)) :
    Price (q - 100*e) (conn u dg p dp h dh d dd r b) := by
  rw [← sub_add_cancel dg (atS (dg 3)), ← sub_add_cancel dp (atS (dp 3)),
    ← sub_add_cancel dh (atS (dh 3)), ← sub_add_cancel dd (atS (dd 3)), conn_add, hs, add_zero]
  exact price_conn_basic he hu hp hh hd hr hb (price_sub_atS hdg) (price_sub_atS hdp)
    (price_sub_atS hdh) (price_sub_atS hdd)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Rosen
