module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Polar/Cartesian dictionary at zoom

The angular period criterion uses zoom integers (`IntK`). In identities
on a polar patch there is no need to deal with these integers.

No stationarity/pilot assumptions are needed. For the fields named
`model_*`, `ModelsOn` in particular gives a witness for `LiftsOn`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK

set_option autoImplicit false

public section

open scoped Matrix
open ZoomCalc Ultra
open ZoomCalc.K (sin cos)
open Cal

class Theory : Prop where
  dt_eq [Zoom] : dt = Pi.single 0 1
  dt_dotProduct [Zoom] (p : KV 4) : dt ⬝ᵥ p = p 0
  dt_zero [Zoom] : dt 0 = 1

  shiftT_eq_add_smul [Zoom] (t : K) (p : KV 4) : shiftT t p = p + t • dt
  ksp_shiftT [Zoom] (t : K) (p : KV 4) : ksp (shiftT t p) = ksp p
  srad_shiftT [Zoom] (t : K) (p : KV 4) : srad (shiftT t p) = srad p
  shiftT_add [Zoom] (s : K) (t : K) (p : KV 4) :
    shiftT (s + t) p = shiftT s (shiftT t p)
  shiftT_zero [Zoom] (p : KV 4) : shiftT 0 p = p
  shiftZ_add [Zoom] (z : K) (w : K) (q : KV 4) :
    shiftZ (z + w) q = shiftZ z (shiftZ w q)
  shiftZ_zero [Zoom] (q : KV 4) : shiftZ 0 q = q
  rev_rev [Zoom] (p : KV 4) : rev (rev p) = p

  rot_zero [Zoom] (p : KV 4) : rot 0 p = p
  rot_add [Zoom] (z : K) (w : K) (p : KV 4) : rot (z + w) p = rot z (rot w p)
  rot_neg_rot [Zoom] (z : K) (p : KV 4) : rot (-z) (rot z p) = p
  rot_rot_neg [Zoom] (z : K) (p : KV 4) : rot z (rot (-z) p) = p
  rot_injective [Zoom] (z : K) : Function.Injective (rot z)
  rev_rot [Zoom] (z : K) (p : KV 4) : rev (rot z p) = rot (-z) (rev p)
  rev_shiftT [Zoom] (t : K) (p : KV 4) : rev (shiftT t p) = shiftT (-t) (rev p)
  rot_shiftT [Zoom] (z : K) (t : K) (p : KV 4) : rot z (shiftT t p) = shiftT t (rot z p)

  rotM_mulVec [Zoom] (z : K) (p : KV 4) : rotM z *ᵥ p = rot z p
  revM_mulVec [Zoom] (p : KV 4) : revM *ᵥ p = rev p
  rotM_add [Zoom] (z : K) (w : K) : rotM (z + w) = rotM z * rotM w
  rotM_zero [Zoom] : rotM 0 = 1
  revM_mul_self [Zoom] : revM * revM = 1
  transpose_rotM [Zoom] (z : K) : (rotM z)ᵀ = rotM (-z)
  transpose_revM [Zoom] : revMᵀ = revM

  srad_nonneg [Zoom] (p : KV 4) : 0 ≤ srad p
  cylrad_nonneg [Zoom] (p : KV 4) : 0 ≤ cylrad p
  srad_sq [Zoom] (p : KV 4) : srad p ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2
  cylrad_sq [Zoom] (p : KV 4) : cylrad p ^ 2 = p 1 ^ 2 + p 2 ^ 2
  srad_sq' [Zoom] (p : KV 4) : srad p ^ 2 = cylrad p ^ 2 + p 3 ^ 2
  cylrad_le [Zoom] (p : KV 4) : cylrad p ≤ srad p
  cylrad_shiftT [Zoom] (t : K) (p : KV 4) : cylrad (shiftT t p) = cylrad p
  cylrad_rev [Zoom] (p : KV 4) : cylrad (rev p) = cylrad p
  srad_rev [Zoom] (p : KV 4) : srad (rev p) = srad p
  cylrad_rot [Zoom] (z : K) (p : KV 4) : cylrad (rot z p) = cylrad p
  srad_rot [Zoom] (z : K) (p : KV 4) : srad (rot z p) = srad p

  dot_unit [Zoom] (z : K) (y : K) : unit z y ⬝ᵥ unit z y = 1
  polar_eq [Zoom] (q : KV 4) : polar q =
    vec4 (q 0)
      (q 2 * (cos (q 3) * cos (q 1)))
      (q 2 * (cos (q 3) * sin (q 1)))
      (q 2 * sin (q 3))
  polar_zero [Zoom] (q : KV 4) : polar q 0 = q 0
  polar_shiftT [Zoom] (t : K) (q : KV 4) : polar (shiftT t q) = shiftT t (polar q)
  polar_shiftZ [Zoom] (z : K) (q : KV 4) : polar (shiftZ z q) = rot z (polar q)
  polar_polarRev [Zoom] (q : KV 4) : polar (polarRev q) = rev (polar q)
  polar_shiftZ_period [Zoom] (q : KV 4) {k : K} (_hk : IntK k) :
    polar (shiftZ (k * (2 * K.pi)) q) = polar q

  polarDom_shiftT [Zoom] (t : K) {q : KV 4} : shiftT t q ∈ polarDom ↔ q ∈ polarDom
  polarDom_shiftZ [Zoom] (z : K) {q : KV 4} : shiftZ z q ∈ polarDom ↔ q ∈ polarDom
  polarDom_polarRev [Zoom] {q : KV 4} : polarRev q ∈ polarDom ↔ q ∈ polarDom
  srad_polar [Zoom] {q : KV 4} (_h : q ∈ polarDom) : srad (polar q) = q 2
  cos_pos [Zoom] {q : KV 4} (_h : q ∈ polarDom) : 0 < cos (q 3)
  cylrad_polar [Zoom] {q : KV 4} (_h : q ∈ polarDom) :
    cylrad (polar q) = q 2 * cos (q 3)
  cylrad_polar_pos [Zoom] {q : KV 4} (_h : q ∈ polarDom) : 0 < cylrad (polar q)
  latitude_polar [Zoom] {q : KV 4} (_h : q ∈ polarDom) : latitude (polar q) = q 3

  polar_eq_polar_iff [Zoom] {p : KV 4} {q : KV 4} (_h : q ∈ polarDom) (_h' : p ∈ polarDom) :
    polar q = polar p ↔ ∃ k : K, IntK k ∧ p = shiftZ (k * (2 * K.pi)) q
  polar_maps [Zoom] {z : K} {q : KV 4} (_h : q ∈ polarPatch z) : polar q ∈ polarTarget z
  longitude_polar [Zoom] {z : K} {q : KV 4} (_h : q ∈ polarPatch z) :
    longitude z (polar q) = q 1
  polarInv_polar [Zoom] {z : K} {q : KV 4} (_h : q ∈ polarPatch z) : polarInv z (polar q) = q
  cylrad_pos_of_target [Zoom] {z : K} {p : KV 4} (_h : p ∈ polarTarget z) : 0 < cylrad p
  srad_pos_of_target [Zoom] {z : K} {p : KV 4} (_h : p ∈ polarTarget z) : 0 < srad p
  polarInv_maps [Zoom] {z : K} {p : KV 4} (_h : p ∈ polarTarget z) : polarInv z p ∈ polarPatch z
  polar_polarInv [Zoom] {z : K} {p : KV 4} (_h : p ∈ polarTarget z) : polar (polarInv z p) = p
  exists_target [Zoom] {p : KV 4} (_h : 0 < cylrad p) :
    ∃ z ∈ ({0, K.pi/2, K.pi, - (K.pi/2)} : Set K), p ∈ polarTarget z
  exists_polar [Zoom] {p : KV 4} (_h : 0 < cylrad p) : ∃ q ∈ polarDom, polar q = p

  parity_parity [Zoom] (x : KV 4) : parity (parity x) = x
  parity_rot [Zoom] (z : K) (x : KV 4) :
    parity (rot z x) = rot z (parity x)
  parity_shiftT [Zoom] (t : K) (x : KV 4) :
    parity (shiftT t x) = shiftT t (parity x)
  parityM_mulVec [Zoom] (x : KV 4) : parityM *ᵥ x = parity x
  transpose_parityM [Zoom] : parityMᵀ = parityM
  parityM_mul_self [Zoom] : parityM * parityM = 1
  srad_parity [Zoom] (x : KV 4) : srad (parity x) = srad x

  det_rotM [Zoom] (z : K) : (rotM z).det = 1
  det_revM [Zoom] : revM.det = -1
  det_parityM [Zoom] : parityM.det = -1
  det_polarJac [Zoom] (q : KV 4) :
    (polarJac q).det = -(q 2 ^ 2 * cos (q 3))

  dr_dot_self [Zoom] {x : KV 4} : 0 < srad x → dr x ⬝ᵥ dr x = 1
  dr_shiftT [Zoom] (t : K) (x : KV 4) :
    dr (shiftT t x) = dr x
  dr_rot [Zoom] (z : K) (x : KV 4) :
    dr (rot z x) = rot z (dr x)
  dr_rev [Zoom] (x : KV 4) : dr (rev x) = rev (dr x)
  dr_parity [Zoom] (x : KV 4) : dr (parity x) = parity (dr x)

  price_rotM [Zoom] (z : K) : Price 0 (rotM z)
  price_dt [Zoom] : Price 0 dt
  price_dr [Zoom] (x : KV 4) : Price 0 (dr x)
  price_revM [Zoom] : Price 0 revM
  price_parityM [Zoom] : Price 0 parityM
  price_rot [Zoom] (z : K) {x : KV 4} {p : ℝ} :
    Price p x → Price p (rot z x)
  price_srad_iff [Zoom] {x : KV 4} {p : ℝ} :
    Price p (srad x) ↔ Price p (ksp x)
  price_srad_sub [Zoom] {x y : KV 4} {p : ℝ} :
    Price p (x - y) → Price p (srad x - srad y)
  price_cylrad_sub [Zoom] {x y : KV 4} {p : ℝ} :
    Price p (x - y) → Price p (cylrad x - cylrad y)

  hol_srad [Zoom] {x : KV 4} {p : ℝ} : Low p (srad x) → Hol srad (disc p x)
  hol_dr [Zoom] {x : KV 4} {p : ℝ} : Low p (srad x) → Hol dr (disc p x)
  hol_cylrad [Zoom] {x : KV 4} {p : ℝ} : Low p (cylrad x) → Hol cylrad (disc p x)
  hol_latitude [Zoom] {x : KV 4} {p : ℝ} :
    Low p (cylrad x) → Hol latitude (disc p x)
  hol_longitude [Zoom] {x : KV 4} {z : K} {p : ℝ} :
    Low p (rot (-z) x 1) → Hol (longitude z) (disc p x)
  hol_polarInv [Zoom] {x : KV 4} {z : K} {p : ℝ} :
    Low p (rot (-z) x 1) → Hol (polarInv z) (disc p x)

  hol_rot [Zoom] (z : K) : Hol (Function.uncurry rot) (disc 0 z ×ˢ Set.univ)
  hol_rot_const [Zoom] (z : K) : Hol (rot z) Set.univ
  hol_rotM [Zoom] (z : K) : Hol rotM (disc 0 z)
  hol_unit [Zoom] (z y : K) : Hol (Function.uncurry unit) (disc 0 (z, y))
  hol_polar [Zoom] (q : KV 4) : Hol polar (disc 0 q)
  hol_polarJac [Zoom] (q : KV 4) : Hol polarJac (disc 0 q)
  hol_rev [Zoom] : Hol rev Set.univ
  hol_parity [Zoom] : Hol parity Set.univ
  hol_axis [Zoom] : Hol axis Set.univ
  hol_shiftT [Zoom] : Hol (Function.uncurry shiftT) Set.univ
  hol_shiftZ [Zoom] : Hol (Function.uncurry shiftZ) Set.univ

  difZ_srad [Zoom] {x : KV 4} (_h : 0 < srad x) (v : KV 4) :
    difZ srad x v = dr x ⬝ᵥ v
  D_srad [Zoom] {x : KV 4} (_h : 0 < srad x) (i : Fin 4) :
    D i srad x = dr x i
  difZ_rot [Zoom] (x : KV 4) (z : K) :
    difZ (fun t => rot t x) z 1 = axis (rot z x)
  difZ_polar [Zoom] (q v : KV 4) : difZ polar q v = polarJac q *ᵥ v
  jac_polar [Zoom] (q : KV 4) : Jac polar q = polarJac q
  jac_shiftT [Zoom] (t : K) (x : KV 4) : Jac (shiftT t) x = 1
  jac_shiftZ [Zoom] (z : K) (q : KV 4) : Jac (shiftZ z) q = 1
  jac_rot [Zoom] (z : K) (x : KV 4) : Jac (rot z) x = rotM z
  jac_rev [Zoom] (x : KV 4) : Jac rev x = revM
  jac_parity [Zoom] (x : KV 4) : Jac parity x = parityM

  model_srad [Zoom] : ModelsOn srad (fun [UIdx] => Ax.srad) Set.univ
  model_dr [Zoom] : ModelsOn dr (fun [UIdx] => Ax.dr) {x | 0 < srad x}
  model_axis [Zoom] : ModelsOn axis (fun [UIdx] => Ax.axis) Set.univ
  model_cylrad [Zoom] : ModelsOn cylrad (fun [UIdx] => Ax.cylrad) Set.univ
  model_rev [Zoom] : ModelsOn rev (fun [UIdx] => Ax.rev) Set.univ
  model_rotM [Zoom] : ModelsOn rotM (fun [UIdx] => Ax.rotM) Set.univ
  model_polar [Zoom] : ModelsOn polar (fun [UIdx] => Ax.polar) Set.univ
  model_polarJac [Zoom] : ModelsOn polarJac (fun [UIdx] => Ax.polarJac) Set.univ
  model_latitude [Zoom] : ModelsOn latitude (fun [UIdx] => Ax.latitude) {x | 0 < cylrad x}
  model_rot [Zoom] : ModelsOn (Function.uncurry rot)
    (fun [UIdx] => Function.uncurry Ax.rot) Set.univ
  model_shiftT [Zoom] : ModelsOn (Function.uncurry shiftT)
    (fun [UIdx] => Function.uncurry Ax.shiftT) Set.univ
  model_shiftZ [Zoom] : ModelsOn (Function.uncurry shiftZ)
    (fun [UIdx] => Function.uncurry Ax.shiftZ) Set.univ
  model_unit [Zoom] : ModelsOn (Function.uncurry unit)
    (fun [UIdx] => Function.uncurry Ax.unit) Set.univ
  model_longitude [Zoom] : ModelsOn (Function.uncurry longitude)
    (fun [UIdx] => Function.uncurry Ax.longitude) {z | z.2 ∈ polarTarget z.1}
  model_polarInv [Zoom] : ModelsOn (Function.uncurry polarInv)
    (fun [UIdx] => Function.uncurry Ax.polarInv) {z | z.2 ∈ polarTarget z.1}
  reads_dt [Zoom] : Reads dt (fun [UIdx] => Ax.dt)
  reads_revM [Zoom] : Reads revM (fun [UIdx] => Ax.revM)

export Theory (dt_eq dt_dotProduct dt_zero shiftT_eq_add_smul ksp_shiftT srad_shiftT shiftT_add
  shiftT_zero shiftZ_add shiftZ_zero rev_rev rot_zero rot_add rot_neg_rot rot_rot_neg rot_injective
  rev_rot rev_shiftT rot_shiftT rotM_mulVec revM_mulVec rotM_add rotM_zero revM_mul_self
  transpose_rotM transpose_revM srad_nonneg cylrad_nonneg srad_sq cylrad_sq srad_sq' cylrad_le
  cylrad_shiftT cylrad_rev srad_rev cylrad_rot srad_rot dot_unit polar_eq polar_zero polar_shiftT
  polar_shiftZ polar_polarRev polar_shiftZ_period polarDom_shiftT polarDom_shiftZ polarDom_polarRev
  srad_polar cos_pos cylrad_polar cylrad_polar_pos latitude_polar polar_eq_polar_iff polar_maps
  longitude_polar polarInv_polar cylrad_pos_of_target srad_pos_of_target polarInv_maps
  polar_polarInv exists_target exists_polar parity_parity parity_rot parity_shiftT parityM_mulVec
  transpose_parityM parityM_mul_self srad_parity det_rotM det_revM det_parityM det_polarJac
  dr_dot_self dr_shiftT dr_rot dr_rev dr_parity price_rotM price_dt price_dr price_revM
  price_parityM price_rot price_srad_iff price_srad_sub price_cylrad_sub hol_srad hol_dr hol_cylrad
  hol_latitude hol_longitude hol_polarInv hol_rot hol_rot_const hol_rotM hol_unit hol_polar
  hol_polarJac hol_rev hol_parity hol_axis hol_shiftT hol_shiftZ difZ_srad D_srad difZ_rot
  difZ_polar jac_polar jac_shiftT jac_shiftZ jac_rot jac_rev jac_parity model_srad model_dr
  model_axis model_cylrad model_rev model_rotM model_polar model_polarJac model_latitude model_rot
  model_shiftT model_shiftZ model_unit model_longitude model_polarInv reads_dt reads_revM)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK
