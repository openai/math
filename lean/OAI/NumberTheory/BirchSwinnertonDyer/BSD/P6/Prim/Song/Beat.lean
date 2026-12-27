module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Rod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Pitch

/-! Kummer and the shift; reading the character on stabilizers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song

open Common Filter Function Topology
open scoped Nat LocalNorm

variable [Palette] {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "Ka" => AlgebraicClosure K
local notation "G" => GalAbs K
local notation "rest" => GalAbs.ratRest e
local notation "β" g:max => Units.val (beta p (rest g))
local notation "O" => Gauss ℤ_[p]
local notation "pr" => PadicInt.toZModPow
local notation "drop" => gRed p
local notation "T" => P4.MatRep.toCRep (refE.cof.over p e)
local notation "gal" g:max => AlgEquiv.restrictScalars ℚ (g : G)
local notation "extPts" => refE.extend K Ka
local notation "alp" => alpha ℤ_[p]

namespace Rod
variable (B : Rod p e)

def amp : O →* O where
  toFun x := 1 - B.idm + B.idm * x
  map_one' := by ring
  map_mul' x y := by linear_combination -(1-x)*(1-y) * B.idm_sq

def coef : G →* Oˣ where
  toFun g := beta p (rest g)
  map_one' := by simp
  map_mul' g h := by rw [map_mul, beta_mul, skewU_pos (B.fixes g)]

def κ : G →* ℤ_[p]ˣ := gN.comp ((Units.map B.amp).comp B.coef)

lemma κ_val (g : G) : (B.κ g).val = (1 - B.idm + B.idm * β g).norm := rfl

lemma κ_cont : Continuous B.κ :=
  continuous_gN.comp ((Units.continuous_map (show Continuous B.amp from
    continuous_const.add (continuous_const.mul continuous_id))).comp
      ((continuous_beta p).comp (rest).continuous))

lemma κ_inertia (g : G) (hg : g ∈ localInertia K) : B.κ g = cyc K p g := by
  rw [← cyc_rest p e g, ← gN_beta p (B.fixes g)]
  apply Units.ext
  rw [κ_val, val_gN]
  congr 1
  linear_combination -(B.inertia hg)

end Rod

/-- A connected Kummer cocycle. -/
structure Beat (B : Rod p e) where
  x : refE.pts Ka
  mem : x ∈ B.H
  fixed (g : G) : gal g • x = x
  val : G → O
  cont : Continuous val
  add (g h : G) : val (g*h) = val g + β g * val h
  lift (n : ℕ) : ∃ q ∈ B.H, (p.val ^ n) • q = x ∧
    ∀ g : G, note p e n (val g) = gal g • q - q

namespace Beat
variable {B : Rod p e} (a : Beat B)

lemma supp (g : G) : B.idm * a.val g = a.val g := by
  apply gRed_ext
  intro n
  obtain ⟨q,hq,_,eq⟩ := a.lift n
  rw [← B.note_mem_iff, eq]
  exact B.H.sub_mem (B.gal_mem hq g) hq

instance : Zero (Beat B) := ⟨{
  x := 0
  val := 0
  mem := by simp
  fixed := by simp
  cont := continuous_const
  add := by simp
  lift := fun _ => ⟨0, by simp⟩
}⟩

def byCM (w : Gauss ℤ) : Beat B where
  x := cmEt e.toRatAlgHom w a.x
  mem := B.cm_mem a.mem _
  fixed g := by rw [cmEt_gal e (B.fixes g), a.fixed]
  val g := gCast _ w * a.val g
  cont := continuous_const.mul a.cont
  add g h := by rw [a.add, mul_add, mul_left_comm]
  lift n := by
    obtain ⟨q,hq,eq,galq⟩ := a.lift n
    exact ⟨_, B.cm_mem hq w, by rw [← map_nsmul, eq],
      fun g => by rw [← cm_note, galq, cmEt_gal e (B.fixes g), map_sub]⟩

lemma of_point (P : refE.pts K) (hx : extPts P ∈ B.H) :
    ∃ (z : (T).Z1) (a : Beat B), refE.kummerCofZ p e P = CRep.H1.mk z ∧
      a.x = extPts P ∧ ∀ g, a.val g = alp (z g) := by
  obtain ⟨z,hz,lift⟩ := kummer_in p e B.H (fun _ hm => B.div_mem hm p.prop.pos) P hx
  have hc : Continuous alp := IsModuleTopology.continuous_of_linearMap _
  let a : Beat B := {
    x := extPts P
    mem := hx
    fixed := fun g => (refE.bc (algebraMap ℚ K)).smul_extend g P
    val := fun g => alp (z g)
    cont := hc.comp z.continuous
    add := fun g h => by rw [z.mul, map_add, alp_act p e (B.fixes g)]
    lift := lift
  }
  exact ⟨_, a, hz, rfl, fun _ => rfl⟩

variable (t h : ℕ)

def key (g : G) (v : Oˣ) : ZMod (p.val ^ h) :=
  pr h (gTrace (v⁻¹.val * (t * a.val g)))

lemma key_zero (g : G) (v : Oˣ) : (0 : Beat B).key t h g v = 0 := by
  change pr h (gTrace (_ * (_ * (0 : O)))) = 0
  simp

lemma key_lc (v : Oˣ) : IsLocallyConstant (fun g => a.key t h g v) :=
  (IsLocallyConstant.iff_continuous _).mpr ((continuous_padic_zmod p h).comp
    (continuous_gTrace.comp (continuous_const.mul (continuous_const.mul a.cont))))

lemma key_congr {v u : Oˣ}
    (e : drop h (B.idm * v.val) = drop h (B.idm * u.val)) (g : G) :
    a.key t h g v = a.key t h g u := by
  have eq : drop h (B.idm * v⁻¹.val) = drop h (B.idm * u⁻¹.val) := by
    apply (((u*v).isUnit).map (drop h)).mul_left_inj.mp
    rw [← map_mul, ← map_mul, Units.val_mul, mul_assoc _ v⁻¹.val, mul_assoc _ u⁻¹.val,
      mul_left_comm v⁻¹.val, Units.inv_mul, mul_one, ← mul_assoc u⁻¹.val, Units.inv_mul, one_mul, e]
  rw [key, key, pr_trace, pr_trace, ← a.supp g, mul_left_comm (t : O),
      ← mul_assoc, ← mul_assoc u⁻¹.val, mul_comm v⁻¹.val, mul_comm u⁻¹.val,
      map_mul, eq, ← map_mul]

lemma key_mul {g g' : G} {v u : Oˣ}
    (hu : drop h (B.idm * (β g * u.val)) = drop h (B.idm * v.val)) :
    a.key t h (g*g') v = a.key t h g v + a.key t h g' u := by
  let b := beta p (rest g)
  rw [← a.key_congr t h (v := b*u) hu, ← a.key_congr t h (v := b*u) hu]
  rw [key, key, key, a.add, mul_add, mul_add, map_add, map_add,
      mul_left_comm (t : O) (β g), ← mul_assoc _ (β g)]
  have : (b*u)⁻¹.val * β g = u⁻¹.val := by
    change _ * b.val = _
    rw [mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  rw [this]

variable {t h}

/-- Read the character on stabilizers of a second division of the shifted point. -/
lemma key_stab {g : G} {n : ℕ} (hn : h < n)
    {s : refE.pts Ka} {v : Oˣ}
    (hv : t • s = note p e n (B.idm * v.val))
    {r : refE.pts Ka}
    (hr : (p.val ^ n) • r = s + (p.val ^ (n-h)) • a.x)
    (hst : gal g • r = r) :
    QModZ.ofZMod _ (a.key t h g v) =
      QModZ.ofPadic (-((p.val : ℚ_[p])^(n+n))⁻¹ * ulog p ((B.κ g).val : ℚ_[p])) := by
  obtain ⟨q,-,hq,hgq⟩ := a.lift h
  let y := t • (r - q)
  have hy : (p.val ^ n) • y = note p e n (B.idm * v.val) := by
    have h₁ : (p.val ^ n) • q = (p.val ^ (n-h)) • a.x := by
      rw [← hq, ← mul_smul, ← pow_add, Nat.sub_add_cancel hn.le]
    unfold y
    rw [smul_comm, smul_sub, hr, h₁, add_sub_cancel_right, hv]
  have hy' : (p.val ^ (n+n)) • y = 0 := by
    rw [pow_add, mul_smul, hy, ← note_range p e]
    exact ⟨_,rfl⟩
  obtain ⟨z,hz⟩ := (note_range p e (n+n) y).mpr hy'
  have hz' : drop n z = drop n (B.idm * v.val) :=
    (note_inj ..).mp (by rw [← hy, ← hz, smul_note p e rfl])
  let k := n+n-h
  have hk : k+h = n+n := Nat.sub_add_cancel (by omega)
  rw [key, ← QModZ.padicStep_apply, B.κ_val]
  refine read_stab hn hk B.idm_sq hz' (by rw [mul_left_comm, a.supp]) ?_
  apply (note_inj p e _).mp
  rw [sub_mul, one_mul, map_sub, ← gal_note p e (B.fixes g), hz,
      ← Nat.cast_pow, ← nsmul_eq_mul, ← nsmul_eq_mul,
      map_nsmul, smul_note p e hk, map_neg, map_nsmul, hgq]
  unfold y
  rw [smul_comm, smul_sub (gal g), hst, ← smul_sub, ← smul_neg]
  congr 1
  abel

end Beat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
