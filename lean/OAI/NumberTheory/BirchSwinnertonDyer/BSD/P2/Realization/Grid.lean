module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VectorCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Digit
import OAI.NumberTheory.BirchSwinnertonDyer.ElementExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VectorPi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale

/-!
# The reference wire grid

Rounding, discreteness and reduction of max powers of the wire.

* `vecIncl`, `vecMod`: inclusion and reduction of lattice vectors.
* `Related`: matched real and finite vectors.
* `vecRound`, `vecRoundScaled`, `vecLift`.
* `rank_round`: bound archimedean rank using reduction length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P3.Vol _root_.CategoryTheory CategoryTheory Probe
open Probe.Element (Elt)

variable (R : Realization)
variable {a b : Type}

def vecIncl [Finite b] :
    Elt (R.W.disc.vec b) →+ (R.W.arch.vec b).E :=
  Element.act (RAb.vecMap b R.W.incl)

/-- Auxiliary package to cross definitional-equality boundaries once. -/
structure DropKit (m : ℕ) (D : R.sat.RAb) (actD : R.A →+* End D) where
  π : D ⟶ R.Wmod m
  epi : Epi π
  zero : (m • 𝟙 _) ≫ π = 0
  ex : (ShortComplex.mk _ _ zero).Exact
  compat (x : R.A) : (actD x).coeHom ≫ π = π ≫ (R.reduce m x).coeHom

def dropCyc (m : ℕ) : R.DropKit m (R.Wmod 0) (R.reduce 0) where
  π := R.trans (dvd_zero m)
  epi := inferInstance
  zero := R.trans_zero (dvd_zero m)
  ex := R.trans_exact (dvd_zero m)
  compat _ := (R.red_iff ..).mp (R.red_reduce ..)

def dropInt (m : ℕ) : R.DropKit m (R.coeff.obj P3.EW.Z) (R.act P3.EW.Z) :=
  R.dropCyc m

def dropKit (m : ℕ) : R.DropKit m R.W.disc R.W.actDisc := by
  have t := R.dropInt m
  rw [R.act_Z] at t
  exact t

def vecDrop (m : ℕ) : R.W.disc ⟶ R.Wmod m :=
  (R.dropKit m).π

instance (m : ℕ) : Epi (R.vecDrop m) := (R.dropKit m).epi

def vecMod (m : ℕ) :
    Elt (R.W.disc.vec b) →+ Elt ((R.Wmod m).vec b) :=
  Element.act (RAb.vecMap b (R.vecDrop m))

/-- Archimedean and finite representatives of a common lattice vector. -/
def Related (m : ℕ) [Finite b] (x : (R.W.arch.vec b).E)
    (z : Elt ((R.Wmod m).vec b)) : Prop :=
  ∃ w : Elt (R.W.disc.vec b), R.vecIncl w = x ∧ R.vecMod m w = z

lemma vecMod_coord (m : ℕ) (i : b) (w : Elt (R.W.disc.vec b)) :
    Element.act ((R.Wmod m).coord i) (R.vecMod m w) =
      Element.act (R.vecDrop m) (Element.act (R.W.disc.coord i) w) := by
  have h := Element.act_congr (RAb.vecMap_coord (R.vecDrop m) i) w
  rw [Element.act_comp, Element.act_comp] at h
  exact h

@[simp] lemma vecMod_op (op : R.sat.Operator) (m : ℕ) (w : Elt (R.W.disc.vec b)) :
    R.vecMod m (op • w) = op • R.vecMod m w :=
  Element.act_smul _ _ _

variable [Finite b]

lemma related (m : ℕ) (w : Elt (R.W.disc.vec b)) :
    R.Related m (R.vecIncl w) (R.vecMod m w) :=
  ⟨_, rfl, rfl⟩

@[simp] lemma vecIncl_op (op : R.sat.Operator) (w : Elt (R.W.disc.vec b)) :
    R.vecIncl (op • w) = op • R.vecIncl w :=
  Element.act_smul _ _ _

lemma vecIncl_coord (i : b) (w : Elt (R.W.disc.vec b)) :
    (R.W.arch.coord i).act (R.vecIncl w) =
      Element.act R.W.incl (Element.act (R.W.disc.coord i) w) := by
  have h := Element.act_congr (RAb.vecMap_coord R.W.incl i) w
  rw [Element.act_comp, Element.act_comp] at h
  exact h

lemma vecIncl_injective :
    Function.Injective (R.vecIncl (b := b)) :=
  Element.injective_act _

lemma vecMod_surjective (m : ℕ) :
    Function.Surjective (R.vecMod (b := b) m) :=
  Element.surjective_act (RAb.vecMap b (R.vecDrop m))

omit [Finite b] in
lemma smul_vecMod_zero (m : ℕ) (z : Elt ((R.Wmod m).vec b)) : m • z = 0 := by
  have h := congrArg (RAb.vecMap b) (R.Wmod_char m)
  rw [RAb.vecMap_nsmul, RAb.vecMap_id, RAb.vecMap_zero] at h
  simpa using Element.act_congr h z

lemma vecMod_act (m : ℕ) (A : Matrix a b R.A) (w : Elt (R.W.disc.vec b)) :
    R.vecMod m (Element.act (RAb.vecMat (A.map R.W.actDisc)) w) =
    Element.act (RAb.vecMat (A.map (R.reduce m))) (R.vecMod m w) := by
  have h :
      (RAb.vecMat (A.map R.W.actDisc)) ≫
        RAb.vecMap _ (R.vecDrop m) =
      RAb.vecMap _ (R.vecDrop m) ≫
        RAb.vecMat (A.map (R.reduce m)) := by
    exact RAb.vecMat_vecMap (R.vecDrop m) fun i j => (R.dropKit m).compat (A i j)
  simpa only [vecMod, Element.act_comp] using Element.act_congr h w

lemma vecIncl_act [Finite a] (A : Matrix a b R.A) (w : Elt (R.W.disc.vec b)) :
    R.vecIncl (Element.act (RAb.vecMat (A.map R.W.actDisc)) w) =
    (Ban.vecMat (A.map R.W.actArchA)).act (R.vecIncl w) := by
  have h :
      RAb.vecMat (A.map R.W.actDisc) ≫ RAb.vecMap _ R.W.incl =
      RAb.vecMap _ R.W.incl ≫ (Ban.vecMat (A.map R.W.actArchA)).hom := by
    rw [Ban.vecMat_hom]
    exact RAb.vecMat_vecMap _ fun i j => Lat.discAct_incl _ _ _
  have := Element.act_congr h w
  rw [Element.act_comp, Element.act_comp] at this
  exact this

namespace Related

variable {R} {m : ℕ} {x x' : (R.W.arch.vec b).E} {z z' : Elt ((R.Wmod m).vec b)}

lemma sub (h : R.Related m x z) (k : R.Related m x' z') : R.Related m (x - x') (z - z') := by
  obtain ⟨w, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := k
  exact ⟨w-v, map_sub .., map_sub ..⟩

lemma add (h : R.Related m x z) (k : R.Related m x' z') : R.Related m (x + x') (z + z') := by
  obtain ⟨w, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := k
  exact ⟨w+v, map_add .., map_add ..⟩

lemma nsmul (h : R.Related m x z) (k : ℕ) : R.Related m (k • x) (k • z) := by
  obtain ⟨w, rfl, rfl⟩ := h
  exact ⟨k • w, map_nsmul .., map_nsmul ..⟩

lemma op (h : R.Related m x z) (p : R.sat.Operator) : R.Related m (p • x) (p • z) := by
  obtain ⟨w, rfl, rfl⟩ := h
  exact ⟨p • w, R.vecIncl_op .., R.vecMod_op ..⟩

lemma unique (h : R.Related m x z) (k : R.Related m x z') : z = z' := by
  obtain ⟨w, rfl, rfl⟩ := h
  obtain ⟨v, e, rfl⟩ := k
  rw [R.vecIncl_injective e]

lemma act [Finite a] (h : R.Related m x z) (A : Matrix a b R.A) :
    R.Related m ((Ban.vecMat (A.map R.W.actArchA)).act x)
      (Element.act (RAb.vecMat (A.map (R.reduce m))) z) := by
  obtain ⟨w, rfl, rfl⟩ := h
  exact ⟨_, R.vecIncl_act .., R.vecMod_act ..⟩

end Related

/-! ### Grid geometry -/

private lemma unit_cover {d : ℝ} (hd : 1 < d) :
    ⊤ ≤ RAb.Part.image ⊤ R.W.incl + R.W.arch.ball d :=
  (R.V_round .base).trans (add_le_add le_rfl (R.W.arch.gauge.ball_mono hd.le))

private lemma unit_discrete {r : ℝ} (hr : r < 1) :
    RAb.Part.preimage (R.W.arch.ball r) R.W.incl = ⊥ :=
  R.V_discrete .base hr

open P3.Vol.Ban

private lemma one_cover {d : ℝ} (hd : 1 < d) (x : R.W.arch.E) :
    ∃ w : Elt R.W.disc, (x - (show R.W.arch.E from Element.act R.W.incl w)).Bd d := by
  obtain ⟨y, hy, t, ht, rfl⟩ := E.mem_add.mp ((E.mem_top x).mono (R.unit_cover hd))
  obtain ⟨w,_, hw⟩ := Element.emem_image.mp hy
  refine ⟨w, ?_⟩
  rw [hw, add_sub_cancel_left]
  exact ht.bd (zero_le_one.trans hd.le)

private lemma mkDisc (w : b → Elt R.W.disc) :
    ∃ t : Elt (R.W.disc.vec b), ∀ i, Element.act (R.W.disc.coord i) t = w i := by
  classical
  let := Fintype.ofFinite b
  refine ⟨∑ i, Element.act (R.W.disc.basis i) (w i), ?_⟩
  intro i
  rw [map_sum, Fintype.sum_eq_single i]
  · rw [← Element.act_comp, RAb.basis_coord_self, Element.act_id]
  · intro j hj
    rw [← Element.act_comp, RAb.basis_coord, _root_.ite_eq_right hj.symm, Element.act_zero]

lemma vecRound {d : ℝ} (hd : 1 < d) (x : (R.W.arch.vec b).E) :
    ∃ w, (x - R.vecIncl w).Bd d := by
  choose w hw using fun i => R.one_cover hd ((R.W.arch.coord i).act x)
  obtain ⟨t, ht⟩ := R.mkDisc w
  refine ⟨t, (E.bd_pi (zero_le_one.trans hd.le)).mpr ?_⟩
  intro i
  change ((R.W.arch.coord i).act (x - R.vecIncl t)).Bd _
  rw [map_sub, R.vecIncl_coord, ht]
  exact hw i

lemma vecRoundScaled {d : ℝ} (hd : 1 < d)
    (x : (R.W.arch.vec b).E) {n : ℕ} (hn : 0 < n) :
    ∃ w, (x - n • R.vecIncl w).Bd (n*d) := by
  obtain ⟨w, hw⟩ := R.vecRound hd ((n : ℝ)⁻¹ • x)
  have hp : 0 < (n:ℝ) := by positivity
  have ht := hw.smul_nonneg hp.le
  rw [smul_sub, smul_inv_smul₀ hp.ne', Nat.cast_smul_eq_nsmul] at ht
  exact ⟨w, ht⟩

lemma vecLift {d : ℝ} (hd : 1 < d)
    {m : ℕ} (hm : 0 < m) (z : Elt ((R.Wmod m).vec b)) :
    ∃ x, R.Related m x z ∧ x.Bd (m*d) := by
  obtain ⟨w, rfl⟩ := R.vecMod_surjective m z
  obtain ⟨v, hv⟩ := R.vecRoundScaled hd (R.vecIncl w) hm
  exact ⟨_, ⟨w-m • v, by rw [map_sub, map_nsmul],
    by rw [map_sub, map_nsmul, smul_vecMod_zero, sub_zero]⟩, hv⟩

private lemma short_one {m : ℕ} {r : ℝ} (hr : r < m)
    (w : Elt R.W.disc) (hw : E.Bd (X := R.W.arch) (Element.act R.W.incl w) r)
    (hz : Element.act (R.vecDrop m) w = 0) : w = 0 := by
  obtain ⟨v, hv⟩ := (Element.exact_mk_iff_act _ _ _).mp (R.dropKit m).ex w hz
  have eq : m • v = w := by simpa using hv
  subst eq
  rw [map_nsmul] at hw
  let x : R.W.arch.E := Element.act R.W.incl v
  have mx : ((m:ℝ) • x).Bd r := by rw [Nat.cast_smul_eq_nsmul]; exact hw
  have mp : 0 < (m:ℝ) := hw.nonneg.trans_lt hr
  have hx : x.Bd ((m:ℝ)⁻¹ * r) := by
    simpa only [inv_smul_smul₀ mp.ne'] using mx.smul_nonneg (inv_nonneg.mpr mp.le)
  have hm := Element.emem_preimage (x := v) (f := R.W.incl) |>.mpr hx.mem
  rw [R.unit_discrete, Element.emem_bot] at hm
  · rw [hm, smul_zero]
  · rwa [inv_mul_lt_iff₀ mp, mul_one]

lemma Related.short {R : Realization} {m : ℕ} {r : ℝ}
    {x : (R.W.arch.vec b).E} {z : Elt ((R.Wmod m).vec b)}
    (h : R.Related m x z) (hr : r < m)
    (hx : x.Bd r) (hz : z = 0) : x = 0 := by
  obtain ⟨w, rfl, rfl⟩ := h
  apply E.pi_ext
  intro i
  have hp : ((R.W.arch.coord i).act (R.vecIncl w)).Bd r := hx.π i
  rw [R.vecIncl_coord] at hp
  have hg := R.short_one hr _ hp (by rw [← R.vecMod_coord, hz, map_zero])
  rw [map_zero]
  change (R.W.arch.coord i).act (R.vecIncl w) = _
  rw [R.vecIncl_coord, hg, map_zero]

open Real

theorem rank_round [Finite a] (A : Matrix a b R.A) (m : ℕ)
    (s t : ℝ) (hst : (exp s + 1) * exp t < m) :
    let f := Ban.vecMat (A.map R.W.actArchA)
    let g := RAb.vecMat (A.map (R.reduce m))
    rk f * ENNReal.ofReal s ≤ h (RAb.Part.image ⊤ g) ⊥ + ocost f t := by
  intro f g
  -- Compare concentric balls of radii exp(s)*r, r in the closed image.
  obtain ⟨r, hr, h⟩ := exists_between
    (show exp t < (m:ℝ) / (exp s + 1) by rwa [lt_div_iff₀ (by positivity), mul_comm])
  rw [lt_div_iff₀ (by positivity), mul_comm, add_mul, one_mul] at h
  have hr₀ : 0 < r := (exp_pos _).trans hr
  have hb := (range f).obj.h_ball_lower (mul_pos (exp_pos s) hr₀) hr₀
  rw [mul_div_cancel_right₀ _ hr₀.ne', log_exp, (range f).obj_ball r,
    ← h_image, (range f).image_ball] at hb
  refine hb.trans (h_le_iff_payE.mpr ?_)
  intro y hy
  rw [E.mem_inf, part_range] at hy
  -- Approximate y by f x with x uncontrolled, write x = λ + small.
  obtain ⟨d, hd, h'⟩ := exists_between (show 1 < r / exp t by
    rwa [lt_div_iff₀ (exp_pos _), one_mul])
  rw [lt_div_iff₀ (exp_pos _), mul_comm] at h'
  obtain ⟨z, hz, e, he, ey⟩ := E.mem_add.mp (hy.1.mono
    ((R.W.arch.vec a).gauge.cl_le _ (sub_pos.mpr h')))
  obtain ⟨x, _, rfl⟩ := E.mem_image.mp hz
  obtain ⟨w, hw⟩ := R.vecRound hd x
  have hg := pay_h (Element.act_mem_image g (Element.emem_top (R.vecMod m w))) ⊥
  refine (hg.and (hw.pay f t)).map ?_
  rintro q ⟨h0, ht⟩
  rw [Element.emem_bot, ← Element.act_smul] at h0
  -- y − f λ is now small.
  have hb := ht.add ((he.bd (sub_nonneg.mpr h'.le)).op q)
  rw [add_sub_cancel, smul_sub, map_sub, sub_add_eq_add_sub,
    ← op_act, ← smul_add, ey] at hb
  have ht' := ((hy.2.bd (by positivity)).op q).sub hb
  rw [sub_sub_cancel] at ht'
  have hz : f.act (q • R.vecIncl w) = 0 :=
    (((R.related m w).op q).act A).short h ht' h0
  rw [hz, sub_zero] at hb
  exact hb.mem

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
