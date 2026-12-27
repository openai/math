module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Codo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.Residue

/-!
# Residue pairing on cube vertex spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
open CY Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] V]
  [IsModuleTopology ℚ_[p] V] (c : Coord V)
  {I J : Band}

theorem diag_codo (g : Gp p) (x y : c.ι → B p J) :
    c.diag g x ⬝ᵥ c.codo.diag g y = chiQp p g • g • (x ⬝ᵥ y) := by
  rw [diag,diag,etAct_codo,tateChar_one, chiQp_apply]
  simp only [dotProduct, Finset.smul_sum, smul_mul']

theorem dot_weight (x : c.D J) (y : c.codo.D J) {g : Gp p} (hg : g ∈ H' p) :
    chiQp p g • g • (x.val ⬝ᵥ y.val) = x.val ⬝ᵥ y.val := by
  rw [← c.diag_codo, (c.mem_D _).mp x.property g hg, (c.codo.mem_D _).mp y.property g hg]

local notation "K" => ℚ_[p]

def dot : c.D J →ₗ[K] c.codo.D J →ₗ[K] S p J :=
  .mk₂ _
    (fun x y => ⟨x.val ⬝ᵥ y.val, fun g hg => by
      simpa only [hg, one_smul] using c.dot_weight x y (sub_H' p hg)⟩)
    (fun x y z => Subtype.ext (add_dotProduct x.val y.val z.val))
    (fun a x y => Subtype.ext (smul_dotProduct a x.val y.val))
    (fun x y z => Subtype.ext (dotProduct_add x.val y.val z.val))
    (fun a x y => Subtype.ext (dotProduct_smul a x.val y.val))

lemma norm_dot (x : c.D J) (y : c.codo.D J) :
    ‖c.dot x y‖ ≤ ‖x‖ * ‖y‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i _ =>
    (norm_mul_le (x.val i) (y.val i)).trans
      (mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)))

private theorem cupCY_exists :
    ∃ f : c.D J →L[K] c.codo.D J →L[K] K, ∀ x y, f x y = S.residue (c.dot x y) :=
  ⟨((S.residue.toLinearMap.compRight K).comp c.dot).mkContinuous₂ 1 (fun x y =>
      ((S.norm_residue _).trans (c.norm_dot x y)).trans_eq (congrArg (· * ‖y‖) (one_mul ‖x‖).symm)),
    fun _ _ => rfl⟩

@[no_expose] def cupCY : c.D J →L[K] c.codo.D J →L[K] K :=
  c.cupCY_exists.choose

theorem cupCY_apply (x : c.D J) (y : c.codo.D J) :
    c.cupCY x y = S.residue (c.dot x y) := c.cupCY_exists.choose_spec x y

theorem cupCY_res (e : I ≤ J) (x : c.D J) (y : c.codo.D J) :
    c.cupCY (c.res e x) (c.codo.res e y) = c.cupCY x y := by
  have h : c.dot (c.res e x) (c.codo.res e y) = S.res e (c.dot x y) :=
    Subtype.ext ((B.res e).toRingHom.map_dotProduct x.val y.val).symm
  refine (c.cupCY_apply ..).trans ((congrArg S.residue h).trans
    (Eq.trans ?_ (c.cupCY_apply x y).symm))
  exact S.residue_res e _

theorem cupCY_phi (e : I.shift p ≤ J) (x : c.D J) (y : c.codo.D J) :
    c.cupCY (c.phi e x) (c.codo.phi e y) = c.cupCY x y := by
  have h : c.dot (c.phi e x) (c.codo.phi e y) = S.phi e (c.dot x y) :=
    Subtype.ext ((B.phi e).toRingHom.map_dotProduct x.val y.val).symm
  refine (c.cupCY_apply ..).trans ((congrArg S.residue h).trans
    (Eq.trans ?_ (c.cupCY_apply x y).symm))
  exact S.residue_phi e _

theorem cupCY_gal (g : Gp p) (x : c.D J) (y : c.codo.D J) :
    c.cupCY (c.gal g x) (c.codo.gal g y) = c.cupCY x y := by
  have h : c.dot (c.gal g x) (c.codo.gal g y) = chiQp p g • S.gal g (c.dot x y) :=
    Subtype.ext (c.diag_codo g x.val y.val)
  refine (c.cupCY_apply ..).trans ((congrArg S.residue h).trans
    (Eq.trans ?_ (c.cupCY_apply x y).symm))
  exact (map_smul S.residue (chiQp p g) _).trans (S.residue_gal g _)

/-- `χ⁻¹`-isotypic element. -/
def CW (z : S p J) : Prop :=
  ∀ g ∈ H' p, chiQp p g • S.gal g z = z

lemma cw_dot (x : c.D J) (y : c.codo.D J) : CW (c.dot x y) :=
  fun _ hg => Subtype.ext (c.dot_weight x y hg)

lemma residue_av_cw (a z : S p J) (h : CW z) :
    S.residue (S.av a * z) = S.residue (a*z) := by
  have e (g : Gp p) (hg : g ∈ H' p) :
      S.residue (S.gal g a * z) = S.residue (a*z) := by
    rw [← S.residue_gal g (a*z),map_mul (S.gal g), ← smul_eq_mul (chiQp p g),← map_smul,← mul_smul_comm,h g hg]
  rw [S.av_apply,S.tr,smul_mul_assoc,map_smul,Finset.sum_mul,map_sum,
    Finset.sum_congr rfl (fun t ht => e _ (S.lift_spec ht).1),
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (S.card_ne p)]

variable {c}
open Matrix

omit [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V] in
private lemma gauge_ext (u : Gauge c J) {y y' : c.ι → B p J}
    (e : ∀ j, (u.v j).val ⬝ᵥ y = (u.v j).val ⬝ᵥ y') : y = y' := by
  have h : u.Mᵀ *ᵥ y = u.Mᵀ *ᵥ y' := funext e
  have h' := congrArg u.Nᵀ.mulVec h
  rwa [mulVec_mulVec, mulVec_mulVec, ← transpose_mul,u.MN,transpose_one,one_mulVec,one_mulVec] at h'

theorem realize (u : Gauge c J) (z : c.ι → S p J) (hz : ∀ j, CW (z j)) :
    ∃ y : c.codo.D J, ∀ j, c.dot (u.v j) y = z j := by
  let v : c.ι → B p J := fun j => z j
  let y := u.Nᵀ *ᵥ v
  have t : u.Mᵀ *ᵥ y = v := by
    rw [show y = u.Nᵀ *ᵥ v from rfl, mulVec_mulVec, ← transpose_mul, u.NM, transpose_one, one_mulVec]
  have e (j) : (u.v j).val ⬝ᵥ y = (z j).val := congrFun t j
  have m : y ∈ c.codo.D J := by
    intro g hg
    apply gauge_ext u
    intro j
    have d := c.diag_codo g (u.v j) y
    rw [(c.mem_D _).mp (u.v j).property g hg, e] at d
    rw [d,e]
    exact congrArg Subtype.val (hz j g hg)
  exact ⟨⟨y,m⟩, fun j => Subtype.ext (e j)⟩

section Feed
omit [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
variable (u : Gauge c J)

def feed (j : c.ι) : S p J →L[K] c.D J :=
  u.write.comp (ContinuousLinearMap.single K (fun _ => S p J) j)

lemma feed_eq (j) (a : S p J) : feed u j a = u.write (Pi.single j a) := rfl

lemma feed_val (j) (a : S p J) :
    (feed u j a).val = (S.av a).val • (u.v j).val := by
  rw [feed_eq, u.coe_write, Finset.sum_eq_single_of_mem j (Finset.mem_univ j), Pi.single_eq_same]
  intro k _ ne
  rw [Pi.single_eq_of_ne ne,map_zero]
  exact zero_smul _ _

lemma read_feed (j k) (a : S p J) :
    u.read (feed u j a) k = if k=j then S.av a else 0 := by
  rw [feed_eq,u.read_write,Pi.single_apply]; split <;> simp

lemma sum_feed (x : c.D J) : ∑ j, feed u j (u.read x j) = x := by
  simp only [feed_eq, ← map_sum]
  have h : ∑ j, (Pi.single j (u.read x j) : c.ι → S p J) = u.read x :=
    funext fun k => (Finset.sum_apply _ _ _).trans (Fintype.sum_pi_single _ _)
  rw [h, u.write_read]

lemma res_feed (e : I ≤ J) (j) (a : S p J) :
    c.res e (feed u j a) = feed (u.res e) j (S.res e a) := by
  rw [feed_eq,feed_eq, u.res_write]
  apply congrArg
  funext k
  rw [Pi.single_apply,Pi.single_apply]; split <;> simp

end Feed

omit [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V] in
lemma feed_gal (u : Gauge c J) (j) (a : S p J) {g : Gp p} (hg : g ∈ H' p) :
    feed u j (S.gal g a) = feed u j a :=
  Subtype.ext (by rw [feed_val, feed_val, ← S.gal_av, S.fixed_av a g hg])

lemma cupCY_feed (u : Gauge c J) (j) (a : S p J) (y : c.codo.D J) :
    c.cupCY (feed u j a) y = S.residue (a * c.dot (u.v j) y) := by
  refine (c.cupCY_apply ..).trans (Eq.trans ?_ (residue_av_cw a _ (c.cw_dot (u.v j) y)))
  apply congrArg
  apply Subtype.ext
  change (feed u j a).val ⬝ᵥ y.val = (S.av a).val * ((u.v j).val ⬝ᵥ y.val)
  exact (congrArg (· ⬝ᵥ y.val) (feed_val u j a)).trans (smul_dotProduct (S.av a).val _ _)

lemma separates (u : Gauge c J)
    (sep : ∀ z : S p J, (∀ a, S.residue (a*z)=0) → z=0)
    (y : c.codo.D J) (h : ∀ x, c.cupCY x y = 0) : y = 0 := by
  apply Subtype.ext
  apply gauge_ext u
  intro j
  have t := sep (c.dot (u.v j) y) (fun a => (cupCY_feed u j a y).symm.trans (h _))
  refine Eq.trans ?_ (dotProduct_zero (u.v j).val).symm
  exact congrArg Subtype.val t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
