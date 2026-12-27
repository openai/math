module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Intersection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Similarity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit

/-! Prescriptions and guards: dictionary. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

def pins (a : PinCut) : P2.Pole := poles a.val

lemma pins_nonneg (a : PinCut) : 0 ≤ pins a := (poles_nonneg _).mpr a.prop.1

lemma pins_pin (a : PinCut) : (pins a).IsPin := (poles_pin _).mpr a.prop.2

lemma pins_surj (p : P2.Pole) (h : 0 ≤ p) (hp : p.IsPin) : ∃ a, pins a = p := by
  obtain ⟨a,rfl⟩ := poles_surjective p
  exact ⟨⟨a,(poles_nonneg a).mp h,(poles_pin a).mp hp⟩,rfl⟩

def prescribe (P : Prescription) : P2.Prescription where
  p := seams P.s
  pos := (seams_nonneg _).mpr P.nonneg
  compact := (seams_compact _).mpr P.compact
  a := pins P.pin
  pin := pins_pin _
  nonneg := pins_nonneg _

lemma Apart.disjoint {P Q : Prescription} (h : Apart P Q) :
    (prescribe P).Disjoint (prescribe Q) :=
  ⟨fun z => mul_eq_zero.mp (h.1 (clock z)),(poles_apart ..).mpr h.2⟩

def imposeRx (P : Prescription) (v : PinCut) : P2.Rx :=
  ⟨(prescribe P).p,(prescribe P).a,pins v⟩

def rx (P : Prescription) := imposeRx P noPin

namespace Local

open MeasureTheory NumberField
open ENNReal (ofReal)
open scoped ENNReal

variable {F : P2.Level}

def here (F : P2.Level) : BSD.Place F ≃ Place (level.symm F) := places


lemma act_here (w : BSD.Place F) (g : F.G) :
    act (here F w) g = here F (g • w) :=
  Subtype.ext (DFunLike.ext _ _ (fun x => (w.abs_smul g x).symm))

lemma arch_inf (w : IPlace F) : Arch (base (here F (.infinite w))) := at_infinite w

lemma conj_here (w : IPlace F) : conj (here F (.infinite w)) = w.conjOver ℚ := by
  unfold conj
  have e (g : F.G) : act (here F (.infinite w)) g = here F (.infinite w) ↔
      g = 1 ∨ g = w.conjOver ℚ := by
    rw [act_here, (here F).injective.eq_iff, ← IPlace.smul_eq_iff]
    exact ⟨BSD.Place.infinite.inj, congrArg _⟩
  obtain ⟨hg,h⟩ := Classical.epsilon_spec (show
      ∃ g : F.G, g ≠ 1 ∧ act (here F (.infinite w)) g = here F (.infinite w) from
      ⟨_,P2.Guard.conj_ne_one w,(e _).mpr (.inr rfl)⟩)
  exact ((e _).mp h).resolve_left hg

section finite
variable (w : FPlace F)

lemma not_arch_fin : ¬Arch (base (here F (.finite w))) := (at_finite w).not_arch

lemma prime_here : prime (here F (.finite w)) = w.p := by
  have h : Padic w.p (base (here F (.finite w))) := at_finite w
  exact Padic.unique (Classical.epsilon_spec (show
    ∃ p, Padic p (base (here F (.finite w))) from ⟨_,h⟩)) h


lemma period_here : period (here F (.finite w)) = P2.Guard.period w := by
  rw [period,prime_here]; rfl

lemma maximal_here : maximal (here F (.finite w)) = w.asIdeal := by
  refine (congrArg Ideal.span (Set.ext (fun x : 𝓞 F => w.abs_lt_one_iff_mem x))).trans ?_
  exact Ideal.span_eq _

lemma lower_here (i) : lower (here F (.finite w)) i = (w.lower ℚ i : Set F.G) := by
  rw [lower,maximal_here]
  rfl

lemma inertia_here :
    lower (here F (.finite w)) 0 = (w.inertiaOver ℚ : Set F.G) := by
  rw [lower_here, FPlace.lower, zero_add, pow_one]
  rfl

lemma d_here : d (here F (.finite w)) = P2.Guard.index w := by
  rw [d,inertia_here]; rfl

lemma upper_here (u) : upper (here F (.finite w)) u = (w.upper ℚ u : Set F.G) := by
  simp_rw [upper,d,lower_here]
  rfl

lemma frob_criterion (φ : F.G) :
    IsArithFrobAt (𝓞 ℚ) φ w.asIdeal ↔ ∀ x : 𝓞 F, φ • x - x ^ w.p.val ∈ w.asIdeal := by
  rw [← w.p_below ℚ]
  change _ ↔ ∀ x : 𝓞 F, φ • x - x ^ (w.below ℚ).q ∈ w.asIdeal
  rw [FPlace.q_eq, FPlace.asIdeal_below, Ideal.absNorm_apply]
  rfl

lemma frob_here (j) : frob (here F (.finite w)) j = w.frobCoset ℚ j := by
  rw [frob,prime_here,maximal_here,inertia_here]
  ext g
  have h := w.frobOver_spec ℚ
  constructor
  · rintro ⟨φ,hφ,hg⟩
    change F.G at φ
    have hφ' : φ ∈ w.frobCoset ℚ 1 := by
      have h0 : φ * (w.frobOver ℚ)⁻¹ ∈ w.frobCoset ℚ 0 := by
        rw [FPlace.frobCoset_zero]
        exact ((frob_criterion w φ).mpr hφ).mul_inv_mem_inertia h
      simpa using w.mul_mem_frobCoset ℚ h0 (w.frob_mem_frobCoset ℚ 1)
    have hj := w.zpow_mem_frobCoset ℚ hφ' j
    rw [one_mul] at hj
    exact (w.mem_frobCoset_iff ℚ hj).mpr hg
  · exact fun hg => ⟨_,(frob_criterion w _).mp h,hg⟩

end finite

/-! ## Level presentations -/

def zhere (F : P2.Level) : F.Time ≃ Z (level.symm F) := P2.TimeType.equivProd

variable {a : PinCut} {h : Place (level.symm F) → ℝ}

lemma defines_iff : Defines h a ↔
    ∀ w : P2.AbsPlace, pins a (.inl w) = h (here F (w.res F)) := by
  refine ⟨fun h w => h (absolute w) _ (res_abs w), ?_⟩
  intro h' v w e
  obtain ⟨v,rfl⟩ := absolute.surjective v
  obtain ⟨w,rfl⟩ := (here F).surjective w
  cases (absolute_res v (level.symm F) w).mp e
  exact h' v

lemma Defines.isLevel (hh : Defines h a) : (pins a).AtLevel F where
  place _ _ he := by rw [defines_iff.mp hh,defines_iff.mp hh,he]
  time _ _ _ := by rw [pins_pin,pins_pin]

lemma Defines.down (hh : Defines h a) (w : BSD.Place F) :
    h (here F w) = (pins a).down F w := by
  obtain ⟨w,rfl⟩ := P2.AbsPlace.surjective_res F w
  rw [hh.isLevel.down_res,defines_iff.mp hh]

lemma defines_down (ha : (pins a).AtLevel F) :
    Defines (fun w => (pins a).down F ((here F).symm w)) a := by
  rw [defines_iff]
  intro w
  rw [Equiv.symm_apply_apply, ha.down_res]

variable {A B : Prescription} (P : Presentation (level.symm F) A)
  (Q : Presentation (level.symm F) B)

include P in
lemma Presentation.isLevel : (prescribe A).AtLevel F :=
  ⟨Presents.atLevel (F := level.symm F) (p := fun g t => P.p (t,g)) P.seam,P.pin.isLevel⟩

include P in
lemma Presentation.rx_level : (rx A).AtLevel F :=
  ⟨P.isLevel.1,P.isLevel.2,P2.Pole.AtLevel.zero _⟩

lemma p_here (x : F.Time) :
    P.p (zhere F x) = (rx A).seam.down F x := by
  obtain ⟨x,rfl⟩ := F.surjective_resTime x
  rw [P.rx_level.seam.down_resTime]
  exact (P.seam x.t x.g).symm

lemma h_here (w : BSD.Place F) :
    P.h (here F w) = (rx A).x.down F w :=
  P.pin.down w

lemma presentation_of_rx (ha : (rx A).AtLevel F) :
    Nonempty (Presentation (level.symm F) A) :=
  ⟨⟨(fun z => (rx A).seam.down F ((zhere F).symm z)),_,
    fun t g => (ha.seam.down_resTime ⟨t,g⟩).symm,
    defines_down (F := F) ha.x⟩⟩

/-! ## Costs -/

def herePt (F : P2.Level) : P2.Guard.Point F ≃ Point (level.symm F) :=
  Equiv.optionCongr (zhere F)

lemma mem_pin (s : Set F.Time) (s' : Set (Z (level.symm F))) (h : ∀ x, zhere F x ∈ s' ↔ x ∈ s)
    (x : P2.Guard.Point F) :
    herePt F x ∈ plusPin s' ↔ x ∈ P2.Guard.points s := by
  cases x <;> simp [herePt,plusPin,P2.Guard.points,h]

lemma depth_here (v : BSD.Place F) (x : P2.Guard.Point F) :
    depth P (here F v) (herePt F x) = P2.Guard.depth v (rx A) x := by
  cases x
  · exact h_here P v
  · exact p_here P _


lemma weight_here (w : FPlace F) (v : BSD.Place F) (x : P2.Guard.Point F) :
    weight (here F (.finite w)) P Q (here F v) (herePt F x) =
      P2.Guard.weight w v (rx A + rx B) x := by
  cases x with
  | none =>
    simp only [herePt, Equiv.optionCongr_apply,Option.map_none, weight, P2.Guard.weight]
    rw [period_here,d_here,h_here,h_here,P2.Rx.x_add,P2.Pole.down_add,
      ENNReal.ofReal_div_of_pos (P2.Guard.period_pos w), mul_comm _ (_ : ℝ),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  | some x =>
    change ofReal (P.p (zhere F x) + Q.p (zhere F x)) =
      ofReal (((rx A).seam + (rx B).seam).down F x)
    rw [p_here,p_here,P2.Profile.down_add]

lemma radius_here (x : P2.Guard.Point F) : radius (herePt F x) = P2.Guard.radius x := by
  cases x <;> rfl

lemma coord_here (g : F.G) (x : P2.Guard.Point F) :
    coord g (herePt F x) = P2.Guard.coord g x := by
  cases x <;> rfl

lemma wild_here (w : FPlace F) (x y : P2.Guard.Point F) :
    wild (here F (.finite w)) (herePt F x) (herePt F y) =
      ∫⁻ u in P2.Guard.indices w x y, P2.Guard.density w u := by
  cases x with
  | none => cases y <;> simp [herePt,wild,P2.Guard.indices]
  | some x =>
    cases y with
    | none => simp [herePt,wild,P2.Guard.indices]
    | some y =>
      simp only [herePt, Equiv.optionCongr_apply, Option.map_some, wild]
      rw [← lintegral_indicator (P2.Guard.measurableSet_indices ..),
          ← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro u
      by_cases hu : 0 < u
      · rw [Set.indicator_of_mem (show u ∈ Set.Ioi _ from hu)]
        classical
        unfold Set.indicator
        refine if_ctx_congr ?_ (fun _ => ?_) (fun _ => rfl)
        · simp only [upper_here,P2.Guard.indices,_root_.Set.mem_ofPred,hu,true_and]; rfl
        · rw [upper_here]; rfl
      · simp [P2.Guard.indices,hu]

lemma M_here (w : FPlace F) (x y : P2.Guard.Point F) :
    M (here F (.finite w)) (herePt F x) (herePt F y) = P2.Guard.M w x y := by
  rw [M]
  split
  next h =>
    cases (herePt F).injective h
    exact (P2.Guard.M_self ..).symm
  rw [period_here,d_here,radius_here,radius_here,wild_here]
  rfl

lemma ray_here (g : F.G) (z : ℝ) :
    ray P Q g z = ∫⁻ t, P2.Guard.ray g (rx A + rx B) z t := by
  refine lintegral_congr fun t => ?_
  rw [P2.Guard.ray,P2.Rx.seam_add,P2.Profile.down_add, ← p_here P, ← p_here Q]
  rfl

lemma cost_inf (w : IPlace F) :
    cost (here F (.infinite w)) P Q =
      P2.cost F (.infinite w) (rx A) (rx B) := by
  rw [cost,_root_.ite_eq_left (arch_inf _),P2.cost,P2.Guard.archCost]
  refine iSup_congr fun g => ?_
  dsimp only
  simp_rw [act_here,conj_here]
  simp_rw [← (herePt F).iSup_comp,depth_here,iSup_and]
  refine iSup_congr fun x => iSup_congr_Prop (mem_pin _ _ (fun _ => Iff.rfl) x) (fun _ =>
    iSup_congr fun y => iSup_congr_Prop (mem_pin _ _ (fun _ => Iff.rfl) y) ?_)

  intro _
  simp_rw [coord_here,h_here,ray_here,P2.Guard.archEval,P2.Rx.x_add,P2.Pole.down_add]


lemma cost_fin (w : FPlace F) :
    cost (here F (.finite w)) P Q =
      P2.cost F (.finite w) (rx A) (rx B) := by
  rw [cost,_root_.ite_eq_right (not_arch_fin _), P2.cost,P2.Guard.finiteCost,← (zhere F).iSup_comp]
  refine iSup_congr fun b => ?_
  let c := zhere F b
  let S := plusPin {y : Z (level.symm F) | ∃ j : ℤ,
    y.1 - c.1 = j * period (here F (.finite w)) ∧ c.2⁻¹ * y.2 ∈ frob (here F (.finite w)) j}
  have e (x) : herePt F x ∈ S ↔ x ∈ P2.Guard.points (P2.Guard.orbit w b) := by
    refine mem_pin _ _ (fun y => ?_) _
    simp only [_root_.Set.mem_ofPred_eq,period_here,frob_here,sub_eq_neg_add]
    rfl
  dsimp only
  simp_rw [← (herePt F).iSup_comp,act_here,depth_here,iSup_and]
  refine iSup_congr fun x => iSup_congr_Prop (e x) (fun _ =>
    iSup_congr fun y => iSup_congr_Prop (e y) (fun _ => iSup_congr fun _ => iSup_congr fun _ => ?_))
  unfold P2.Guard.finiteSum
  refine (((herePt F).subtypeEquiv (fun x => (e x).symm)).tsum_eq _).symm.trans
    (tsum_congr fun z => ?_)
  simp only [Equiv.subtypeEquiv_apply,weight_here,M_here]
  rfl

lemma cost_here (w : BSD.Place F) :
    cost (here F w) P Q = P2.cost F w (rx A) (rx B) := by
  cases w
  · exact cost_fin ..
  · exact cost_inf ..

lemma guard_iff {v : PinCut} : Guard A B v ↔ P2.Guards (rx A) (rx B) (pins v) := by
  constructor
  · rintro ⟨F⟩
    obtain ⟨F,rfl⟩ := level.symm.surjective F
    rename_i h
    obtain ⟨P,Q,r,h,b⟩ := h
    exact ⟨F,pins_nonneg v,pins_pin v,P.rx_level,Q.rx_level,h.isLevel,
      fun w => by rw [← cost_here P Q,← h.down]; exact b _⟩
  · rintro ⟨F,h⟩
    obtain ⟨P⟩ := presentation_of_rx h.left
    obtain ⟨Q⟩ := presentation_of_rx h.right
    refine ⟨_,P,Q,_,defines_down h.level, fun w => ?_⟩
    obtain ⟨w,rfl⟩ := (here F).surjective w
    rw [cost_here,Equiv.symm_apply_apply]
    exact h.bound _

end Local
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
