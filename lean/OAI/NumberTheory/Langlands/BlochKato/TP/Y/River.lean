module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Weave
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricRule
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.RedStem
import OAI.NumberTheory.Langlands.BlochKato.TP.Creek
import OAI.NumberTheory.Langlands.BlochKato.TP.RadTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent.Shimmer
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Tint on physical pulses for a woven dye
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

theorem fee_large {T u H : ℝ} (hT : 1 ≤ T) (hu : 1 ≤ u) (hH : 2 ≤ H)
    {k : ℕ} (hk : 1 ≤ k) : 1 ≤ (T*u*H^k)/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), one_mul]
  refine hH.trans ?_
  have hg : 1 ≤ H := by linarith
  have : H ≤ H^k := by simpa using (pow_le_pow_right₀ hg hk)
  exact this.trans (le_mul_of_one_le_left ((by norm_num : (0:ℝ) ≤ 2).trans (hH.trans this))
    (one_le_mul_of_one_le_of_one_le hT hu))

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {m n : ℕ}
variable [Division] [TorsionData] [Quartic] [Package]
variable {W : World (Chart.little K) w χ.weight}

open Studio

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

variable (W)

abbrev clef := W.B.cadre W.E w
abbrev chalk := W.B.dye W.E w
abbrev ribbonDye := (clef W).weave (chalk W)
abbrev Current := (clef W).Creek (chalk W)

def splash (d) (m : ℕ) [NeZero m] :
    ((clef W).tower d).V m →ₗ[W.E.R] Pulse W.B (J m) :=
  (W.B.includeCadre W.E w (Coef.pair m)).comp
    ((clef W).X (Coef.pair m) d).subtype

def river (m : ℕ) [NeZero m] : Tint W m :=
  fun d A => splash W d m '' (((clef W).tower d).shore ((chalk W).banks d) m A)

variable [NeZero m]

theorem river_preimage :
    (fun d A => (W.B.includeCadre W.E w (Coef.pair m)) ⁻¹' river W m d A)
      = (ribbonDye W).low m := by
  funext d A
  rw [river,splash,LinearMap.coe_comp,Set.image_comp,
    Set.preimage_image_eq _ (W.B.includeCadre_injective W.E w _)]
  rfl

theorem river_le (d A) : river W m d A ⊆ natTint W m d A := by
  rintro _ ⟨y,ym,rfl⟩
  exact BellTower.shore_le _ _ _ _ ym

omit [Quartic] [Package] in
theorem splash_mem (d x) : splash W d m x ∈ queue W m (bench d) :=
  x.property

omit [Quartic] [Package] in
theorem splash_surj (d) {x} (hx : x ∈ queue W m (bench d)) :
    ∃ y, splash W d m y = x :=
  ⟨⟨⟨x,W.B.slot_le_generated W.E _ hx⟩,hx⟩,rfl⟩

variable {W} [RadAPI]

omit [Quartic] [Package] in
theorem queue_stone (W : World (Chart.little K) w χ.weight) (m : ℕ) [NeZero m] :
    W.E.Stone (Pulse W.B (J m)) :=
  (W.excellent.radial.pulse_tidy W.excellent.shimmers (J m) 0).stone

/-- Upgrade a forced radius estimate modulo any compact kernel. -/
theorem river_lift (cur : Current W)
    {L : Set (Pulse W.B (J m))} (kc : W.E.Compact L)
    {D} (base : Floor D) {A c : ℝ} (high : 1 ≤ A/2)
    {x : Pulse W.B (J m)}
    (h : ∀ n [NeZero n] (e : m ∣ n), W.E.Force c fun g =>
      ∃ y ∈ queue W n D, W.B.Gauge D (A/2) y ∧ g • x - spill W e y ∈ L) :
    W.E.Force c fun g =>
      ∃ y ∈ queue W m D, y ∈ river W m D.1 A ∧ g • x - y ∈ L := by

  let d := D.1
  have ed : D = bench d := base.eq.symm
  have xs := queue_stone W m
  have flow := cur d
  have k : W.E.Compact {q | Prod.fst q - splash W d m q.2 ∈ L} :=
    (xs.prod (flow.stone m)).preimage xs (Point.equivar_sub.comp (Point.equivar_fst.prodMk
      ((W.E.equivar_linearMap _).comp Point.equivar_snd))) kc
  refine (BellTower.Creek.lift (E := W.E) flow xs (x := x) k high ?_).imp ?_
  · intro n _ e
    apply (h n e).imp
    rintro g ⟨y,ym,b,ok⟩
    rw [ed] at ym b
    obtain ⟨z,rfl⟩ := splash_surj W d ym
    exact ⟨z,b,ok⟩
  · rintro g ⟨y,ym,ok⟩
    rw [mul_div_cancel₀ A (by norm_num : (2:ℝ) ≠ 0)] at ym
    refine ⟨_,?_,⟨y,ym,rfl⟩,ok⟩
    exact (congrArg (queue W m) ed).ge (splash_mem W d y)

theorem river_hit (cur : Current W)
    {D} (base : Floor D) {A c : ℝ} (high : 1 ≤ A/2)
    {x : Pulse W.B (J m)}
    (h : ∀ n [NeZero n] (e : m ∣ n), ∃ y ∈ queue W n D, spill W e y = x ∧
      W.E.Force c (fun g => W.B.Gauge D (A/2) (g • y))) :
    W.E.Force c (fun g => g • x ∈ river W m D.1 A) := by
  have kc : W.E.Compact ({0} : Set (Pulse W.B (J m))) :=
    Point.compact_singleton fun _ => smul_zero _
  refine (river_lift cur kc base high (x := x) ?_).imp ?_
  · intro n _ e
    obtain ⟨y,ym,eq,pay⟩ := h n e
    refine pay.imp fun g pg => ⟨_,Submodule.smul_mem _ (W.E.of g) ym,pg,?_⟩
    rw [Set.mem_singleton_iff, sub_eq_zero, ← eq]
    exact (W.E.equivar_linearMap _ g y).symm
  · rintro g ⟨y,_,ym,ok⟩
    rwa [sub_eq_zero.mp ok]

omit [Quartic] [Package] [RadAPI] [NeZero m] in
theorem drip_intOf (e : m ∣ n) (t : Label W.B.Trunc ℤ) :
    drip W e (Color.intOf _ n t) = Color.intOf _ m t := by
  change Color.map _ _ _ = _
  rw [Color.intOf_apply,Color.intOf_apply,Color.map_of]
  congr 1
  ext p
  exact map_intCast (ZMod.castHom e (ZMod m)) (t p)

omit [Quartic] [Package] [RadAPI] [NeZero m] in
theorem dial_lift (e : m ∣ n) {A} {l : dial W m} (hl : W.B.Bounded 0 A l.val) :
    ∃ l' : dial W n, W.B.Bounded 0 A l'.val ∧ dripDial W e l' = l := by
  obtain ⟨t,meas,tiny,eq⟩ := hl
  exact ⟨⟨_,integer_slot W.E W.excellent.radial.closed meas⟩,
    ⟨t,meas,tiny,rfl⟩,Subtype.ext ((drip_intOf (W := W) e t).trans eq)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
