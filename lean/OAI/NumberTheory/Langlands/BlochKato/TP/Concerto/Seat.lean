module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.SoloEdge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Laws
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Glassware
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Temperature
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Blend
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Singer

/-!
# Threads at temperature

* At each axis, we can evaluate the **temperature** of the tune
  into the thread module, via the distinguished row.
* This also respects single edges, under the further evaluation
  and compatibility hypotheses of `seat_rides`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Concerto

variable {ep : Unit} [Epoch ep]

open Scale Amp Filter
open scoped NNReal
variable {E : Point} {C : Concerto E Amp.w} {x y : ℕ}
  {U : Zoom E} {e : C.Edge x y}

local notation:max "lineAt " i:arg => (fun _ : ℕ ↦ C.tune i)

lemma Ready.dose_horizontal (h : C.Ready {x, y} (C.soloEdge e)) (ne : x ≠ y)
    {u : (C.tune x).warm U} {v : (C.tune y).warm U}
    (hor : ∀ᶠ ω in U.env, C.Horizontal e (U.rep u.val ω) (U.rep v.val ω)) (a) :
    ∀ᶠ ω in U.env, C.Horizontal e
      (U.rep (U.dose (lineAt x) a u.val) ω)
      (U.rep (U.dose (lineAt y) a v.val) ω) := by
  filter_upwards [hor, U.rep_dose _ a (ACloud.warm_tame _ U u),
    U.rep_dose _ a (ACloud.warm_tame _ U v)] with ω hok ⟨f, i⟩ ⟨g, j⟩
  exact (congrArg₂ (C.Horizontal e) i j).mpr
    (h.act_horizontal ne (u := ⟨_, f⟩) (v := ⟨_, g⟩) hok (a.rep _))

lemma Ready.bounded_pair (h : C.Ready {x, y} (C.soloEdge e)) (ne : x ≠ y)
    {u : (C.tune x).warm U} {v : (C.tune y).warm U}
    (hor : ∀ᶠ ω in U.env, C.Horizontal e (U.rep u.val ω) (U.rep v.val ω)) :
    ∃ u' ∈ U.floe (lineAt x) 1, ∃ v' ∈ U.floe (lineAt y) 1,
      (∀ᶠ ω in U.env, C.Horizontal e (U.rep u' ω) (U.rep v' ω)) ∧
      ∃ k, QP k ∧ u.val = U.dose (lineAt x) k u' ∧ v.val = U.dose (lineAt y) k v' := by
  obtain ⟨c, cp, cq, cu⟩ := u.property
  obtain ⟨d, dp, dq, dv⟩ := v.property
  rw [mul_one] at cu dv
  let k := c+d
  have kp : 0 < k := add_pos cp dp
  have ck : c ≤ k := le_add_of_nonneg_right dp.le
  have dk : d ≤ k := le_add_of_nonneg_left cp.le
  have norm (z) (w : (C.tune z).warm U)
      (hw : w.val ∈ U.floe (lineAt z) k) :
      U.dose (lineAt z) k⁻¹ w.val ∈ U.floe (lineAt z) 1 ∧
      w.val = U.dose (lineAt z) k (U.dose (lineAt z) k⁻¹ w.val) := by
    have wt := ACloud.warm_tame _ U w
    constructor
    · simpa [abs_of_pos kp, kp.ne'] using U.dose_floe _ k⁻¹ hw
    · rw [← U.mul_dose _ _ _ wt, mul_inv_cancel₀ kp.ne', U.one_dose _ wt]
  have un := norm x u (U.floe_mono _ ck cu)
  have vn := norm y v (U.floe_mono _ dk dv)
  exact ⟨_, un.1, _, vn.1, h.dose_horizontal ne hor _, k, cq.add dq, un.2, vn.2⟩

variable (I : Batch)

lemma summon_lull {u} (hu : u ∈ (C.tune x).warm U) : C.Lull (U.summon I u) :=
  (U.summon_ice I (lineAt x) _ _).mpr hu

public lemma summon_low {k} (hk : Fine k) {u} (hu : u ∈ (C.tune x).warm U) :
    C.Low room (C.readSong x k (U.summon I u)) :=
  ((summon_lull I hu).low_fine hk).relax

public lemma read_summon (C : Concerto E Amp.w) (x k) (u : U.Obj (fun _ ↦ C.Stream x)) :
    C.readSong x k (U.summon I u) =
      U.summon I (U.lin (fun n ↦ LinearMap.proj (k n)) u) := by
  apply U.ext
  filter_upwards [C.rep_readSong (U.summon I u) k, U.rep_summon I u,
    U.rep_summon I (U.lin (fun n ↦ LinearMap.proj (k n)) u),
    U.rep_lin (fun n ↦ LinearMap.proj (k n)) u] with ω a b c d
  funext i
  rw [a, b, c, d, Pi.single_apply, Pi.single_apply]
  split <;> rfl

lemma read_summon_dose (k) {u} (hu : u ∈ (C.tune x).warm U) (r) :
    C.readSong x k (U.summon I (U.dose (lineAt x) r u)) =
      C.shade r (C.readSong x k (U.summon I u)) := by
  have ht := U.ice_tame _ _ hu
  rw [U.summon_dose I _ _ ht]
  refine U.lin_dose (tray I (lineAt x)) (tray I (fun n ↦ C.voice x (k n))) _
    (Eventually.of_forall fun n ↦ ?_) _ ((U.summon_tame I _ u).mpr ht)
  intro z hz
  rw [mem_tray_tame] at hz ⊢
  exact fun i ↦ C.tune_eval (hz i) (k n)

lemma summon_cold {k} (hk : Fine k) {u} (hu : u ∈ (C.tune x).cold U) :
    C.Low pitch⁻¹ (C.readSong x k (U.summon I u)) := by
  have pos : 0 < Q.intReal⁻¹ := inv_pos.mpr (one_pos.trans_le den_Q.one_le)
  have bij := U.dose_bijOn_ice (lineAt x) pos.ne' 1
  rw [abs_of_pos pos, mul_one] at bij
  obtain ⟨v, hv, rfl⟩ := bij.surjOn hu
  rw [read_summon_dose I k hv]
  refine ((summon_low I hk hv).shade pos.le).mono ?_
  growth [pitch_mul_room, pitch_pos, Q_pos, huge_N]

lemma silent_summon (u : U.Obj (fun _ ↦ C.Stream x)) :
    Silent U (fun n ↦ {I.first n}) (U.summon I u) := by
  filter_upwards [U.rep_summon I u] with ω a i hi
  simp only [Finset.mem_singleton] at hi
  rw [a, Pi.single_eq_of_ne hi]

namespace Cascade

variable {I} {F : Cascade C U I} {P : Tactus C} {k : ℕ → ℕ}

lemma Evaluates.summon_resonance (ev : F.Evaluates P) (z : C.Horizontal e 0 0)
    (drive : P.Drive (fun _ ↦ e) k) {u v}
    (hu : u ∈ U.floe (lineAt x) 1) (hv : v ∈ U.floe (lineAt y) 1)
    (hor : ∀ᶠ ω in U.env, C.Horizontal e (U.rep u ω) (U.rep v ω)) :
    F.Resonates (fun _ ↦ e) k
      (C.readSong x k (U.summon I u)) (C.readSong y _ (U.summon I v)) := by
  rw [U.floe_as _ (show uf.cls (fun _ ↦ (1 : ℝ)) = 1 from rfl), U.mem_set] at hu hv
  refine ev.edge drive (r := (1 : ℝ).toNNReal) ?_ ?_ (silent_summon I u) (silent_summon I v)
  · filter_upwards [hu, hv, hor, U.rep_summon I u, U.rep_summon I v]
      with ω a b c p q i
    rw [p, q, Pi.single_apply, Pi.single_apply]
    split
    · exact ⟨a, b, c⟩
    · exact ⟨ACloud.zero _ _, ACloud.zero _ _, z⟩
  · simp only [Finset.card_singleton, Nat.cast_one]
    growth [huge_N]

namespace Flowing

variable (g : F.Flowing P)

/-- The local map, defined on the whole temperature module. -/
public def seat (x : ℕ) : (C.tune x).Temp U →ₗ[U.target.R] F.Thread x :=
  let f : (C.tune x).warm U →ₗ[U.target.R] C.lull U I x :=
    (U.summon I).restrict (fun _ hu ↦ summon_lull I hu)
  ((C.tune x).cool U).liftQ (g.singer x ∘ₗ f) (by
    intro u cold
    refine g.peek_ext fun k hk ↦ ?_
    rw [LinearMap.comp_apply, g.records_singer x (f u) k hk, map_zero]
    exact (g.digit_zero_iff hk (summon_low I hk u.property)).mpr (summon_cold I hk cold))

/-- All Fine peeks of this seat are given by digitizing the warm
representative inserted in the distinguished row. -/
public theorem seat_records (u) :
    F.Records (U.summon I u.val) (g.seat x ((C.tune x).pack U u)) :=
  g.records_singer x ⟨_, summon_lull I u.property⟩

/-- Single test compatibility of these local maps. The
`shade` hypothesis is compatibility of resonance at drives
with QP scaling on quiet-enough inputs. -/
public theorem seat_rides (p : P.Steady) (ev : F.Evaluates P) (ne : x ≠ y)
    (h : C.Ready {x, y} (C.soloEdge e))
    (shade : ∀ {k}, P.Drive (fun _ ↦ e) k →
      ∀ {u v}, C.Low room u → C.Low room v → F.Resonates (fun _ ↦ e) k u v →
        ∀ {r}, QP r → F.Resonates (fun _ ↦ e) k (C.shade r u) (C.shade r v))
    {u : (C.tune x).warm U} {v : (C.tune y).warm U}
    (hor : ∀ᶠ ω in U.env, C.Horizontal e (U.rep u.val ω) (U.rep v.val ω)) :
    F.Rides P e (g.seat x ((C.tune x).pack U u)) (g.seat y ((C.tune y).pack U v)) := by
  have z : C.Horizontal e 0 0 :=
    (h.tame.mp (Submodule.zero_mem _)).2.2 x (by simp) y (by simp) e ⟨rfl, rfl, rfl⟩
  refine (records_pair p (g.seat_records u) (g.seat_records v) e).mpr fun k d ↦ ?_
  obtain ⟨a, ha, b, hb, hor', r, qp, ea, eb⟩ := h.bounded_pair ne hor
  have wa := U.ice_of_floe _ ha
  have wb := U.ice_of_floe _ hb
  rw [ea, eb, read_summon_dose I _ wa, read_summon_dose I _ wb]
  exact shade d (summon_low I d.fine wa) (summon_low I (p.later_fine d) wb)
    (ev.summon_resonance z d ha hb hor') qp

end Flowing
end Cascade

end OAI.NumberTheory.Langlands.BlochKato.TP.Concerto
