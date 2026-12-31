module

public import OAI.MathematicalPhysics.NewtonianGravity.StickDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.Y.NC
import OAI.MathematicalPhysics.NewtonianGravity.NBodyNC
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.StickIdx

open scoped FastNormed FastBox FastBoxCLM FastCoord

open NC
open scoped RealInnerProductSpace

variable {ι κ : Type} {d : ℕ}
variable (I : StickIdx ι κ)

lemma body_injective : Function.Injective I.body := I.lab.injective.comp Sum.inl_injective

lemma ext_injective : Function.Injective I.ext := I.lab.injective.comp Sum.inr_injective

lemma body_ne_ext (a) (j) : I.body a ≠ I.ext j := I.lab.injective.ne (by simp)

lemma forall_iff (p : ι → Prop) :
    (∀ i, p i) ↔ (∀ a, p (I.body a)) ∧ (∀ j, p (I.ext j)) :=
  (I.lab.forall_congr_right).symm.trans Sum.forall

lemma sum_bodies [Fintype ι] [Fintype κ] {E : Type*} [AddCommMonoid E] (f : ι → E) :
    ∑ i, f i = (∑ a, f (I.body a)) + ∑ j, f (I.ext j) :=
  (I.lab.sum_comp f).symm.trans (Fintype.sum_sum_type _)

lemma station_none : I.station none = I.visit := Y.swap_none _

lemma station_some (j : κ) : I.station (some j) = Y.other I.visit j := rfl

lemma station_ne_visit (j : κ) : I.station (some j) ≠ I.visit := Y.other_ne _ _

lemma forall_site_iff (p : Option κ → Prop) :
    (∀ i, p i) ↔ p I.visit ∧ (∀ j, p (I.station (some j))) := by
  rw [← I.station.forall_congr_right, Option.forall, I.station_none]

lemma sum_stations [Fintype κ] {E : Type*} [AddCommMonoid E] (f : Option κ → E) :
    ∑ i, f i = f I.visit + ∑ j, f (I.station (some j)) := by
  rw [← I.station.sum_comp f, Fintype.sum_option, I.station_none]

variable {α : Type}

lemma bodies_body (t) (outer : κ → α) (a) : I.bodies t outer (I.body a) = t a := by
  simp [bodies, body]

lemma bodies_ext (t) (outer : κ → α) (j) : I.bodies t outer (I.ext j) = outer j := by
  simp [bodies, ext]

lemma stations_visit (x : α) (outer) : I.stations x outer I.visit = x := by
  rw [← I.station_none]; simp [stations]

lemma stations_station (x : α) (outer) (j) :
    I.stations x outer (I.station (some j)) = outer j := by
  simp [stations]

/-! ### Masses -/

variable (s t : Triple.Split)
variable (m : Mass ι)

lemma triple_apply (a) : I.triple m a = m (I.body a) := rfl

lemma site_visit : I.site m I.visit = I.M m := I.stations_visit _ _

lemma site_station (j : κ) : I.site m (I.station (some j)) = m (I.ext j) := I.stations_station ..

lemma total_site [Fintype ι] [Fintype κ] : (I.site m).total = m.total := by
  simp only [Mass.total, Mass.weight]
  rw [I.sum_stations, I.sum_bodies m, site_visit]
  simp_rw [site_station]
  rfl

section

variable {m} (hm : m.Pos)
include hm

lemma pos_triple : (I.triple m).Pos := fun _ => hm _

lemma M_pos : 0 < I.M m := (I.pos_triple hm).total_pos

lemma pos_site : (I.site m).Pos :=
  (I.forall_site_iff _).mpr ⟨I.site_visit m ▸ I.M_pos hm, fun j => I.site_station m j ▸ hm _⟩

lemma pos_unitMass : (I.unitMass m).Pos := fun _ => mul_pos (inv_pos.mpr <| I.M_pos hm) (hm _)

lemma total_unitMass : (I.unitMass m).total = 1 := by
  unfold unitMass Mass.total Mass.weight
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ (I.M_pos hm).ne'

lemma M_smul_unitMass : I.M m • I.unitMass m = I.triple m := smul_inv_smul₀ (I.M_pos hm).ne' _

lemma pos_units {c : ℝ} (hc : 0 < c) : (I.units m c).Pos := ⟨I.M_pos hm, hc⟩

end

/-! ### Reading and writing -/

lemma sub_apply (x : Config ι d) (a) : I.sub x a = x (I.body a) := rfl

lemma lump_visit (x : Config ι d) : I.lump m x I.visit = (I.triple m).cm (I.sub x) := by
  simp [lump, stations_visit]

lemma lump_station (x : Config ι d) (j) :
    I.lump m x (I.station (some j)) = x (I.ext j) := by
  simp [lump, stations_station]

lemma insert_body (x : Config (Fin 3) d) (a) : I.insert x (I.body a) = x a := by
  simp [insert, bodies_body]

lemma insert_ext (x : Config (Fin 3) d) (j) : I.insert x (I.ext j) = 0 := by
  simp [insert, bodies_ext]

lemma spread_body (x : Config (Option κ) d) (a) :
    I.spread x (I.body a) = x I.visit := by
  simp [spread, bodies_body]

lemma spread_ext (x : Config (Option κ) d) (j) :
    I.spread x (I.ext j) = x (I.station (some j)) := by
  simp [spread, bodies_ext]

variable [Fintype κ]

section

variable (ε : ℝ)

lemma read_apply (z : Phase ι d) :
    I.read s m ε z = (s.read (I.triple m) (I.sub z.1, I.sub z.2),
      Y.ofPhase (I.site m) (ε • I.lump m z.1, I.lump m z.2)) :=
  rfl

lemma write_apply (x : Triple.Pt d × Y κ d) :
    I.write s m ε x =
      (I.insert (s.writeQ (I.triple m) x.1.1) + ε⁻¹ • I.spread (Y.pos (I.site m) x.2),
        I.insert (s.writeQ (I.triple m) x.1.2) + I.spread (Y.vel (I.site m) x.2)) :=
  rfl

/-! ### Covariance -/

lemma write_decompose (x : Triple.Pt d × Y κ d) :
    I.write s m ε x =
      I.write s m 0 x + ε⁻¹ • (I.write s m 1 x - I.write s m 0 x) := by
  let := Fintype.ofEquiv _ I.lab
  simp only [write_apply, inv_zero, inv_one]
  vector

omit [Fintype κ] in
private lemma rotate_eq (R : V d →L[ℝ] V d) (z : Phase ι d) :
    rotatePhase R z = (fun i => R (z.1 i), fun i => R (z.2 i)) :=
  rfl

lemma read_rotate (R : V d →L[ℝ] V d) (z : Phase ι d) :
    I.read s m ε (rotatePhase R z) =
      (Triple.mapPt R (I.read s m ε z).1, Y.act R (I.read s m ε z).2) := by
  have hs (q : Config ι d) : I.sub (fun i => R (q i)) = (fun a => R (I.sub q a)) := rfl
  have hl (q : Config ι d) : I.lump m (fun i => R (q i)) = (fun j => R (I.lump m q j)) := by
    refine funext ((I.forall_site_iff _).mpr ⟨?_, fun j => ?_⟩)
    · simp only [lump_visit, Mass.cm_apply, hs, map_smul, map_sum]
    · simp only [lump_station]
  simp only [read_apply, rotate_eq, hs, hl]
  apply Prod.ext
  · simp only [Triple.Split.read_apply, Triple.Split.readQ_apply, Mode.read_map]
    rfl
  refine Y.ext_leaf (fun j => ?_) (fun j => ?_)
  · simp only [Y.gap_act, Y.gap_ofPhase, Pi.smul_apply, map_sub, map_smul]
  · simp only [Y.mom_act, Y.mom_some_ofPhase, Y.central_map, map_smul]

lemma write_act (R : V d →L[ℝ] V d) (z : Triple.Pt d) (y : Y κ d) :
    I.write s m ε (Triple.mapPt R z, Y.act R y) =
      rotatePhase R (I.write s m ε (z, y)) := by
  simp only [write_apply, rotate_eq, Triple.mapPt_apply]
  apply Prod.ext
  all_goals
    refine funext ((I.forall_iff _).mpr ⟨fun a => ?_, fun j => ?_⟩)
  all_goals
    simp only [Pi.add_apply, Pi.smul_apply, spread_body, spread_ext,
      insert_body, insert_ext, Y.pos_act, Y.vel_act, Triple.Split.writeQ_mapQ,
      map_add, map_smul, map_zero]

lemma read_scale (a b : ℝ) (z : Phase ι d) :
    I.read s m ε (a • z.1, b • z.2) =
      (Triple.scale a b (I.read s m ε z).1, Y.scale a b (I.read s m ε z).2) := by
  simp only [read_apply, map_smul, Triple.Split.read_apply, Triple.scale_apply,
    Prod.mk.injEq, true_and]
  refine Y.ext_leaf (fun j => ?_) (fun j => ?_)
  · simp only [Y.gap_scale, Y.gap_ofPhase, Pi.smul_apply]
    vector
  · simp only [Y.mom_scale, Y.mom_some_ofPhase, map_smul, Pi.smul_apply]
    vector

lemma write_scale (a b : ℝ) (z : Triple.Pt d) (y : Y κ d) :
    I.write s m ε (Triple.scale a b z, Y.scale a b y) =
      (a • (I.write s m ε (z, y)).1, b • (I.write s m ε (z, y)).2) := by
  let := Fintype.ofEquiv _ I.lab
  simp only [write_apply, Triple.scale_apply, Y.pos_scale, Y.vel_scale]
  vector

end

section

variable {m} (hm : m.Pos) (ε : ℝ)
include hm

lemma write_change (z : Triple.Pt d) (y : Y κ d) :
    I.write t m ε (s.change t (I.triple m) z, y) = I.write s m ε (z, y) := by
  simp only [write_apply, Triple.Split.change_apply, s.writeQ_changeQ t (I.pos_triple hm)]

lemma change_read (z : Phase ι d) :
    s.change t (I.triple m) (I.read s m ε z).1 = (I.read t m ε z).1 :=
  s.change_read t (I.pos_triple hm) _

omit [Fintype κ] in
private lemma read_const_aux (x : V d) : s.readQ (I.triple m) (fun _ => x) = 0 := by
  rw [Triple.Split.readQ_apply,
    Mode.read_const _ (I.pos_triple hm), Mode.read_const _ (I.pos_triple hm)]
  rfl

lemma read_galilean (w) (z : Phase ι d) :
    I.read s m ε (galilean w z) = I.read s m ε z := by
  rw [show galilean w z = z + ((fun _ => w.1, fun _ => w.2) : Phase ι d) from rfl]
  rw [map_add, add_eq_left, read_apply, Triple.Split.read_apply]
  have hl (x : V d) : I.lump m (fun _ => x) = fun _ => x := by
    refine funext ((I.forall_site_iff _).mpr ⟨?_, fun j => I.lump_station ..⟩)
    rw [lump_visit]
    exact (I.pos_triple hm).cm_const x
  refine Prod.ext (Prod.ext (I.read_const_aux s hm w.1) (I.read_const_aux s hm w.2))
    (Y.ext_leaf (fun j => ?_) (fun j => ?_))
  · simp only [Y.gap_ofPhase, hl, Pi.smul_apply, sub_self, Prod.snd_zero, map_zero]
  · simp only [Y.mom_some_ofPhase, hl, Mass.central_apply, (I.pos_site hm).cm_const,
      sub_self, smul_zero, Prod.snd_zero, map_zero]

/-! ### Inverse formulas -/

lemma cm_lump [Fintype ι] (q : Config ι d) : (I.site m).cm (I.lump m q) = m.cm q := by
  rw [Mass.cm_apply, I.sum_stations, Mass.cm_apply m, I.sum_bodies,
    total_site, site_visit, lump_visit, M, (I.pos_triple hm).smul_cm]
  simp only [site_station, lump_station, sub_apply, triple_apply]

section

omit [Fintype κ]
variable (q : Triple.Q d) (y : Config (Option κ) d)

omit hm in
private lemma sub_mix :
    I.sub (I.insert (s.writeQ (I.triple m) q) + I.spread y) =
      s.writeQ (I.triple m) q + fun _ => y I.visit :=
  funext fun _ => by rw [sub_apply, Pi.add_apply, insert_body, spread_body]; rfl

private lemma read_mix :
    s.readQ (I.triple m) (I.sub (I.insert (s.writeQ (I.triple m) q) + I.spread y)) = q := by
  rw [sub_mix, map_add, I.read_const_aux s hm, s.readQ_writeQ (I.pos_triple hm), add_zero]

private lemma lump_mix :
    I.lump m (I.insert (s.writeQ (I.triple m) q) + I.spread y) = y := by
  refine funext ((I.forall_site_iff _).mpr ⟨?_, fun j => ?_⟩)
  · rw [lump_visit, sub_mix, map_add, s.cm_writeQ (I.pos_triple hm), zero_add,
      (I.pos_triple hm).cm_const]
  · rw [lump_station, Pi.add_apply, insert_ext, spread_ext, zero_add]

end

lemma lump_write_fst (x : Triple.Pt d × Y κ d) :
    I.lump m (I.write s m ε x).1 = ε⁻¹ • Y.pos (I.site m) x.2 := by
  rw [write_apply, ← map_smul]; exact I.lump_mix s hm ..

lemma lump_write_snd (x : Triple.Pt d × Y κ d) :
    I.lump m (I.write s m ε x).2 = Y.vel (I.site m) x.2 :=
  I.lump_mix s hm ..

lemma com_write [Fintype ι] (x : Triple.Pt d × Y κ d) : m.com (I.write s m ε x) = 0 := by
  rw [Mass.com_apply, ← I.cm_lump hm, ← I.cm_lump hm, I.lump_write_fst s hm, I.lump_write_snd s hm,
    map_smul, Y.cm_pos (I.pos_site hm), Y.cm_vel (I.pos_site hm), smul_zero, smul_zero]
  rfl

variable {ε} (hε : ε ≠ 0)
include hε

lemma read_write (x : Triple.Pt d × Y κ d) :
    I.read s m ε (I.write s m ε x) = x := by
  rw [read_apply, I.lump_write_fst s hm, I.lump_write_snd s hm, smul_inv_smul₀ hε,
    ← Y.phase_apply, Y.ofPhase_phase (I.pos_site hm), write_apply, ← map_smul]
  exact Prod.ext (Prod.ext (I.read_mix s hm ..) (I.read_mix s hm ..)) rfl

lemma read_write_change (x : Triple.Pt d × Y κ d) :
    I.read t m ε (I.write s m ε x) = (s.change t (I.triple m) x.1, x.2) := by
  rw [← I.write_change s t hm ε x.1 x.2, I.read_write t hm hε]

variable [Fintype ι]

lemma write_read (z : Phase ι d) :
    I.write s m ε (I.read s m ε z) = m.centralPhase z := by
  have h (q : Config ι d) :
      I.insert ((I.triple m).central (I.sub q)) + I.spread ((I.site m).central (I.lump m q)) =
        m.central q := by
    refine funext ((I.forall_iff _).mpr ⟨fun a => ?_, fun j => ?_⟩)
    · rw [Pi.add_apply, insert_body, spread_body, Mass.central_apply, Mass.central_apply,
        I.cm_lump hm, lump_visit, sub_add_sub_cancel]
      rfl
    · rw [Pi.add_apply, insert_ext, zero_add, spread_ext, Mass.central_apply, I.cm_lump hm,
        lump_station, Mass.central_apply]
  simp only [read_apply, write_apply, Triple.Split.read_apply,
    s.writeQ_readQ (I.pos_triple hm), Y.pos_ofPhase (I.pos_site hm),
    Y.vel_ofPhase (I.pos_site hm), map_smul, inv_smul_smul₀ hε, h]
  rfl

lemma write_read_centered {z : Phase ι d} (hz : m.com z = 0) :
    I.write s m ε (I.read s m ε z) = z := by
  have : Nonempty ι := ⟨I.body 0⟩
  rw [I.write_read s hm hε, hm.centralPhase_of_com_zero hz]

end

/-! ### Invariants -/

section

variable [Fintype ι] {m} (hm : m.Pos) (ε : ℝ)
include hm

private lemma form_mix {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : V d →L[ℝ] V d →L[ℝ] G) (q r : Triple.Q d) (x y : Config (Option κ) d) :
    m.form B
      (I.insert (s.writeQ (I.triple m) q) + I.spread x)
      (I.insert (s.writeQ (I.triple m) r) + I.spread y) =
    (I.triple m).form B (s.writeQ (I.triple m) q) (s.writeQ (I.triple m) r) +
    (I.site m).form B x y := by
  have split (a b : Config ι d) : m.form B a b =
      (I.triple m).form B (I.sub a) (I.sub b) +
      ∑ j, m (I.ext j) • B (a (I.ext j)) (b (I.ext j)) := by
    rw [Mass.form_apply, I.sum_bodies, Mass.form_apply]
    rfl
  have hp := I.pos_triple hm
  rw [split, hp.form_split]
  simp only [← s.writeQ_readQ hp, read_mix I s hm, ← lump_visit, lump_mix I s hm]
  rw [(I.site m).form_apply, I.sum_stations]
  simp only [site_visit, site_station, Pi.add_apply, insert_ext, spread_ext, zero_add, M, add_assoc]

lemma K_write (x : Triple.Pt d × Y κ d) :
    m.K (I.write s m ε x).2 = Triple.K x.1.2 + Y.kinetic (I.site m) x.2 := by
  rw [← s.K_writeQ (I.pos_triple hm), write_apply]
  unfold Y.kinetic Mass.K Mass.inertia Mass.pairing
  rw [I.form_mix s hm, add_div]

lemma J_write (x : Triple.Pt d × Y κ d) :
    m.J (I.write s m ε x) = Triple.J x.1 + ε⁻¹ • Y.angular x.2 := by
  rw [← s.J_write (I.pos_triple hm), ← Y.J_phase (I.pos_site hm), write_apply, ← map_smul]
  unfold Mass.J
  rw [I.form_mix s hm, map_smul, smul_apply]
  rfl

lemma pairing_write (x z : Triple.Pt d × Y κ d) :
    m.pairing (I.write s m ε x).1 (I.write s m ε z).2 =
      Triple.pairing d x.1.1 z.1.2 +
      ε⁻¹ * ∑ i : κ, ⟪Y.gap (some i) x.2, Y.leafMom i z.2⟫ := by
  have he := Y.pairing_eq (I.pos_site hm) x.2 z.2
  rw [Y.pairing_apply] at he
  change ∑ i, ⟪Y.gap (some i) x.2, Y.leafMom i z.2⟫ = _ at he
  rw [write_apply, write_apply, ← map_smul, he, ← s.pairing_writeQ (I.pos_triple hm)]
  unfold Mass.pairing
  rw [I.form_mix s hm, map_smul, smul_apply, smul_eq_mul]

lemma symp_write (x z : Triple.Pt d × Y κ d) :
    m.symp d (I.write s m ε x) (I.write s m ε z) = stickForm κ d ε x z := by
  rw [Mass.symp_apply, I.pairing_write s hm, I.pairing_write s hm, stickForm,
    Symp.prodForm_apply, Triple.form_apply, smul_apply,
    smul_apply, smul_eq_mul, Y.omega_pairing,
    Y.pairing_apply, Y.pairing_apply]
  simp only [Y.mom]
  ring

end

/-! ### Potentials -/

section

variable (ε : ℝ) (x : Triple.Pt d × Y κ d)

lemma diff_body (a b) :
    (I.write s m ε x).1 (I.body a) - (I.write s m ε x).1 (I.body b) =
      s.writeQ (I.triple m) x.1.1 a - s.writeQ (I.triple m) x.1.1 b := by
  simp only [write_apply, Pi.add_apply, Pi.smul_apply, insert_body, spread_body,
    add_sub_add_right_eq_sub]

lemma diff_ext (i j) :
    (I.write s m ε x).1 (I.ext i) - (I.write s m ε x).1 (I.ext j) =
      ε⁻¹ • (Y.gap (I.station (some i)) x.2 - Y.gap (I.station (some j)) x.2) := by
  simp only [write_apply, Pi.add_apply, Pi.smul_apply, insert_ext, spread_ext,
    zero_add, ← smul_sub, Y.pos_sub]

lemma diff_cross (hε : ε ≠ 0) (j a) :
    (I.write s m ε x).1 (I.ext j) - (I.write s m ε x).1 (I.body a) =
      ε⁻¹ • (I.D j x.2 - ε • s.writeQ (I.triple m) x.1.1 a) := by
  rw [D, _root_.sub_apply, ← Y.pos_sub (I.site m)]
  simp only [write_apply, Pi.add_apply, Pi.smul_apply, insert_ext, insert_body, spread_ext,
    spread_body]
  vector [hε]

end

private lemma U_split [Fintype ι] [Fintype α]
    (B : α → ι) (E : κ → ι)
    (hs : ∀ f : ι → ℝ, ∑ i, f i = (∑ a, f (B a)) + ∑ j, f (E j))
    (q : Config ι d) :
    m.U q =
      (∑ a, ∑ b, m (B a) * m (B b) / ‖q (B a) - q (B b)‖) / 2 +
      (∑ i, ∑ j, m (E i) * m (E j) / ‖q (E i) - q (E j)‖) / 2 +
      ∑ j, m (E j) * ∑ a, m (B a) / ‖q (E j) - q (B a)‖ := by
  have cross :
      (∑ a, ∑ j, m (B a) * m (E j) / ‖q (B a) - q (E j)‖) =
      ∑ j, ∑ a, m (E j) * m (B a) / ‖q (E j) - q (B a)‖ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by
      rw [norm_sub_rev, mul_comm]
  simp only [Mass.U, hs, Finset.sum_add_distrib, cross, Finset.mul_sum, ← mul_div_assoc]
  ring

private lemma U_write_aux [Fintype ι] {ε : ℝ} (hε : 0 < ε)
    (x : Triple.Pt d × Y κ d) :
    m.U (I.write s m ε x).1 =
      (I.triple m).U (s.writeQ (I.triple m) x.1.1) +
      ε * (Y.potential (I.site m) x.2 -
        I.R m (ε • 1) (s.writeQ (I.triple m) x.1.1) x.2) := by
  have hs (f : Option κ → ℝ) : ∑ i, f i =
      (∑ _ : Unit, f I.visit) + ∑ j, f (I.station (some j)) := by
    simpa using I.sum_stations f
  rw [U_split m I.body I.ext (I.sum_bodies), Mass.U, Y.potential,
    U_split (I.site m) (fun _ : Unit => I.visit) (fun j => I.station (some j)) hs]
  have hs' (a : ℝ) (v : V d) : a / ‖ε⁻¹ • v‖ = ε * (a / ‖v‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    vector
  simp only [diff_body, diff_ext, diff_cross _ _ _ _ _ hε.ne', hs', Fintype.sum_unique,
    site_visit, site_station, sub_self, norm_zero, div_zero, R, smul_apply,
    one_apply_eq_self, D, _root_.sub_apply, triple_apply,
    mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_left_comm _ ε]
  vector

section

variable [Fintype ι] {m} (hm : m.Pos)
include hm

lemma H_write {ε : ℝ} (hε : 0 < ε) (x : Triple.Pt d × Y κ d) :
    m.H (I.write s m ε x) =
      s.H (I.triple m) x.1 + I.Ho m ε x.2 +
      ε * I.R m (ε • 1) (s.writeQ (I.triple m) x.1.1) x.2 := by
  rw [Mass.H, I.K_write s hm, I.U_write_aux s m hε, s.U_writeQ (I.pos_triple hm),
    Triple.Split.H, Ho, Y.H]
  ring

end

/-! ### Clearance and tidal potential -/

variable {y : Y κ d} {q : Config (Fin 3) d} {U : V d →L[ℝ] V d}

/-- Under clearance, if two distinct particles coincide in the written configuration
then they both belong to the triple. -/
lemma collision_internal {ε : ℝ} (hε : ε ≠ 0) {x : Triple.Pt d × Y κ d}
    (hc : I.Clear (ε • 1) (s.writeQ (I.triple m) x.1.1) x.2)
    ⦃i k⦄ (hne : i ≠ k)
    (he : (I.write s m ε x).1 i = (I.write s m ε x).1 k) :
    i ∈ Set.range I.body := by
  revert i
  refine (I.forall_iff _).mpr ⟨fun a _ _ => ⟨a, rfl⟩, fun j => ?_⟩
  revert k
  refine (I.forall_iff _).mpr ⟨fun a _ he => ?_, fun k hne he => ?_⟩
  · rw [← sub_eq_zero, I.diff_cross s m ε x hε, smul_eq_zero_iff_right (inv_ne_zero hε)] at he
    exact (hc.2 j a he).elim
  · rw [← sub_eq_zero, diff_ext, smul_eq_zero_iff_right (inv_ne_zero hε), sub_eq_zero] at he
    exact (hne (congrArg I.ext (Option.some.inj (I.station.injective (hc.1 he))))).elim

lemma write_mem_ordinary {m} (hm : Mass.Pos m) {ε : ℝ} (hε : ε ≠ 0)
    {x : Triple.Pt d × Y κ d} (hy : x.2 ∈ Y.dom κ d) :
    I.write s m ε x ∈ ordinary ↔
      x.1 ∈ s.dom (I.triple m) ∧ I.Clear (ε • 1) (s.writeQ (I.triple m) x.1.1) x.2 := by
  rw [Triple.Split.mem_dom, ← s.writeQ_mem_regularConfig (I.pos_triple hm)]
  constructor
  · intro h
    refine ⟨?_, hy, fun j a he => I.body_ne_ext a j (h ?_).symm⟩
    · intro a b he
      rw [← sub_eq_zero, ← I.diff_body s m ε x, sub_eq_zero] at he
      exact I.body_injective (h he)
    · rw [← sub_eq_zero, I.diff_cross s m ε x hε, smul_eq_zero_iff_right (inv_ne_zero hε)]
      exact he
  · rintro ⟨hd, hc⟩ i j he
    by_contra hij
    obtain ⟨a, rfl⟩ := I.collision_internal s m hε hc hij he
    obtain ⟨b, rfl⟩ := I.collision_internal s m hε hc (Ne.symm hij) he.symm
    rw [← sub_eq_zero, diff_body, sub_eq_zero] at he
    exact hij (congrArg I.body (hd he))

lemma isOpen_clear :
    IsOpen {p : (V d →L[ℝ] V d) × Config (Fin 3) d × Y κ d | I.Clear p.1 p.2.1 p.2.2} := by
  unfold Clear
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (Y.isOpen_dom.preimage (continuous_snd.comp continuous_snd)).inter
    (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun a =>
      isOpen_ne_fun (by fun_prop) continuous_const)

omit [Fintype κ] in
lemma D_ne_zero (hy : y ∈ Y.dom κ d) (j : κ) : I.D j y ≠ 0 :=
  sub_ne_zero.mpr (Function.Injective.ne hy (I.station_ne_visit j))

omit [Fintype κ] in
lemma clear_zero : I.Clear 0 q y ↔ y ∈ Y.dom κ d := by
  simp only [Clear, zero_apply, sub_zero, and_iff_left_iff_imp]
  exact fun hy j _ => I.D_ne_zero hy j

lemma R_zero (q) (y : Y κ d) : I.R m 0 q y = 0 := by
  simp only [R, zero_apply, sub_zero, ← Finset.sum_div, M, Mass.total, Mass.weight,
    sub_self, mul_zero, Finset.sum_const_zero]

section

variable {L S U' : V d →L[ℝ] V d} (hS : ∀ v, ‖S v‖ = ‖v‖)
variable (hU : ∀ v, U' (L v) = S (U v))
include hS hU

lemma clear_act :
    I.Clear U' (rotateConfig L q) (Y.act S y) ↔ I.Clear U q y := by
  have hin : Function.Injective S := (AddMonoidHomClass.isometry_of_norm _ hS).injective
  have hr (a) : rotateConfig L q a = L (q a) := rfl
  simp only [Clear, Y.act_mem_dom hin, D, _root_.sub_apply, Y.gap_act, hr, hU,
    ← map_sub, ne_eq, map_eq_zero_iff S hin]

lemma R_act (q) (y) :
    I.R m U' (rotateConfig L q) (Y.act S y) = I.R m U q y := by
  have hr (a) : rotateConfig L q a = L (q a) := rfl
  simp only [R, D, _root_.sub_apply, Y.gap_act, hr, hU, ← map_sub, hS]

end

lemma clear_scale {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    I.Clear U (a • q) (Y.scale a b y) ↔ I.Clear U q y := by
  simp only [Clear, Y.scale_mem_dom ha, D, _root_.sub_apply, Y.gap_scale, Pi.smul_apply,
    map_smul, ← smul_sub, ne_eq, smul_eq_zero_iff_right ha]

lemma R_scale (a b : ℝ) (U : V d →L[ℝ] V d) (q) (y) :
    I.R m U (a • q) (Y.scale a b y) = |a|⁻¹ * I.R m U q y := by
  have hs (r t : ℝ) : r / (|a| * t) = |a|⁻¹ * (r / t) := by vector
  simp only [R, D, _root_.sub_apply, Y.gap_scale, Pi.smul_apply, map_smul, ← smul_sub,
    norm_smul, Real.norm_eq_abs, hs, ← Finset.mul_sum, ← mul_sub, mul_left_comm _ |a|⁻¹]

/-! ### NC -/

variable [Fintype ι]

omit [Fintype κ] in
lemma ncAt_triple : NCAt I.triple m := NCAt.pi fun a => NCAt.id.apply (I.body a)

omit [Fintype κ] in
lemma ncAt_M : NCAt I.M m := (I.ncAt_triple m).mass_total

omit [Fintype κ] in
lemma ncAt_units (c : ℝ) : NCAt (fun p : Mass ι × ℝ => I.units p.1 p.2) (m, c) := by
  unfold units; nc [I.ncAt_M m]

lemma ncAt_site : NCAt I.site m := by
  refine NCAt.pi ((I.forall_site_iff _).mpr ⟨?_, fun j => ?_⟩)
  · simp only [site_visit]
    exact I.ncAt_M m
  · simp only [site_station]
    nc

omit [Fintype κ] in
lemma ncConst_sub (d : ℕ) : NCConst (I.sub (d := d)) := by
  intro k c
  exact RunsR.clm fun _ hx => RunsR.pi fun a => hx.apply (I.body a)

omit [Fintype κ] in
lemma ncConst_insert (d : ℕ) : NCConst (I.insert (d := d)) := by
  intro k c
  refine RunsR.clm fun x hx => RunsR.pi ((I.forall_iff _).mpr ⟨fun a => ?_, fun j => ?_⟩)
  · simp only [insert_body]; nc
  · simp only [insert_ext]; nc

lemma ncConst_spread (d : ℕ) : NCConst (I.spread (d := d)) := by
  intro k c
  refine RunsR.clm fun x hx => RunsR.pi ((I.forall_iff _).mpr ⟨fun a => ?_, fun j => ?_⟩)
  · simp only [spread_body]; nc
  · simp only [spread_ext]; nc

omit [Fintype ι] in
lemma ncConst_D (d : ℕ) (j : κ) : NCConst (I.D j (d := d)) := by
  refine NCAt.of_const (x := (0 : ℝ)) (NCAt.clm fun y hy => ?_)
  simp only [D, _root_.sub_apply]
  nc

lemma ncAt_R (hc : I.Clear U q y) :
    NCAt (fun p : Mass ι × (V d →L[ℝ] V d) × Config (Fin 3) d × Y κ d =>
      I.R p.1 p.2.1 p.2.2.1 p.2.2.2) (m, U, q, y) := by
  refine NCAt.sum fun j _ => NCAt.mul (by nc) (NCAt.sub ?_ (NCAt.sum fun a _ => ?_))
  · have h := I.D_ne_zero hc.1 j
    nc [I.ncConst_D d j, I.ncAt_M m, norm_ne_zero_iff.mpr h]
  · have h := hc.2 j a
    nc [I.ncConst_D d j, I.ncAt_triple m, norm_ne_zero_iff.mpr h]

variable {m} (hm : m.Pos)
include hm

omit [Fintype κ] in
lemma ncAt_unitMass : NCAt I.unitMass m := by
  unfold unitMass; nc [I.ncAt_triple m, I.ncAt_M m, (I.M_pos hm).ne']

lemma ncAt_lump (d : ℕ) : NCAt (I.lump (d := d)) m := by
  refine NCAt.clm fun q hq => NCAt.pi ((I.forall_site_iff _).mpr ⟨?_, fun j => ?_⟩)
  · simp only [lump_visit]
    nc [I.ncAt_triple m, I.ncConst_sub d, (I.pos_triple hm).total_pos.ne']
  · simp only [lump_station]; nc

lemma ncAt_read (d : ℕ) (ε : ℝ) :
    NCAt (fun p : Mass ι × ℝ => I.read s p.1 p.2 (d := d)) (m, ε) := by
  refine NCAt.clm fun z hz => ?_
  simp only [read_apply]
  nc [I.ncAt_triple m, I.ncAt_site m, I.pos_site hm, I.ncAt_lump hm d, I.ncConst_sub d,
    s.ncAt_read (I.pos_triple hm) d]

omit hm in
private lemma nc_write {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
    {x : P} {f : P → Mass ι} {e : P → ℝ}
    (d : ℕ) (hf : NCAt f x) (hp : (f x).Pos) (he : NCAt (fun p => (e p)⁻¹) x) :
    NCAt (fun p => I.write s (f p) (e p) (d := d)) x := by
  refine NCAt.clm fun z hz => ?_
  simp only [write_apply]
  nc [I.ncAt_triple (f x), I.ncAt_site (f x), I.pos_site hp,
    s.ncAt_writeQ (I.pos_triple hp) d, I.ncConst_insert d, I.ncConst_spread d]

lemma ncAt_write (d : ℕ) {ε : ℝ} (hε : ε ≠ 0) :
    NCAt (fun p : Mass ι × ℝ => I.write s p.1 p.2 (d := d)) (m, ε) :=
  I.nc_write s d (.fst .id) hm (by nc)

lemma ncAt_write_zero (d : ℕ) : NCAt (fun m => I.write s m 0 (d := d)) m :=
  I.nc_write s d .id hm (by simp only [inv_zero]; nc)

lemma ncAt_Ho (ε : ℝ) (hy : y ∈ Y.dom κ d) :
    NCAt (fun p : Mass ι × ℝ × Y κ d => I.Ho p.1 p.2.1 p.2.2) (m, ε, y) := by
  unfold Ho; nc [I.ncAt_site m, I.pos_site hm]

end OAI.MathematicalPhysics.NewtonianGravity.StickIdx
