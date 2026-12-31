module

public import OAI.NumberTheory.Langlands.BlochKato.Active
public import OAI.NumberTheory.Langlands.BlochKato.Choir

/-!
# Warmed twin test

Harnessing a step flywheel.
-/

@[expose] public noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam EN Lab Mark Descent _root_.Filter _root_.Topology Assembly

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
  {C : Reel G} {k : ℕ} {B : Surface (C.G k)}
  {F : Fam B.D} [Scene F] [Gates F]
  {K : Kit F}
  {A U V : Lab finiteKit} {Y Z : ALab finiteKit}
  {p : Pulse (C.G k) (C.A k) Y Z}
  {ℓ : Nat.Primes} {D : ℕ → C.Encoder ℓ} {ρ : ℕ → ℝ} {L : ℝ} {i : Bool}

lemma Tone.Chime.wash {t : Tone Y.lab} (h : Chime Y t) :
    (t.product t).pull (backwash Y).coord = t.product t := by
  ext ⟨a, b⟩ ⟨c, d⟩
  change Y at a b c d
  change t.product t ((b:Y)-a, a) ((d:Y)-c, c) = _
  rw [h.product_at h, h.product_at h]
  have e : t (d-a) (d-c) = t c a := by
    simpa only [show (c:Y) + (d-c-a) = d-a by abel,
      show (a:Y) + (d-c-a) = d-c by abel] using h.trans c a (d-c-a)
  have e' : t (b-a) (d-a) = t b d := by simpa only [sub_eq_add_neg] using h.trans b d (-a)

  apply le_antisymm
  · refine max_le ((h.tri _ (d-a) _).trans ?_) (le_max_left ..)
    rw [e', e, h.symm c a, max_comm]
  · refine max_le (le_max_right ..) ?_
    rw [← e']
    refine (h.tri _ (d-c) _).trans ?_
    rw [h.symm (d-c), e, h.symm c a]

namespace Kit.Valid

variable [DeckAPI] (h : K.Valid)
include h

lemma split_parallel (a : Place (U.prod V))
    {u : Tone U} {v : Tone V} (hu : u.Good) (hv : v.Good) :
    ConeParallel (K.temp a (heater U V 1)) (K.temp a (heater U V (-1)))
      (K.temp a (u.product v)) := by
  refine ⟨h.cart.temp_heater_poles a, ?_⟩
  simp only [pairing, h.cart.temp_norm, h.cart.temp_dist, Tone.state_product _ hu hv, heater_state,
    dist_tens_zero_sq, dist_tens_sq, dist_self, dist_anchor_zero_sq, dist_anchor_sq]
  ring

lemma breath (a : Place A) (g : Piece A U) (r) :
    K.breathe a g r = K.temp (a.trans g.coord.toEquiv) (heater U g.rest r) := by
  rw [← h.cart.temp_pull a g.coord (heater_good r), Cart.temp,
    Tone.state_pull _ _ (heater_good r), heater_state]
  rfl

lemma breath_parallel (a b : Place Y.lab) (d)
    {t : Tone Y.lab} (ht : Tone.Chime Y t) :
    ConeParallel (K.breathe (a.prod b d) (backwash Y) 1)
      (K.breathe (a.prod b d) (backwash Y) (-1)) (K.temp a t + K.temp b t) := by
  erw [h.breath, h.breath, ← h.cart.temp_product a b d ht.good ht.good,
    ← ht.wash, h.cart.temp_pull (A := Y.lab.prod Y.lab) _ (backwash Y).coord
      (ht.good.product ht.good)]
  exact h.split_parallel _ ht.good ht.good

end Kit.Valid

namespace Kit

def Dais.spur (b : Dais Y Z) : Spur Y.lab Z.lab :=
  ⟨b.y, b.z, b.d⟩

instance : Nonempty (Dais Y Z) := by
  let z : Place Z.lab := Classical.ofNonempty
  obtain ⟨y, d⟩ := Place.exists_disjoint Y.lab (.of_finite z.finite)
  exact ⟨⟨y, z, d⟩⟩

def slidePerm (p : Pulse (C.G k) (C.A k) Y Z) (j : C.A k)
    (y : Y.lab) : Equiv.Perm Z.lab :=
  Equiv.addRight (p.read j y)

lemma dais_turn (b : Dais Y Z) (x : Score2 K.Ext) (j) :
    b.gate p j • x = b.spur.turned K x (.swivelPin (slidePerm p j)) 1 := by
  rw [Spur.turned, ← Score2.dilate_eq, one_dilate]
  rfl

lemma swivel_mask (j) :
    swivel (slidePerm p j) 1 = p.mask.tone j := by
  unfold swivel Pulse.tone
  congr 1
  funext a
  exact add_comm (a.2:Z) (p.read j a.1)

namespace Valid

variable [DeckAPI] (h : K.Valid)

include h

lemma hum_eq (b : Dais Y Z) (t) :
    K.hum b t = K.motor b.spur.q t :=
  (h.cart.motor_line b.z t).symm

lemma carry_eq (b : Dais Y Z) :
    K.carry p b = K.temp b.place ∘ p.mask.tone := by
  funext j
  rw [carry, dais_turn, h.hum_eq, h.turned_motor _ _ zero_le_one, swivel_mask]
  rfl

variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
  [Fintype B.Bad] [F.Sound] [UnfoldAPI]

lemma muffled (T : K.Tandem) (b : Dais Y Z) (a : Place A) (d) (z) :
    K.Muffled p b a d i z := by
  intro q t w hw
  rw [h.hum_eq, h.hum_eq] at t
  simp_rw [dais_turn]
  exact h.turned_ceiling T a b.spur d t z hw (fun j => .swivelPin (slidePerm p j))
    (fun _ => zero_le_one)

omit [UnfoldAPI] in
lemma ringout_face (b : Dais Y Z) (r : Pitched B (groove p)) :
    K.ringout p b = K.engine.face p.age Z.lab := by
  let v := Tone.full Z.lab 1
  let f := groove p
  let d j := B.rel (f j)
  have g : Script.Good d (0 : C.A k → Tone Y.lab) :=
    r.tray_good fun _ => Tone.good_zero
  have e := h.supply.solo g (v := v) (Tone.good_full _ _) 0
    (c := fun _ => 1) (fun _ => zero_le_one)
  have em : K.engine.line d (0 : C.A k → Tone Y.lab) 0 = 0 := by
    rw [Engine.line, Script.chart_blank]; exact h.supply.pay_zero Y.lab
  have sum : ∑ j, d j = B.rel p.age := by
    unfold d f groove; rw [← map_sum, Stencil.sum_texture]
  simp only [one_smul, sum, em, zero_add] at e
  rw [show K.engine.remote.tens (0 : K.engine.remote.Refs Y.lab) (A' := Z.lab) 0 = 0
      from K.engine.remote.padRef_zero ..,
    h.line_price (A := Y.lab.prod Z.lab) b.spur.place
      (g.pairing (g.like fun _ => Tone.good_full Z.lab 1))] at e
  rw [ringout, h.hum_eq, h.cart.motor_right b.spur.p _ b.spur.d, h.face_motor b.z,
    mul_comm, Cart.motor, h.cart.temp_norm]
  exact e

variable {W : K.remote.Tank i} {b : Dais Y Z}

omit [UnfoldAPI] in
lemma single_step (r : Pitched B (groove p)) (f : K.FlyTest W p b) :
    K.engine.face p.age Z.lab ≤
      K.engine.sing (groove p) p.mask.tone
        (K.remote.padRef (K.remote.fillSide i fun s => W.project s (W.fuel s Y)) Z.lab) := by
  rw [← h.ringout_face b r, h.sing_at b.place r (fun j => (p.mask.tone_chime j).good),
    ← h.carry_eq]
  exact f.projected

lemma twin_step (T : K.Tandem) (r : Pitched B (groove p)) (f : K.FlyTest W p b)
    {z : K.remote.Refs (Y.prod Z).lab} (hz : K.remote.OneSide i z)
    {t : ℝ} (ht : 0 ≤ t) :
    let u := p.mask.tone
    K.engine.sing (groove p) u z + K.engine.face p.age Z.lab ≤
      K.engine.sing (groove p) (fun j => (u j).product (u j))
        (W.returnTrip Y Z (backwash (Y.prod Z)) t z) := by
  intro u
  have hu j : (u j).Good := (p.mask.tone_chime j).good
  have ex (A : Lab finiteKit) := Place.exists_disjoint A (.of_finite b.place.finite)
  obtain ⟨a, d⟩ := ex (Y.prod Z).lab
  obtain ⟨_, pav, l⟩ := h.pave_temp (A := (Y.prod Z).lab) a hu

  rw [h.sing_at a r hu, h.sing_join a b.place d r hu hu, ← h.ringout_face b r,
    show K.temp b.place ∘ u = K.carry p b from (h.carry_eq b).symm]
  refine f.warmed hz (h.muffled T b a d z)
    (mem_closure_of_tendsto l (.of_forall pav)) _ ht ?_
  intro j
  rw [h.carry_eq]
  exact h.breath_parallel a b.place d (p.mask.tone_chime j)

end Valid
end Kit
end OAI.NumberTheory.Langlands.BlochKato

/-!
## Erasure

Final passage to all eligible pulses.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam EN Lab Mark Descent _root_.Filter _root_.Topology Assembly ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {K : Kit F}
  {A U V : Lab finiteKit}
  {ι : Type}

namespace Stencil

variable {L : Type} {S : Stencil G L} {f g : Age G}

lemma Slot.restrict (h : S.Slot f) (a : 0 ≤ g) (l : g ≤ f)
    (c : S.Coarse g) : S.Slot g :=
  ⟨a, c, Pitched.clip_short h.narrow a l,
    fun z w b d => h.same z w
      ((lt_of_le_of_ne (a z) b.symm).trans_le (l z)).ne'
      ((lt_of_le_of_ne (a w) d.symm).trans_le (l w)).ne'⟩

lemma Thickness.restrict {i T} (h : Thickness i f T) (l : g ≤ f) :
    Thickness i g T := by
  intro z
  refine le_trans ?_ (h z)
  split
  · exact mul_le_mul_of_nonneg_left (l z) (Age.u_pos z).le
  exact l z

lemma Coarse.tile (h : S.Coarse f) (j) : S.Coarse (f.mask (S.clopen j)) := by
  intro z w a b
  by_cases e : S.label w.2 = j
  · simp [Age.mask_apply, e, b.trans e, h z w a b]
  · have e' : S.label z.2 ≠ j := fun c => e (b.symm.trans c)
    simp [Age.mask_apply, e, e']

lemma sum_steps {g : L → Age G} (b : ∀ j, Steps (g j)) (t : Finset L) :
    Steps (∑ j ∈ t, g j) := by
  classical
  unfold Steps
  induction t using Finset.induction with
  | empty => simp
  | @insert j t a ih =>
    rw [Finset.sum_insert a, Age.sig_add]
    refine (Set.Finite.image2 (· + ·) (b j) ih).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, rfl⟩

lemma recover_tile [Fintype L] {g : L → Age G} (a : 0 ≤ g)
    (l : ∀ j, g j ≤ f.mask (S.clopen j)) (j) :
    (∑ i, g i).mask (S.clopen j) = g j := by
  ext z
  have e i (w : S.label z.2 ≠ i) : g i z = 0 :=
    le_antisymm ((l i z).trans_eq (show f.mask (S.clopen i) z = 0 by simp [Age.mask_apply, w])) (a i z)
  rw [Age.mask_apply]
  by_cases h : S.label z.2 = j
  · rw [Set.indicator_of_mem (by exact h), Age.sum_apply, Finset.sum_eq_single j]
    · exact fun i _ ij => e i (by rw [h];exact ij.symm)
    · simp
  rw [Set.indicator_of_notMem (by exact h), e j h]

end Stencil
end OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam EN Lab Mark Descent _root_.Filter _root_.Topology Assembly

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
  {C : Reel G} {k : ℕ} {B : Surface (C.G k)}
  {F : Fam B.D} [Scene F] [Gates F]
  {K : Kit F}
  {A U V : Lab finiteKit} {Y Z : ALab finiteKit}
  {p : Pulse (C.G k) (C.A k) Y Z}
  {ℓ : Nat.Primes} {D : ℕ → C.Encoder ℓ} {ρ : ℕ → ℝ} {L : ℝ} {i : Bool}

open Kit

namespace Pulse

def retime (p : Pulse (C.G k) (C.A k) Y Z) (f : Age (C.G k)) :
    Pulse (C.G k) (C.A k) Y Z := ⟨f, p.read⟩

lemma Eligible.stairs {D : C.Encoder ℓ} (e : p.Eligible D i L) (m : B.score.Sound) :
    ∃ f, Stairs B (groove p) (fun n => groove (p.retime (f n))) ∧
      B.score.Converges f p.age ∧
      ∀ n, Steps (f n) ∧ (p.retime (f n)).Eligible D i L := by
  let S := C.stencil k
  have a : Pitched B (groove p) := S.pitched B e.slot.nonneg e.slot.narrow
  obtain ⟨g, s, c⟩ := a.stairs e.slot.coarse.tile m
  have z : ∑ j, groove p j = p.age := S.sum_texture _
  refine ⟨fun n => ∑ j, g n j, ?_, ?_, fun n => ?_⟩

  · rw [show (fun n => groove (p.retime (∑ j, g n j))) = g from
      funext fun n => funext (Stencil.recover_tile (S := S) (f := p.age) (s.nonneg n) (s.le n))]
    exact s
  · simpa [z] using s.sum_converges (fun _ => 1) Finset.univ
  · have l : ∑ j, g n j ≤ p.age := (Finset.sum_le_sum (fun j _ => s.le n j)).trans_eq z
    refine ⟨Stencil.sum_steps (s.steps n) _,
      e.slot.restrict (Finset.sum_nonneg (fun j _ => s.nonneg n j)) l ?_,
      e.thickness.restrict l, e.realizes, e.free⟩
    intro z w a b
    simp only [retime, Age.sum_apply]
    exact Finset.sum_congr rfl fun j _ => c n j z w a b

end Pulse

namespace Kit.Valid

variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
  [Fintype B.Bad] [F.Sound] [UnfoldAPI]

theorem refuel_proof [DeckAPI] (h : K.Valid) (T : K.Tandem)
    {W : K.remote.Tank i} (f : K.Flywheel D ρ L W) :
    K.engine.Refuels D ρ L W where
  single := by
    intro Y Z a b N p e
    obtain ⟨_, s, l, r⟩ := e.stairs h.cart.score
    let z := K.remote.padRef (K.remote.fillSide i fun s => W.project s (W.fuel s Y)) Z.lab
    exact le_of_tendsto_of_tendsto' (K.engine.face_limit l Z.lab)
      (h.sing_limit s (fun j => (p.mask.tone_chime j).good) z) fun n =>
        h.single_step (s.tread n)
          (f a b (r n).2 (r n).1 Classical.ofNonempty)
  twin := by
    intro Y Z a b N p e z hz t ht m
    obtain ⟨_, s, l, r⟩ := e.stairs h.cart.score
    have g j := (p.mask.tone_chime j).good
    have k := s.pitched.tray_good g
    let v := K.remote.padRef z Z.lab
    let w := W.returnTrip Y Z (backwash (Y.prod Z)) t v
    rw [show m.product m = _ from Script.product_chart k k]
    exact le_of_tendsto_of_tendsto'
      ((h.sing_limit s g v).add (K.engine.face_limit l Z.lab))
      (h.sing_limit s (fun j => (g j).product (g j)) w) fun n =>
        h.twin_step T (s.tread n)
          (f a b (r n).2 (r n).1 Classical.ofNonempty)
          (hz.pad Z.lab) ht

end Kit.Valid

theorem Kit.erase_api [DeckAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
    [UnfoldAPI] : EraseAPI where
  result := by
    intro G _ _ _ C k B F _ _ K h _ t
    let := h.cart.sound
    exact ⟨h.insertion_proof t, fun f => h.refuel_proof t f⟩

end OAI.NumberTheory.Langlands.BlochKato
