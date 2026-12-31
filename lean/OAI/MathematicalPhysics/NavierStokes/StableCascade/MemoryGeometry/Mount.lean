module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.House
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Studio


open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.MemoryGeometry

open Analysis.AsymptoticField
open ResponseSwitch (Phase)
open LocalizedVorticity Book PacketExpression

/-!
## Travel roster: initial placement

Use three separate houses, with marker books in 0,1 and backups in
2. Markers placed exactly at supplied plank coordinates; backups
placed by stacking. Start on a coarser pitch, to allow switching grids
under deformation. The same coarse-pitch grid gives a scan code.
-/

open Crew (Worker)

namespace Manifest

variable {d : Dim}

/-- Center index of a crew on side trip. -/
abbrev house (c : Worker .late) : Fin 3 := c.val.side

abbrev first : Worker .late := Crew.Player.mic.worker

theorem house_first : house first = 0 := rfl

theorem house_other {c : Worker .late} (h : c ≠ first) : house c = 2 := by
  rcases c with ⟨c, _, hbusy⟩
  cases c
  case mic => exact (h rfl).elim
  case sign => exact (hbusy rfl).elim
  all_goals rfl

theorem house_ne_one (c : Worker .late) : house c ≠ 1 := by
  by_cases h : c = first
  · rw [h, house_first]; decide
  · rw [house_other h]; decide

abbrev residue (a : Book.Site) : Fin 3 :=
  Fin.ofNat 3 ((a 0 % 3).toNat)

abbrev atRoll (c : Worker .late) (i : d.cell c) : d.Cargo .late := ⟨c, i⟩

/-- Packing at pre-deformation scale. -/
structure Crimp (x : Root) (D : Deck d) (stuff : d.Cargo .late → R3) : Prop where
  roll (c : Worker .late) : Woven (x.coarse x.Em) 0 (D.roll c.val) (stuff ∘ atRoll c)
  distinct {i j : d.Cargo .late} : house i.1 = house j.1 → stuff i = stuff j → i = j

abbrev content (x : Root) (cargo : d.Cargo .late → R3) (i : d.Cargo .late) :=
  x.content (house i.1) (cargo i)

variable (m : Manifest d) (x : Root) (D : Deck d)

abbrev stuff := content x (m.label .late ∘ Sum.inr)

abbrev foil (t : Fin 3) (i : d.J) :=
  x.content 1 (m.label .late (d.sign t i))

/-- Non-sign departure content about house offsets from recipient. -/
abbrev send (i : d.Cargo .late) :=
  m.start x .late (.inr i)

/-- Labels in the sites; placements for each bundle; also scan code
on the coarse lattice at Side departure. -/
structure Stowed : Prop where
  site (p) (j : d.Port p) : x.Site (d.box j) (m.label p j)
  cargo : Crimp x D (m.stuff x)
  signs (t : Fin 3) : Woven (x.coarse x.Em) (x.offsetM (t.val + 1))
    (.singleton D.con.J) (m.foil x t)
  direct : Woven (x.g x.Eo) 0 (D.port .early) (m.label .early)
  code (i a) :
    m.send x i = x.recipient + x.δ 0 + readAt (x.coarse x.Em) a →
      m.scan i = residue a

variable [x.Tuned] [x.Grain]

/-- Pack **as if** the backup house were to take all non-sign Side cargo. -/
private theorem backup (q : x.Quota d) :
    ∃ b : d.Cargo .late → R3, (∀ i, x.Side 2 (b i)) ∧
      Woven (x.coarse x.Em) 0 (D.cargo .late) (x.content 2 ∘ b) := by
  obtain ⟨v, hv, hv'⟩ := Stack.station .ord _ (q.cargo D .late) (by weave []) 0
  choose b hb he using fun i => x.stow (v i) (by simpa using hv' i)
  refine ⟨b, hb, ?_⟩
  rw [show x.content 2 ∘ b = v from funext he]
  exact hv.finer dyad_finer

set_option backward.isDefEq.respectTransparency false in
/-- Use this packing but assign Mic to the Mic house
and use the supplied positions for it. -/
private theorem cargo (q : x.Quota d) (mic : d.Y → R3) (mic_ok : ∀ i, x.Side 0 (mic i))
    (hw : Woven (x.coarse x.Em) 0 (.singleton D.con.Y) (x.content 0 ∘ mic)) :
    ∃ b : d.Cargo .late → R3, (∀ i, x.Side (house i.1) (b i)) ∧
      Crimp x D (content x b) ∧ ∀ i, b (d.receiver i) = mic i := by
  obtain ⟨v, hv, hb⟩ := backup x D q
  let row := Function.update (fun (c : Worker .late) => v ∘ atRoll c) first mic
  let b (i : d.Cargo .late) := row i.1 i.2
  have self (i) : b ⟨first, i⟩ = mic i := by simp [b, row]
  have other {c} (h : c ≠ first) (i) : b ⟨c, i⟩ = v ⟨c, i⟩ :=
    by simp [b, row, h]
  have rest {c} (h : c ≠ first) (i) : content x b ⟨c, i⟩ = x.content 2 (v ⟨c, i⟩) := by
    change x.content (house c) _ = _
    rw [house_other h, other h]
  have rolls (c : Worker .late) : Woven (x.coarse x.Em) 0 (D.roll c)
      (content x b ∘ atRoll c) := by
    by_cases h : c = first
    · subst c
      rw [show content x b ∘ atRoll first = x.content 0 ∘ mic from
        funext fun i => congrArg _ (self i)]
      exact hw
    · rw [show content x b ∘ atRoll c = (x.content 2 ∘ v) ∘ atRoll c from funext (rest h)]
      exact hb.branch c

  refine ⟨b, ?_, ⟨rolls, ?_⟩, self⟩
  · rintro ⟨c, i⟩
    change x.Side (house c) _
    by_cases h : c = first
    · subst c; rw [self]; exact mic_ok _
    · rw [house_other h, other h]; exact hv _
  · rintro ⟨c, i⟩ ⟨c', j⟩ hh he
    change house c = house c' at hh
    rcases eq_or_ne c first with rfl | h <;> rcases eq_or_ne c' first with rfl | h'
    · exact congrArg _ ((rolls _).injective he)
    · rw [house_first, house_other h'] at hh; contradiction
    · rw [house_first, house_other h] at hh; contradiction
    · rw [rest h, rest h'] at he
      exact hb.injective he

omit [x.Tuned] [x.Grain] in
/-- Pick the residue of the coarse site, if provided. -/
private theorem colorist :
    ∃ f : R3 → Fin 3, ∀ p a,
      p = x.recipient + x.δ 0 + readAt (x.coarse x.Em) a → f p = residue a := by
  let key a := x.recipient + x.δ 0 + readAt (x.coarse x.Em) a
  have hk : Function.Injective key := fun _ _ h => readAt_inj (by weave) (add_left_cancel h)
  exact ⟨Function.extend key residue (fun _ => 0), fun p a he => by
    rw [show p = key a from he, hk.extend_apply]⟩

private def labels {d : Dim} (mic : Micro d)
    (b : d.Cargo .late → R3) (v : d.Port .early → R3) :
    (p : Phase) → d.Port p → R3
  | .late => Sum.elim (Function.uncurry mic.sign) b
  | .early => v

abbrev useMic (a : d.Addresses) (mic : Micro d) : d.Addresses :=
  { a with y := mic.y.addr, j := mic.j.addr }

theorem stow (q : x.Quota d) (a : d.Addresses) (mic : Micro d) (h : Micro.Ready x mic) :
    ∃ m : Manifest d, m.Drawn mic ∧ m.Stowed x (useMic a mic).deck := by
  let D := (useMic a mic).deck
  have pin (i) : x.content 0 (mic.mic i) = readAt (x.coarse x.Em) (mic.y.site i) := by
    ext; exact h.mic_place i _
  obtain ⟨b, bs, hb, bm⟩ := cargo x D q _ h.mic (.base (by weave []) _ h.y fun i =>
    (pin i).trans (zero_add _).symm)

  obtain ⟨v, hv, vr⟩ := Stack.station .ord _ (q.port D .early) (by weave []) 0
  obtain ⟨f, hf⟩ := colorist x
  let m : Manifest d := ⟨labels mic b v, fun i => f (x.start (some (house i.1)) (b i))⟩
  refine ⟨m, ⟨bm, ?_, fun _ _ => rfl⟩, ?_, hb, ?_, ?_, fun _ => hf _⟩
  · intro i
    refine hf _ (mic.y.site i) ?_
    rw [bm]
    change _ + x.content 0 (mic.mic i) = _
    rw [pin]
    rfl
  · rintro (_ | _) j
    · rcases j with (⟨t, i⟩ | j)
      · exact h.sign _ _
      · exact bs _
    · have : ‖v j‖ ≤ x.Eo⁻¹ := by simpa using vr j
      exact this.trans (by weave [])
  · intro t
    refine .base (by weave []) _ h.j fun i => ?_
    rw [add_comm]
    ext
    exact h.sign_place t i _
  · exact hv.finer (x.finer .ord)

end Manifest

namespace Root

variable (x : Root)

abbrev grid (E N : ℝ) : Grid := ⟨x.g E, x.h E * (128 * N)⟩

abbrev minus := x.grid x.Em x.N
abbrev ingress := x.grid x.Ei x.N

theorem ingress_offset [x.Tuned] (k) :
    x.ingress.offset k = x.n • x.offsetM k := by
  have eh : x.h x.Ei = x.n * x.h x.Em := by weave
  ext
  change x.h x.Ei * _ * _ = x.n * (x.h x.Em * _ * _)
  rw [eh, mul_assoc x.n, mul_assoc]

end Root

namespace Manifest

variable {d : Dim} (m : Manifest d) (x : Root)

/-- Non-sign Side arrival: now around donor; enlarge the contents,
not the offsets. -/
abbrev receive (i : d.Cargo .late) := m.finish x .late (.inr i)

/-- Lane indices at minus exit. -/
abbrev lane : d.Husk → ℕ :=
  Sum.elim color (Sum.elim (fun _ => 0) (fun _ => 4))

namespace Stowed

variable {m} {x} {D : Deck d} (h : m.Stowed x D)
include h

theorem cargo_side (i : d.Cargo .late) :
    x.Side (house i.1) (m.label .late (.inr i)) := h.site .late (.inr i)

theorem marker_side (i : d.cell .sign) :
    x.Side 1 (m.label .late (.inl i)) := h.site .late (.inl i)

theorem direct_site (i : d.Port .early) :
    x.Site none (m.label .early i) := h.site .early _

variable [x.Tuned]

private theorem collision_free {z : R3} {f : R3 → R3}
    (hf : Function.Injective f)
    (hd : ∀ i : d.Cargo .late,
      dist (z + x.δ (house i.1) + f (m.stuff x i)) (z + x.δ (house i.1)) ≤ 1) :
    Function.Injective fun i : d.Cargo .late => z + x.δ (house i.1) + f (m.stuff x i) := by
  intro i j he
  dsimp only at he
  have hj := hd j
  rw [← he] at hj
  have eh := x.δ_detect _ _ (hd i) hj
  rw [eh] at he
  exact h.cargo.distinct eh (hf (add_left_cancel he))

variable [x.Grain]

theorem sends :
    Woven (x.coarse x.Em) x.recipient (D.cargo .late) (m.send x) := by
  refine .choice (fun c => ?_) (h.collision_free (z := x.recipient) Function.injective_id
    (fun i => (h.cargo_side i).from))
  refine Patched.recenter (z := x.recipient + x.δ (house c)) ((h.cargo.roll c).shift ?_)
    (by rw [add_sub_cancel_left]; exact x.δ_grid _)
  intro i
  rw [sub_zero]
  exact add_sub_cancel_left _ _

theorem receives :
    Woven (x.g x.Ei) x.donor (D.cargo .late) (m.receive x) := by
  refine .choice (fun c => ?_) (h.collision_free (z := x.donor)
    (smul_right_injective _ (show 0 < x.n by weave []).ne')
    (fun i => (h.cargo_side i).to))
  refine Patched.recenter (z := x.donor + x.δ (house c))
    (Woven.finer x.finer_arrival ((h.cargo.roll c).stretch (by weave []) ?_))
    (by rw [add_sub_cancel_left]; exact (x.δ_grid _).finer x.finer_i)
  intro i
  rw [sub_zero]
  exact add_sub_cancel_left _ _

theorem sign_patch :
    Patched x.minus (x.recipient + x.δ 1) (D.roll .sign) color
      (m.start x .late ∘ Sum.inl) := by
  refine Patched.triple (fun t => ((h.signs t).finer x.finer_m).shift ?_)
  intro i
  exact add_sub_add_left_eq_sub _ _ _

theorem spent_patch :
    Patched x.ingress (x.donor + x.δ 1) (D.roll .sign) color
      (m.finish x .late ∘ Sum.inl) := by
  refine Patched.triple
    (fun t => Woven.finer x.finer_arrival ((h.signs t).stretch (by weave []) ?_))
  intro i
  rw [x.ingress_offset, smul_sub]
  exact add_sub_add_left_eq_sub _ _ _

theorem depart_patch :
    Patched x.minus x.recipient (D.port .early) (fun _ => 4) (m.start x .early) := by
  have finer : Finer (x.g x.Em) (x.g x.Eo) := dyad_finer
  refine Patched.recenter (z := x.recipient - x.W • unitVec 2)
    (Woven.assign ((h.direct.finer finer).shift ?_) le_rfl) ?_
  · intro i
    rw [sub_zero]
    exact add_sub_cancel_left _ _
  · rw [sub_right_comm, sub_self, zero_sub]
    exact .neg (.axis dyad_finer _)

omit h in
private theorem cancel {a b : ℤ} {n : ℕ}
    (h : (2 ^ n * a) % 3 = (2 ^ n * b) % 3) : a % 3 = b % 3 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc, mul_assoc] at h
    apply ih; omega

/-- Scan-residue equality survives pitch refinement (the correction
by house-zero offset is common, refinement by a power of two
preserves equality and inequality mod three). -/
theorem scan_match {i j} {a b}
    (ha : m.send x i = x.recipient + readAt (x.g x.Em) a)
    (hb : m.send x j = x.recipient + readAt (x.g x.Em) b)
    (he : a 0 ≡ b 0 [ZMOD 3]) :
    m.scan i = m.scan j := by
  obtain ⟨s, _, hs⟩ := h.sends.slots
  obtain ⟨d, hd⟩ := x.δ_grid 0
  have code (k) : m.scan k = residue (s k - d) :=
    h.code _ _ (by rw [hs, hd, add_assoc, ← readAt_add, add_sub_cancel])
  obtain ⟨n, hn⟩ := x.finer_m
  rw [hs, hn, ← readAt_grow] at ha hb
  have inj := readAt_inj (g := x.g x.Em) (by weave [])
  rw [← inj (add_left_cancel ha), ← inj (add_left_cancel hb)] at he
  have hc : s i 0 ≡ s j 0 [ZMOD 3] := cancel (n := n) he
  have : (s i - d) 0 % 3 = (s j - d) 0 % 3 := hc.sub (.refl _)
  rw [code, code, residue, residue, this]

end Stowed
end Manifest

/-!
## Mounting a studio

Add placements for strictly internal slots; obtain all required
layouts on grids centered at points of interest (houses/stations).
Geometry only; actually fitting in rooms, fees and quotas for local
calls to follow.
-/

variable {d : Dim}

namespace Root

variable (x : Root)

abbrev station (b : Station) := x.grid (x.E b) x.N'

abbrev stand : R3 := x.cGR • unitVec 0

theorem stand_norm : ‖x.stand‖ = x.cGR := norm_axis _ (by weave) _

theorem spec_norm : ‖x.center .spec‖ = x.c := norm_axis _ (by weave) _

theorem center_le (b : Station) : ‖x.center b‖ ≤ x.c := by
  cases b
  · rw [center, norm_zero]; weave []
  · exact x.spec_norm.le

variable [x.Tuned]

theorem gr_dist (h : x.Pins d) (j : d.GR) : dist (x.gr j) x.stand ≤ 1 := by
  rw [dist_eq_norm, gr, stand, add_sub_cancel_left]
  refine coord_bound fun i => ?_
  change |x.g x.Eo * (j i).val| ≤ _
  have hi : ((j i).val : ℝ) ≤ 2 ^ d.bitsGR := by exact_mod_cast (j i).isLt.le
  weave [hi, h.gr]

omit [x.Tuned] in
theorem raw_dist (h : x.Pins d) (b) (j : d.Raw b) :
    dist (x.raw j) (x.center b) ≤ 3 * (4 * x.B) := by
  have hm : 0 ≤ x.mesh b := by cases b <;> weave []
  rw [dist_eq_norm]
  refine norm_le_three_mul _ fun i => ?_

  change |x.center b i - 4 * x.B + x.mesh b * (j i).val - x.center b i| ≤ _
  rw [add_comm, add_sub_assoc, sub_right_comm, sub_self, zero_sub, ← sub_eq_add_neg,
    abs_sub_le_iff]
  have hi : ((j i).val : ℝ) ≤ 2 ^ (d.bitsRaw b) := by exact_mod_cast (j i).isLt.le
  refine ⟨sub_le_iff_le_add.mpr ?_, sub_le_self _ (by positivity)⟩
  rw [← add_mul, show (4 : ℝ) + 4 = 8 by norm_num, ← h.raw b]
  exact mul_le_mul_of_nonneg_left hi hm

theorem paint_dist (h : x.Pins d) (b) (j : d.Paint b) :
    dist (x.paint b j) (x.center b) ≤ 32 * x.B := by
  have small : ‖x.offset b (j.1.val + 1)‖ ≤ 1 := by
    have hle : ((j.1.val + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast j.1.isLt
    cases b <;> exact (norm_diag _ (by weave [])).trans (by weave [hle])
  apply (dist_triangle _ (x.raw j.2) _).trans
  rw [paint, dist_eq_norm, add_sub_cancel_left]
  weave [small, x.raw_dist h b j.2]

variable (a : d.Addresses)

omit [x.Tuned] in
theorem gr_layout :
    Woven (x.g x.Eo) x.stand (.singleton a.deck.GR) x.gr :=
  .base (by weave []) _ Cubic.rect (by intro i; ext; simp [gr, stand])

variable [x.Grain]

theorem raw_layout (b) :
    Woven (x.g (x.E b)) (x.center b) (.singleton (a.deck.Raw b)) x.raw := by
  have hw : Woven (x.mesh b) (x.center b - diag3 (4 * x.B)) (.singleton (a.deck.Raw b)) x.raw :=
    .base (by cases b <;> weave []) _ Cubic.rect (by intro i; ext; simp [raw])
  have finer : Finer (x.g (x.E b)) (x.mesh b) := by
    cases b <;> exact dyad_finer
  refine (hw.finer finer).recenter ?_
  rw [sub_right_comm, sub_self, zero_sub]
  cases b <;> exact .neg (.diagonal dyad_finer)

theorem paint_layout (b) :
    Patched (x.station b) (x.center b) (a.deck.paint b) color (x.paint b) :=
  Patched.triple fun _ => (x.raw_layout a b).shift fun _ => add_sub_add_right_eq_sub _ _ _

theorem finer_t : Finer (x.g x.Eo) (x.g x.Et) := dyad_finer

end Root

namespace Studio

variable (T : Studio d)

/-- The geometric arrangements for the computer. -/
structure Mounted : Prop where
  pins : T.x.Pins d
  quota : T.x.Quota d
  stow : T.manifest.Stowed T.x T.deck
  hand : Woven (T.x.g T.x.Eo) 0 T.deck.hand T.hand
  hand_dist i : dist (T.hand i) 0 ≤ 1
  pocket : Woven (T.x.g T.x.Et) (T.x.center .spec) (T.deck.pocket .spec) T.pocket
  pocket_dist i : dist (T.pocket i) (T.x.center .spec) ≤ 1
  stand : Woven (T.x.g T.x.Eo) T.x.stand (.singleton T.deck.GR) T.gr
  paint (b) :
    Patched (T.x.station b) (T.x.center b) (T.deck.paint b) color (T.paint b)

/-- Assemble all the positions from supplied Mic and sign placements. -/
theorem mount (x : Root) [x.Tuned] [x.Grain] (s : Capstan)
    (pins : x.Pins d) (q : x.Quota d)
    (a : d.Addresses) (mic : Micro d) (h : Micro.Ready x mic) :
    ∃ (m : Manifest d) (u : Shuttle d), m.Drawn mic ∧ Mounted ⟨x, s, m, u⟩ := by
  let b := Manifest.useMic a mic
  obtain ⟨m, hm, stow⟩ := Manifest.stow x q a mic h
  obtain ⟨hand, hw, hr⟩ := Stack.station .ord _ (q.hand b.deck) (by weave []) 0
  obtain ⟨pkt, pw, pr⟩ :=
    Stack.station .spec _ (q.pocket_spec b.deck) (by weave []) (x.center .spec)
  have tiny : x.Eo⁻¹ ≤ 1 := by weave []

  exact ⟨m, ⟨b.deck, hand, pkt⟩, hm, pins, q, stow,
    hw.finer (x.finer .ord), fun i => (hr i).trans tiny,
    pw.finer (x.finer .spec), fun i => (pr i).trans tiny,
    x.gr_layout b, x.paint_layout b⟩

namespace Mounted

variable {T} (p : T.Mounted)
include p

theorem direct : Woven (T.x.g T.x.Eo) 0 (T.deck.port .early) (T.finish .early) :=
  p.stow.direct

theorem ain_early : Woven (T.x.g T.x.Eo) 0 (T.deck.cargo .early) (T.ain .early) :=
  p.direct.inr

theorem direct_dist i : dist (T.finish .early i) 0 ≤ 1 :=
  by rw [dist_zero_right]; exact p.stow.direct_site i

variable [T.x.Tuned]

theorem gr_dist i : dist (T.gr i) T.x.stand ≤ 1 := T.x.gr_dist p.pins i

theorem gr_ne (i j) : T.gr i ≠ T.finish .early j := by
  have hf : 1 < dist (T.gr i) 0 := by
    weave [dist_triangle_left T.x.stand 0 (T.gr i),
      (dist_zero_right _).trans T.x.stand_norm, p.gr_dist i]
  exact fun he => hf.not_ge (he ▸ p.direct_dist j)

theorem paint_dist (b i) : dist (T.paint b i) (T.x.center b) ≤ 32 * T.x.B :=
  T.x.paint_dist p.pins _ _

theorem start_dist (r i) : dist (T.start r i) T.x.recipient ≤ 2 * T.x.W :=
  (p.stow.site _ _).range

theorem corn_dist (i) : dist (T.corn i) T.x.recipient ≤ 2 * T.x.W := by
  cases i
  · exact p.start_dist .late (.inr _)
  · exact p.start_dist .early _

theorem husk_dist (i) : dist (T.husk i) T.x.recipient ≤ 2 * T.x.W := by
  cases i
  · exact p.start_dist .late (.inl _)
  · exact p.corn_dist _

theorem sign_dist (i) : dist (T.sign i) (T.x.recipient + T.x.δ 1) ≤ 1 :=
  (p.stow.marker_side i).from

theorem corn_far (i) :
    T.x.spanW 0.96 / 4 ≤ dist (T.corn i) (T.x.recipient + T.x.δ 1) := by
  rcases i with (i | i)
  · exact T.x.δ_far _ _ (Manifest.house_ne_one _) (p.stow.cargo_side i).from
  · exact (p.stow.direct_site i).far 1

theorem spent_dist (i) : dist (T.spent i) (T.x.donor + T.x.δ 1) ≤ 1 :=
  (p.stow.marker_side i).to

theorem cargo_far (i) :
    T.x.spanW 0.96 / 4 ≤ dist (T.finish .late (.inr i)) (T.x.donor + T.x.δ 1) :=
  T.x.δ_far _ _ (Manifest.house_ne_one _) (p.stow.cargo_side i).to

theorem receive_dist (i) :
    dist (T.finish .late (.inr i)) T.x.donor ≤ 0.001 * T.x.W :=
  ((dist_triangle ..).trans
    (add_le_add (p.stow.cargo_side i).to (T.x.δ_dist _ _))).trans (by weave [])

omit p [T.x.Tuned] in
theorem ain_sub (T : Studio d) (i) :
    T.ain .late i - T.x.recipient = T.finish .late (.inr i) - T.x.donor := by
  dsimp only [Studio.ain]
  abel

theorem ain_dist (i) : dist (T.ain .late i) T.x.recipient ≤ 2 * T.x.W := by
  rw [dist_eq_norm, ain_sub, ← dist_eq_norm]
  exact (p.receive_dist i).trans (by weave [])

variable [T.x.Grain]

theorem receives :
    Woven (T.x.g T.x.Ei) T.x.donor (T.deck.cargo .late) (T.finish .late ∘ Sum.inr) :=
  p.stow.receives

theorem ain_late :
    Woven (T.x.g T.x.Em) T.x.recipient (T.deck.cargo .late) (T.ain .late) :=
  (p.receives.finer T.x.finer_mi).shift (ain_sub T)

/-- Layout for the **combined** minus exit. Three lane groups. -/
theorem patch : Patched T.x.minus T.x.recipient T.deck.husk Manifest.lane T.husk := by
  refine Patched.join (p.stow.sign_patch.recenter ?_)
    (Patched.join (p.stow.sends.finer T.x.finer_m).patch p.stow.depart_patch ?_) ?_
  · rw [add_sub_cancel_left]
    exact (T.x.δ_grid _).finer T.x.finer_m
  · intro _ _ he
    exact False.elim ((by decide : (0 : ℕ) ≠ 4) he)
  · rintro ⟨t, i⟩ (_ | _) he
    · change t.val + 1 = 0 at he; omega
    · change t.val + 1 = 4 at he; omega

theorem stand_zero : Woven (T.x.g T.x.Eo) 0 (.singleton T.deck.GR) T.gr :=
  p.stand.recenter (by
    rw [sub_zero]
    exact .axis dyad_finer _)

theorem pocket_o :
    Woven (T.x.g T.x.Eo) (T.x.center .spec) (T.deck.pocket .spec) T.pocket :=
  p.pocket.finer T.x.finer_t

theorem pocket_zero :
    Woven (T.x.g T.x.Eo) 0 (T.deck.pocket .spec) T.pocket :=
  p.pocket_o.recenter (by
    rw [sub_zero]
    exact .axis dyad_finer _)

end Mounted
end Studio

end StableCascade.MemoryGeometry

end

end OAI.MathematicalPhysics.NavierStokes
