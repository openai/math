module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Load.Send
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Extraction from the wall

See ADS qpackwall, qecho. The adjoint transfer from wall signals back to
packet space will be nondegenerate on admissible signals. At the single-row
level the echo response identifies it with decoding a packet trace
(`Here.pull_back`); use this to check admissibility including joint liftability
throughout the rows, as well as the two-sided price estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Load

set_option autoImplicit false

@[expose] public section

noncomputable section

open Echo Lab Pack ZoomCalc
open scoped ComplexConjugate
variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {k : ℝ}

variable {Λ : WallTen} {a U : ℝ} {i : Site} {w : Word}

abbrev weight [SecNorm] : KC :=
  -KC.I / (2 * K.real qDrive)

theorem extract_not {g : Grid} (hw : ¬ IntWord w) : g.extract Λ i w = 0 :=
  ite_eq_right fun e => hw e.1

theorem extract_empty {g : Grid} (hi : g.u i = 0) : g.extract Λ i = 0 := by
  funext w
  unfold Grid.extract
  split
  · rw [hi, K.sqrt_zero, zero_smul]; rfl
  · rfl

section
variable [FaceWallTheory]

theorem pick_empty (hp : P.Valid k) (s : P.Signal k a Λ) (hi : P.g.u i = 0)
    (hw : IntWord w) : pick Λ i w = 0 :=
  not_ne_iff.mp fun hn => (s.single_shot hp hw hn).1 hi

theorem pick_neg (Λ : WallTen) (i w) :
    pick Λ i (-w) = wconj (pick Λ i w) := by
  unfold pick
  rw [Phase.single_neg, signalCoeff_neg_label]

theorem pick_rev (Λ : WallTen) (i w) :
    pick Λ i w = wconj (pick Λ i (-w)) := by
  rw [← pick_neg, neg_neg]

theorem pick_price (s : P.Signal k a Λ) (i w) : Price a (pick Λ i w) :=
  s.signal.toSmoothW.price_signalCoeff s.price _

namespace Here

variable (h : Here P k i U) (s : P.Signal k a Λ)
include h s

theorem pickMark (pos : (P.c i).Positive w) : Ribbon P i w (pick Λ i w) :=
  s.markTube h.valid h.active pos.1

theorem either (hw : IntWord w) :
    EitherMark 2 (P.g.q i) (P.g.u i) (pick Λ i w) := by
  by_cases hz : pick Λ i w = 0
  · exact .inl hz
  right
  rcases tierSmall h.valid with ⟨a', b⟩
  rcases h.split (s.single_shot h.valid hw hz).2.1 with p|p
  · exact ⟨_, _, _, a', b, h.ready.rowPair p, .inl (h.pickMark s p)⟩
  · exact ⟨_, _, _, a', b, h.ready.rowPair p, .inr (pick_neg .. ▸ h.pickMark s p)⟩

theorem miss (hw : IntWord w) (hn : ¬ (P.c i).Shot w) : pick Λ i w = 0 :=
  not_ne_iff.mp fun hz => hn (s.single_shot h.valid hw hz).2.1

variable [WallTheory]

omit s [FaceWallTheory] in
theorem adj_zero : markAdj (P.g.q i) (P.g.u i) 0 = 0 :=
  markAdj_zero _ (by norm_num) h.narrow2

theorem extract_form (hw : IntWord w) :
    P.g.extract Λ i w =
      (P.g.u i).sqrt • markAdj (P.g.q i) (P.g.u i) (pick Λ i w) := by
  by_cases hz : w = 0
  · subst w
    unfold Grid.extract pick
    rw [ite_eq_right (fun e => e.2 rfl), Phase.single_zero, s.signal.coeff_zero, h.adj_zero, smul_zero]
  · exact ite_eq_left ⟨hw, hz⟩

variable [SecNorm] [SolverOps] [SolverTheory]

theorem response (p : (P.c i).Positive w) :
    PacketResponse (P.g.q i) (P.g.u i) U qDrive (pick Λ i w) (pick (deltaW P.s Λ) i w) :=
  (h.packets p).response SecNorm.ne (h.pickMark s p)
    (h.pickMark (SolverTheory.plan_deltaW h.valid s) p)
    (SolverTheory.deltaW_match h.valid s (Phase.label_single.mpr p.1.1.int))

theorem pull_back (hw : IntWord w) :
    P.g.extract Λ i w =
      (P.g.u i).sqrt • weight • markInv (P.g.q i) (P.g.u i) (pick (deltaW P.s Λ) i w) := by
  rw [h.extract_form s hw]
  refine congrArg _ ?_
  have t := SolverTheory.plan_deltaW h.valid s
  by_cases hn : (P.c i).Shot w
  · rcases h.split hn with p|p
    · exact (h.response s p).adj_eq
    · rw [pick_rev Λ i w, pick_rev (deltaW P.s Λ) i w, (h.response s p).adj_conj,
        (h.packets p).inv_conj (h.pickMark t p), smul_zero]
  · rw [h.miss s hw hn, h.miss t hw hn, h.adj_zero,
      markInv_zero _ (by norm_num) h.narrow2, smul_zero]

theorem adj_probe (hw : IntWord w) {y} (hy : Pos y) :
    kip2 y (inst (P.g.q i) (P.g.u i) (markAdj (P.g.q i) (P.g.u i) (pick Λ i w))) =
      wwip (Grav.kWall y) (pick Λ i w) := by
  by_cases hn : (P.c i).Shot w
  · rcases h.split hn with p|p
    · exact (h.response s p).pairing hy
    · rw [pick_rev Λ i w, (h.response s p).adj_conj, (h.response s p).opposite hy,
        inst_origin, kip2_zero_right]
  · rw [h.miss s hw hn, h.adj_zero, inst_origin, kip2_zero_right, wwip_zero_right]

theorem extract_support (hz : P.g.extract Λ i w ≠ 0) :
    (P.c i).Positive w ∧ OddWord w := by
  have hw : IntWord w := not_not.mp fun hn => hz (extract_not hn)
  rw [h.extract_form s hw] at hz
  have hn : pick Λ i w ≠ 0 := fun e => hz (by rw [e, h.adj_zero, smul_zero])
  have ⟨_, shot, odd⟩ := s.single_shot h.valid hw hn
  refine ⟨?_, odd⟩
  refine (h.split shot).resolve_right fun p => hz ?_
  rw [pick_rev Λ i w, (h.response s p).adj_conj, smul_zero]

theorem extract_packet (p : (P.c i).Positive w) :
    let x := P.g.extract Λ i w
    rflip x = x ∧ (P.c i).Tube (P.useExt i) P.p w x ∧ Price (a - dues k) x := by
  dsimp only
  have t := SolverTheory.plan_deltaW h.valid s
  have J := h.packets p
  have m := h.pickMark t p
  have u := J.inv_tube m
  have even := (J.mark_even u).mp (by rw [J.mark_inv m]; exact t.signal.wEven _)
  rw [h.pull_back s p.1.1.int]
  refine ⟨congrArg ((P.g.u i).sqrt • weight • ·) even, ?_, ?_⟩
  · rw [← IsScalarTower.algebraMap_smul KC (P.g.u i).sqrt]
    exact (u.smul _).smul _
  · have fee : Price 0 weight := by unfold weight; zprice [ExactPrice.real SecNorm.ne]
    refine (h.root.price.smul (fee.smul (J.inv_price m (pick_price t i w)))).mono ?_
    unfold dues toll
    linarith only [ten h.valid, h.nonneg]

end Here
end

theorem priced [Plan.Face.Foundation] (hp : P.Valid k) (s : P.Tender k Λ) :
    ∃ a, P.Signal k a Λ :=
  let ⟨_, h⟩ := (tender hp).priced s
  ⟨_, s.withPrice h⟩

section
open Row in
private theorem lift_pick_aux {T R : Type} [Reps T R] (F : Family T)
    (w : Phase → T → WallFn)
    (lift : LiftsOn (fun p : T × Phase × KCyl => w p.2.1 p.1 p.2.2) (F.dom ×ˢ Set.univ)) :
    LiftPacket (fun p : Index T => w (Phase.single p.2.1 p.2.2) p.1) (hereSet F) :=
  lift.comp
    (.pair (.fst (.fst .id))
      (.pair (Phase.lifts_single.comp (.snd (.fst .id)) (fun _ _ => Set.mem_univ _)) (.snd .id)))
    (fun _ m => ⟨m.1.1, Set.mem_univ _⟩)

variable [FaceWallTheory] [WallTheory] [SecNorm] [SolverOps] [SolverTheory]

open Row in
theorem extract_joint {T R : Type} [Reps T R] {F : Family T} {l}
    (hf : F.Route) (s : F.Signal a l) :
    Bank.Joint (fun t => (F.plan t).g.extract (l t)) F.dom := by
  have g (p) (m : p ∈ hereSet F) := here (hf.plan _ m.1.1) m.2
  let x (p : Index T) := pick (F.deltaW l p.1) p.2.1 p.2.2
  have d := SolverTheory.fam_deltaW hf.toValid s
  have lift : LiftPacket x (hereSet F) :=
    lift_pick_aux F (fun ν t => signalCoeff ν (F.deltaW l t)) d.face.joint.liftsOn_signalCoeff
  have y := lifts_markInv (show 0 < (2:ℝ) by norm_num)
    (fun p m => let ⟨_, h⟩ := g p m; ⟨_, h.upper, h.narrow2⟩)
    (fun p m => let ⟨_, h⟩ := g p m; h.either (d.eval _ m.1.1) m.1.2)
    (fun _ m => pick_price (d.eval _ m.1.1) _ _) (here_q hf) (here_u hf) lift
  refine (lift_entry (F := F)).mpr (lifts_dom hf
    (fun _ _ hz => congrFun (extract_empty hz) _) ?_)
  refine (LiftsOn.smul ((here_u hf).sqrt.comp (.fst .id) (fun _ m => m))
    (LiftsOn.csmul (.const weight) y)).congr ?_
  intro p m
  obtain ⟨_, h⟩ := g _ m
  exact congrFun (h.pull_back (s.eval _ m.1.1) m.1.2).symm _

variable (hp : P.Valid k) (s : P.Signal k a Λ)
include hp s

private theorem support (hz : P.g.extract Λ i w ≠ 0) :
    let x := P.g.extract Λ i w
    (P.c i).Positive w ∧ OddWord w ∧
    rflip x = x ∧ (P.c i).Tube (P.useExt i) P.p w x ∧ Price (a - dues k) x :=
  let ⟨_, h⟩ := here hp (fun e => hz (congrFun (extract_empty e) _))
  let ⟨p, o⟩ := h.extract_support s hz
  ⟨p, o, h.extract_packet s p⟩

theorem extract_price : Price (a - dues k) (P.g.extract Λ) := by
  intro i w
  by_cases hz : P.g.extract Λ i w = 0
  · rw [hz]; exact .zero
  exact (support hp s hz).2.2.2.2

variable [TorusTheory]

private theorem cargo : P.Cargo (P.g.extract Λ) := by
  have lift : Bank.Lifts (P.g.extract Λ) :=
    (extract_joint (Family.route_singleton.mpr hp) s.single).comp
      (.pair (.const ()) .id) (fun _ m => ⟨Set.mem_univ (), m⟩)
  refine hp.cargo ⟨fun i => ?_, lift⟩ (fun _ => extract_empty)
  refine ⟨fun hz => (support hp s hz).1, fun hz => ?_, fun w => ?_, fun w => ?_, ?_⟩
  · have r := support hp s hz
    exact (odd_iff r.1.1.1.int).mp r.2.1
  · by_cases hz : P.g.extract Λ i w = 0
    · rw [hz]; rfl
    exact (support hp s hz).2.2.1
  · by_cases hz : P.g.extract Λ i w = 0
    · rw [hz]; exact BlendTube.zero
    exact (support hp s hz).2.2.2.1
  · exact lift.comp (.pair (.const i) .id) (fun _ m => m)

omit s in
theorem extract [Plan.Face.Foundation] (l : P.Tender k Λ) : P.Cargo (P.g.extract Λ) :=
  let ⟨_, g⟩ := priced hp l
  cargo hp g

end

/-! ## Row testing and quantitative nondegeneracy -/

section
variable [FaceWallTheory] [WallTheory] [SecNorm] [SolverOps] [SolverTheory]
variable [FitTheory] [InstallTheory] [TorusTheory] [Plan.Face.Foundation]

theorem test (hp : P.Valid k) (l : P.Tender k Λ) {y} (hy : RadBand 10 y)
    (i) (hw : IntWord w) :
    kip2 y (P.g.extract Λ i w) =
      (P.g.u i).sqrt • wwip (mark (P.g.q i) (P.g.u i) y) (pick Λ i w) := by
  by_cases hz : P.g.u i = 0
  · rw [hz, K.sqrt_zero, zero_smul, extract_empty hz, Pi.zero_apply, kip2_zero_right]
  obtain ⟨_, h⟩ := here hp hz
  obtain ⟨_, s⟩ := priced hp l
  rw [← h.iso hy (rad (extract hp l) i w), h.extract_form s hw, inst_real, kip2_real_right,
    h.adj_probe s hw (h.socket.pos hy.ess)]
  rfl

end

section
omit [Request] [Design] [Block] [Loom]
variable [Zoom]

private theorem fee [IntegrationTheory] [KIPTheory] {x y : Rad} (h : RadBand 10 x) (g : RadBand 10 y)
    {r b : ℝ} (p : Price r x) (q : Price b y) :
    Price (r+b-1000) (kip2 x y) := by
  refine (h.band.integrableZ.price_kip2 g.band.integrableZ
    (h.band.price_knorm2 p) (g.band.price_knorm2 q)).mono ?_
  have dim : Nat.card (Cart.Index Sp) = 4 := by
    change Nat.card (Σ _ : Fin 4, Unit) = 4
    simp [Nat.card_eq_fintype_card]
  rw [dim, Nat.cast_ofNat]; linarith only

/-- Price feedback. -/
private theorem boost (x : K) {p : ℝ}
    (step : ∀ r, Price r x → Price ((r+p)/2) x) : Price p x := by
  by_cases hz : x = 0
  · rw [hz]; exact .zero
  obtain ⟨r, hr⟩ := exists_exact hz
  exact hr.price.mono (by linarith only [(step r hr.price).le hr.low])

private theorem conj_price {f : WallFn} {r : ℝ} (h : Price r f) : Price r (wconj f) :=
  fun p i j => (h p i j).conj

end

section
variable [FaceWallTheory] [WallTheory] [SecNorm] [SolverOps] [SolverTheory]
variable [FitTheory] [InstallTheory] [TorusTheory] [Plan.Face.Foundation]
variable [TubeTheory] [IntegrationTheory] [KIPTheory]

private theorem Here.lower_price (h : Here P k i U) (l : P.Tender k Λ)
    (p : (P.c i).Positive w) (q : Price a (P.g.extract Λ)) :
    Price (a - 300*k) (pick Λ i w) := by
  obtain ⟨_, s⟩ := priced h.valid l
  let y := markInv (P.g.q i) (P.g.u i) (pick Λ i w)
  have J := h.packets p
  have m := h.pickMark s p
  have band : RadBand 10 y := ((J.inv_tube m).rad (h.ready.rowPair p)).mono
    ((tierSmall h.valid).2.trans (by norm_num))
  refine (J.pointwise m (boost _ (p := a - 200*k) ?_)).mono
    (by linarith only [h.upper, ten h.valid])
  intro r b
  have cost := fee band (rad (extract h.valid l) i w) (J.inv_price m (J.pointwise m b)) (q i w)
  rw [test h.valid l band i p.1.1.int, show mark _ _ y = _ from J.mark_inv m] at cost
  have val := h.root.inv.price.smul cost
  rw [inv_smul_smul₀ h.root.low.ne_zero] at val
  exact val.re.sqrt.mono (by linarith only [h.upper, ten h.valid])

theorem of_extract_price (hp : P.Valid k) (l : P.Tender k Λ) (q : Price a (P.g.extract Λ)) :
    Price (a - loss k) Λ := by
  refine (l.face.price_of_signalCoeff hp (w := a - 300*k) ?_).mono
    (by unfold loss; linarith only [hp.lower, ten hp])
  intro ν hn
  by_cases hz : signalCoeff ν Λ = 0
  · rw [hz]; exact .zero
  obtain ⟨_, s⟩ := priced hp l
  obtain ⟨i, w, hi, shot, _, rfl⟩ := s.shot hp hn hz
  obtain ⟨_, h⟩ := here hp hi
  rcases h.split shot with p|p
  · exact h.lower_price l p q
  · change Price _ (pick Λ i w)
    rw [pick_rev]
    exact conj_price (h.lower_price l p q)

end

/-! ## Linearity by testing -/

theorem pick_add (Λ Γ : WallTen) (i w) :
    pick (Λ + Γ) i w = pick Λ i w + pick Γ i w := by
  funext p a b
  simp only [pick, signalCoeff, Matrix.of_apply, Pi.add_apply, Matrix.add_apply, KC.ofK_add,
    Phase.coeff_add]

theorem pick_scale (Λ : WallTen) (c : K) (i w) :
    pick (c • Λ) i w = c • pick Λ i w := by
  funext p a b
  simp only [pick, signalCoeff, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    KC.ofK_mul]
  rw [KC.smul_def]
  exact Phase.coeff_smul c (fun θ => KC.ofK (Λ θ p a b)) _

section
variable [FitTheory] [IntegrationTheory] [KIPTheory]

theorem same {Q : Plan} {X Y} (hx : P.Cargo X) (hy : Q.Cargo Y)
    (h : ∀ i w, IntWord w → ∀ y, RadBand 10 y → kip2 y (X i w) = kip2 y (Y i w)) :
    X = Y := by
  funext i w
  by_cases hw : IntWord w
  · have t := (rad hx i w).sub (rad hy i w)
    exact sub_eq_zero.mp (t.band.integrableZ.kip2_self_eq_zero.mp
      (by rw [kip2_sub_right, h i w hw _ t, sub_self]))
  · exact (not_ne_iff.mp fun hz => hw ((hx.tight.site i).shot hz).1.1.int).trans
      (not_ne_iff.mp fun hz => hw ((hy.tight.site i).shot hz).1.1.int).symm
end

section
variable [FaceWallTheory] [WallTheory] [SecNorm] [SolverOps] [SolverTheory]
variable [FitTheory] [InstallTheory] [TorusTheory] [Plan.Face.Foundation]
variable [IntegrationTheory] [KIPTheory]

theorem extract_link (hp : P.Valid k) : Solid.Link (P.Tender k) P.g.extract where
  add s t := by
    have u := (tender hp).add s t
    refine same (extract hp u) ((cargo_solid hp).add (extract hp s) (extract hp t))
      fun i w hw _ hy => ?_
    rw [Pi.add_apply, Pi.add_apply, kip2_add_right, test hp u hy i hw, test hp s hy i hw,
      test hp t hy i hw, pick_add, wwip_add_right, smul_add]
  smul s c := by
    have u := (tender hp).smul s c
    refine same (extract hp u) ((cargo_solid hp).smul (extract hp s) c)
      fun i w hw _ hy => ?_
    rw [Pi.smul_apply, Pi.smul_apply, kip2_real_right, test hp u hy i hw, test hp s hy i hw,
      pick_scale, wwip_real_right, smul_comm]
  cost := ⟨-dues k, fun s p => extract_price hp (s.withPrice p)⟩

end

/-! ## Vacancies -/

local notation "Mat" => Matrix (Fin 3) (Fin 3)

omit [Loom] in
def blue : Mat K →ₗ[K] Mat KC where
  toFun p := p.map KC.ofK
  map_add' _ _ := Matrix.ext fun _ _ => KC.ofK_add _ _
  map_smul' c p := Matrix.ext fun i j =>
    (KC.ofK_mul c (p i j)).trans (KC.smul_def ..).symm

theorem lift_blue (l : P.Tender k Λ) (x) :
    Lifts (fun θ => blue (Λ θ x)) :=
  (l.signal.smooth.liftsOn.comp (.pair .id (.const x)) (fun _ _ => Set.mem_univ _)).linear blue

theorem per_blue (l : P.Tender k Λ) (x) :
    Phase.Per (fun θ => blue (Λ θ x)) :=
  (l.signal.phase x).comp blue

theorem blue_coeff (Λ : WallTen) (ν x) :
    Phase.coeff (fun θ => blue (Λ θ x)) ν = signalCoeff ν Λ x := rfl

private theorem pick_phase [TorusTheory] (l : P.Tender k Λ) (φ i) (hw : IntWord w) :
    pick (fun θ => Λ (θ + φ)) i w = KC.phase (φ i ⬝ᵥ w) • pick Λ i w := by
  funext x
  have e := Phase.coeff_translate (lift_blue l x) (per_blue l x)
    (Phase.label_single (i := i) |>.mpr hw) φ
  rw [Phase.wave, Phase.dot_comm, Phase.dot_single] at e
  exact e

private theorem pick_reindex [TorusTheory] (l : P.Tender k Λ)
    (e : Site ≃ Site) (he : Lifts e) (i) (hw : IntWord w) :
    pick (fun θ => Λ (Phase.reindex e he θ)) (e i) w = pick Λ i w := by
  funext x
  have h := Phase.coeff_reindex e he (lift_blue l x) (per_blue l x)
    (Phase.label_single (i := e i) |>.mpr hw)
  rw [Phase.reindex_single, Equiv.symm_apply_apply] at h
  exact h

theorem extract_at (g : Grid) (Λ : WallTen) (i) {w} (hw : IntWord w ∧ w ≠ 0) :
    g.extract Λ i w = (g.u i).sqrt • markAdj (g.q i) (g.u i) (pick Λ i w) :=
  ite_eq_left hw

section
variable [FaceWallTheory] [WallTheory] [SecNorm] [SolverOps] [SolverTheory]
variable [FitTheory] [InstallTheory] [TorusTheory] [Plan.Face.Foundation]
variable [IntegrationTheory] [KIPTheory]

theorem vacancyLaws (hp : P.Valid k) : VacancyLaws P k where
  wave_phase _ := wave_phase _ _
  wave_reindex e he _ _ _ hu hq _ _ hx _ := wave_reindex hp e he hu hq hx
  wave_ghost _ hr _ _ hx := wave_ghost hx hr
  extract_phase hq eq φ _ l t := by
    refine same (extract hq t) ((extract hp l).retain.phase _) fun i w hw y hy => ?_
    rw [test hq t hy i hw, eq, pick_phase l φ i hw, wwip_smul_right]
    unfold Bank.phase
    rw [kip2_smul_right, test hp l hy i hw, mul_smul_comm]
  extract_ghost := by
    intro Q _ hq hg _ l t
    refine same (extract hq t) (extract hp l) fun i w hw y hy => ?_
    rw [test hq t hy i hw, test hp l hy i hw]
    obtain ⟨_, s⟩ := priced hq t
    by_cases hz : Q.g.u i = 0
    · rw [pick_empty hq s hz hw, wwip_zero_right, wwip_zero_right, smul_zero, smul_zero]
    · rw [(hg i hz).1, (hg i hz).2]
  extract_reindex e he _ _ _ hu hq _ _ _ t eq i := by
    funext w
    by_cases hw : IntWord w ∧ w ≠ 0
    · rw [extract_at _ _ _ hw, extract_at _ _ _ hw, ← pick_reindex t e he i hw.1,
        funext eq, hu, hq]
    · unfold Grid.extract
      rw [ite_eq_right hw, ite_eq_right hw]

end

/-! ## Recovering by probe -/

private theorem spot (Y : Mat KC) (f : Phase → Mat KC) (ν) :
    Phase.coeff (fun θ => kip Y (f θ)) ν = kip Y (Phase.coeff f ν) := by
  unfold Phase.coeff
  simp only [kip_integralZ_right, kip_smul_right, smul_eq_mul]

section

variable [GenericTheory] [TorusTheory]

private theorem layers
    {T X R N : Type} [Reps T R] [Reps X N]
    (m : MeasureZ T) [m.Finite] (n : MeasureZ X) [n.Finite]
    (f : Phase → T → X → KC)
    (h : Lifts (fun p : Phase × T × X => f p.1 p.2.1 p.2.2)) :
    let u θ := ∫ᶻ t, (∫ᶻ x, f θ t x ∂n) ∂m
    Lifts u ∧
    (∀ ν,
      Phase.coeff u ν = ∫ᶻ t, (∫ᶻ x, Phase.coeff (fun θ => f θ t x) ν ∂n) ∂m) := by
  have e : Lifts (fun p : Phase × T => ∫ᶻ x, f p.1 p.2 x ∂n) :=
    LiftsOn.integralZ_finite (h.comp
      (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))) (fun _ _ => Set.mem_univ _))
  refine ⟨LiftsOn.integralZ_finite (e.restrict _), fun ν =>
    (Phase.coeff_integralZ (f := fun t θ => ∫ᶻ x, f θ t x ∂n)
      (e.comp (.pair (.snd .id) (.fst .id)) (fun _ _ => Set.mem_univ _)) ν).trans ?_⟩
  exact integralZ_congr fun t _ => Phase.coeff_integralZ (f := fun x θ => f θ t x)
    (h.comp (.pair (.snd .id) (.pair (.const t) (.fst .id))) (fun _ _ => Set.mem_univ _)) ν

variable [IntegrationTheory] [TT.KTheory] [KBridgeTheory]

private theorem observe (l : P.Tender k Λ) {y} (hy : Pos y) :
    let u θ := wwip (Grav.kWall y) (fun p => blue (Λ θ p))
    Lifts u ∧ Phase.Per u ∧ Phase.Spectral u ∧
      ∀ ν, Phase.coeff u ν = wwip (Grav.kWall y) (signalCoeff ν Λ) := by
  obtain ⟨r, br, hr⟩ := (hy.1.bands.and (Filter.eventually_ge_atTop 0)).exists
  have wall : Lifts (Grav.kWall y) :=
    SmoothZ.liftsOn ⟨_, TT.KTheory.regular_wall hr br⟩
  have a := layers (boxZ 0 (2*K.pi)) kArea2
    (fun θ t v => kip (Grav.kWall y (t,v)) (blue (Λ θ (t,v))))
    ((wall.comp (.snd .id) (fun _ _ => Set.mem_univ _)).kip (l.signal.smooth.liftsOn.linear blue))
  have order : Phase.Order 2 (fun θ p => blue (Λ θ p)) :=
    Phase.order_pi.mpr fun p => (l.face.order p).map blue
  refine ⟨a.1, fun _ _ hi => congrArg (wwip _) (funext fun p => per_blue l p _ _ hi),
    (order.map (wwipLinear _)).spectral, fun ν => (a.2 ν).trans ?_⟩
  simp only [spot, blue_coeff, wwip]

end

section
variable [FaceWallTheory] [WallTheory] [SecNorm] [SolverOps] [SolverTheory]

private theorem observe_row (hp : P.Valid k) (s : P.Signal k a Λ)
    {y} (hy : Pos y) (i) (hw : IntWord w) :
    kip2 y (P.g.board (P.g.divU (P.g.extract Λ)) i w) =
      wwip (Grav.kWall y) (pick Λ i w) := by
  unfold Grid.board Grid.divU
  by_cases hz : P.g.u i = 0
  · rw [hz, K.sqrt_zero, zero_smul, kip2_zero_right, pick_empty hp s hz hw, wwip_zero_right]
  obtain ⟨_, h⟩ := here hp hz
  rw [Pi.smul_apply, h.extract_form s hw, inst_real, inst_real,
    smul_comm (P.g.u i)⁻¹, smul_smul, ← pow_two, K.sq_sqrt h.pos.le,
    smul_inv_smul₀ hz, h.adj_probe s hw hy]

variable [FitTheory] [InstallTheory] [TorusTheory] [Plan.Face.Foundation]
variable [IntegrationTheory] [KIPTheory]
variable [GenericTheory] [TT.KTheory] [KBridgeTheory]

theorem probe (hp : P.Valid k) (l : P.Tender k Λ) (θ) {y} (hy : Pos y) :
    kip2 y (P.g.wave (P.g.divU (P.g.extract Λ)) θ) =
      wwip (Grav.kWall y) (fun p => blue (Λ θ p)) := by
  have cargo := (extract hp l).retain.divU hp.reg
  have inp := kip_input hp cargo hy.1
  rw [kip_render hp cargo hy.1]
  obtain ⟨lift, per, spectral, coeff⟩ := observe l hy
  refine congrFun (Phase.eq_of_coeff inp.lifts_render (Phase.per_render _)
    (Phase.order_render _).spectral lift per spectral ?_) θ
  intro ν hn
  rw [coeff]
  obtain ⟨_, s⟩ := priced hp l
  by_cases he : ∃ i w, IntWord w ∧ ν = Phase.single i w
  · obtain ⟨i, w, hw, rfl⟩ := he
    exact (inp.coeff_render_single i hw).trans (observe_row hp s hy i hw)
  · have hz : signalCoeff ν Λ = 0 := not_ne_iff.mp fun hz =>
      let ⟨i, w, _, p, _, e⟩ := s.shot hp hn hz
      he ⟨i, w, p.1.int, e⟩
    rw [hz, wwip_zero_right, coeff_else inp hn he]

variable [SiteTheory]

theorem duality (hp : P.Valid k) (l : P.Tender k Λ) {X} (hx : P.Cargo X) :
    Bank.pair (P.g.extract Λ) X = pairW Λ (P.g.send X) := by
  have hy := extract hp l
  have d := congrArg (fun z : KC => 2*z.re) (diagonal hp hx (hy.retain.divU hp.reg))
  simp only [re_integralZ, ← integralZ_const_mul] at d
  refine Eq.trans ?_ (d.symm.trans ?_)
  · refine integralZ_congr fun i _ => integralZ_congr fun w _ => ?_
    unfold Grid.divU
    by_cases hz : P.g.u i = 0
    · rw [hz, hy.absent i hz, zero_smul, Pi.zero_apply, kip2_zero_left]
    · rw [Pi.smul_apply, kip2_real_right, smul_inv_smul₀ hz, ← kip2_conj_symm, KC.conj_re]
  · refine integralZ_congr fun θ _ => ?_
    rw [probe hp l θ (wave_pos hp hx θ)]
    exact wwip_kWall _ _

variable [TubeTheory]

theorem extractLaws (hp : P.Valid k) : ExtractLaws P k where
  extract := extract hp
  extract_price l p := (extract_price hp (l.withPrice p)).mono (by zprice [hp.lower])
  of_extract_price := of_extract_price hp
  extract_zero := (extract_link hp).zero (tender hp)
  extract_add := (extract_link hp).add
  extract_sub := (extract_link hp).sub (tender hp)
  extract_neg := (extract_link hp).neg
  extract_smul := (extract_link hp).smul
  extract_inj s t e := by
    refine eq_of_price fun a => ?_
    rw [← add_sub_cancel_right a (loss k)]
    refine of_extract_price hp ((tender hp).sub s t) ?_
    rw [(extract_link hp).sub (tender hp) s t, e, sub_self]
    exact .zero
  probe s θ := probe hp s θ
  pair s x := duality hp s x

end

/-! ## Fixed-plan variation -/

private theorem wall_dif {l : K → WallTen} {d} (h : HasDifZ l 0 1 d) :
    (fun θ p => difZ (fun t => l t θ p) 0 1) = d :=
  funext₂ fun θ p => ((h.apply θ).apply p).difZ

variable [FaceWallTheory] [WallTheory] [SecNorm] [SolverOps] [SolverTheory]
variable [FitTheory] [InstallTheory] [TorusTheory] [Plan.Face.Foundation]
variable [IntegrationTheory] [KIPTheory]
variable [TT.KTheory] [ArcTheory]

theorem variationLaws (hp : P.Valid k) : VariationLaws P k where
  arc_send s t := (send_link hp).arc (cargo_solid hp) s t
  arc_extract s t := (extract_link hp).arc (tender hp) s t
  tender_dif s t := by
    rw [wall_dif ((tender hp).hasDifZ t s .zero)]
    exact (tender hp).dif t s .zero
  dif_send s t := wall_dif ((send_link hp).hasDifZ (cargo_solid hp) s t .zero)
  dif_extract s t := by
    rw [wall_dif ((tender hp).hasDifZ t s .zero)]
    exact (extract_link hp).dif (tender hp) s t .zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Load
