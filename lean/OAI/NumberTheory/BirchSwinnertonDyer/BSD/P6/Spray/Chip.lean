module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Shard.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Shard.Film
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Tongs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Nibble
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Family

/-!
# Presentation and readings of the arithmetic brackets

We lift the action of the signer group and present an equivariant
degree-one Čech cocycle on the cover with full level and division
in the vertical directions, using our deck description.
We evaluate the bracket periods by the path reading rule.
Then we evaluate products on the fixed top cube of the vertical torus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open BSD.Common Filter _root_.Topology Topology
open scoped BSD.Common.Analytic

open Esis Polar Edge Garden

attribute [local instance] kiteFact

namespace Shard

variable {p : Nat.Primes} {s : Stair p} {g : Tail s} {d₀ : Smoother s}
variable (r : Shard d₀)

variable (j t : ℕ)

/-- Cover with full level, dividing the vertical coordinates. -/
def tap : vine (s.D j) t ⟶ r.veil j t := times _ _ (p.val ^ j) ≫ r.mask j t

lemma tap_cover : (r.tap j t).IsEtCover :=
  (times_cover ..).comp (r.mask_cover j t)

lemma tap_surjective (b : ℚ →+* ℂ) : Function.Surjective ((r.tap j t).hom.app b) :=
  (r.mask_surjective j b t).comp (times_surjective _ _ (p.val ^ j) b)

lemma tap_ch (b : ℚ →+* ℂ) (m) {z : ℂ} (hz : 0 < z.im) (x) :
    (r.tap j t).hom.app b (ch b m z x) =
      r.veilPt j b _ z ((p.val ^ j) • x) _ (r.spot_high (Nat.zero_le j) m) := by
  rw [tap,QP.comp_hom,Sch.comp_app,times_ch _ _ _ hz,mask_ch _ _ _ _ hz]

variable {j t} {b : ℚ →+* ℂ}

/-- Deck motions index pairs. -/
lemma acts_iff (a a') :
    r.Acts a a' ↔ (r.tap j t).hom.app b a = (r.tap j t).hom.app b a' := by
  obtain ⟨m,z,x,hz,rfl⟩ := onto_ch b a
  rw [tap_ch _ _ _ _ _ hz,eq_comm,tap,QP.comp_hom,Sch.comp_app,
    mask_fiber _ _ _ _ hz]
  constructor
  · intro h
    obtain ⟨n,y,hy,rfl⟩ := h.side hz
    refine ⟨n,hy.red.symm,congrArg (mark _) hy.same.symm,?_⟩
    rw [times_ch _ _ _ hz,hy.diff]
  · rintro ⟨n,hn,en,e⟩
    obtain ⟨y,hy,rfl⟩ := (times_fiber _ _ _ hz _ _).mp e.symm
    exact Side.acts ⟨hn.symm,mark_injective _ en.symm,hy.symm⟩ b hz

variable (j) (σ : Signed t)

/-- Signed permutation lifted to the veil. -/
def swish : r.veil j t ⟶ r.veil j t :=
  QP.fiberLift _ (r.drape j t ≫ (family _ _).turn σ) (r.hem j t)
    (by rw [Category.assoc, turn_foot, (r.veilPB j t).comm])

lemma swish_drape : r.swish j σ ≫ r.drape j t =
    r.drape j t ≫ (family _ _).turn σ := rfl

lemma swish_hem : r.swish j σ ≫ r.hem j t = r.hem j t := rfl

lemma swish_velvet : r.swish j σ ≫ r.velvet j t = r.velvet j t := rfl

lemma swish_pt (b) (M) {z : ℂ} (hz : 0 < z.im) (x) (v)
    (hv : (p.val ^ j) • v = spot M (r.P 0)) :
    (r.swish j σ).hom.app b (r.veilPt j b M z x v hv) =
      r.veilPt j b M z (σ.on x) v hv := by
  apply ((r.veilPB j t).top b).ext
  · rw [← Sch.comp_app,← QP.comp_hom,swish_drape,QP.comp_hom,Sch.comp_app,
      drape_veilPt _ _ _ _ hz,drape_veilPt _ _ _ _ hz,turn_ch _ _ _ hz]
  · rw [← Sch.comp_app,← QP.comp_hom,swish_hem,
      hem_veilPt _ _ _ _ hz,hem_veilPt _ _ _ _ hz]

lemma swish_pb : QP.PB (r.swish j σ) (r.drape j t) (r.drape j t) ((family _ _).turn σ) := by
  apply QP.PB.of_bijOn (σ := here) (r.drape_cover j t) (r.drape_cover j t)
  intro a
  obtain ⟨M,z,x,hz,rfl⟩ := onto_ch _ a
  rw [turn_ch _ _ _ hz]
  have h (y) := (r.fiber_veilPt j here M hz x y).mp
  constructor
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := h _ hy
    rw [swish_pt _ _ _ _ _ hz]
    exact r.drape_veilPt j here M hz _ v hv
  constructor
  · intro y hy y' hy' e
    obtain ⟨v,hv,rfl⟩ := h _ hy
    obtain ⟨v',hv',rfl⟩ := h _ hy'
    rw [r.swish_pt j σ _ _ hz, r.swish_pt j σ _ _ hz] at e
    obtain rfl := r.inj_veilPt j here M hz _ _ _ _ _ e
    rfl
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := (r.fiber_veilPt j here M hz _ _).mp hy
    exact ⟨_, r.drape_veilPt j here M hz _ v hv,r.swish_pt j σ _ _ hz x v hv⟩

lemma tap_swish : r.tap j t ≫ r.swish j σ = (family _ _).turn σ ≫ r.tap j t :=
  ext_ch here fun m z hz x => by
    rw [QP.comp_hom,QP.comp_hom,Sch.comp_app,Sch.comp_app,turn_ch _ _ _ hz,
      tap_ch _ _ _ _ _ hz,tap_ch _ _ _ _ _ hz,swish_pt _ _ _ _ _ hz,map_nsmul]

end Shard

namespace Shard

variable {p : Nat.Primes} {s : Stair p} {g : Tail s} {d₀ : Smoother s}
variable (r : Shard d₀)

variable (B : Vista ℚ) (j t : ℕ)

def crown : Canopy B (r.veil j t) :=
  ⟨_,r.tap j t,r.tap_cover j t,r.tap_surjective _ _ _⟩

variable {t}

/-- The bracket cocycle on the dividing cover. -/
def chip (i : Fin t) : Nibble B (r.tap j t) (ZMod (p.val ^ j)) where
  val y z _ := r.score (s.pulse B j t) i y z
  cocycle e e' := score_cocycle _ (s.pulse_ch B j t)
    ((r.acts_iff _ _).mpr e) ((r.acts_iff _ _).mpr e') i
  move {y z} hy hz e := by
    have h : IsLocallyConstant (fun u => r.score (s.pulse B j t) i (y u) (z u)) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro u
      have he := score_locally _ ((r.acts_iff _ _).mpr (e u)) (s.pulse_lc B j t) i
      filter_upwards [(hy.prodMk hz).continuousAt.eventually he] with v hv
      exact hv ((r.acts_iff _ _).mpr (e v))
    exact h.apply_eq_of_preconnectedSpace _ _

lemma chip_respects (i : Fin t) :
    (r.chip B j i).Respects (cycTw ℚ (p.val ^ j)) :=
  fun u _ _ e => score_equivariant _ ((r.acts_iff _ _).mpr e) i (u.on _)
    (fun f => u.on_map f _) _ (s.pulse_turn j t u _)

def swishLift (σ : Signed t) :
    (r.crown B j t).Lift (r.crown B j t) (r.swish j σ) :=
  .alg ((family _ _).turn σ) (r.tap_swish j σ).symm

lemma chip_swish (σ : Signed t) (i : Fin t) :
    (r.chip B j i).pull (r.swishLift B j σ).box =
      ((σ.sgn i : ℤ) : ZMod (p.val ^ j)) • r.chip B j (σ.perm i) := by
  ext a a' e
  rw [Nibble.smul_val,Int.cast_smul_eq_zsmul]
  change r.score _ i (((family _ _).turn σ).hom.app B.emb a)
    (((family _ _).turn σ).hom.app B.emb a') = _
  obtain ⟨m,z,x,hz,rfl⟩ := onto_ch _ a
  obtain ⟨n,y,hy,rfl⟩ := ((r.acts_iff _ _).mpr e).side hz
  rw [turn_ch _ _ _ hz,turn_ch _ _ _ hz]
  exact score_signed _ (s.pulse_ch B j t) hy hz σ i

lemma chip_val (i : Fin t) {m n : Label (s.D j)} {x y : Fin t → Tor}
    (h : r.Side m x n y) {z : ℂ} (hz : 0 < z.im)
    (d) (hd : y i - x i = mark (p.val ^ j) d) (e) :
    (r.chip B j i).val (ch B.emb m z x) (ch B.emb n z y) e =
      - box (redTile (s.power j) (display m (r.P j))) d :=
  h.score _ (s.pulse_ch B j t) hz i d hd

end Shard

open Sing Hearth
open scoped unitInterval

variable {p : Nat.Primes} {s : Stair p} {g : Tail s} {d₀ : Smoother s}
variable (r : Shard d₀)

namespace Shard

variable (B : Vista ℚ) (j t : ℕ)

/-- Following a vertical loop through division lifts. -/
lemma loopRead_of_chip (i : Fin t) (β : Betti (B.pt (r.veil j t)) (ZMod (p.val ^ j)))
    (hβ : ∀ γ : I → B.pt (vine (s.D j) t), Continuous γ →
      ∀ q : I → B.pt (r.veil j t), (∀ u, q u = B.map (r.tap j t) (γ u)) →
      ∀ e (hc : Continuous q) (cc : (Ch _).Cycle (edge hc)),
      bEval _ _ β ((Ch _).cl _ cc) = -(r.chip B j i).val (γ 0) (γ 1) e) :
    r.LoopRead j t B.emb i β := by
  intro M z hz w hw f hf a ha q hq hc cc
  obtain ⟨m,rfl,rfl⟩ := r.lift (Nat.zero_le j) M w hw
  obtain ⟨y,hy,hN,hδ⟩ := orbit_div (p.val ^ j) f hf a ha
  have side : r.Side m (y 0) m (y 1) := by
    refine ⟨rfl,rfl,?_⟩
    funext i'
    rw [Pi.smul_apply,Pi.smul_apply,eq_comm,← sub_eq_zero,← smul_sub]
    exact (exists_mark _).mp ⟨_, (hδ i').symm⟩
  have cy : Continuous (fun u => ch B.emb m z (y u)) := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    exact (continuousAt_ch _ _ hz (y u)).comp
      (f := fun u => (z,y u)) (continuous_const.prodMk hy).continuousAt
  have h u : q u = (r.tap j t).hom.app B.emb (ch B.emb m z (y u)) := by
    rw [hq,tap_ch _ _ _ _ _ hz,hN]; rfl
  have e := (r.acts_iff _ _).mp (side.acts B.emb hz)
  rw [hβ _ cy q h e hc cc, r.chip_val B j i side hz _ (hδ i), neg_neg]

end Shard

variable {r} {b : ℚ →+* ℂ} {j t : ℕ}

lemma Shard.LoopRead.tick {i : Fin t}
    {β : Betti ((r.veil j t).space.pt b) (ZMod (p.val ^ j))}
    (h : r.LoopRead j t b i β)
    (m : Label (s.D j)) {z : ℂ} (hz : 0 < z.im)
    {π : Jar t → (vine (s.D j) t).space.pt b} (hc : Continuous π)
    (hπ : ∀ x, π x = ch b m z x) (l : Fin (t+t)) :
    bEval _ _ (bPull (((r.mask j t).hom.continuous_app b).comp hc) _ β) (Hearth.tick l) =
      box (redTile (s.power j) (display m (r.P j))) (tile _ (peg l i)) := by
  obtain ⟨f,hf,hj,he⟩ := jarBox_edge l _ (Box.continuous_single l)
    (by simp) (by intro k hk; simp [hk])
  have cg := ((r.mask j t).hom.continuous_app b).comp hc
  have e := push_edge cg (continuous_jarBox.comp (Box.continuous_single l))
  have c := (push cg).cycle (jarRolled.cycle_edge continuous_jarBox l)
  rw [bEval_bPull,Hearth.tick,Rolled.edge,DG.Hom.H_cl,
    DG.cl_congr (hy := e ▸ c) e]
  refine h (redLabel (s.base j) m) z hz _ ?_ f hf _ he _ ?_ _ _
  · rw [redTile_display,r.P_down (Nat.zero_le j)]
  · intro u
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,hπ,
      r.mask_ch j b m hz,funext (hj u)]
    rfl

/-- Correct degree and vertical determinant test, for powers of
the determinant phase to appear after fibre integration. -/
structure Stair.Twill (s : Stair p) (j t : ℕ) (b : ℚ →+* ℂ)
    (d : Betti ((vine (s.D j) t).space.pt b) (ZMod (p.val ^ j))) : Prop where
  deg : (Betti _ _).Deg ((t+t:ℕ):ℤ) d
  vertical (m : Label (s.D j)) (z : ℂ) (hz : 0 < z.im)
    (π : Jar t → (vine (s.D j) t).space.pt b) (hc : Continuous π)
    (hπ : ∀ x, π x = ch b m z x) :
    bEval _ _ (bPull hc _ d) (tock t) =
      s.pitch (le_refl j) t (phase b (rootPt b m z))

lemma Kite.twill_cup (k : Kite g)
    (u : Fin t → Betti ((k.left.veil j t).space.pt b) (ZMod (p.val ^ j)))
    (v : Fin t → Betti ((k.right.veil j t).space.pt b) (ZMod (p.val ^ j)))
    (du : ∀ i, (Betti _ _).Deg 1 (u i)) (dv : ∀ i, (Betti _ _).Deg 1 (v i))
    (hu : ∀ i, k.left.LoopRead j t b i (u i))
    (hv : ∀ i, k.right.LoopRead j t b i (v i)) :
    s.Twill j t b (bCup _ _
      (bPull ((k.left.mask j t).hom.continuous_app b) _ (bRows u))
      (bPull ((k.right.mask j t).hom.continuous_app b) _ (bRows v))) := by
  constructor
  · rw [Nat.cast_add]
    exact (bCup _ _).deg ((bPull _ _).deg₀ (bRows_deg du)) ((bPull _ _).deg₀ (bRows_deg dv))
  · intro m z hz π hc hπ
    rw [bPull_bCup,bPull_bPull,bPull_bPull,bRows_pull,bRows_pull]
    rw [tock_det _ _ _ _
      (fun i => (bPull _ _).deg₀ (du i)) (fun i => (bPull _ _).deg₀ (dv i))
      (fun i => (hu i).tick m hz hc hπ) (fun i => (hv i).tick m hz hc hπ)]
    rw [phase_rootPt _ _ hz,s.pitch_natCast,k.left_P,k.right_P,← redTile_box]
    exact congrArg (· ^ t) (k.box_display j (pow_dvd_pow _ (by omega)) m)

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
