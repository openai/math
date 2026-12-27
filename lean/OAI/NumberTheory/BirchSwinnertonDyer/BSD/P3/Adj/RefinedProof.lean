module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Fused
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Translation.ResultsFits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SoundPlus

/-!
# Refined bound

Apply the common estimate on phase projectors.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Adj
open SharedCat P2 Marker Common.Hodge
open scoped NNReal
attribute [-simp] End.one_def End.mul_def
-- Keep a common ambient context (e.g. pole hypotheses) on auxiliary lemmas

variable {p : Nat.Primes}

open _root_.MeasureTheory MeasureTheory Filter

variable {K : Level}

lemma reads_phase {R : Type*} [Ring R] {L : WindowActions p R} {e : R}
    {D : ℝ≥0} {t : AInf p →+* R} {E : Events (Phase p) R} {g : GQ}
    (stamp : L.marker.StampPhase t E 1 (Duration.window p D).val)
    (time : ∀ B, MeasurableSet B → E (Phase.time ⁻¹' B) = L.time B)
    (h : ∀ s, MeasurableSet s → (∀ q : Phase p, K.res q.rep.g = K.res g → q ∈ s) → E s * e = e) :
    Reads L e D K g t where
  kill := by simpa using stamp.killed
  depth a ha := by
    suffices t (AInf.teich a) * E Set.univ = 0 by simp at this; simp [this]
    refine stamp.depth _ _ (Eventually.of_forall fun q _ => le_trans (WithTop.coe_le_coe.mpr ?_) ha)
    simp only [Duration.window,Duration.const_apply]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ q.delta_pos).mpr ?_) D.coe_nonneg
    exact (div_le_iff₀' (by exact_mod_cast p.prop.pos)).mp q.lt_delta.le
  fires_sharp {z} hz a ha j := by
    intro o B hm _ I J d hi hj leap
    let s := {q : Phase p | q.readRep (g z) = (TiltInt.sharp a).val}
    have ms : MeasurableSet s := Phase.measurableSet_readRep _ {_}
    have he := h s ms (fun q hq => show _ = _ from by
      rw [Phase.readRep_apply,color_base hq hz,ha]; rfl)
    have jmp := (stamp.jump (j := j) (r := d) (s := Phase.time ⁻¹' B ∩ s) (b := a)
      (pInt_of_integer (hz.action g).int)
      (Eventually.of_forall fun _ h => h.2)
      (sharp_pFlat p) hi hj (Eventually.of_forall fun q h => by
        simpa [Duration.window,(Phase.period_pos p).ne'] using leap _ h.1)).mul e
    rw [E.inter (hm.preimage Phase.measurable_time) ms,time B hm,jumpFactor_one,
      map_one,one_mul,mul_assoc,he,phi_teich] at jmp
    exact jmp

open WeilGroup

private lemma offset (g : WeilGroup p) (a : TiltInt p) (j : ℤ) :
    (TiltInt.phi ^ j) (g.hatTilt a) = (TiltInt.phi ^ (j-g.deg)) (gal g • a) := by
  rw [sub_eq_add_neg,zpow_add,RingAut.mul_apply,hatTilt_apply,phi_smul (j := -g.deg)]

private lemma offset_k0 (g : WeilGroup p) (a : k0 p) (j : ℤ) :
    (TiltInt.phi ^ (j-g.deg)) (gal g • algebraMap _ (TiltInt p) a) =
      (TiltInt.phi ^ j) (algebraMap _ _ a) := by
  have h := g.congruent
  rw [← localDegreeMap_eq_one_iff, map_div, map_zpow, localDegreeMap_frob, div_eq_one] at h
  rw [TiltInt.smul_algebraMap,k0.smul_eq _ _ h,TiltInt.phi_zpow_k0,TiltInt.phi_zpow_k0,
    ← RingAut.mul_apply, ← zpow_add, sub_add_cancel]

variable {I : Type} [Finite I] [LinearOrder I]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [LengthInf D]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {X : Sh I (Twist I (RefinedPole p) Seam) C}
variable {Q : C ⥤ D} [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
variable {c : ℝ} (S : Sounder X Q c) {x y : I} (xy : Twins x y)

variable (A : PhaseActions p 1 X)
variable (W : (i : I) → WindowActions p (TowerEnd X [window p i 1]))

open TowerEnd PhaseActions
open QSlot (Live)

local notation "Op" => TowerEnd X (pairAxes p x y)

omit [Finite I] [LinearOrder I] in
private lemma sub [Finite I] [LinearOrder I] {x y : I} (xy : Twins x y) (i) :
    [window (P := RefinedPole p) (S := Seam) p i 1] ⊆ pairAxes p x y := by
  rcases xy.cases i with rfl|rfl <;> simp [pairAxes]

omit [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C] in
private lemma live [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I (RefinedPole p) Seam) C} {x y : I} (xy : Twins x y)
    (i : I) {qs} (h : Live X (pairAxes p x y) qs) :
    Live X [expPin p i 1] qs :=
  live_expPin_iff.mpr (h.subset (sub xy i))

include xy

private def wide (i : I) : WindowActions p Op :=
  (W i).map (widen (sub xy i))

private def focus (i : I) : TowerEnd X [expPin p i 1] →+* Op :=
  restrict (fun _ => live xy i)

private def coeff (i : I) : AInf p →+* Op :=
  (focus xy i).comp (A.scalar i)

private def restrictPair : TowerEnd X (pairExp p x y) →+* Op :=
  restrict fun _ h d hd => by
    simp [pairExp] at hd
    rcases hd with rfl|rfl
    · exact live xy x h _ List.mem_cons_self
    · exact live xy y h _ List.mem_cons_self

variable (U : Set (Phase p × Phase p))

private def spot : Op := restrictPair xy (A.pair xy.ne U)

private lemma comm_spot (i a) : Commute (spot xy A U) (coeff xy A i a) :=
  (comm_iff ..).mp (fun qs _ hy =>
    A.pair_act_comm xy.ne i U _ qs _ (live xy i hy))

private lemma comm (i j a b) : Commute (coeff xy A i a) (coeff xy A j b) :=
  (comm_iff ..).mp (fun qs hx hy =>
    A.act_comm i j _ _ qs (live xy i hx) (live xy j hy))

variable {A W} (h : A.Fits W)
include h

private lemma clear_coeff (i j a) : (wide xy W j).Clear (coeff xy A i a) := by
  intro k
  rw [wide,WindowActions.map_eval]
  exact (comm_iff ..).mp (fun qs hx hy => h.act_comm i j _ k qs (live xy i hx)
    (hy.subset (sub xy j)))

private lemma clear_spot (i) : (wide xy W i).Clear (spot xy A U) := by
  by_cases m : MeasurableSet U
  · intro k
    rw [wide,WindowActions.map_eval,spot,PhaseEvents.pair_eq _ _ m]
    exact (comm_iff ..).mp (fun qs _ hy =>
      h.joint_comm _ i _ k qs _ (hy.subset (sub xy i)))
  · rw [spot,Events.not_measurable _ m,map_zero]
    exact .zero

omit h

private lemma spot_hit (i : I) {s} (hs : MeasurableSet s)
    (hx : i = x → ∀ᵐ q, q ∈ U → q.1 ∈ s)
    (hy : i = y → ∀ᵐ q, q ∈ U → q.2 ∈ s) :
    focus xy i (A.event i s) * spot xy A U = spot xy A U := by
  by_cases m : MeasurableSet U
  swap
  · simp [spot,Events.not_measurable _ m]
  have hit (V : Set (Phase p × Phase p)) (mv : MeasurableSet V) (h : ∀ᵐ q, q ∈ U → q ∈ V) :
      restrictPair xy (A.pair xy.ne V) * spot xy A U = spot xy A U := by
    rw [spot,← map_mul, ← Events.inter _ mv m,
      A.pair_ae _ (mv.inter m) m ?_]
    exact h.mono fun _ h => propext ⟨fun h => h.2,fun v => ⟨h v,v⟩⟩
  rcases xy.cases i with rfl|rfl
  · have e := hit _ (hs.preimage measurable_fst) (hx rfl)
    rw [A.pair_fst _ hs] at e
    exact e
  · have e := hit _ (hs.preimage measurable_snd) (hy rfl)
    rw [A.pair_snd _ hs] at e
    exact e

variable {B : ℝ} {E : Cut Seam} (hE : E.val.Compact) (hb : Bounded E.val B)
  (s : ℝ≥0) (d : Twist I (RefinedPole p) Seam)

local notation "wire" => S.wire p xy.ne hE s d
local notation "t" i:max => RingHom.comp wire (coeff xy A i)

include h hb in
private lemma reads (i) (g : GQ)
    (hx : i = x → ∀ᵐ q, q ∈ U → K.res q.1.rep.g = K.res g)
    (hy : i = y → ∀ᵐ q, q ∈ U → K.res q.2.rep.g = K.res g) :
    Reads ((wide xy W i).map wire) (wire (spot xy A U)) (cover B s) K g (t i) := by
  refine reads_phase (D := roof hb.one s)
    (E := ((A.event i).map (focus xy i)).map wire) ?_ ?_ ?_
  · exact (h.stamp i _ (live xy i (S.live_contact p xy.ne hE s))
      (Duration.window ..) (by rw [durationPin_window]; exact kill_cover S xy s hb i)).map
      (S.sample _ (S.regular_contact p xy.ne E s) d)
  · intro V hm
    rw [Events.map_apply,Events.map_apply,h.time i V hm]; rfl
  · intro V hm hv
    rw [Events.map_apply,Events.map_apply,← map_mul,spot_hit _ _ _ hm]
    · exact fun e => (hx e).mono (fun _ h m => hv _ (h m))
    · exact fun e => (hy e).mono (fun _ h m => hv _ (h m))

variable (align : ∀ a : Wk0 p, coeff xy A x (algebraMap _ _ a) =
  coeff xy A y (algebraMap _ _ a))

include hb h align in
private lemma linked (gx gy : GQ) (g : WeilGroup p)
    (r : Fin (count p B g.deg) ↪ k0 p)
    (hr : ∀ i, Close K (algebraMap _ (TiltInt p) (r i)))
    (color : ∀ᵐ q, q ∈ U →
      K.res q.1.rep.g = K.res gx ∧ K.res q.2.rep.g = K.res gy)
    (seam : ∀ a, 0 < E.val a →
      K.res a.g = K.res (gx * (ratPlace p).loc (gal g) * gy⁻¹)) :
    Linked ((wide xy W x).map wire) ((wide xy W y).map wire) (wire (spot xy A U))
      E.val B g.deg s K gx gy (gal g) (t x) (t y) where
  left := reads S xy U h hE hb s d x gx (fun _ => color.mono fun _ h m => (h m).1)
    (fun e => False.elim (xy.ne e))
  right := reads S xy U h hE hb s d y gy (fun e => False.elim (xy.ne e.symm))
    (fun _ => color.mono fun _ h m => (h m).2)
  clear_x a := Inert.map ⟨clear_coeff xy h _ _ _,clear_coeff xy h _ _ _⟩ _
  clear_y a := Inert.map ⟨clear_coeff xy h _ _ _,clear_coeff xy h _ _ _⟩ _
  event_x _ := (comm_spot ..).map wire
  event_y _ := (comm_spot ..).map wire
  scalar _ _ := (comm ..).map wire
  seam := seam
  picks := by
    refine ⟨r,fun i => ⟨hr i, fun j => ?_⟩⟩
    simp only [knob,offset_k0,TiltInt.phi_zpow_k0,AInf.teich_wk0,RingHom.comp_apply,align]

omit [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] xy in
private lemma diff_eq [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {c : ℝ} (S : Sounder X Q c) {x y : I} (xy : Twins x y) {A : PhaseActions p 1 X}
    {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0) (d : Twist I (RefinedPole p) Seam)
    (g : WeilGroup p) (a : TiltInt p) (j : ℤ)
    (l : Live X (pairExp p x y) (contactCuts p x y E s)) :
    S.listen _ (S.regular_contact p xy.ne E s) d _ l (A.jumpDiff x y a g j) =
      diff ((S.wire p xy.ne hE s d).comp (coeff xy A x))
        ((S.wire p xy.ne hE s d).comp (coeff xy A y)) (gal g) g.deg a j := by
  rw [jumpDiff,map_sub,offset]; rfl

include h align in
private lemma adjugate (f : Weld S xy (wide xy W x) (wide xy W y)) :
    A.Adjugate S xy.ne := by
  intro b i
  let B := max 1 b
  let r : Fin (count p B i) ↪ k0 p :=
    (Function.Embedding.mk Fin.val Fin.val_injective).trans (Infinite.natEmbedding _)
  obtain ⟨K₀,hK₀⟩ := Close.exists_grid r
  refine ⟨rate p B i, le_trans (by norm_num) (rate_ge ..),K₀,?_⟩
  rintro K le E hE thick span gx gy g rfl seam U color a ⟨z,hz,hi,hn⟩ j s d l
  have hb : Bounded E.val B := ⟨le_max_left ..,fun _ => (thick _).trans (le_max_right ..),
    fun _ h => (span _ h).trans (le_max_right ..)⟩
  obtain ⟨P⟩ := f.engine hE hb s d (spot xy A U)
    ⟨clear_spot xy U h x,clear_spot xy U h y⟩
    ((Events.idempotent ..).map _)
  dsimp only
  rw [map_mul,diff_eq S xy hE]
  exact (linked S xy U h hE hb s d align gx gy g r (fun _ => (hK₀ _).mono le)
    color seam).decays hb.one P a ⟨_,⟨hz,hi⟩,hn⟩ j

end BSD.P3.Adj

namespace BSD.P3.Adj
open SharedCat P2

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}

public theorem refined_proof (M : Refinement R z p p)
    (B : AxBlock (Refinement.Axis z) I) (h : Twins x y) :
    (M.phaseActions 1 B).Adjugate (M.sounder 1 B) h.ne := by
  refine adjugate _ h (M.phase_fits 1 B) ?_ ?_
  · intro a
    simp only [coeff,RingHom.comp_apply,M.phase_wk0]
    rfl
  · have left := M.broadcast 1 B x rfl
    have right := M.broadcast 1 B y rfl
    refine (fused _ h left.laws right.laws (M.windowStamp ..) (M.windowStamp ..)
      (M.window_comm 1 B h.ne) fun o => ⟨inkPair _ _ _ ?_ ?_ ?_ left.marker right.marker⟩).toWeld
    · intro; rfl
    · intro; rfl
    · exact fun _ _ _ _ => M.fan_commute _ _ _ rfl rfl h.ne

end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
