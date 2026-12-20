module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.RigTasks
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Loop.BridgeTask
import OAI.NumberTheory.BSD.RADCOM.C07.D.Exact
import OAI.NumberTheory.BSD.RADCOM.C07.D.Actions
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Period
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

/-!
# Bridge commutation

After two crossings, the band returns; the age lag is twice the gap.
At each epoch put a mask between the crossings. This bridge arrow respects
the old packets by the Frobenius rule twice, and marker, sub-box,
and fold arrows by naturality and tensor compatibility.

We advance the bridge through epochs as in Motion, now after reduction.
The local single-trial win naturality then shows by induction that the
specialized permanent win kernels are carried (lag-adjusted thresholds).
By simultaneous recovery and specialization of the positive observation
lattice this gives carriage of low-mask kernels on this bridge.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Arr

variable {W : Coh} {P : GoodSet}

namespace PhaseRF

private theorem bridge_right [W.Here] [MoveTheory]
    {G : QGroup} {F : PhaseRF W P G} (hf : F.Valid)
    {Y} (hy : W.Neutral Y) {p d} (hp : p ∈ P) (hd : 0 ≤ d)
    (B w) {n} (hn : MeasurableSet n) :
    (F.right Y).bridge p d B w n = F.bridge p d B w n * Y.id := by
  unfold bridge
  rwₒ [right_fam, hf.mobile.loc_right hp hd hy.bundle _ _ hn,
    hf.rf.cross_right hy hp hd (B.cross_mid ..),
    hf.rf.cross_right hy hp hd (B.cross_early ..), comp_mul_id, comp_mul_id]

end PhaseRF


namespace Trials.Rig

variable {T : Tower} [T.CoreBridge] [W.Coords] [W.RRegular P]
    (r : Rig T W P)

/-- Fixed parameters as we advance across epochs. -/
private structure Params where
  built : r.Built
  f : ℕ → Film
  reads : r.Reads f
  ink : Ink
  p : Nat.Primes
  hp : p ∈ P
  d : ℝ
  hd : 0 ≤ d
  n : Set (Z ⊤)
  hn : MeasurableSet n

namespace Params

variable {r} (k : Params r) {j : ℕ} {A A' : HMat ℕ}

private abbrev F (j A) := (r.phase j (k.f j) k.ink).phase A
private abbrev bridge (j A B w) := (k.F j A).bridge k.p k.d B w k.n
private abbrev early (B : Box) := B.early k.p k.d
private abbrev lag (B : Box) := B.gap k.p k.d + B.gap k.p k.d
private abbrev v := W.place k.p
private abbrev red := k.v.red k.d
private abbrev redArr := k.v.redArr k.d
private abbrev spec := k.v.spec k.d

private lemma valid (ha : A.DP (r.y j)) : (k.F j A).Valid :=
  (k.reads.masks ..).phase ha

private lemma bridge_on (j A B w) :
    k.bridge j A B w :ₒ k.red (r.arena j A (k.early B) w).slot ⟶
      k.red (r.arena j A B w).slot :=
  PhaseRF.bridge_on ..

private abbrev res (j A B b w) := k.redArr (r.res j A B b w)

private lemma slot_bundle (r : Rig T W P) (j A B w) :
    W.Bundle (r.arena j A B w).slot :=
  (r.rf_full ..).bundle_S ..


/-! ## Clock compatibility -/

private lemma res_on (j A B b w) :
    k.res j A B b w :ₒ k.red (r.arena j A B w).slot ⟶ k.red (r.arena j A b w).slot :=
  k.v.redArr_on k.d ((r.rf_full ..).valid.res ..)

private lemma spec_clk (j A B w) {b} (h : b ≤ B) :
    k.spec (r.arena j A B w).slot ((r.cell j A B w).clk b) =
      (k.res j A B b w).ker := by
  have f := r.rf_full j A
  have e := ((W.extended k.p).dom ⟨f.bundle_S b w, bot_le⟩).spec_comap_of_epi k.hd
    (f.bundle_S B w) (f.valid.res ..) (f.localEpi_res k.hp h w k.d k.hd)
  rw [comap_bot, (W.place k.p).spec_bot k.hd (f.bundle_S ..), comap_bot] at e
  exact e

private lemma ker_mono (j A B w) {a b} (h : b ≤ B) (g : a ≤ b) :
    (k.res j A B b w).ker ≤ (k.res j A B a w).ker := by
  have f := r.rf_full j A
  unfold res Rig.res redArr
  rwₒ [← f.res_comp h g, k.v.redArr_comp, ker_comp]
  exact ker_le_comap ..

private lemma lag_nonneg (B) : 0 ≤ k.lag B :=
  add_nonneg (Box.gap_nonneg ..) (Box.gap_nonneg ..)

private lemma lag_self (B : Box) : B.box (B.h + k.lag B) = k.early B := by
  refine Box.ext rfl ?_
  rw [Band.h_box_of_nonneg _ (add_nonneg B.h_nonneg (k.lag_nonneg B)),
    lag, ← add_assoc]
  rfl

open PhaseRF

section
variable [BridgeTheory]

private lemma ker_bridge (ha : A.DP (r.y j)) (B w) {b} (h : b ≤ B) :
    (k.bridge j A B w).map (k.res j A (k.early B) (k.early b) w).ker ≤
      (k.res j A B b w).ker := by
  have sq : k.bridge j A b w ⊚ k.res j A (k.early B) (k.early b) w =
      k.res j A B b w ⊚ k.bridge j A B w :=
    BridgeTheory.res (k.valid ha) k.hp k.hd h w k.hn
  have := k.res_on j A (k.early B) (k.early b) w
  have := k.res_on j A B b w
  have := k.bridge_on j A B w
  have := k.bridge_on j A b w
  rwₒ [map_le_iff_le_comap, ← ker_comp, ← sq, ker_comp]
  exact ker_le_comap ..

private lemma ker_bridge_lag (ha : A.DP (r.y j)) (B w) {b} (h : b ≤ B) :
    (k.bridge j A B w).map (k.res j A (k.early B) (b.box (b.h + k.lag B)) w).ker ≤
      (k.res j A B b w).ker := by
  have gap := Box.gap_mono (p := k.p) h (le_refl k.d)
  refine le_trans ((k.bridge j A B w).map_mono (k.ker_mono j A (k.early B) w ?_ ?_))
    (k.ker_bridge ha B w h)
  · rw [← k.lag_self]
    exact Box.box_le_box h.1 (add_le_add h.2 le_rfl)
  · rw [← k.lag_self]
    exact Box.box_le_box le_rfl (add_le_add le_rfl (add_le_add gap gap))


/-! ## Fresh trial -/

private lemma natural_mark (ha : A.DP (r.y j)) (ha' : A'.DP (r.y j))
    {s} (hs : s ∈ T.H (A'-A)) (B w) :
    k.bridge j A' B w ⊚
        k.redArr ((W.vertex P (.slot (k.early B) w)).arr (r.mark j A A' s)) =
      k.redArr ((W.vertex P (.slot B w)).arr (r.mark j A A' s)) ⊚ k.bridge j A B w :=
  BridgeTheory.natural (k.valid ha) (k.valid ha') {
    fam := r.hom (r.marker_map_on ha ha' s)
    proj := fun B w _ hm => (k.reads.masks j k.ink).proj_map ha ha' hs B w hm
  } k.hp k.hd B w k.hn

private lemma fresh {t : Draw} (ht : t.At (r.y j) A) (B w) {e e' l}
    (hs : t.Shift (k.early B) B e e' l (k.lag B)) (i s) :
    (k.bridge j A B w * (r.o.x t).id).map
        (k.spec ((r.arena j A (k.early B) w).slot * r.o.x t)
          (r.o.win (r.arena j A (k.early B) w) t e l i s)) ≤
      k.spec ((r.arena j A B w).slot * r.o.x t)
        (r.o.win (r.arena j A B w) t e' l i s) := by
  refine r.furnished.spec_carries k.hp k.hd
    (L := r.arena j A (k.early B) w) (L' := r.arena j A B w)
    ⟨r.armed j,ht⟩ ⟨r.armed j,ht⟩ hs (k.bridge_on j A B w) ?_
    (fun _ => k.ker_bridge_lag ht.dp B w) (k.bridge_on j (A+t.rise) B w)
    (fun _ h => k.natural_mark ht.dp (r.rise_dp ht) (by simpa using h) B w) i s
  intro z b
  exact BridgeTheory.packet (k.valid ht.dp) k.hp k.hd
    (show T.E.Good k.p from r.input.primes .E k.p k.hp)
    (r.packet ht.dp ht.y) B w k.hn z b
    (fun C g => (k.reads.masks ..).proj_packet ht.dp C w k.hn ht.y g b)

end

/-! ## Fold step -/

private abbrev fold (j A B w) := k.redArr (r.fold j A (.slot B w))

private lemma fold_on (ha : A.DP (r.y j)) (B w) :
    k.fold j A B w :ₒ (k.red (r.step j A B w).slot * r.x j) ⟶
      k.red (r.arena j A B w).slot := by
  have h := k.v.redArr_on k.d (r.fold_on ha B w)
  rw [k.v.red_mul] at h
  exact h

private lemma step_bundle (r : Rig T W P) (j A B w) :
    W.Bundle ((r.step j A B w).slot * r.x j) :=
  (slot_bundle r ..).mul (r.x_bundle j)

private lemma spec_gfold (ha : A.DP (r.y j)) (B w)
    {U} (hu : U ≤ ((r.step j A B w).gslot * r.gx j).full) :
    k.spec (r.arena j A B w).slot ((r.gfold j A B w).map U) =
      (k.fold j A B w).map (k.spec ((r.step j A B w).slot * r.x j) U) :=
  ((W.extended k.p).dom ⟨step_bundle r j A B w, by rwₒ [W.η.ob_mul]; exact hu⟩).spec_map_of_mono
    k.hd (slot_bundle ..) (r.fold_on ha B w) (k.v.iso_redArr k.d (r.fold_iso ha _)).mono

variable [Decoder] [MoveTheory] [BridgeTheory]

private lemma bridge_fold (ha : A.DP (r.y j)) (B w) :
    k.bridge j A B w ⊚ k.fold j A (k.early B) w =
      k.fold j A B w ⊚ k.bridge (j+1) (r.grow j A) B w * (r.x j).id := by
  have hf := k.valid (r.dp_grow ha)
  have h := BridgeTheory.natural (hf.right (r.x_neutral j) (r.x_pos j)) (k.valid ha)
    (f := r.fold j A) { fam := r.fold_hom ha
                        proj := fun C u _ hm =>
                          k.built.proj_gfold ha C u (hm.preimage k.ink.measurable_label) }
    k.hp k.hd B w k.hn
  rw [bridge_right hf (r.x_neutral j) k.hp k.hd B w k.hn] at h
  exact h

private lemma carry_fold (ha : A.DP (r.y j)) (B w)
    {U V}
    (hu : U ≤ ((r.step j A (k.early B) w).gslot * r.gx j).full)
    (hv : V ≤ ((r.step j A B w).gslot * r.gx j).full)
    (le : (k.bridge (j+1) (r.grow j A) B w * (r.x j).id).map
        (k.spec ((r.step j A (k.early B) w).slot * r.x j) U) ≤
      k.spec ((r.step j A B w).slot * r.x j) V) :
    (k.bridge j A B w).map
        (k.spec (r.arena j A (k.early B) w).slot ((r.gfold j A (k.early B) w).map U)) ≤
      k.spec (r.arena j A B w).slot ((r.gfold j A B w).map V) := by
  have := k.fold_on ha (k.early B) w
  have := k.fold_on ha B w
  have := k.bridge_on j A B w
  have := k.bridge_on (j+1) (r.grow j A) B w
  rwₒ [k.spec_gfold ha _ _ hu, k.spec_gfold ha _ _ hv,
    ← map_comp, k.bridge_fold ha, map_comp]
  exact map_mono _ le

/-! ## Induction and masks -/

private lemma win (ha : A.DP (r.y j)) (B w) (t : ℕ) {e e' l}
    (eql : e = e' + l*k.lag B)
    (he : (r.cell j A (k.early B) w).Legal ⟨t,e,l⟩)
    (he' : (r.cell j A B w).Legal ⟨t,e',l⟩)
    (i s) :
    (k.bridge j A B w).map (k.spec (r.arena j A (k.early B) w).slot
        ((r.cell j A (k.early B) w).win ⟨t,e,l⟩ i s)) ≤
      k.spec (r.arena j A B w).slot ((r.cell j A B w).win ⟨t,e',l⟩ i s) := by
  induction t generalizing j A with
  | zero =>
    rw [win_zero, win_zero]
    exact k.carry_fold ha B w (r.furnished.le (r.game ha ..) ..)
      (r.furnished.le (r.game ha ..) ..)
      (k.fresh (r.draw_at ha) B w ⟨k.lag_nonneg _, (k.lag_self B).le, eql, he, he'⟩ i s)
  | succ t ih =>
    rw [legal_step] at he he'
    have d := r.dp_grow ha
    have u := k.built.win_le d (k.early B) w ⟨t,e,l⟩ i s
    have v := k.built.win_le d B w ⟨t,e',l⟩ i s
    have u' := (W.extended k.p).dom ⟨slot_bundle ..,u⟩
    have v' := (W.extended k.p).dom ⟨slot_bundle ..,v⟩
    rw [win_succ, win_succ]
    apply k.carry_fold ha
    · rw [Ob.full_mul]; exact mul_le_mul' u le_rfl
    · rw [Ob.full_mul]; exact mul_le_mul' v le_rfl
    · unfold spec Params.v
      rw [u'.spec_mul_full k.hd (r.x_bundle j), v'.spec_mul_full k.hd (r.x_bundle j),
        map_mul_id _ le_rfl]
      · exact mul_le_mul' (ih d he he') le_rfl
      · rw [(k.bridge_on ..).src]
        exact u'.spec_le k.hd

private lemma mask (ha : A.DP (r.y j)) (B w) {M} (hm : MeasurableSet M) :
    Carrier.sends k.p k.d (r.arena j A (k.early B) w).slot (r.arena j A B w).slot
      (k.bridge j A B w)
      ((r.cell j A (k.early B) w).mask M) ((r.cell j A B w).mask M) := by
  refine Carrier.Observes.mask (k := 0) (g := k.lag B) ?_
    (k.built.exact ha k.hp k.hd (k.early B) w)
    (k.built.exact ha k.hp k.hd B w) (k.bridge_on ..) hm
  refine ⟨le_refl B.band, ?_, fun _ => rfl, k.win ha B w⟩
  intro b h
  have h' : k.early b ≤ k.early B := Box.early_mono h le_rfl
  refine ⟨k.early b, h', rfl, ?_⟩
  have g := k.ker_bridge ha B w h
  rw [← k.spec_clk j A _ w h', ← k.spec_clk j A B w h] at g
  exact g

private lemma finish [LocalTheory] (ha : A.DP (r.y j)) (B w)
    {m} (hm : MeasurableSet m) :
    (k.F j A).loc k.p k.d B w m ⊚ k.bridge j A B w =
      k.bridge j A B w ⊚ (k.F j A).loc k.p k.d (k.early B) w m := by
  have L := (k.valid ha).local k.hp k.hd
  have ker (b) {n} (hn : MeasurableSet n) :
      ((k.F j A).loc k.p k.d b w n).ker =
        k.spec (r.arena j A b w).slot ((r.cell j A b w).mask (k.ink.label ⁻¹' n)) := by
    rw [← (k.built.decoded ha b w).ker_proj (hn.preimage k.ink.measurable_label)]
    exact L.ker_spec b w hn
  symm
  rw [((L.masks (k.early B) w).proj hm).intertwine_iff ((L.masks B w).proj hm)
      (show k.bridge j A B w :ₒ _ ⟶ _ from k.bridge_on ..),
    ← (L.masks (k.early B) w).ker_compl hm, ← (L.masks B w).ker_compl hm,
    ker _ hm, ker _ hm, ker _ hm.compl, ker _ hm.compl]
  exact ⟨k.mask ha B w (hm.compl.preimage k.ink.measurable_label),
    k.mask ha B w (hm.preimage k.ink.measurable_label)⟩

end Params

public theorem loopThm [Decoder] [PhaseRF.MoveTheory] [PhaseRF.LocalTheory]
    [PhaseRF.BridgeTheory] : LoopThm where
  commutes := by
    intro _ _ _ _ _ _ _ _ _ _ r hb f hr _ _ ha i
    constructor
    intro p d hp hd B w _ n hm hn
    exact (Params.mk hb f hr i p hp d hd.le n hn).finish ha B w hm

end Trials.Rig
end OAI.NumberTheory.BSD.RADCOM
