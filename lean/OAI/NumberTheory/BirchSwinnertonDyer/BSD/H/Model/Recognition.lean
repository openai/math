module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Adjust
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Projection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Identify

/-!
# Recognizing boxes from emitting rays

Transport a palette runner, presented just in metric terms, to a winner
(native box predicate) of the model interpretation. And back.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open CAT _root_.CategoryTheory CategoryTheory H2 P2 Count _root_.Filter Filter SharedCat Slot

variable {σ : Scale} {F : Level} {G : Rig}
  {A : Anchored (places F) G σ} {Q : Bouquet A} {v : FPlace F}


abbrev ccTag (D : CountCat σ) := ((CC σ).obj D).label

variable {R : Realm Q (CC σ)}

namespace Showing
variable (S : Showing R v) (r : Request σ F) (M : Radix σ) {h : ℝ}

def panel (h : ℝ) : (R.atlas.loc v h).Cut (r.reel M) :=
  S.cinema.eval h M ((r.wash v).job r.B r.c h)

lemma panel_rank (ha : r.B.Active v.p M.width) (hh : 0 ≤ h) :
    codim (S.panel r M h) = h * r.rank :=
  S.cinema.codim_basic _ _ _ ha hh

lemma norm (ha : r.B.Active v.p M.width) (hh : 0 ≤ h) :
    dist 0 (R.stamp v hh (S.panel r M h)) ^ 2 = h ^ 2 * r.rank := by
  rw [Realm.stamp, Portal.norm_view]
  exact S.screen_norm M ((r.wash v).steep r.B r.c) hh _ (fun _ ht =>
    (S.vol_screen ..).trans (S.panel_rank r M ha ht))

lemma panel_eq (hh : 0 ≤ h) :
    S.panel r M h = (R.atlas.loc v h).pull (digit _ _ M _ _)
      ((S.film h).draw (r.mask v h)) :=
  (S.good hh).eval_of M ((r.wash v).cap ..) ((r.wash v).presents r.B r.c hh le_rfl)

variable {z : A.st (some v) (ccTag (r.reel M))}

lemma writes_iff (hh : 0 ≤ h) (hz : z ∈ Q.set (some v) (ccTag (r.reel M))) :
    S.s.Writes r M h z ↔
      (A.send z 0 ∧ A.send z (R.stamp v hh (S.panel r M h))) := by
  have hf : (r.mask v h).Cap h := (r.wash v).cap ..
  change _ ∧ _ ↔ _
  rw [A.c_zero,S.panel_eq r M hh]
  refine and_congr_right fun lo => ?_
  rw [R.pull_stamp v hh (r.readTag_rep v M h) hz lo,S.stamp_draw hh hf]
  rfl

lemma writes_stamp (hh : 0 ≤ h) (Y : (R.atlas.loc v h).Cut (r.reel M)) :
    S.s.Writes r M h (R.stamp v hh Y) ↔ Y ≤ S.panel r M h :=
  (S.writes_iff r M hh (R.stamp_mem ..)).trans (by
    rw [and_iff_right (R.stamp_low ..),R.send_stamp])

lemma support (ha : r.B.Active v.p M.width) (hh : 0 ≤ h)
    (hz : z ∈ Q.set (some v) (ccTag (r.reel M)))
    (w : S.s.Writes r M h z) :
    h ^ 2 * r.rank + dist z (R.stamp v hh (S.panel r M h)) ^ 2 ≤ dist 0 z ^ 2 := by
  rw [← S.norm r M ha hh]
  exact R.norm_test v hh hz _ ((S.writes_iff r M hh hz).mp w).2

lemma norm_le (ha : r.B.Active v.p M.width) (hh : 0 ≤ h)
    (hz : z ∈ Q.set (some v) (ccTag (r.reel M)))
    (w : S.s.Writes r M h z) : h ^ 2 * r.rank ≤ dist 0 z ^ 2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (S.support r M ha hh hz w)

lemma exact_stamp (ha : r.B.Active v.p M.width) (hh : 0 ≤ h)
    (hz : z ∈ Q.set (some v) (ccTag (r.reel M)))
    (w : S.s.Writes r M h z) (hn : dist 0 z ^ 2 ≤ h ^ 2 * r.rank) :
    z = R.stamp v hh (S.panel r M h) := by
  have e := (S.support r M ha hh hz w).trans hn
  rw [add_le_iff_nonpos_right, sq_nonpos_iff, dist_eq_zero] at e
  exact e

/-- An emitting ray in one active place yields a generic predicate
of exact rank. -/
lemma flag (ha : r.B.Active v.p M.width) {x}
    (hx : x ∈ Q.set none (ccTag (r.reel M))) (hf : A.h x ≠ ⊤)
    (hn : dist 0 x ^ 2 ≤ r.rank)
    (hw : ∀ h, 0 < h → S.s.Writes r M h (A.R v (scale h x))) :
    ∃ X : R.atlas.gen.Cut (r.reel M), R.flag X = x ∧ codim X = r.rank := by
  have e (h) (hh : 0 < h) :
      A.R v (scale h x) = R.stamp v hh.le (S.panel r M h) := by
    refine S.exact_stamp r M ha hh.le (Q.spec v (Q.scale h hx)) (hw h hh) ?_
    rw [A.norm_R,dist_zero_scale hh.le,mul_pow]
    exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)
  have e₁ := e 1 zero_lt_one
  rw [scale_one] at e₁
  have er : A.coord none x = r.rank := by
    rw [← A.coord_R v,e₁,R.coord_stamp]
    change codim _ = _
    rw [S.panel_rank r M ha zero_le_one,one_mul]
  have en : dist 0 x ^ 2 = A.coord none x := by
    rw [er,← A.norm_R v,e₁,S.norm r M ha zero_le_one]
    ring
  obtain ⟨X,rfl⟩ := R.exists_flag_of_stamp hx hf en v fun h hh => ⟨_,(e h hh).symm⟩
  exact ⟨X,rfl,(R.coord_flag X).symm.trans er⟩

end Showing

variable {S : Set (FPlace F)} {P : Palette A.toBurner S}

namespace Palette.Selected

variable (R) (hp : P.Selected Q)

def showing (v) (hv : v ∈ S) : Showing R v := ⟨_,hp v hv⟩

def venue : Venue R.atlas S := ⟨fun v hv => (hp.showing R v hv).cinema⟩

variable {r : Request σ F} {M : Radix σ} {t : Tariff}

lemma writes_iff (X : R.atlas.gen.Cut (r.reel M)) (hv : v ∈ S) {h} (hh : 0 ≤ h) :
    (P.sketch v hv).Writes r M h (A.R v (scale h (R.flag X))) ↔
      R.atlas.red v h X ≤ (hp.venue R).eval r M v hv h :=
  (iff_of_eq (congrArg _ (R.stamp_red v hh X).symm)).trans
    ((hp.showing R v hv).writes_stamp r M hh _)

lemma wins {x} (hx : x ∈ Q.set none (ccTag (r.reel M))) (hr : P.Runner t r M x)
    (hv : v ∈ S) (ha : r.B.Active v.p M.width) :
    ∃ X, (hp.venue R).Winner t r M X := by
  obtain ⟨X,rfl,he⟩ := (hp.showing R v hv).flag r M ha hx hr.finite.ne hr.norm (hr.writes _ hv)
  refine ⟨X,he,?_,?_⟩
  · rw [R.ht,Cost.enn_le_ofReal (r.price_nonneg t M.nonneg)]
    exact hr.height
  intro u hu h hh
  rcases hh.eq_or_lt with rfl|hh
  · have e : (⊥ : (R.atlas.loc u 0).Cut (r.reel M)) = ⊤ := by
      rw [← codim_eq_zero,codim_bot,R.loc_len u le_rfl,zero_mul]
    exact le_top.trans (e.ge.trans bot_le)
  exact (hp.writes_iff R X hu hh.le).mp (hr.writes _ hu h hh)

lemma runs {X} (hw : (hp.venue R).Winner t r M X) :
    ∃ x ∈ Q.set none (tag (r.reel M)), P.Runner t r M x := by
  have hn : dist 0 (R.flag X) ^ 2 = r.rank :=
    (R.flag_norm_sq X).trans ((R.coord_flag X).trans hw.rank)
  have ht := hw.price
  rw [R.ht,Cost.enn_le_ofReal (r.price_nonneg t M.nonneg)] at ht
  exact ⟨_,R.flag_mem X, Q.centered (R.flag_mem X), hn.le, ht,
    fun u hu _ hh => (hp.writes_iff R X hu hh.le).mpr (hw.red _ hu _ hh.le)⟩

lemma shrink (S' : Set (FPlace F)) (h : S' ⊆ S) (hp : P.Selected Q) :
    (P.shrink S' h).Selected Q := fun _ hu => hp _ (h hu)

end Palette.Selected

namespace Palette

variable (R) {L : Roll F} {t : Tariff}

/-- Arbitrarily wide runners selected. -/
def Ocean (P : Palette A.toBurner S) (t : Tariff) (Q : Bouquet A) : Prop :=
  P.Selected Q ∧ ∀ (r : Request σ F) (w : ℝ), ∃ M : Radix σ, w ≤ M.width ∧
    ∃ x ∈ Q.set none (tag (r.reel M)), P.Runner t r M x

include R in
lemma Ocean.finish {P : Palette A.toBurner L.all} (ho : P.Ocean t Q) :
    (P.shrink L.core L.core_subset).Finished t Q := by
  have hc := ho.1.shrink L.core L.core_subset
  refine ⟨hc,?_⟩
  intro r M hM
  obtain ⟨N,hN,x,hx,hr⟩ := ho.2 r (max (r.B.h * logPeriod L.q) (M.width+1))
  obtain ⟨hN,hlt⟩ := max_le_iff.mp hN
  obtain ⟨v,hv⟩ := L.nonempty
  obtain ⟨Y,hY⟩ := ho.1.wins R hx hr hv (L.active _ _ hN v hv)
  obtain ⟨_,hX⟩ := Venue.adjust hY hM hN ((lt_add_one _).trans_le hlt)
  exact hc.runs R hX

lemma Finished.complete (hf : P.Finished t Q) : P.Complete t :=
  fun r M hm => let ⟨x,_,h⟩ := hf.2 r M hm; ⟨x,h⟩

lemma Finished.supply {P : Palette A.toBurner Set.univ} (hf : P.Finished t Q)
    (r : Request σ F) (M : Radix σ) (hM : r.B.h * Real.log 2 ≤ M.width) :
    ∃ X, (hf.1.venue R).Winner t r M X := by
  obtain ⟨v,hv⟩ := place_two F
  obtain ⟨x,hx,hr⟩ := hf.2 r M hM
  exact hf.1.wins R hx hr trivial (active_two _ _ hM hv)

end Palette

/-! ### Stepping -/

variable {J : Rig} {B : Anchored (places F) J σ} (f : Step A B)

namespace Sketch

def step (s : Sketch A.toBurner v) : Sketch B.toBurner v where
  mark y := f.map _ (s.mark y)
  centered y := f.centered (s.centered y)
  full e _ ht := by rw [s.full e ht,f.map_c]
  dist_mark y z := by rw [f.dist_map (s.centered y) (s.centered z),s.dist_mark]
  emits y z d h := (f.emits (s.centered y) (s.centered z) _).2 (s.emits y z d h)

variable {s : Sketch A.toBurner v} {r : Request σ F} {M : Radix σ} {h : ℝ}

lemma Writes.step {z} (hw : s.Writes r M h z) (hz : Centered z) :
    (s.step f).Writes r M h (f.map _ z) := by
  refine ⟨?_,(f.emits hz (s.centered _) _).2 hw.2⟩
  rw [← f.map_c]
  exact (f.emits hz (A.centered_c _ trivial _) _).2 hw.1

end Sketch

def Chosen (Q' : Bouquet B) : Prop :=
  ∀ j D (x : A.st j D), Centered x → f.map j x ∈ Q'.set j D

variable {Q' : Bouquet B} {f}

lemma Chosen.sketch (hk : Chosen f Q') (s : Sketch A.toBurner v) :
    (s.step f).Selected Q' :=
  fun y => hk _ _ _ (s.centered y)

/-- Writes has metric force already in centered states before
a saturated extension. -/
lemma Chosen.force (R' : Realm Q' (CC σ)) (hk : Chosen f Q')
    {s : Sketch A.toBurner v} {r : Request σ F} {M : Radix σ}
    (ha : r.B.Active v.p M.width) {h : ℝ} (hh : 0 ≤ h)
    {z} (hw : s.Writes r M h z) (hz : Centered z) :
    h ^ 2 * r.rank ≤ dist 0 z ^ 2 := by
  let T : Showing R' v := ⟨_,hk.sketch s⟩
  rw [← f.norm_map hz]
  exact T.norm_le r M ha hh (hk _ _ _ hz) (hw.step f hz)

namespace Palette

variable (f) {t : Tariff}

def step (P : Palette A.toBurner S) : Palette B.toBurner S :=
  ⟨fun v hv => (P.sketch v hv).step f⟩

lemma Runner.step {r M x} (hx : P.Runner t r M x) :
    (P.step f).Runner t r M (f.map _ x) where
  centered := f.centered hx.centered
  norm := by rw [f.norm_map hx.centered]; exact hx.norm
  height := (f.h_le hx.centered).trans hx.height
  writes v hv h hh := by
    rw [← f.map_scale h hx.centered,← f.map_R v (hx.centered.scale _)]
    exact (hx.writes v hv h hh).step f ((A.centered_R ..).2 (hx.centered.scale _))

variable {f}

lemma Complete.finish (hc : P.Complete t) (hk : Chosen f Q') :
    (P.step f).Finished t Q' :=
  ⟨fun _ _ => hk.sketch _, fun r M hM =>
    let ⟨_,hx⟩ := hc r M hM; ⟨_,hk _ _ _ hx.centered,hx.step f⟩⟩

lemma Broad.ocean (hc : P.Broad t) (hk : Chosen f Q') :
    (P.step f).Ocean t Q' :=
  ⟨fun _ _ => hk.sketch _, fun r w =>
    let ⟨M,hM,_,hx⟩ := hc r w; ⟨M,hM,_,hk _ _ _ hx.centered,hx.step f⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Palette
