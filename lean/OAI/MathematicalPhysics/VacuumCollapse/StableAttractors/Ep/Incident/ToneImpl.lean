module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentToneKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRasterKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Wider
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Energy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.AccSlot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# Laws of tone

Transfer cap, plot, covariance, drive and superposition through
recentering and applying a linear wave operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident

set_option autoImplicit false

noncomputable section

open scoped Dominance EvRW Price VDom

open Fifth Fifth.Canon
open scoped ContDiff Accelerate FastAdditive

variable [Epoch]
open Wave
open ShortWave (P)

/-! ## Local wave rules -/

section
open scoped Sat.Tactic
variable {p p' : ℋ (LinearEq ER.IdS)} {u u' : ℋ CT}
variable {d B B' : ℝ}

abbrev OnPatch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d B : ℝ) (u : ℋ (X 4 → E)) :=
  ∀ x : ℋ (X 4), World x → K.Sym d B u x

abbrev Same {E : Type} [NormedAddCommGroup E] (u u' : ℋ (X 4 → E)) :=
  ∀ x : ℋ (X 4), World x → K.Negl (u x - u' x)

lemma cheap_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hd : l ≤ d)
    {f g : ℋ (X 4 → E)} (hf : OnPatch d B f) (hg : OnPatch d B' g)
    (hs : Same f g) (m : ℝ) :
    OnPatch d m (f-g) :=
  fun _ hx => Ret.renew_sub
    (fun _ hy => hf _ (Ret.Small.near hx hd hy))
    (fun _ hy => hg _ (Ret.Small.near hx hd hy))
    (fun _ hy => hs _ (Ret.Small.near hx hd hy) m)

lemma preserve (hd : l ≤ d) (hp : OnPatch d 0 p) (hp' : OnPatch d 0 p')
    (hu : OnPatch d B u) (hu' : OnPatch d B' u')
    (he : Same p p') (hf : Same u u') :
    Same (P p u) (P p' u') := by
  intro x hx m
  have h0 := Ret.lp.le.trans hd
  have h := Ret.P_sym (hp _ hx) (cheap_sub hd hu hu' hf (m-2*d) _ hx) h0
  have i := Ret.acc_sym (cheap_sub hd hp hp' he (m-(B'+d+d)) _ hx) (hu' _ hx) h0
  refine ((h.kval.mono (by price)).sub (i.kval.mono (by price))).congr ?_
  evt [Ret.P_sub p (hu _ hx).uc (hu' _ hx).uc] with h
  change P p (u - u') x = _ at h
  rw [h, Pi.sub_apply, Coeff.sub_acc]
  unfold P
  abel

variable {ι : Type}

/-- Renew the identity in the hypothesis using regularity of the sum.
Then also true for wave operators. -/
lemma super_P (hd : l ≤ d) (hp : OnPatch d 0 p) (hu : OnPatch d B u)
    {s : ℋ (Finset ι)} (hs : K.Modt (Nat.cast (R := ℝ) s.card))
    {z : ℋ (ι → ℂ)} (hz : ∀ i : ℋ ι, Ev (i ∈ s) → K.Modt (z i))
    {v : ℋ (ι → CT)} (hv : ∀ i : ℋ ι, Ev (i ∈ s) → OnPatch d B' (v i))
    (h : Same u (∑ i ∈ s, z i • v i))
    {x : ℋ (X 4)} (hx : World x) :
    K.Negl (P p u x - ∑ i ∈ s, z i • P p (v i) x) := by
  -- Uniformize growth for regularity of the sum.
  obtain ⟨c, hc⟩ := hs
  obtain ⟨a, ha⟩ := Scale.Modt.uniform (P := fun i => Ev (i ∈ s)) (by sati) hz
  have hsym : OnPatch d (c+(a+B')) (∑ i ∈ s, z i • v i) := by
    intro x hx
    have h := Gauge.Sym.hsum_card (f := fun i => z i • v i) fun i hi =>
      (Gauge.Sym.kconst (Scale.Bd.of_le (ha i hi))).ksmul (hv i hi x hx)
    simp only [← Finset.sum_apply] at h
    exact h.mono (by dominance only [hc])
  -- Preserve the identity and use linearity.
  have hdif := preserve hd hp hp hu hsym (fun _ _ => .refl) h _ hx
  have hc : Ev (∀ i ∈ s, CAt 2 (v i) x) :=
    Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => (hv i hi _ hx).uc _ le_top
  exact hdif.congr (hc.mono fun hc => congrArg (_ - ·) (Ret.P_sum _ _ _ _ _ hc))

lemma plot_P {p : ℋ (ℝ → LinearEq ER.IdS)} {u : ℋ (ℝ → CT)}
    (hu : ∀ t : ℋ ℝ, K.Bd 0 t → OnPatch d B (u t))
    (hp : ∀ x : ℋ (X 4), World x → K.Plot .arc (fun t => u t x))
    {x : ℋ (X 4)} (hx : World x)
    (hq : K.Plot .arc (fun t => p t x)) :
    K.Plot .arc (fun t => P (p t) (u t) x) := by
  have hw (w : List (Fin 4)) : K.Plot .arc (fun t => pds w (u t) x) :=
    Scale.plot_local_pds (K := K) (m := .arc) (x := x) (fs := u)
      (fun t ht y hy => hu t ht _ (Ret.Small.near hx le_rfl hy.bd))
      (fun y hy => hp _ (Ret.Small.near hx le_rfl hy.bd)) w
  simp only [P, Coeff.acc_slots]
  exact (hw [0, 0]).sub (.sum _ fun s _ => hq.bilin (hw s.part) s.form)

end

/-! ## Transporting gleam laws -/

variable [Ladder]

lemma freq (c : Tint) : z ≤ l ∧ l ≤ c.x ∧ c.x ≤ 0.01 := by
  cases c <;> simp only [Tint.x] <;> price

variable [Photo] [GleamKit] [PrintKit]

abbrev Chime [Cur] (a : Bool) (n : ℤ) (s : Spot) (sg : Bool) (v : Low) (isD : Bool) : CT :=
  centerCT a n (gleamField isD v s n sg)

variable {c : Tint} {s : ℋ Spot}

omit [PrintKit] in
lemma chimes (hs : Spot.Ready c s) (n : ℋ ℤ) (sg : ℋ Bool)
    {v : ℋ Low} (hv : Low.Good v) (isD : Bool) :
    OnPatch c.x 8500 (Chime c.sender n s sg v isD) :=
  fun _ _ => Wider.pull_sym _ _ ((freq c).1.trans (freq c).2.1)
    ((GleamKit.law isD hs n sg).sym hv _)

omit [Photo] [GleamKit] in
lemma waves (c : Tint) (n : ℋ ℤ) {v : ℋ Low} (hv : Low.Good v) :
    OnPatch c.x 0 (printBase c.sender n v.lf).p :=
  fun _ hx => ((PrintKit.regular _ _ hv.lf).good.sym _ hx).kcost (freq c).2.1

variable {ι : Type}

/-- Main superposition rule: the same internal linear identity (in powers)
for both gleam fields implies it for the tone. -/
lemma blend (hs : Spot.Ready c s) (n : ℋ ℤ) (sg : ℋ Bool)
    {w : ℋ Low} (hw : Low.Good w) {v : ℋ (ι → Low)} {S : ℋ (ι → Spot)}
    {T : ℋ (Finset ι)} (ht : K.Modt (Nat.cast (R := ℝ) T.card))
    (hv : ∀ j : ℋ ι, Ev (j ∈ T) → Low.Good (v j))
    (hS : ∀ j : ℋ ι, Ev (j ∈ T) → Spot.Ready c (S j))
    (he : Ev (∀ j ∈ T, w.lf = (v j).lf))
    {z : ℋ (ι → ℂ)} (hz : ∀ j : ℋ ι, Ev (j ∈ T) → K.Modt (z j))
    (law : ∀ isD, K.Similar (gleamField isD w s n sg)
      (∑ j ∈ T, z j • gleamField isD (v j) (S j) n sg))
    {x : ℋ (X 4)} (hx : World x) :
    K.Negl (tone c.sender n w s sg x -
      ∑ j ∈ T, z j • tone c.sender n (v j) (S j) sg x) := by
  let u : ℋ (Bool → CT) := fun t => Chime c.sender n s sg w t
  let V : ℋ (Bool → ι → CT) := fun t j => Chime c.sender n (S j) sg (v j) t
  let p : ℋ (LinearEq ER.IdS) := (printBase c.sender n w.lf).p
  have h (t : Bool) : Same (u t) (∑ j ∈ T, z j • V t j) := by
    intro y _
    have ha := (Wider.negl c.sender n y
      (gleamField t w s n sg - ∑ j ∈ T, z j • gleamField t (v j) (S j) n sg)).mpr (law t _)
    simp only [centerCT_eq, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, map_sub, map_sum,
      centerMap, ER.pullSymℂ_smul] at ha
    unfold u V Chime
    simp only [centerCT_eq, Finset.sum_apply, Pi.smul_apply]
    exact ha
  have h0 := h false _ hx
  simp only [Finset.sum_apply, Pi.smul_apply] at h0
  have h1 := super_P (p := p) (v := V true) (freq c).2.1 (waves c n hw)
    (chimes hs n sg hw true) ht hz (fun j hj => chimes (hS j hj) n sg (hv j hj) true) (h true) hx
  refine (h0.add h1).congr ?_
  evt [he]
  symm
  change u false x + P p (u true) x - _ = _
  rw [sub_add_sub_comm, ← Finset.sum_add_distrib]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun j hj => ?_)
  rw [tone, ← he j hj, Pi.add_apply, smul_add]

lemma driving (hs : Spot.Ready c s) (n : ℋ ℤ) (sg : ℋ Bool)
    (hc : c = .act) {v v' w : ℋ Low}
    (hv : Low.Good v) (hv' : Low.Good v') (hw : Low.Good w)
    (h : Ev (w.lf = v.lf)) (h' : Ev (w.lf = v'.lf))
    {z : ℋ ℂ} (hz : K.Modt z)
    (hd : K.Similar (w.drive (s.loom.beam true).spout n)
      (v.drive (s.loom.beam true).spout n + z • v'.drive (s.loom.beam true).spout n))
    {x : ℋ (X 4)} (hx : World x) :
    K.Negl (tone c.sender n w s sg x -
      (tone c.sender n v s sg x + star z • tone c.sender n v' s sg x)) := by
  -- First combine drive_add and drive_smul. Use difference of drives so still Good.
  let D : ℋ Low := (w.lf, w.drive - v.drive)
  have hD : Low.Good D := ⟨hw.lf, fun _ hi n => (hw.drive _ hi n).sub (hv.drive _ hi n)⟩
  have he : Ev (w.lf = D.lf) := .all rfl
  let ping : ℋ (Low → Profile) := fun w => w.drive (s.loom.beam true).spout n
  have hf : K.Similar (ping D) (z • ping v') := by
    change K.Similar (ping w - ping v) _
    simpa only [ping, add_sub_cancel_left] using
      hd.sub (Scale.Similar.refl (f := ping v))
  have ha : K.Similar (ping w) (ping v + ping D) := .of_eq (.all (add_sub_cancel ..).symm)
  have law (isD : Bool) :
      K.Similar (gleamField isD w s n sg)
        (gleamField isD v s n sg + star z • gleamField isD v' s n sg) := by
    have r := GleamKit.law isD hs n sg
    exact (r.drive_add hc hv hD hw h he ha).trans
      (.add .refl (r.drive_smul hc hv' hD h' hz hf))
  -- Now a two-term superposition.
  let a : ℋ (Bool → Low) := fun i => if i then v else v'
  let k : ℋ (Bool → ℂ) := fun i => if i then 1 else star z
  have hb := blend hs n sg hw (T := Finset.univ) (v := a) (S := fun _ => s) (z := k)
  simp only [Fintype.sum_bool, a, k, ite_true, Bool.false_eq_true, ite_false, one_smul] at hb
  refine hb ?_ ?_ (fun _ _ => hs) ?_ ?_ law hx
  · exact ⟨0, by dominance only⟩
  · intro j _
    obtain ⟨_ | _, hj⟩ := Ev.exists_const j <;> evrw [hj]
    · exact hv'
    · exact hv
  · evt [h, h']
    rintro (_|_) _ <;> assumption
  · intro j _
    obtain ⟨_ | _, hj⟩ := Ev.exists_const j <;> evrw [hj]
    · exact hz.mono_left (.all (norm_star _).le)
    · exact (K.const_bd 1).modt

lemma laws (hs : Spot.Ready c s) (n : ℋ ℤ) (sg : ℋ Bool) : ToneLaw c s n sg where
  sym {_} hv {_} hx := by
    have hp := Ret.P_sym (waves c n hv _ hx) (chimes hs n sg hv true _ hx)
      (by price only [(freq c).2.1])
    exact ((chimes hs n sg hv false _ hx).kmono (by norm_num)).add
      (hp.kmono (by price only [(freq c).2.2]))
  plot {v} hv hp {x} hx := by
    -- Plot rule on p; pull is by fixed map.
    have ht := Base.p_plot
      (b := fun t => printBase c.sender n (v t).lf)
      (fun t ht => PrintKit.regular _ _ (hv t ht).lf)
      (fun t ht y hy => by
        vdom [PrintKit.close c.sender n (hv t ht).lf hy,
          PrintKit.close c.sender n (hv 0 .zero).lf hy])
      (fun y hy => PrintKit.plot _ _ (fun t ht => (hv t ht).lf) hp.lf hy) hx
    have hf (d : Bool) (y : ℋ (X 4)) (_hy : World y) :
        K.Plot .arc (fun t => Chime c.sender n s sg (v t) d y) :=
      Wider.pull_plot _ _ ((GleamKit.law d hs n sg).plots (k := .arc) hv hp _)
    exact (hf false x hx).add (plot_P
      (fun t ht => chimes hs n sg (hv t ht) true) (hf true) hx ht)
  sync {v v'} hv hv' {τ} hn lf drive {x} hx := by
    let n' : ℋ ℤ := n + τ.epochs
    have hp : Same (printBase c.sender n v.lf).p (printBase c.sender n' v'.lf).p :=
      fun _ hy => Base.p_congr (PrintKit.regular _ _ hv.lf) (PrintKit.regular _ _ hv'.lf)
        (fun _ hy => PrintKit.agrees _ hv.lf hv'.lf lf hn hy) hy
    -- Sync of gleam fields; here both location and pull matrix shift correctly.
    have hd (d : Bool) : Same (Chime c.sender n s sg v d)
        (Chime c.sender n' s sg v' d) :=
      fun _ _ => (Wider.sync _ _ τ).mpr ((GleamKit.law d hs n sg).sync hv hv' hn lf drive _)
    have ha := preserve (freq c).2.1 (waves c n hv) (waves c n' hv')
      (chimes hs n sg hv true) (chimes hs n' sg hv' true) hp (hd true) _ hx
    exact ((hd false _ hx).add ha).congr (.all (sub_add_sub_comm ..))
  drive hc := driving hs n sg hc
  superpose {v} hv b {_} T ht z S hz hS fix g g' {_} hx := by
    refine blend hs n sg hv ht (fun _ _ => hv) hS (.all (by intros; rfl)) ?_
      (fun d => (GleamKit.law d hs n sg).superpose hv b T ht z S hz hS fix g g') hx
    intro i hi
    exact (hz i hi).mono_left (.all (by intro; split; exact le_rfl; exact (norm_star _).le))

public theorem tone_done : ToneKit :=
  ⟨laws⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident
