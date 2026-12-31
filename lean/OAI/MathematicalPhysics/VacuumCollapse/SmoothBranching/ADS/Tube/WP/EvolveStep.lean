module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WP.EvolveScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardCircuit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SoftLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Panel

/-!
# Step of smooth slab iteration

The panel (`Ward.Reduction`) has several primitive equations and one Maxwell
system (with integral gauge). Their RHS's have order zero. We make a
Picard step: the input supplies these RHS's as well as the Maxwell
coefficient. We prove the step estimates and sector property for solving
the exact solution homotopy, and for linear solution families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WP

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open scoped DecArith FilterAll PolyFamily Ultra.Grow
open Panel Soft Maxwell

variable [Setup]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section
/-! ## Grouping the primitive equations -/

def Rows := First × Next
cefe_inst Rows as First × Next

def Feed := Res × HP
cefe_inst Feed as Res × HP

def rows (s : State) : Rows := (getFirst s,getNext s)

def make (p : Rows × Pot) : State :=
  ((p.1.1.1,p.1.1.2,p.1.2.1,p.2),p.1.2.2)

section
omit [Setup]

lemma rows_lin : IsLinearMap ℝ rows := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

lemma pot_lin : IsLinearMap ℝ pot := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

lemma make_lin : IsLinearMap ℝ make := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

lemma fits_state {P : Ply} {s : HF State} (hr : P.fits (rows ∘ s)) (hp : P.fits (pot ∘ s)) :
    P.fits s :=
  have h := (hr.pair hp).map make_lin; h

end

def supply : Action Feed :=
  fun z u Y s x => (drive z u Y s x,driveAux z u Y s x)

lemma wired_supply : Wired supply := wired.pair wiredAux

section
open Size.Extensions
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
open ContinuousLinearMap

def tie (K : Wavelet E F) (L : Wavelet E G) : Wavelet E (F × G) where
  density v := (K.density v).prod (L.density v)
  cd := (prodL (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ).contDiff.comp (K.cd.prodMk L.cd)
  off v h := by rw [K.off v h,L.off v h]; rfl

omit [FiniteDimensional ℝ E] in
lemma tie_send [UIdx] [CompleteSpace F] [CompleteSpace G]
    (K : Wavelet E F) (L : Wavelet E G)
    {f : Fld E} (hf : Fine f) (x : V 4) :
    (tie K L).send f x = (K.send f x,L.send f x) :=
  Prod.ext (congrFun ((tie K L).act_map (.range reach) K (.id _ _) (fst ..)
    (fun _ _ => rfl) hf).symm x) (congrFun ((tie K L).act_map (.range reach) L (.id _ _) (snd ..)
    (fun _ _ => rfl) hf).symm x)

omit [FiniteDimensional ℝ E] in
lemma pre_send [UIdx] [CompleteSpace G] (K : Wavelet F G) (L : E →L[ℝ] F)
    {f : Fld E} (hf : Fine f) :
    (K.pre L).send f = K.send (fun x => L (f x)) :=
  K.pre_act L (.range reach) hf

def stream : Wavelet Feed Rows :=
  tie (tie (H₁.pre (plin% (fun p : Feed => Res.E p.1)).tubeCL)
      (H₂.pre (plin% (fun p : Feed => Res.F p.1)).tubeCL))
    (tie (H₃.pre (plin% (fun p : Feed => Res.G p.1)).tubeCL) (grout.pre (snd ..)))

lemma stream_send [UIdx] {z : ℝ} {u : Fld Split} {Y : Fld Res} {s : Fld State}
    (hu : Fine u) (hY : Quiet Y) (hs : Quiet s) (x : V 4) :
    stream.send (supply z u Y s) x =
      (raiseFirst (drive z u Y s) x,
       H₃.send (Res.G ∘ drive z u Y s) x,
       grout.send (driveAux z u Y s) x) := by
  have h := (wired_supply.quiet z hu hY hs).toFine
  unfold stream
  erw [tie_send _ _ h, tie_send _ _ h, tie_send _ _ h,
    pre_send _ _ h, pre_send _ _ h, pre_send _ _ h, pre_send _ _ h]
  rfl

end

/-! ## Step and algebra -/

def frameMap (z : ℝ) (p : Split × State) := p.1.cof + z • p.2.V.cof

omit [Setup] in
lemma frame_lin (z : ℝ) : IsLinearMap ℝ (frameMap z) := by
  unfold frameMap; poly_fam

abbrev Input := Split × Res

variable {z : ℝ}

section
variable [UIdx]

def Safe (m : Fld Mtx) := ∀ x ∈ slab, m x ∈ port.range

/-- Picard step: fix data, input canonical, safety on input coframe;
equations on the canonical output. The auxiliary is in `rows`. -/
structure Step (z : ℝ) (u : Fld Split) (Y : Fld Res) (s t : Fld State) : Prop where
  env : Fine u
  req : Quiet Y
  src : TrueCopy s
  tgt : TrueCopy t
  safe : Safe (coframe z u s)
  row : slab.EqOn (rows ∘ t) (stream.send (supply z u Y s))
  eqn : slab.EqOn (out (coframe z u s) (pot ∘ t)) (driveA z u Y s)
  clean : slab.EqOn (gauge (pot ∘ t)) 0

variable {u : Fld Split} {Y : Fld Res} {s t : Fld State}

lemma Step.fixed [MaxwellAPI] (h : Step z u Y s s) : Fixed z u Y s := by
  have r := fun x hx => (h.row hx).trans (stream_send h.env h.req h.src.toQuiet x)
  exact ⟨fun _ hx => congrArg (·.1.1) (r _ hx),
         fun _ hx => congrArg (·.1.2) (r _ hx),
         fun _ hx => congrArg (·.2.1) (r _ hx),
         (out_law h.safe).mpr h.eqn, h.clean,
         fun _ hx => congrArg (·.2.2) (r _ hx)⟩

lemma Step.feed (h : Step z u Y s t) : Quiet (supply z u Y s) :=
  wired_supply.quiet z h.env h.req h.src.toQuiet

lemma Step.potential (h : Step z u Y s t) : Quiet (pot ∘ t) :=
  have hp := h.tgt.toQuiet.map pot_lin; hp

omit [Setup] [UIdx] in
lemma cframe_fine (z : ℝ) (hu : Fine u) (hs : Fine s) : Fine (coframe z u s) :=
  have h := (hu.pair hs).map (frame_lin z); h

lemma Step.out_fine (h : Step z u Y s t) :
    Fine (out (coframe z u s) (pot ∘ t)) :=
  fine_out (cframe_fine z h.env h.src.toFine) h.potential.toFine

lemma Step.rows_fine (h : Step z u Y s t) : Fine (rows ∘ t) :=
  have he := h.tgt.toFine.map rows_lin; he

omit [Setup] [UIdx] in
lemma frame_linear (u : Fld Split) (s : Fld State) : coframe 0 u s = Split.cof ∘ u := by
  funext x; rw [coframe,zero_smul,add_zero]; rfl

omit [FiniteDimensional ℝ E] in
lemma quiet_smul {f : Fld E} (hf : Quiet f) (c : ℝ) : Quiet (c • f) :=
  hf.lin (c • ContinuousLinearMap.id ℝ E)

section
variable {a b : Fld Pot}

lemma gauge_add (ha : Fine a) (hb : Fine b) : gauge (a+b) = gauge a + gauge b := by
  rw [Maxwell.gauge,H₁.send_add ha hb,edge₀_eq]
  exact extD_add _ (H₁.fine_send ha) (H₁.fine_send hb)

lemma gauge_sub (ha : Fine a) (hb : Fine b) : gauge (a-b) = gauge a - gauge b := by
  rw [eq_sub_iff_add_eq, ← gauge_add (ha.sub hb) hb,sub_add_cancel]

lemma gauge_smul (ha : Fine a) (c : ℝ) : gauge (c • a) = c • gauge a := by
  rw [Maxwell.gauge,H₁.send_smul ha,edge₀_eq]
  exact extD_smul ..

lemma gauge_zero : gauge 0 = 0 := by simpa only [zero_smul] using gauge_smul .zero 0

lemma gauge_congr (h : Span) (ha : Fine a) (hb : Fine b) (he : slab.EqOn a b) :
    slab.EqOn (gauge a) (gauge b) := by
  unfold Maxwell.gauge
  rw [edge₀_eq]
  exact extD_congr _ (H₁.fine_send ha) (H₁.fine_send hb)
    h.start.unique (H₁.send_congr h.start he)

lemma out_congr (m : Fld Mtx) (h : Span) (ha : Fine a) (hb : Fine b) (he : slab.EqOn a b) :
    slab.EqOn (out m a) (out m b) := by
  intro x hx
  unfold out; rw [edge₁_eq,extD_congr _ ha hb h.start.unique he hx]

omit [UIdx]
lemma out_add (m : Fld Mtx) (ha : Fine a) (hb : Fine b) : out m (a+b) = out m a + out m b := by
  funext x
  rw [out,edge₁_eq,extD_add _ ha hb,Pi.add_apply,map_add]
  rfl

lemma out_smul (m : Fld Mtx) (a : Fld Pot) (c : ℝ) : out m (c • a) = c • out m a := by
  funext x
  rw [out,edge₁_eq,extD_smul,Pi.smul_apply,map_smul]
  rfl

lemma out_zero (m : Fld Mtx) : out m 0 = 0 := by simpa only [zero_smul] using out_smul m 0 0

end

lemma Step.add {Y' : Fld Res} {s' t' : Fld State}
    (h : Step 0 u Y s t) (h' : Step 0 u Y' s' t') :
    Step 0 u (Y+Y') (s+s') (t+t') := by
  have ef : coframe 0 u (s+s') = coframe 0 u s := by rw [frame_linear,frame_linear]
  refine ⟨h.env,h.req.add h'.req,h.src.add h'.src,h.tgt.add h'.tgt,ef.symm ▸ h.safe,?_,?_,?_⟩
  · rw [wired_supply.add h.env h.req h'.req h.src.toQuiet h'.src.toQuiet,
      stream.send_add h.feed.toFine h'.feed.toFine]
    exact fun _ hx => congrArg₂ (· + ·) (h.row hx) (h'.row hx)
  · rw [wiredA.add h.env h.req h'.req h.src.toQuiet h'.src.toQuiet, ef,
      show pot ∘ (t+t') = pot ∘ t + pot ∘ t' from rfl,
      out_add _ h.potential.toFine h'.potential.toFine]
    have ef' : coframe 0 u s = coframe 0 u s' := by rw [frame_linear,frame_linear]
    exact fun _ hx => by rw [Pi.add_apply,h.eqn hx,ef',h'.eqn hx,Pi.add_apply]
  · rw [show pot ∘ (t+t') = pot ∘ t + pot ∘ t' from rfl,
      gauge_add h.potential.toFine h'.potential.toFine]
    exact fun _ hx => by rw [Pi.add_apply,h.clean hx,h'.clean hx,Pi.zero_apply,add_zero]

lemma Step.smul (h : Step 0 u Y s t) (c : ℝ) : Step 0 u (c • Y) (c • s) (c • t) := by
  have ef : coframe 0 u (c • s) = coframe 0 u s := by rw [frame_linear,frame_linear]
  have ep : pot ∘ (c • t) = c • (pot ∘ t) := rfl
  refine ⟨h.env,quiet_smul h.req c,h.src.smul c,h.tgt.smul c,ef.symm ▸ h.safe,?_,?_,?_⟩
  · rw [wired_supply.smul h.env h.req h.src.toQuiet, stream.send_smul h.feed.toFine]
    exact fun _ hx => congrArg (c • ·) (h.row hx)
  · rw [wiredA.smul h.env h.req h.src.toQuiet, ef, ep, out_smul]
    exact fun _ hx => congrArg (c • ·) (h.eqn hx)
  · rw [ep,gauge_smul h.potential.toFine]
    exact fun _ hx => by rw [Pi.smul_apply,h.clean hx,Pi.zero_apply,smul_zero]

/-! ## Persistence of zero -/

variable {Z : Set (V 4)}

omit [FiniteDimensional ℝ E] in
lemma send_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (K : Wavelet E F) (hz : Start Z) {f : Fld E} (hf : Z.EqOn f 0) :
    Z.EqOn (K.send f) 0 :=
  K.send_zero ▸ K.send_congr hz hf

omit [FiniteDimensional ℝ E] in
lemma parts_zero (hz : Start Z) {f : Fld E} (hf : Fine f) (he : Z.EqOn f 0) :
    Z.EqOn (parts f) 0 :=
  fun _ hx => funext fun i => (hf.eq_pd .zero hz.unique he i hx).trans pd_zero

lemma wire_zero {f : Action E} (hw : Wired (@f))
    (z : ℝ) (hu : Fine u) (hY : Quiet Y) (hs : Quiet s)
    (hz : Start Z) (h1 : Z.EqOn Y 0) (h2 : Z.EqOn s 0) :
    Z.EqOn (f z u Y s) 0 := by
  induction hw with
  | input => exact fun _ hx => Prod.ext (h1 hx) (h2 hx)
  | pair _ _ a b => exact fun _ hx => Prod.ext (a hx) (b hx)
  | gate B _ off _ _ a =>
    intro x hx
    beta_reduce at *
    rw [a hx,Pi.zero_apply,off]
    rfl
  | wave K h a =>
    exact parts_zero hz (K.fine_send (h.quiet z hu hY hs).toFine) (send_zero K hz a)
  | groutDiv h a =>
    refine send_zero grout hz (fun _ hx => ?_)
    rw [edge₃, parts_zero hz (h.quiet z hu hY hs).toFine a hx]
    exact (plin% (d₃ (α := HP))).map_zero

lemma step_zero (h : Span) (hu : Fine u) (hr : Safe (coframe z u 0)) :
    Step z u 0 0 0 := by
  refine ⟨hu,.zero,.zero,.zero,hr,?_,?_,?_⟩
  · exact (send_zero stream h.start
      (wire_zero wired_supply z hu .zero .zero h.start (fun _ _ => rfl) (fun _ _ => rfl))).symm
  · rw [show pot ∘ (0 : Fld State) = (0 : Fld Pot) from rfl,out_zero]
    exact (wire_zero wiredA z hu .zero .zero h.start (fun _ _ => rfl) (fun _ _ => rfl)).symm
  · exact fun _ _ => congrFun gauge_zero _

def Close [Load] (m : Fld Mtx) := ∀ x ∈ slab, dist (m x) (frame x) ≤ sail

variable [Load]

lemma Close.safe {m} (hm : Close m) (h : Sound) : Safe m :=
  fun _ hx => h.inside _ _ hx (hm _ hx)

def ZeroZone (Z : Set (V 4)) :=
  Z = ∅ ∨ ∃ a ∈ Set.Ioc 0 5, ∃ c ∈ Set.Ico 1 2, Z = sector a c

lemma zone_known : ZeroZone known :=
  .inr ⟨1,⟨by darith,by darith⟩,1.75,⟨by darith,by darith⟩,rfl⟩

lemma zone_past : ZeroZone past :=
  .inr ⟨4,⟨by darith,by darith⟩,1.25,⟨by darith,by darith⟩,rfl⟩

lemma advance [MaxAPI] [MaxwellAPI] [Seeley.Theory] (h : Sound)
    (hu : Fine u) (hY : Quiet Y) (hs : TrueCopy s)
    (hc : Close (coframe z u s))
    (hz : ZeroZone Z) (h1 : Z.EqOn Y 0) (h2 : Z.EqOn s 0) :
    ∃ t, Step z u Y s t ∧ Z.EqOn t 0 := by
  obtain ⟨a,ha,he,hg,hz0⟩ := MaxAPI.solve h.toSpan (cframe_fine z hu hs.toFine)
    (hc.safe h) (wiredA.quiet z hu hY hs.toQuiet)
  let r := stream.send (supply z u Y s)
  let t x := make (r x,a x)
  have hr : Quiet r := stream.quiet_send (wired_supply.quiet z hu hY hs.toQuiet)
  have ht : Quiet t := (hr.pair ha).map make_lin
  have hy := true_canon h.toSpan ht
  have hb : slab.EqOn (pot ∘ canon t) a := fun _ hx => congrArg pot (canon_eq ht hx)
  have hf := hy.toFine.map pot_lin
  refine ⟨_,⟨hu,hY,hs,hy,hc.safe h,(fun _ hx => congrArg rows (canon_eq ht hx)),
    (out_congr _ h.toSpan hf ha.toFine hb).trans ((out_law (hc.safe h)).mp he),
    (gauge_congr h.toSpan hf ha.toFine hb).trans hg⟩,?_⟩
  rcases hz with rfl | ⟨b,hb,c,hc',rfl⟩
  · exact Set.eqOn_empty ..
  · have start := h.startSector ⟨hb.1.le,hb.2⟩ hc'
    have ez := hz0 h hc b hb c hc' (wire_zero wiredA z hu hY hs.toQuiet start h1 h2)
    have rz : (sector b c).EqOn r 0 := send_zero stream start
      (wire_zero wired_supply z hu hY hs.toQuiet start h1 h2)
    intro x hx
    rw [canon_eq ht (start.sub hx)]
    unfold t
    rw [rz hx, ez hx]
    rfl

end

/-! ## Criterion for estimates -/

abbrev env (d : Fld Input) : Fld Split := Prod.fst ∘ d
abbrev req (d : Fld Input) : Fld Res := Prod.snd ∘ d

def step (z : ℝ) : Test State Input := fun d => Step z (env d) (req d)

variable {J : Hy UIdx} {Λ A : Hy ℝ} {k : ℕ} {d : HF Input} {s t : HF State}
variable {f : Action E}

abbrev wire (J : Hy UIdx) (z : ℝ) (d : HF Input) (s : HF State) (f : Action E) : HF E :=
  atJ J f z (env d) (req d) s

def Batch (J : Hy UIdx) (z : ℝ) (d : HF Input) (s t : HF State) : Prop :=
  Ev (atJ J (step z) d s t)

namespace Batch

lemma quiet (h : Batch J z d s t) (hw : Wired (@f)) :
    Ev (atJ J Quiet (wire J z d s f)) :=
  filter_all _ =>
    have hi := ¡h
    letI := J
    hw.quiet z hi.env hi.req hi.src.toQuiet

lemma safe (h : Batch J z d s t) : Ev (atJ J Safe (coframe z (env d) s)) :=
  filter_all _ => letI := J; (¡h).safe

lemma pot (h : Batch J z d s t) : Ev (atJ J Quiet (Soft.pot ∘ t)) :=
  filter_all _ => letI := J; (¡h).potential

end Batch

omit [Setup] in
lemma fits_env {P : Ply} (h : P.fits d) : P.fits (env d) :=
  h.map (plin% (Prod.fst : Input → Split))

omit [Setup] in
lemma fits_req {P : Ply} (h : P.fits d) : P.fits (req d) :=
  h.map (plin% (Prod.snd : Input → Res))

omit [Setup] in
lemma fits_frame {P : Ply} (z : ℝ) (hd : P.fits d) (hs : P.fits s) :
    P.fits (coframe z (env d) s) :=
  have h := ((fits_env hd).pair hs).map (frame_lin z); h

omit [Setup] [FiniteDimensional ℝ E] in
lemma gate_cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : ℝ × Prim × E → F} (z : ℝ) (hc : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun x => B (z,x)) :=
  hc.comp (contDiff_const.prodMk contDiff_id)

lemma Wk_lower {m : ℕ} (h : m ≤ k) : (Wk J Λ k A).To (Wk J Λ m A) :=
  Ws_mono h fun _ _ => .rfl

lemma Wk_parts {p : HF E} (hp : (Wk J Λ (k+1) A).fits p) :
    (Wk J Λ k A).fits (parts p) :=
  .pi (fun i => hp.diff [i] le_rfl)

lemma Wk_primer {u : HF Split} (hu : (Wk J Λ (k+1) A).fits u) :
    (Wk J Λ k A).fits (primer u) :=
  have h := (Wk_lower (Nat.le_succ _) hu).pair (Wk_parts hu); h

/-- Pack the assumptions for high-order control of a step through its input.
At order `k+1` we measure with weight `Λ`. -/
structure Rich (J : Hy UIdx) (Λ : Hy ℝ) (k : ℕ) (A : Hy ℝ) (z : ℝ)
    (d : HF Input) (s t : HF State) : Prop where
  batch : Batch J z d s t
  cut : Cut J Λ k A
  bound : (Wk J 0 (k+2) 1).fits d
  src : (fork J Λ k A).fits s

namespace Rich

lemma data (h : Rich J Λ k A z d s t) : (fork J Λ k A).fits d :=
  h.cut.enter (Wk_lower (Nat.le_succ _) h.bound)

lemma frame (h : Rich J Λ k A z d s t) : (fork J Λ k A).fits (coframe z (env d) s) :=
  fits_frame z h.data h.src

lemma prim (h : Rich J Λ k A z d s t) : (fork J Λ k A).fits (primer (env d)) :=
  h.cut.enter (Wk_primer (fits_env h.bound))

variable [SlabAPI]

lemma action (h : Rich J Λ k A z d s t) (hw : Wired (@f)) :
    (fork J Λ k A).fits (wire J z d s f) := by
  induction hw with
  | input => exact (fits_req h.data).pair h.src
  | pair _ _ a b => exact a.pair b
  | gate B hc _ _ _ a => exact without_expected_type h.cut.post (gate_cd z hc) (h.prim.pair a)
  | wave K hp a => exact h.cut.parts_send K (h.batch.quiet hp) a
  | groutDiv hp a => exact h.cut.div grout (h.batch.quiet hp) a

lemma high [MaxwellAPI] [MaxAPI]
    (h : Rich J Λ k A z d s t) (hk : 12 ≤ k) (hl : Large J Λ)
    (ht : (Wk J Λ (k+1) A).fits t) :
    (Wk J Λ (k+1) (A/Λ)).fits t := by
  apply fits_state
  · refine Ws_congr hl.span (Ws_mono le_rfl (fun i _ => ?_)
      (Ws_send_adv stream hl.nn (h.batch.quiet wired_supply) (h.action wired_supply).2))
      (filter_all _ => letI := J; (¡h.batch).rows_fine)
      (filter_all _ => letI := J; (¡h.batch).row.symm)
    ugrow [hl.pos]
  · exact h.cut.high_max hl hk h.frame h.batch.safe h.batch.pot
      (h.cut.congr (h.action wiredA)
        (filter_all _ => letI := J; (¡h.batch).out_fine)
        (filter_all _ => letI := J; (¡h.batch).eqn.symm))
      (filter_all _ => letI := J; (¡h.batch).clean)
      (without_expected_type ht.map pot_lin)

end Rich

/-- Pack the assumptions for low-order comparison.
Rich on both sides; mass controls difference. -/
structure Compare (J : Hy UIdx) (Λ A : Hy ℝ) (z : ℝ)
    (d d' : HF Input) (s s' t t' : HF State) : Prop where
  one : Rich J 0 11 1 z d s t
  two : Rich J 0 11 1 z d' s' t'
  large : Large J Λ
  data : (Wk J Λ 1 A).fits (d-d')
  src : (W J Λ A).fits (s-s')

namespace Compare

variable {d' : HF Input} {s' t' : HF State}

omit [Setup] in
lemma prim_sub {u v : Fld Split} (hu : Fine u) (hv : Fine v) :
    primer (u-v) = primer u - primer v :=
  funext fun _ => Prod.ext rfl (congrFun (extD_sub FormCalc.alt₀ hu hv) _)

lemma frame (h : Compare J Λ A z d d' s s' t t') :
    (W J Λ A).fits (coframe z (env d) s - coframe z (env d') s') :=
  (fits_frame z h.data.self h.src).congr
    (.of_forall (funext fun x => (frame_lin z).map_sub (env d x,s x) (env d' x,s' x)))

lemma prim (h : Compare J Λ A z d d' s s' t t') :
    (W J Λ A).fits (primer (env d) - primer (env d')) :=
  (Wk_primer (fits_env h.data)).self.congr
    (filter_all _ => letI := J; prim_sub (¡h.one.batch).env (¡h.two.batch).env)

variable [SlabAPI]

lemma action (h : Compare J Λ A z d d' s s' t t') (hw : Wired (@f)) :
    (W J Λ A).fits (wire J z d s f - wire J z d' s' f) := by
  induction hw with
  | input => exact (fits_req h.data.self).pair h.src
  | pair _ _ a b => exact a.pair b
  | gate B hc _ _ hp a =>
    have c := h.one.cut
    exact without_expected_type W_gate (gate_cd z hc)
      (c.basic h.one.prim) (c.basic h.two.prim)
      (c.basic (h.one.action hp)) (c.basic (h.two.action hp)) h.prim a
  | wave K hp a =>
    exact W_parts_diff K h.large.span h.large.nn (h.one.batch.quiet hp) (h.two.batch.quiet hp) a
  | groutDiv hp a =>
    exact W_div_diff grout h.large.span h.large.nn (h.one.batch.quiet hp) (h.two.batch.quiet hp) a

lemma row (h : Compare J Λ A z d d' s s' t t') :
    (W J Λ (A/Λ)).fits (rows ∘ t - rows ∘ t') := by
  refine W_mono (A := A/(1+Λ)) (by ugrow [h.large.pos]) ?_
  refine W_congr (W_send_adv stream h.large.nn
    (filter_all _ => letI := J; (¡h.one.batch).feed.sub (¡h.two.batch).feed)
    (h.action wired_supply))
    (filter_all _ => letI := J; (¡h.one.batch).rows_fine.sub (¡h.two.batch).rows_fine) ?_
  filter_upwards [h.one.batch,h.two.batch] with i ho ht x hx
  let := J
  have he := stream.send_sub ho.feed.toFine ht.feed.toFine
  exact (congrFun he x).trans (congrArg₂ (· - ·) (ho.row hx).symm (ht.row hx).symm)

lemma potential [MaxwellAPI] [MaxAPI] (h : Compare J Λ A z d d' s s' t t')
    (ht' : (Wk J 0 12 1).fits t') :
    (W J Λ (A/Λ)).fits (pot ∘ t - pot ∘ t') := by
  have c := h.one.cut
  refine W_max_compare h.large (c.coeff h.one.frame h.one.batch.safe)
    h.one.batch.pot h.two.batch.pot (c.basic h.one.frame) (c.basic h.two.frame)
    (Wk_U h.large.span (by decide) (without_expected_type ht'.map pot_lin)) h.frame
    (W_congr (h.action wiredA)
      (filter_all _ => letI := J; (¡h.one.batch).out_fine.sub (¡h.two.batch).out_fine)
      (filter_all _ => letI := J; fun _ hx =>
        congrArg₂ (· - ·) ((¡h.one.batch).eqn hx).symm ((¡h.two.batch).eqn hx).symm)) ?_
  filter_upwards [h.one.batch,h.two.batch] with i ho ht x hx
  simp only [atJ]
  let := J
  rw [gauge_sub ho.potential.toFine ht.potential.toFine,
    Pi.sub_apply,ho.clean hx,ht.clean hx,sub_self,Pi.zero_apply]

end Compare

variable [SlabAPI] [MaxAPI] [MaxwellAPI]

lemma criterion (z : ℝ) : Criterion (step z) where
  regular h := ⟨h.env.pair h.req.toFine,h.src,h.tgt⟩
  high := by
    intro J Λ A k hk hl hc d s t hs hd hf hg
    have h : Rich J Λ k A z d s t := ⟨hs,hc,hd,hf⟩
    exact h.high hk hl hg
  low := by
    intro J Λ A hl d d' s t s' t' hs hs' hd hd' hf hf' ht' hΔd hΔs
    have c : Cut J 0 11 1 := ⟨hl.span,.of_forall le_rfl,by decide,.rfl⟩
    have h : Compare J Λ A z d d' s s' t t' :=
      ⟨⟨hs,c,hd,c.enter hf⟩,⟨hs',c,hd',c.enter hf'⟩,hl,hΔd,hΔs⟩
    exact fits_state h.row (h.potential ht')

lemma estimates (z : ℝ) [UIdx] (h : Span) : Estimates (step z) :=
  (criterion z).estimates h

end

/-! ## Full-state bounds from bounds on physical components

We'll need this when passing to limits (closedness) in continuation.
The auxiliary component may be eliminated via the verdict equation.
-/

def view : State →L[ℝ] Split := .fst ..

abbrev main (s : Fld State) : Fld Split := view ∘ s

omit [Setup] in
lemma main_fine {s : Fld State} (hs : Fine s) : Fine (main s) :=
  hs.lin view

lemma main_quiet [UIdx] {s : Fld State} (hs : Quiet s) : Quiet (main s) :=
  hs.lin view

omit [Setup] in
lemma frame_one (u : Fld Split) (s : Fld State) :
    coframe 1 u s = Split.cof ∘ (u + main s) := by
  funext x
  rw [coframe,one_smul, Function.comp_apply,Pi.add_apply, Rules.linear.Split.cof.map_add]
  rfl

section

def replay (m : Fld Mtx) (v : Fld Split) : Fld HP :=
  let k := edge₂ (fun x => kinetic (colegs (m x)) (v x).a)
  fun x => rub (m x) (parts m x) (k x)

lemma aux_replay [MaxwellAPI] [ReductionAPI] [UIdx] (h : Span)
    {z : ℝ} {u : Fld Split} {Y : Fld Res} {s : Fld State} (hs : Step z u Y s s) :
    slab.EqOn (replay (coframe z u s) (main s)) (driveAux z u Y s) := by
  have he := ReductionAPI.verdict_eq h z hs.env hs.req hs.src.toQuiet hs.safe hs.fixed
  intro x hx
  rw [driveAux,hs.fixed.fullDM_eq h hs.env hs.req hs.src.toQuiet hx,he hx]
  rfl

variable {J : Hy UIdx}

lemma Wk_post {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hj : Ev (atJ J Span)) {k : ℕ} (hk : 9 ≤ k)
    {φ : E → F} (hφ : ContDiff ℝ ∞ φ)
    {f : HF E} (hf : (Wk J 0 (k+1) 1).fits f) :
    (Wk J 0 (k+1) 1).fits (φ ∘ f) :=
  have c : Cut J 0 k 1 := ⟨hj,.of_forall le_rfl,hk,.rfl⟩
  (c.post hφ (c.enter hf)).2

lemma Wk_replay (hj : Ev (atJ J Span))
    {m : HF Mtx} {v : HF Split} (hm : (Wk J 0 13 1).fits m) (hv : (Wk J 0 13 1).fits v) :
    (Wk J 0 12 1).fits (replay m v) := by
  have hc : ContDiff ℝ ∞ (fun x : Mtx × Split => kinetic (colegs x.1) x.2.a) := by poly_fam
  have hk := (Wk_parts (Wk_post hj (by decide) hc (hm.pair hv))).map Rules.linear.d₂
  have h := Wk_post hj (by decide) rub_cd
    ((Wk_lower (Nat.le_succ 12) hm).pair ((Wk_parts hm).pair hk))
  exact h

variable [MaxwellAPI] [ReductionAPI]

lemma Wk_full (hj : Ev (atJ J Span))
    {u : HF Split} {Y : HF Res} {s : HF State} (hs : Ev (atJ J Step 1 u Y s s))
    (hu : (Wk J 0 13 1).fits u) (hv : (Wk J 0 13 1).fits (main s)) :
    (Wk J 0 12 1).fits s := by
  have hm : (Wk J 0 13 1).fits (coframe 1 u s) :=
    ((hu.add hv).map Rules.linear.Split.cof).congr (.of_forall (frame_one ..).symm)
  have hq : Ev (atJ J Quiet (atJ J driveAux 1 u Y s)) :=
    filter_all _ => letI := J; wiredAux.quiet 1 (¡hs).env (¡hs).req (¡hs).src.toQuiet
  have ha := Ws_send grout (.of_forall le_rfl) hq (Ws_congr hj (Wk_replay hj hm hv)
    (filter_all _ => letI := J; (¡hq).toFine)
    (filter_all _ => letI := J; aux_replay ¡hj ¡hs))
  have hc : (Wk J 0 12 1).fits (State.aux ∘ s) :=
    Ws_congr hj ha (filter_all _ => letI := J;
      without_expected_type (¡hs).src.toFine.map (plin% State.aux))
      (filter_all _ => letI := J; (¡hs).fixed.aux.symm)
  have h := (Wk_lower (Nat.le_succ 12) hv).pair hc
  exact h

lemma full_bound [j : UIdx] (h : Span) (A B : ℝ) :
    ∃ C, ∀ u Y s, Step 1 u Y s s →
      burden 13 u ≤ A → burden 13 (main s) ≤ B → burden 12 s ≤ C := by
  obtain ⟨C,hc,-⟩ := slow (J := j) (.of_forall h) (fun _ => True) (fun _ _ => .of_forall trivial)
  have hb : Ev (∀ u Y s, atJ j Step 1 u Y s s →
      atJ j burden 13 u ≤ A → atJ j burden 13 (main s) ≤ B → atJ j burden 12 s ≤ C) := by
    refine ev_forall.mpr fun u => ev_forall.mpr fun Y => ev_forall.mpr fun s =>
      ev_imp.mpr fun hs => ev_imp.mpr fun hu => ev_imp.mpr fun hv => ?_
    have hf := Wk_full hc.span hs
      (Wk_bounded (filter_all _ => letI := j; (¡hs).env) hu)
      (Wk_bounded (filter_all _ => letI := j; main_fine (¡hs).src.toFine) hv)
    have low : atJ j burden 12 s ≺ C := by
      have he : atJ j burden 12 s ≲ 1 := (Wk_iff.mp hf).2
      ugrow [he,hc.big]
    exact filter_all _ => (le_abs_self _).trans ((¡low.lt).le.trans (abs_of_pos ¡hc.pos).le)
  obtain ⟨_,hb⟩ := hb.exists
  exact ⟨_,hb⟩

end

abbrev input (u : Fld Split) (Y : Fld Res) : Fld Input :=
  fun x => (u x, Y x)

omit [Setup] in
lemma Approach.input {I : Type} {l : Filter I} {u : I → Fld Split} {v : Fld Split}
    {Y : I → Fld Res} {y : Fld Res} (hu : Approach l u v) (hY : Approach l Y y) :
    Approach l (fun i => input (u i) (Y i)) (input v y) :=
  ⟨(hu.good.and hY.good).mono fun _ h => h.1.pair h.2, hu.fine.pair hY.fine,
    fun x => (hu.tends x).prodMk (hY.tends x)⟩

/-! ## Nonlinear continuation

Openness: room in physical burden (by no-exit) gives safety inside an
iteration ball. Closedness: uniform bounds at low derivatives extend to
the auxiliary, hence by estimates all higher derivatives too; extract a
canonical limit solution.
-/

section
variable [UIdx] [Load]

structure Goal (u : Fld Split) (Y : Fld Res) (k : ℕ) (δ : ℝ) : Prop where
  sound : Sound
  env : Fine u
  req : Fine Y
  zero : known.EqOn Y 0
  order : 20 ≤ k
  pos : 0 < δ
  safe : ∀ x ∈ slab, ∀ z : Split, ‖z‖ ≤ burdenC * δ →
    dist (u x + z).cof (frame x) < sail
  noexit : ∀ b ∈ Set.Icc 0 1, ∀ v, Repair u Y b v → burden k v ≠ δ

structure Win (u : Fld Split) (Y : Fld Res) (k : ℕ) (δ b : ℝ) (s : Fld State) : Prop where
  fixed : step 1 (input u (b • Y)) s s
  zero : known.EqOn s 0
  bound : burden k (main s) ≤ δ

def wins (u : Fld Split) (Y : Fld Res) (k : ℕ) (δ : ℝ) : Set ℝ :=
  {b | ∃ s, Win u Y k δ b s}

variable {u : Fld Split} {Y : Fld Res} {k : ℕ} {δ b : ℝ} {s : Fld State}

lemma Win.repair [ReductionAPI] [MaxwellAPI] (h : Span)
    (hw : Win u Y k δ b s) : Repair u Y b (main s) := by
  have hf : Step 1 u (b • Y) s s := hw.fixed
  have hv := main_quiet hf.src.toQuiet
  have hr := ReductionAPI.reduced h 1 hf.env hf.req hf.src.toQuiet hf.safe hf.fixed
  exact ⟨hv,(fun _ hx => congrArg view (hw.zero hx)),by
    rw [← ReductionAPI.diffT_one hf.env hv.toFine,← frame_one,
      show main s = State.V ∘ s from rfl]; exact hr⟩

namespace Goal
open scoped RealArith

variable (h : Goal u Y k δ)
include h

lemma span : Span := h.sound.toSpan

lemma quiet : Quiet Y :=
  ⟨h.req, fun _ hx => h.zero ⟨h.span.start_rest.sub hx,.inr (hx.2.trans
    (by unfold rest; darith [τpos]))⟩⟩

lemma close (hs : Fine s) (hb : burden k (main s) ≤ δ) :
    Close (coframe 1 u s) := by
  rw [frame_one]
  exact fun _ hx => (h.safe _ hx _ ((burden_embed h.span (main_fine hs) hx).trans
    (mul_le_mul_of_nonneg_left ((burden.mono (by have := h.order; omega)).trans hb)
      burdenC_nonneg))).le

lemma start : 0 ∈ wins u Y k δ := by
  have hb : burden k (main (0 : Fld State)) ≤ δ :=
    le_trans (le_of_eq (burden_zero (E := Split))) h.pos.le
  refine ⟨0, ⟨?_,fun _ _ => rfl,hb⟩⟩
  rw [zero_smul]
  exact step_zero h.span h.env ((h.close .zero hb).safe h.sound)

variable [Seeley.Theory] [MaxwellAPI] [MaxAPI]

lemma can (b : ℝ) (hs : TrueCopy s) (hz : known.EqOn s 0)
    (hb : burden k (main s) ≤ δ) :
    ∃ t, step 1 (input u (b • Y)) s t ∧ known.EqOn t 0 :=
  advance (Y := b • Y) h.sound h.env (quiet_smul h.quiet b) hs (h.close hs.toFine hb)
    zone_known (fun _ hx => by rw [Pi.smul_apply,h.zero hx,Pi.zero_apply,smul_zero]) hz

variable [ReductionAPI] [SlabAPI]

lemma closed : IsClosed (wins u Y k δ) := by
  classical
  refine isClosed_iff_ultrafilter.mpr fun b l hl hs => ?_
  change ∀ᶠ i in (l : Filter ℝ), ∃ s, Win u Y k δ i s at hs
  let t i := Classical.epsilon (Win u Y k δ i)
  have ht : ∀ᶠ i in (l : Filter ℝ), Win u Y k δ i (t i) :=
    hs.mono fun _ hi => Classical.epsilon_spec hi
  have hd := Approach.input (.fixed h.env)
    ((Approach.fixed h.req).smul (tendsto_id'.mpr hl))
  obtain ⟨C,hC⟩ := full_bound h.span (burden 13 u) δ
  have hb := ht.mono fun i hi => hC u (i • Y) _ hi.fixed le_rfl
    ((burden.mono (by have := h.order; omega)).trans hi.bound)
  obtain ⟨s,hf,ha,hid⟩ := (estimates 1 h.span).extract hd
    (ht.mono fun _ hi => hi.fixed) ⟨C,hb⟩
  have hz : known.EqOn s 0 := fun x hx =>
    tendsto_nhds_unique (ha.point x)
      (tendsto_const_nhds.congr' (ht.mono fun _ hi => (hi.zero hx).symm))
  have he : burden k (main s) ≤ δ :=
    le_of_tendsto ((ha.lin view).tburden h.span k) (ht.mono fun _ hi => hi.bound)
  obtain ⟨g,hg,-⟩ := h.can b hf hz he
  exact ⟨s, ⟨(hid _ _ hg (.inl rfl)) ▸ hg, hz,he⟩⟩

lemma inward (hb : b ∈ Set.Icc 0 1) (hs : b ∈ wins u Y k δ) :
    b ∈ interior (wins u Y k δ) := by
  obtain ⟨s,hw⟩ := hs
  have hf := (estimates 1 h.span).start hw.fixed
  have ht : burden k (main s) < δ := hw.bound.lt_of_ne (h.noexit b hb _ (hw.repair h.span))
  let ε := (δ - burden k (main s)) / (‖view‖+1)
  have he : 0 < ε := div_pos (sub_pos.mpr ht) (by positivity)
  have near x (hx : TrueCopy x) (hε : burden k (x-s) ≤ ε) : burden k (main x) ≤ δ := by
    have h1 : burden k (main x - main s) ≤ ‖view‖ * burden k (x-s) := by
      rw [show main x - main s = main (x-s) from rfl]
      exact burden_lin (f := x-s) view (hx.toFine.sub hf.toFine)
    refine (Estimates.near (main_fine hx.toFine) (main_fine hf.toFine) h1).trans ?_
    have h2 := (le_div_iff₀ (by positivity : 0 < ‖view‖+1)).mp hε
    rarith [h2, burden.nonneg (k := k) (f := x-s)]
  have hd := Approach.input (.fixed h.env)
    ((Approach.fixed h.req).smul (show Tendsto (fun i => i) (𝓝 b) (𝓝 b) from tendsto_id))
  have possible := (estimates 1 h.span).continueLocal hw.fixed hw.zero hd
    (show 12 ≤ k by have := h.order; omega) he
    (.of_forall fun i x hx hz hb => h.can i hx hz (near x hx hb))
  refine mem_interior_iff_mem_nhds.mpr (possible.mono ?_)
  rintro i ⟨g,hg,hz,hε⟩
  exact ⟨g, ⟨hg,hz,near g ((estimates 1 h.span).start hg) hε⟩⟩

lemma reach_one : ∃ s, Win u Y k δ 1 s := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hall : Set.Icc 0 1 ⊆ interior (wins u Y k δ) :=
    isPreconnected_Icc.subset_of_closure_inter_subset isOpen_interior
      ⟨0,h0,h.inward h0 h.start⟩ (fun _ hb => h.inward hb.2
        (closure_minimal interior_subset h.closed hb.1))
  exact (interior_subset (s := wins u Y k δ)) (hall ⟨zero_le_one,le_rfl⟩)

end Goal
end

omit [Setup] in
theorem evolveProvider [ReductionAPI] [MaxwellAPI] [SlabAPI] [MaxAPI] [Seeley.Theory] :
    EvolveAPI where
  finish := by
    intro _ _ h k hk δ hp u hu Y hY hz hs hn
    have ex (p : Par) : ∃ s, vary (Win (u p) (Y p) k δ 1 s) p := by
      let := data p
      exact Goal.reach_one ⟨h p,hu.fine p,hY.fine p,hz p,hk,hp,hs p,hn p⟩
    choose s hw using ex
    have span : Span := by
      obtain ⟨p⟩ := (inferInstance : Nonempty Par)
      let := data p
      exact (h p).toSpan
    have fixed (p : Par) : step 1 (input (u p) (Y p)) (s p) (s p) := by
      let := data p
      simpa only [one_smul] using (hw p).fixed
    have hb (p) : burden k (main (s p)) ≤ δ := by
      let := data p
      exact (hw p).bound
    have hf : Family s := by
      refine (estimates 1 span).continuous (hu.pair hY) fixed fun p => ?_
      obtain ⟨C,hC⟩ := full_bound span (burden 13 (u p)+1) δ
      refine ⟨C, ((hu.cont_burden.tendsto p).eventually_le_const (lt_add_one _)).mono
        fun i hi => hC (u i) (Y i) _ (fixed i) hi ((burden.mono (by omega)).trans (hb i))⟩
    refine ⟨(fun p => main (s p)),hf.lin view,fun p => ⟨?_,hb p⟩⟩
    let := data p
    exact (hw p).repair span

/-! ## Linear response

Scaling plus openness at zero gives existence; extend to linear maps
and check continuity via local continuation around each solution.
-/

section

def quietInputs [UIdx] : Submodule ℝ (Fld Res) where
  carrier := {g | Quiet g}
  zero_mem' := Quiet.zero
  add_mem' := Quiet.add
  smul_mem' c _ h := quiet_smul h c

def ResponseOK [UIdx] [Load] (R : Fld Res →ₗ[ℝ] Fld State) :=
  ∀ g, Quiet g → Step 0 refSol g (R g) (R g)

def response [UIdx] [Load] : Fld Res →ₗ[ℝ] Fld State :=
  Classical.epsilon ResponseOK

section
variable [UIdx] [Load]

lemma coframe_ref (s : Fld State) : Close (coframe 0 refSol s) := by
  rw [frame_linear]
  intro x _
  exact (dist_self (frame x)).le.trans sail_pos.le

variable [MaxAPI] [MaxwellAPI] [Seeley.Theory]

lemma can_linear (h : Sound) {g : Fld Res} (hg : Quiet g)
    {Z} (hz : ZeroZone Z) (he : Z.EqOn g 0) (k : ℕ) (s : Fld State) (ε : ℝ) :
    Estimates.CanStep (step 0) (input refSol g) Z k s ε :=
  fun x hx hxz _ => advance h h.refFine hg hx (coframe_ref x) hz he hxz

variable [SlabAPI]

lemma solve_linear (h : Sound) {g : Fld Res} (hg : Quiet g)
    {Z} (hz : ZeroZone Z) (he : Z.EqOn g 0) :
    ∃ s, Step 0 refSol g s s ∧ Z.EqOn s 0 := by
  have hd := Approach.input (.fixed h.refFine) ((Approach.fixed hg.toFine).smul
    (tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))))
  rw [zero_smul] at hd
  have hs : step 0 (input refSol 0) 0 0 :=
    step_zero h.toSpan h.refFine ((coframe_ref 0).safe h)
  have near := (estimates 0 h.toSpan).continueLocal hs (Z := Z)
    (fun _ _ => rfl) hd le_rfl one_pos (.of_forall fun a =>
      can_linear h (quiet_smul hg a) hz (fun _ hx => by
        rw [Pi.smul_apply,he hx,Pi.zero_apply,smul_zero]) 12 0 1)
  obtain ⟨a,⟨s,hf,hz,-⟩,ha⟩ := (near.and self_mem_nhdsWithin).exists
  change Step 0 refSol (a • g) s s at hf
  refine ⟨a⁻¹ • s, ?_, fun _ hx => by rw [Pi.smul_apply,hz hx,Pi.zero_apply,smul_zero]⟩
  simpa only [inv_smul_smul₀ (ne_of_gt ha)] using hf.smul a⁻¹

omit [Seeley.Theory] in
lemma linear_unique (h : Sound) {g : Fld Res} {s t : Fld State}
    (hs : Step 0 refSol g s s) (ht : Step 0 refSol g t t) : s = t :=
  (estimates 0 h.toSpan).unique (d := input refSol g) hs ht

lemma response_ok (h : Sound) : ResponseOK response := by
  choose s hs using fun (g : quietInputs) => solve_linear h g.property (.inl rfl) (Set.eqOn_empty ..)
  let L : quietInputs →ₗ[ℝ] Fld State := {
    toFun := s
    map_add' f g := linear_unique h (hs _).1 ((hs f).1.add (hs g).1)
    map_smul' c f := linear_unique h (hs _).1 ((hs f).1.smul c)
  }
  obtain ⟨R,hR⟩ := L.exists_extend
  refine Classical.epsilon_spec ⟨R,fun g hg => ?_⟩
  have he : R g = s ⟨g,hg⟩ := LinearMap.congr_fun hR ⟨g,hg⟩
  rw [he]
  exact (hs ⟨g,hg⟩).1

lemma response_past (h : Sound) {g : Fld Res} (hg : Quiet g) (he : past.EqOn g 0) :
    past.EqOn (response g) 0 := by
  obtain ⟨s,hs,hz⟩ := solve_linear h hg zone_past he
  rwa [linear_unique h (response_ok h g hg) hs]

end

variable [MaxAPI] [MaxwellAPI] [Seeley.Theory] [SlabAPI]

lemma response_family [UIdx] (hr : Rack) (h : ∀ p, vary Sound p)
    {g : Par → Fld Res} (hf : Family g) (hq : ∀ p, Quiet (g p)) :
    Family (fun p => (vary response p) (g p)) := by
  let d p := input (vary refSol p) (g p)
  let s p := (vary response p) (g p)
  have hd : Family d := hr.refFamily.pair hf
  have hs (p : Par) : step 0 (d p) (s p) (s p) := by
    let := data p
    exact response_ok (h p) _ (hq p)
  have span : Span := by
    obtain ⟨p⟩ := (inferInstance : Nonempty Par)
    let := data p
    exact (h p).toSpan
  have H := estimates 0 span
  refine H.continuous hd hs fun p => ?_
  have hc (i) : Estimates.CanStep (step 0) (d i) ∅ 12 (s p) 1 := by
    let := data i
    exact can_linear (h i) (hq i) (.inl rfl) (Set.eqOn_empty ..) _ _ _
  have nh := H.continueLocal (hs p) (Set.eqOn_empty ..)
    (Approach.family hd tendsto_id) le_rfl one_pos (.of_forall hc)
  refine ⟨1 + burden 12 (s p), ?_⟩
  filter_upwards [nh] with i hi
  obtain ⟨t,ht,-,hb⟩ := hi
  change burden 12 (s i) ≤ _
  rw [H.unique (hs i) ht]
  exact Estimates.near (H.start ht).toFine (H.start (hs p)).toFine hb

lemma solve [Ready] : ∃ R, Responds R := by
  refine ⟨vary response, ⟨?_,?_⟩⟩
  · filter_upwards [rackSound] with i h
    exact fun _ => response_family h.1 h.2
  · intro _
    filter_upwards [sound] with i h g hg
    have ok := response_ok h g hg
    exact ⟨ok.src.toQuiet,ok.fixed,response_past h hg⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.WP.evolveProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WP
