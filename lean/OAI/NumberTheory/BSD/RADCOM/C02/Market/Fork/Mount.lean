module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Budget
public import OAI.NumberTheory.RankCircuits.DeskTheory.Meter

@[expose] public section
noncomputable section

/-! ## Source: RC DeskTheory.Lab -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

/-!
An anchored tape is a multiset of probes (queries) addressed to signals
all available in a configuration at an anchor. A lab prices such pairs of
valid configuration and tape. This file isolates just the structure needed
to obtain an exact flow price. We handle the probe-world semantics separately.
-/

structure XLegit (h : ℝ) (x : XCfg S K α) (w : Tape P α) : Prop where
  valid : x.Valid
  held : ∀ q ∈ w, x.Holds (S.core h) q.f

/-- Assign prices to anchored tapes. -/
structure XLab (C : Costs S K) (v : Flavor K) (P : Ports) where
  cost {α : Type} [Finite α] [Nonempty α] :
    ℝ → XCfg S K α → Tape P α → ℝ
  base {α : Type} [Finite α] [Nonempty α] (h) {x : XCfg S K α} (hx : x.Valid) :
    cost h x 0 = C.cost v x
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {h} {x : XCfg S K α} {w} (hx : XLegit h x w)
    {y : XCfg S K β} {u} (hy : XLegit h y u) :
    cost h (x.prod y) (w.prod u) = cost h x w + cost h y u
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {h} {x : XCfg S K α} {w} (hx : XLegit h x w) (e : β ≃ α) :
    cost h (XCfg.pull e x) (Tape.pull e w) = cost h x w
  mono {α : Type} [Finite α] [Nonempty α]
    {h} {x y : XCfg S K α} {w u} (hx : XLegit h x w) (hy : XLegit h (x+y) (w+u)) :
    cost h x w ≤ cost h (x+y) (w+u)
  free {α : Type} [Finite α] [Nonempty α]
    {h} {x : XCfg S K α} {w} (hx : XLegit h x w)
    {p : S.Site} {A : Type} {f : α → A} (hp : x.Holds p f) :
    cost h (x + record p f) w = cost h x w
  convex {α : Type} [Finite α] [Nonempty α]
    {h} {x y z : XCfg S K α} {w u r}
    (hx : XLegit h x w) (hy : XLegit h y u) (hz : XLegit h z r)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (mix : Mix s x y z) (tm : Tape.Mix s w u r) :
    cost h z r ≤ (1-s)*cost h x w + s*cost h y u
  anchor {α : Type} [Finite α] [Nonempty α]
    {h k} {x : XCfg S K α} {w} (hx : XLegit h x w) (hy : XLegit k x w) :
    cost h x w = cost k x w
  exact {α : Type} [Finite α] [Nonempty α]
    {h} {x : XCfg S K α} {w} (hx : XLegit h x w)
    {d : ℝ} {l : P.Label} {f : α → P.Val l}
    (ha : x.Holds (S.core h) f) (hd : x.Holds (S.core d) f) :
    cost h x (w + Tape.read d l f) ≤ cost h x w
  shallow {α : Type} [Finite α] [Nonempty α]
    {h} {x : XCfg S K α} {w} (hx : XLegit h x w)
    {d e : ℝ} {l : P.Label} {f : α → P.Val l}
    (hf : (⟨e,l,f⟩ : Query P α) ∈ w) (hde : d ≤ e) :
    cost h x (w + Tape.read d l f) ≤ cost h x w
  diff {α : Type} [Finite α] [Nonempty α]
    {h} {x : XCfg S K α} {w} (hx : XLegit h x w)
    {d : ℝ} {l : P.Label} {f g : α → P.Val l}
    (hf : (⟨d,l,f⟩ : Query P α) ∈ w) (hg : (⟨d,l,g⟩ : Query P α) ∈ w) :
    cost h x (w + Tape.read d l (f-g)) ≤ cost h x w

namespace XLegit
omit [NumberField K]
variable {h : ℝ} {x y : XCfg S K α} {w u : Tape P α}

lemma add_cfg (a : XLegit h x w) (hy : y.Good) : XLegit h (x+y) w :=
  ⟨a.valid.add hy, fun q hq => (a.held q hq).add⟩

lemma left (a : XLegit h x (w+u)) : XLegit h x w :=
  ⟨a.valid, fun q hq => a.held q (Multiset.mem_add.mpr (.inl hq))⟩

lemma right (a : XLegit h x (w+u)) : XLegit h x u :=
  ⟨a.valid, fun q hq => a.held q (Multiset.mem_add.mpr (.inr hq))⟩

end XLegit

namespace XLab
variable [Finite α] [Nonempty α] {h : ℝ} {x y : XCfg S K α} {w u : Tape P α}
  (L : XLab C v P)

lemma mono_cfg (hx : XLegit h x w) (hy : y.Good) :
    L.cost h x w ≤ L.cost h (x+y) w := by
  simpa using L.mono hx (y := y) (u := 0) (by simpa using hx.add_cfg hy)

lemma mono_tape (hx : XLegit h x (w+u)) : L.cost h x w ≤ L.cost h x (w+u) := by
  simpa using L.mono hx.left (y := 0) (u := u) (by simpa using hx)

lemma chord (h : ℝ) (w : Tape P α) :
    XChordCompatible (fun x => XLegit h x w) (fun x => L.cost h x w) where
  valid := XLegit.add_cfg
  mono := L.mono_cfg
  free hx hp := L.free hx hp
  convex x y z s m := L.convex x y z s m (.refl _)

lemma same (hx : XLegit h x w) (hy : XLegit h y w) (m : XMatch x y) :
    L.cost h x w = L.cost h y w :=
  m.eq_of (L.chord h w) hx hy

end XLab

/-- The empty-probe lab. -/
def simpleLabX (C : Costs S K) (v : Flavor K) : XLab C v plain where
  cost _ x _ := C.cost v x
  base _ _ _ := rfl
  prod hx _ _ hy := C.prod v hx.valid hy.valid
  pull hx e := C.pull v hx.valid e
  mono hx hy := C.mono v hx.valid (good_add.mp hy.valid.good).2
  free hx _ _ _ hp := C.free v hx.valid hp
  convex hx hy _ _ hs m _ := C.convex v hx.valid hy.valid hs m
  anchor _ _ := rfl
  exact _ _ _ _ _ _ := le_rfl
  shallow _ _ _ _ _ _ _ := le_rfl
  diff _ _ _ _ _ _ _ := le_rfl

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Decode -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg
open Flow (Ports Test Read)

variable {P : Ports} {α β : Type}

variable (S : Scene) (K : Type) [Field K]

/-- Exact records. -/
def manifestX : Test P α →+ XCfg S K α :=
  foldTest fun
    | ⟨d,.exact _,f⟩ => sendX d f
    | ⟨_,.probe _,_⟩ => 0

@[simp] lemma manifest_exactX (d : ℝ) (f : α → β) :
    manifestX S K (P := P) (.exact d f) = sendX d f := by
  rw [manifestX, Test.exact, fold_single]; rfl

@[simp] lemma manifest_probeX (d l) (f : α → P.Val l) :
    manifestX S K (.probe d l f) = 0 := by
  rw [manifestX, Test.probe, fold_single]; rfl

lemma good_manifestX (t : Test P α) : (manifestX S K t).Good := by
  induction t using test_cases <;> simp [*]

lemma manifest_pullX (t : Test P α) (f : β → α) :
    manifestX S K (t.pull f) = pull f (manifestX S K t) := by
  induction t using test_cases <;> simp [*]

lemma manifest_holdsX {t : Test P α} {d} {f : α → β} (h : Read.exact d f ∈ t) :
    (manifestX S K t).Holds (S.core d) f := by
  obtain ⟨u,e⟩ := test_contains h
  rw [show t = Test.exact d f + u from e, map_add, manifest_exactX]
  exact holds_record.add

lemma widen_manifestX (t : Exact α) :
    manifestX S K (P := P) (widen t) = manifestX S K t := by
  induction t using test_cases with
  | probe _ l => exact l.elim
  | _ => simp [*]

lemma manifest_scaleX (t : Test P α) {r : ℝ} (hr : 0 ≤ r) :
    manifestX S K (t.retime (r * ·)) = scale r (manifestX S K t) := by
  induction t using test_cases with
  | exact =>
    rw [Test.exact_retime, manifest_exactX, manifest_exactX, scale_sendX hr]
  | _ => simp [*]

lemma manifest_shiftX (t : Test P α) (r : ℝ) :
    manifestX S K (t.shift r) = shift r (manifestX S K t) := by
  induction t using test_cases <;> simp [*]

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Meter -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof.XLab
export OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Lab (tape_has)
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof.XLab

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

section

variable {x y : XCfg S K Ω} {h : ℝ} {p : Ω → α}

/-- The port signal is available. -/
structure XPlug (h : ℝ) (x : XCfg S K Ω) (p : Ω → α) : Prop where
  valid : x.Valid
  port : x.Holds (S.core h) p

/-- Installing the exact part. -/
def stageX (x : XCfg S K Ω) (p : Ω → α) (t : Test P α) :=
  x + pull p (manifestX S K t)

omit [NumberField K]

lemma XPlug.add (hx : XPlug h x p) (hy : y.Good) : XPlug h (x+y) p :=
  ⟨hx.valid.add hy, hx.port.add⟩

lemma XPlug.stageX (hx : XPlug h x p) (t : Test P α) : XPlug h (stageX x p t) p :=
  hx.add ((good_pull _).mpr (good_manifestX _ _ _))

lemma XPlug.legit (hx : XPlug h x p) (w : Tape P α) : XLegit h x (Tape.pull p w) := by
  refine ⟨hx.valid, ?_⟩
  intro q hq
  obtain ⟨r,_,rfl⟩ := (Tape.pull_mem ..).mp hq
  exact hx.port.comp r.f

@[simp] lemma stage_zeroX : stageX x p (0 : Test P α) = x := by simp [stageX]

lemma stage_addX (t u : Test P α) : stageX x p (t+u) = stageX (stageX x p t) p u := by
  simp [stageX,add_assoc]

lemma stage_exactX (d) (f : α → β) :
    stageX x p (Test.exact d f : Test P α) = x + sendX d (f ∘ p) := by
  rw [stageX, manifest_exactX, pull_sendX]

lemma stage_probeX (d) (l : P.Label) (f : α → P.Val l) :
    stageX x p (.probe d l f) = x := by simp [stageX]

lemma stage_holdsX {t : Test P α} {d} {f : α → β} (g : Read.exact d f ∈ t) :
    (stageX x p t).Holds (S.core d) (f ∘ p) :=
  ((manifest_holdsX S K g).pull p).add_left

lemma XPlug.recover [Finite Ω] (hx : XPlug h x p) {t : Test P α}
    {d} {f : α → β} (hd : h ≤ d) (g : t.Determines d f) :
    XRD (Proof.stageX x p t) (S.core d) (f ∘ p) := by
  apply XRD.separated
  intro i j ne
  have : ¬ t.Agree d (p i) (p j) := fun a => ne (g a)
  unfold Test.Agree at this
  push Not at this
  obtain ⟨e,he,A,u,m,n⟩ := this
  exact ⟨A,u ∘ p, XRD.between (XRD.holds ((hx.stageX t).port.comp u))
    (XRD.holds (stage_holdsX m)) hd he,n⟩

end

namespace XLab

variable [Finite Ω] [Nonempty Ω] (L : XLab C v P)

/-- Price of tests installed with a plug. -/
def meter (h : ℝ) (x : XCfg S K Ω) (p : Ω → α) (t : Test P α) :=
  L.cost h (stageX x p t) (Tape.pull p (tape t))

variable {x y : XCfg S K Ω} {h : ℝ} {p : Ω → α} {t u : Test P α}

lemma meter_plain (hx : XPlug h x p) (ht : tape t = 0) :
    L.meter h x p t = C.cost v (stageX x p t) := by
  rw [meter, ht, map_zero, L.base h (hx.stageX t).valid]

lemma meter_add (hx : XPlug h x p) (t u : Test P α) :
    L.meter h x p t ≤ L.meter h x p (t+u) := by
  have g := (hx.stageX (t+u)).legit (tape (t+u))
  unfold meter
  rw [stage_addX,map_add,map_add] at g ⊢
  exact L.mono ((hx.stageX t).legit _) g

lemma meter_add_plain (ht : tape t = 0) (u : Test P α) :
    L.meter h x p (t+u) = L.meter h (stageX x p t) p u := by
  simp [meter,stage_addX,ht]

lemma meter_same (hx : XPlug h x p) (hy : XPlug h y p) (m : XMatch x y) (t : Test P α) :
    L.meter h x p t = L.meter h y p t :=
  L.same ((hx.stageX t).legit _) ((hy.stageX t).legit _) (m.add_right _)

lemma meter_anchor {k : ℝ} (hx : XPlug h x p) (hy : XPlug k x p) (t : Test P α) :
    L.meter h x p t = L.meter k x p t :=
  L.anchor ((hx.stageX t).legit _) ((hy.stageX t).legit _)

lemma meter_recover (hx : XPlug h x p) {d} {f : α → β}
    (hr : XRD (stageX x p t) (S.core d) (f ∘ p)) :
    L.meter h x p (t + Test.exact d f) = L.meter h x p t := by
  unfold meter
  rw [map_add, tape_exact, add_zero]
  apply L.same ((hx.stageX _).legit _) ((hx.stageX _).legit _)
  rw [stage_addX,stage_exactX]
  exact hr.cert.symm

lemma meter_query (d l f) :
    L.meter h x p (t + Test.probe d l f) =
      L.cost h (stageX x p t) (Tape.pull p (tape t) + Tape.read d l (f ∘ p)) := by
  rw [meter,stage_addX,stage_probeX,map_add,tape_probe,map_add,Tape.pull_read]

lemma meter_probe_free (hx : XPlug h x p) {d l} {f : α → P.Val l}
    (hp : (stageX x p t).Holds (S.core d) (f ∘ p)) :
    L.meter h x p (t + Test.probe d l f) ≤ L.meter h x p t := by
  rw [meter_query]
  exact L.exact ((hx.stageX t).legit _) ((hx.stageX t).port.comp f) hp

lemma meter_probe_exact (hx : XPlug h x p) (t : Test P α) (d l f) :
    L.meter h x p (t + Test.probe d l f) ≤ L.meter h x p (t + Test.exact d f) := by
  apply (L.meter_add hx _ (Test.exact d f)).trans
  rw [add_right_comm]
  exact L.meter_probe_free hx (stage_holdsX (by simp))

lemma meter_majorant (t : Test P α) :
    ∃ u : Test P α, tape u = 0 ∧
      ∀ {h} {x : XCfg S K Ω} {p}, XPlug h x p → ∀ a,
        L.meter h x p (a+t) ≤ L.meter h x p (a+u) := by
  induction t using test_cases with
  | zero => exact ⟨_,map_zero _,fun _ _ => le_rfl⟩
  | add t t' ih ik =>
    obtain ⟨u,hu,g⟩ := ih
    obtain ⟨u',hu',g'⟩ := ik
    refine ⟨u+u', by simp [hu,hu'], fun hx a => ?_⟩
    rw [← add_assoc]
    apply (g' hx _).trans
    rw [add_right_comm, add_comm u u', ← add_assoc]
    exact g hx _
  | exact => exact ⟨_,tape_exact _ _,fun _ _ => le_rfl⟩
  | probe d l f => exact ⟨_,tape_exact _ _, fun hx a => L.meter_probe_exact hx a d l f⟩

lemma meter_can (hx : XPlug h x p) {r} (g : t.Can r) (hd : h ≤ r.depth) (a : Test P α) :
    L.meter h x p (t+a+{r}) ≤ L.meter h x p (t+a) := by
  induction g generalizing a with
  | @determined r hg =>
    have rd : XRD (stageX x p (t+a)) (S.core r.depth) (r.fn ∘ p) := by
      rw [stage_addX]; exact (hx.recover hd hg).add
    rcases r with ⟨d,_|l,f⟩
    · exact (L.meter_recover hx rd).le
    · exact (L.meter_probe_exact hx _ d l f).trans (L.meter_recover hx rd).le
  | @givenProbe d e l f hde hg =>
    change L.meter _ _ _ (_ + Test.probe d l f) ≤ _
    rw [meter_query]
    exact L.shallow ((hx.stageX _).legit _) (tape_has _ (Test.mem_add.mpr (.inl hg))) hde
  | @subProbe d l f g _ _ i j =>
    change L.meter _ _ _ (_ + Test.probe d l (f-g)) ≤ _
    apply (L.meter_add hx _ (Test.probe d l f + Test.probe d l g)).trans
    rw [add_right_comm, meter_query]
    have r : (f-g) ∘ p = f ∘ p - g ∘ p := rfl
    rw [r]
    apply (L.diff ((hx.stageX _).legit _) (tape_has _ (by simp)) (tape_has _ (by simp))).trans
    apply le_trans _ (i hd a)
    simpa [meter, Test.probe, add_assoc] using j hd (a + Test.probe d l f)

lemma meter_mono (hx : XPlug h x p) (g : u ≤ t) (hd : ∀ r ∈ u, h ≤ r.depth) :
    L.meter h x p u ≤ L.meter h x p t := by
  apply (L.meter_add hx _ t).trans
  rw [add_comm]
  induction u using Test.induction with
  | zero => simp
  | step r u ih =>
    have m : r ∈ ({r} + u) := by simp
    rw [add_comm _ u, ← add_assoc]
    exact (L.meter_can hx (g m) (hd r m) u).trans
      (ih (Test.add_le.mp g).2 (fun _ k => hd _ (by simp [k])))

variable [Finite Ω'] [Nonempty Ω']

lemma meter_iso (hx : XPlug h x p) (E : Ω' ≃ Ω)
    (e : β → α) {p' : Ω' → β} (hp : e ∘ p' = p ∘ E) (t : Test P α) :
    L.meter h (XCfg.pull E x) p' (t.pull e) = L.meter h x p t := by
  unfold meter
  rw [← L.pull ((hx.stageX t).legit _) E]
  rw [stageX, stageX, manifest_pullX, map_add, XCfg.pull_pull, XCfg.pull_pull,
    tape_pull, Tape.pull_pull, Tape.pull_pull, hp]

lemma meter_prod (hx : XPlug h x p) {y : XCfg S K Ω'} {q : Ω' → β} (hy : XPlug h y q)
    (t : Test P α) (u : Test P β) :
    L.meter h (x.prod y) (Prod.map p q) (t.pull Prod.fst + u.pull Prod.snd) =
      L.meter h x p t + L.meter h y q u := by
  unfold meter
  rw [← L.prod ((hx.stageX t).legit _) ((hy.stageX u).legit _)]
  simp only [stageX, XCfg.prod, Tape.prod, map_add, manifest_pullX, tape_pull,
    XCfg.pull_pull, Tape.pull_pull]
  rw [add_add_add_comm]
  rfl

lemma meter_convex {z : XCfg S K Ω}
    (hx : XPlug h x p) (hy : XPlug h y p) (hz : XPlug h z p)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (m : Mix s x y z)
    (t u : Test P α) (a b : ℝ) :
    L.meter h z p (t + u.shift ((1-s)*a+s*b)) ≤
      (1-s)*L.meter h x p (t + u.shift a) + s*L.meter h y p (t + u.shift b) := by
  apply L.convex ((hx.stageX _).legit _) ((hy.stageX _).legit _) ((hz.stageX _).legit _) hs
  · apply m.add
    apply Mix.pull
    simp only [map_add, manifest_shiftX]
    exact Mix.add (.refl _) (mix_shift_sameX ..)
  · apply Tape.Mix.pull
    simp only [map_add]
    exact Tape.Mix.add (.refl _) (tape_mix ..)

end XLab

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Mount -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

namespace XReel

/-- We can establish an anchor at h redundantly. -/
def Anchor (x : XReel C Ω α) (h : ℝ) : Prop :=
  ∀ᶠ s in horizon, XRD (x.shot s).cfg (S.core h) x.port

end XReel

namespace XLab

variable [Finite Ω] [Nonempty Ω]
variable (L : XLab C v P)

/-- Meter the reel using a particular anchor. May include additional
cost for establishing the anchor if it's not already recoverable. -/
def raw (x : XReel C Ω α) (h : ℝ) (t : Test P α) (s : Clock) :=
  L.meter h ((x.shot s).cfg + sendX h x.port) x.port t - (x.shot s).q

def mount (x : XReel C Ω α) (h : ℝ) (t : Test P α) := limUnder horizon (L.raw x h t)

variable {x : XReel C Ω α} {h : ℝ} {t : Test P α}

omit [NumberField K] [Finite Ω] [Nonempty Ω] in
lemma mount_plug {X : XCfg S K Ω} (hx : X.Valid) (h : ℝ) (p : Ω → α) :
    XPlug h (X + sendX h p) p :=
  ⟨hx.add good_sendX, holds_record.add_left⟩

lemma raw_add (hx : x.Pulse) (h : ℝ) (t u : Test P α) :
    L.raw x h t ≤ᶠ[horizon] L.raw x h (t+u) := by
  filter_upwards [Clock.eventually_ge 0] with s hs
  exact sub_le_sub (L.meter_add (mount_plug (hx.valid hs) h x.port) t u) le_rfl

lemma raw_plain (hx : x.Roll) (h : ℝ) (ht : tape t = 0) :
    Tendsto (L.raw x h t) horizon (𝓝 (x.price v (sendX h id + manifestX S K t))) := by
  apply (hx.tendsto v (good_sendX.add (good_manifestX _ _ _))).congr'
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [raw, L.meter_plain (mount_plug (hx.valid hs) _ _) ht, stageX,
    XShot.bill, XReel.trial_cfg, XReel.trial_q, map_add, pull_fullX, add_assoc]

lemma majorant (t : Test P α) :
    ∃ u : Test P α, tape u = 0 ∧ ∀ x : XReel C Ω α, x.Roll → ∀ h,
      L.raw x h t ≤ᶠ[horizon] L.raw x h u := by
  obtain ⟨u,hu,g⟩ := L.meter_majorant (Ω := Ω) t
  refine ⟨u,hu,fun x hx h => ?_⟩
  filter_upwards [Clock.eventually_ge 0] with s hs
  exact sub_le_sub (by simpa using g (mount_plug (hx.valid hs) h x.port) 0) le_rfl

private lemma lim_between {f g k : Clock → ℝ} (hl : Light f) {a b : ℝ}
    (ha : Tendsto g horizon (𝓝 a)) (hb : Tendsto k horizon (𝓝 b))
    (lo : g ≤ᶠ[horizon] f) (hi : f ≤ᶠ[horizon] k) :
    Tendsto f horizon (𝓝 (limUnder horizon f)) := by
  have h : ∀ᶠ s in horizon, f s ∈ Set.Icc (a-1) (b+1) := by
    filter_upwards [lo, hi, ha.eventually (le_mem_nhds (sub_lt_self a zero_lt_one)),
      hb.eventually (ge_mem_nhds (lt_add_of_pos_right b zero_lt_one))]
      with _ l r u v
    exact ⟨le_trans u l,le_trans r v⟩
  obtain ⟨_,_,t⟩ := hl.compact isCompact_Icc h
  rwa [t.limUnder_eq]

lemma tendsto_mount (hx : x.Roll) (h : ℝ) (t : Test P α) :
    Tendsto (L.raw x h t) horizon (𝓝 (L.mount x h t)) := by
  obtain ⟨u,g,k⟩ := L.majorant (Ω := Ω) t
  exact lim_between (hx.light.map (fun s =>
    L.meter h (s.cfg + sendX h x.port) x.port t - s.q))
    (L.raw_plain hx h (map_zero _)) (L.raw_plain hx h g)
    (by simpa using L.raw_add hx.toPulse h 0 t) (k x hx h)

lemma mount_plain (hx : x.Roll) (h : ℝ) (ht : tape t = 0) :
    L.mount x h t = x.price v (sendX h id + manifestX S K t) :=
  tendsto_nhds_unique (L.tendsto_mount hx h t) (L.raw_plain hx h ht)

lemma mount_anchor (hx : x.Roll) (ha : x.Anchor h) {k} (hb : x.Anchor k) (t : Test P α) :
    L.mount x h t = L.mount x k t := by
  apply tendsto_nhds_unique (L.tendsto_mount hx h t)
  refine (L.tendsto_mount hx k t).congr' ?_
  filter_upwards [Clock.eventually_ge 0, ha, hb] with s hs a b
  have u := mount_plug (hx.valid hs) h x.port
  have r := mount_plug (hx.valid hs) k x.port
  let g := @good_sendX S K _ Ω α h x.port
  let j := @good_sendX S K _ Ω α k x.port
  have z := r.add g
  rw [add_right_comm] at z
  unfold raw
  rw [L.meter_same u (u.add j) b.add.cert,
    L.meter_anchor (u.add j) z, L.meter_same r (r.add g) a.add.cert, add_right_comm]

lemma mount_mono (hx : x.Roll) {u : Test P α}
    (g : t ≤ u) (d : ∀ r ∈ t, h ≤ r.depth) :
    L.mount x h t ≤ L.mount x h u := by
  apply le_of_tendsto_of_tendsto (L.tendsto_mount hx h t) (L.tendsto_mount hx h u)
  filter_upwards [Clock.eventually_ge 0] with s hs
  exact sub_le_sub (L.meter_mono (mount_plug (hx.valid hs) _ _) g d) le_rfl

lemma mount_chase (hx : x.Roll) {y : XReel C Ω α} (hy : y.Roll)
    {d : ℝ} (c : XReel.Chase x y (manifestX S K t) d) (ht : tape t = 0)
    (h : ℝ) (u : Test P α) :
    L.mount x h (t+u) = L.mount y h u + d := by
  apply tendsto_nhds_unique (L.tendsto_mount hx h (t+u))
  refine ((L.tendsto_mount hy h u).add_const d).congr' ?_
  filter_upwards [Clock.eventually_ge 0, c.recover,c.fee] with s hs m q
  have g := (mount_plug (hx.valid hs) h x.port).stageX t
  unfold raw
  rw [q,c.port,L.meter_add_plain ht u (x := (x.shot s).cfg + sendX h x.port)]
  rw [L.meter_same (mount_plug (hy.valid hs) h x.port) g]
  · ring
  · rw [stageX,add_right_comm (x.shot s).cfg]
    exact m.add_right _

lemma raw_eq_meter {s : Clock} {X : XCfg S K Ω} (g : XPlug h X x.port)
    (m : XMatch X ((x.shot s).cfg + sendX h x.port)) (hs : (x.shot s).cfg.Valid)
    (t : Test P α) :
    L.raw x h t s = L.meter h X x.port t - (x.shot s).q := by
  rw [L.meter_same g (mount_plug hs _ _) m]; rfl

variable [Finite Ω'] [Nonempty Ω'] {y : XReel C Ω' β}

lemma mount_prod (hx : x.Roll) (hy : y.Roll) (h : ℝ) (t : Test P α) (u : Test P β) :
    L.mount (x.prod y) h (t.pull Prod.fst + u.pull Prod.snd) =
      L.mount x h t + L.mount y h u := by
  apply tendsto_nhds_unique (L.tendsto_mount (hx.prod hy) h _)
  refine ((L.tendsto_mount hx h t).add (L.tendsto_mount hy h u)).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  have g := mount_plug (hx.valid hs) h x.port
  have j := mount_plug (hy.valid hs) h y.port
  rw [L.raw_eq_meter ⟨g.valid.prod j.valid,XReel.prod_holds g.port j.port⟩ _
    ((hx.prod hy).valid hs)]
  · rw [XReel.prod_port, XReel.prod_shot, XShot.q_prod, L.meter_prod g j, add_sub_add_comm]
    rfl
  · rw [XReel.prod_port, XReel.prod_shot, XShot.cfg_prod, XCfg.prod, map_add, map_add, add_add_add_comm]
    exact (match_prodX h x.port y.port).add_left _

lemma mount_iso {e E} (i : x.Iso y e E) (hy : y.Roll) (h : ℝ) (t : Test P β) :
    L.mount x h (t.pull e) = L.mount y h t := by
  apply tendsto_nhds_unique (L.tendsto_mount (i.roll hy) h _)
  refine (L.tendsto_mount hy h t).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  unfold raw
  rw [← L.meter_iso (mount_plug (hy.valid hs) h y.port) E _ i.port t,
    map_add, pull_sendX, ← i.port, i.shot, XShot.cfg_pull, XShot.q_pull]
  have eq : sendX h (e ∘ x.port) = (sendX h x.port : XCfg S K Ω) :=
    record_congr _ (fun a b => e.injective.eq_iff)
  rw [eq]

lemma mount_bound (x : XReel C Ω α) (hx : x.Roll) (h : ℝ) (t : Test P α) :
    ∃ b, ∀ y : XReel C Ω α, y.Roll → x.Reaches y → L.mount y h t ≤ b := by
  obtain ⟨u,p,q⟩ := L.majorant (Ω := Ω) t
  refine ⟨L.mount x h u, fun y hy r => ?_⟩
  apply (le_of_tendsto_of_tendsto (L.tendsto_mount hy h t) (L.tendsto_mount hy h u)
    (q y hy h)).trans
  rw [L.mount_plain hx h p, L.mount_plain hy h p]
  exact hx.reaches_le hy r v (good_sendX.add (good_manifestX _ _ _))

end XLab

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
