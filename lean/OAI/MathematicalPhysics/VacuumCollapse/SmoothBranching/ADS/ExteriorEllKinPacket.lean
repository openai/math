module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Rows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Purse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSpotSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Packets for the kinematic screen rows

The square uses finite-dimensional constitutive laws at points of
the screen. Here we bound that algebra and its response to changes
of background and to linearized fields. No symmetry or PDEs are used.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace ZoomCalc
open scoped FastAdd
variable [Zoom]
  {A B RA RB : Type} [Arcs A] [Arcs B]
  [Reps A RA] [Reps B RB] [Prices B] {s : Set A}

/-- A bounded analytic map. We'll use domains where denominators are
units, containing a full disc of step 0 around each point. -/
structure Capsule (s : Set A) (F : A → B) : Prop where
  lifts : LiftsOn F s
  hol : Hol F s
  price : ∀ x ∈ s, Price 0 (F x)

/-! ### Capsules on domains of full width -/

section

variable [Prices A] [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup B] [Module K B] [Cart B] {f : A → B}

/-- A domain padded to step 0. -/
def CapDomain (s : Set A) : Prop := ∀ x ∈ s, disc 0 x ⊆ s

omit [Zoom] [Module K A] [Cart A] [Arcs A] [Reps A RA] in
lemma CapDomain.wide (h : CapDomain s) : WideZ s := ⟨_, h⟩

omit [Reps A RA] in
lemma CapDomain.price : CapDomain {x : A | Price 0 x} :=
  fun _ h _ k => by
    simpa only [Set.mem_ofPred_eq, add_sub_cancel] using Price.add h (mem_disc.mp k).price

omit [Zoom] [Arcs A] [Arcs B] [Module K A] [Cart A] [Module K B] [Cart B]
  [Reps A RA] [Reps B RB] in
lemma CapDomain.prod (h : CapDomain s) {t : Set B} (j : CapDomain t) :
    CapDomain (s ×ˢ t) :=
  fun _ hx _ k => ⟨h _ hx.1 (mem_disc.mp k).fst, j _ hx.2 (mem_disc.mp k).snd⟩

variable [ArcTheory] {x : A} {r : ℝ}

variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  {a : X} {k : ℕ} {q e : ℝ} {u v : X → A}

section
omit [Reps A RA] [Reps B RB]

lemma Hol.jet_pad (h : Hol f s) (d : CapDomain s)
    (p : ∀ x ∈ s, Price q (f x)) (ju : SafeJet k e 0 u a) (U : u a ∈ s) :
    SafeJet k e q (fun x => f (u x)) a :=
  (SafeJet.of_disc (h.mono (d _ U)) (fun x hx => p x (d _ U hx))).comp ju

private lemma normalize (j : SafeJet k e q u a) :
    SafeJet k e 0 (fun x => mon (-q) • u x) a := by
  simpa only [neg_add_cancel] using (SafeJet.const (.mon (-q))).smul j

omit [Arcs A] [Prices A] [Cart A] [ArcTheory] in
private lemma cancel (q : ℝ) (x : A) : mon q • mon (-q) • x = x := by
  rw [smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul]

lemma Hol.jet_pad_sub (h : Hol f s) (d : CapDomain s)
    (p : ∀ x ∈ s, Price q (f x))
    (ju : SafeJet k e 0 u a) (jv : SafeJet k e 0 v a)
    (U : u a ∈ s) (V : v a ∈ s)
    (j : SafeJet k e r (fun x => u x - v x) a) :
    SafeJet k e (q+r) (fun x => f (u x) - f (v x)) a := by
  rcases le_or_gt r 0 with z|z
  · exact ((h.jet_pad d p ju U).sub (h.jet_pad d p jv V)).mono (by linarith)
  let t := s ×ˢ {x : A | Price 0 x}
  let g (x : A × A) := x.1 + mon r • x.2
  have add (x : A × A) (hx : x ∈ t) : Price r (g x - x.1) := by
    simpa only [g, add_sub_cancel_left, add_zero] using
      (Price.mon r).smul (show Price 0 x.2 from hx.2)
  have mem (x) (hx : x ∈ t) : g x ∈ disc 0 x.1 := ⟨_, z, add x hx⟩
  have hol : Hol (fun x => f (g x) - f x.1) t :=
    (h.comp (.add Hol.id.fst ((Hol.const _).smul Hol.id.snd))
      (fun x hx => d _ hx.1 (mem x hx))).sub (h.comp Hol.id.fst (fun _ hx => hx.1))
  have sub (x) (hx : x ∈ t) : Price (q+r) (f (g x) - f x.1) := by
    simpa only [sub_zero] using (h.mono (d _ hx.1)).price_sub_disc
      (fun x z => p x (d _ hx.1 z)) (mem x hx) mem_disc_self (add x hx)
  simpa only [g, cancel, add_sub_cancel] using hol.jet_pad (d.prod .price) sub
    (jv.pair (normalize j)) ⟨V, (normalize j).val⟩

end

namespace Capsule

variable {u' : X → A}

private lemma difZ_scaled (h : Capsule s f) (d : CapDomain s) (q : ℝ) :
    let F (x : A × A) := difZ f x.1 (mon q • x.2)
    let t := s ×ˢ {x : A | Price 0 x}
    Hol F t ∧ ∀ x ∈ t, Price q (F x) := by
  refine ⟨(h.hol.hol_difZ d.wide).comp (f := fun x : A × A => (x.1, mon q • x.2))
    (Hol.id.fst.pair ((Hol.const _).smul Hol.id.snd)) (fun _ hx => ⟨hx.1, trivial⟩), ?_⟩
  intro x hx
  simpa only [add_zero, zero_add, sub_zero] using (h.hol.mono (d _ hx.1)).price_difZ_disc
    (fun _ z => h.price _ (d _ hx.1 z)) mem_disc_self
    ((Price.mon q).smul (show Price 0 x.2 from hx.2))

lemma jet_difZ (h : Capsule s f) (d : CapDomain s)
    (ju : SafeJet k e 0 u a) (U : u a ∈ s) (j : SafeJet k e q v a) :
    SafeJet k e q (fun x => difZ f (u x) (v x)) a := by
  obtain ⟨g, p⟩ := h.difZ_scaled d q
  simpa only [cancel] using g.jet_pad (d.prod .price) p
    (ju.pair (normalize j)) ⟨U, (normalize j).val⟩

lemma jet_difZ_sub (h : Capsule s f) (d : CapDomain s)
    (ju : SafeJet k e 0 u a) (ju' : SafeJet k e 0 u' a)
    (U : u a ∈ s) (U' : u' a ∈ s)
    (j : SafeJet k e q v a)
    (e' : SafeJet k e r (fun x => u x - u' x) a) :
    SafeJet k e (q+r) (fun x => difZ f (u x) (v x) - difZ f (u' x) (v x)) a := by
  obtain ⟨g, p⟩ := h.difZ_scaled d q
  have j := normalize j
  simpa only [cancel] using g.jet_pad_sub (d.prod .price) p
    (ju.pair j) (ju'.pair j) ⟨U, j.val⟩ ⟨U', j.val⟩ (r := r) (by
      simp only [Prod.mk_sub_mk, sub_self]
      exact e'.pair .zero)

omit [ArcTheory] [Module K A] [Cart A] [AddCommGroup B] [Module K B] [Cart B] in
lemma holAt (h : Capsule s f) (d : CapDomain s) (hx : x ∈ s) : HolAt f x :=
  ⟨_, h.hol.mono (d _ hx)⟩

variable [AddCommGroup RA] [Module ℝ RA] [RepsCart A RA]
  [AddCommGroup RB] [Module ℝ RB] [RepsCart B RB] [TransferTheory] [FilterTheory]

omit [ArcTheory] in
lemma lifts_difZ {I R : Type} [Reps I R] {u v : I → A} {t : Set I}
    (h : Capsule s f) (d : CapDomain s) (U : LiftsOn u t) (V : LiftsOn v t)
    (m : Set.MapsTo u t s) :
    LiftsOn (fun x => difZ f (u x) (v x)) t :=
  (h.lifts.difZ_wide h.hol d.wide).comp (f := fun x => (u x, v x))
    (U.pair V) fun _ hx => ⟨m hx, trivial⟩

lemma regular_difZ {u v : KS2 → A} {w : ℝ}
    (h : Capsule s f) (d : CapDomain s)
    (U : RegularZ w u Set.univ) (V : RegularZ w v Set.univ)
    (m : ∀ x, u x ∈ s) :
    RegularZ w (fun x => difZ f (u x) (v x)) Set.univ where
  lifts := h.lifts_difZ d U.lifts V.lifts (fun _ _ => m _)
  hol x hx := (h.hol.hol_difZ d.wide).comp (f := fun x => (u x, v x))
    ((U.hol x hx).pair (V.hol x hx))
    (fun _ _ => ⟨m _, trivial⟩)

end Capsule
end
end ZoomCalc
end

section
namespace Screen.SS.Packet

open ZoomCalc AxK
open scoped FastAdd
variable [Zoom]

/-! ## Slots

Align with `Spy.purse`. Depending on `δ` we load either first or
zeroth order data; the latter to get the extra derivative in the gap
trace. We use a parameter `c` for the pointwise value of the test
adjustment on which to evaluate the work density. -/

abbrev Pt := K × K × K
abbrev Field := KMat 4 4 × (Fin 4 → KMat 4 4)
abbrev Data := KV 3 × (Field × Field) × Pt × Pt

def count : Bool → ℕ
  | true => 1
  | false => 2

def unit : Pt := (0, 1, 0)

def field (δ : Bool) (h : Ten) (T : K) (n : KS2) : Field :=
  (h (Kin.face T n), if δ then fun i => difZ h (Kin.face T n) (Pi.single i 1) else 0)

def base (δ : Bool) (c : Pt) (p : Pilot) (T : K) (n : KS2) : Data :=
  (n.1, (field δ p.g 0 n, field δ p.g T n), unit, c)

def variation (δ : Bool) (h : Ten) (b : Knob) (T : K) (n : KS2) : Data :=
  (0, (0, field δ h T n), b.point n, 0)

variable {δ : Bool} {p p' : Pilot} {w d d' q r : ℝ} {h j : Ten} {b b' : Knob} {c : Pt}

variable [AFTheory]

section
variable [ArcTheory]

lemma field_add (a : RegAF w h) (b : RegAF w j) (δ : Bool) (T n) :
    field δ (h+j) T n = field δ h T n + field δ j T n := by
  have m := SpotSphere.face_mem (w := w) T n
  refine Prod.ext rfl ?_
  cases δ
  · exact (add_zero _).symm
  exact funext fun i => (a.holAt m).difZ_add (b.holAt m) _

lemma field_sub (a : RegAF w h) (b : RegAF w j) (δ : Bool) (T n) :
    field δ (h-j) T n = field δ h T n - field δ j T n := by
  rw [eq_sub_iff_add_eq, ← field_add (a.sub b) b, sub_add_cancel]

lemma field_smul (a : RegAF w h) (z : K) (δ : Bool) (T n) :
    field δ (z • h) T n = z • field δ h T n := by
  have m := SpotSphere.face_mem (w := w) T n
  refine Prod.ext rfl ?_
  cases δ
  · exact (smul_zero _).symm
  exact funext fun i => (a.holAt m).difZ_const_smul z _

end

omit [AFTheory] in
lemma basis (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact Price.one
  exact Price.zero

lemma field_reg (hw : 0 ≤ w) (a : RegAF w h) (δ : Bool) (T : K) :
    RegularZ w (field δ h T) Set.univ := by
  refine .pair (SpotSphere.face_reg a hw T) ?_
  cases δ
  · exact .const _
  exact .pi fun i => SpotSphere.face_reg (a.dif hw _) hw T

section
variable [ArcTheory] [KGeom]

/-- Jet bound of the radial extension at each screen point. -/
abbrev Jet (δ : Bool) {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
    (q : ℝ) (f : KS2 → B) (n : KS2) : Prop :=
  SafeJet (count δ) 0 q (fun x => f (KSph.toSph x)) n.val

omit [AFTheory] [ArcTheory] [KGeom] [Zoom] in
lemma count_le (δ : Bool) : count δ ≤ 2 := by cases δ <;> decide

lemma field_jet (hw : 0 ≤ w) (a : RegAF w h) (b : BoundAF w 2 d q h)
    (δ : Bool) (T n) :
    Jet δ q (field δ h T) n := by
  refine .pair (((SpotSphere.face_bound a b T).jet (SpotSphere.face_reg a hw T) n).order
    (count_le δ)) ?_
  cases δ
  · exact .zero
  refine .pi fun i => ?_
  exact (SpotSphere.face_bound (a.dif hw _) (b.dif a (basis i)) T).jet
    (SpotSphere.face_reg (a.dif hw _) hw T) n

lemma variation_jet (hw : 0 ≤ w) (a : RegAF w h) (ab : RegularZ w b.1 Set.univ)
    (ah : BoundAF w 2 d q h) (bb : BoundK 2 q b)
    (δ : Bool) (T n) :
    Jet δ q (variation δ h b T) n :=
  .pair .zero (.pair (.pair .zero (field_jet hw a ah δ T n))
    (.pair (.pair ((bb.1.jet ab n).order (count_le δ)) (.const bb.2)) .zero))

variable [ToolsTheory]

lemma base_jet (ok : Okay p w) (pc : Price 0 c) (δ : Bool) (T n) :
    Jet δ 0 (base δ c p T) n := by
  let F := ok.facts
  have a := field_jet F.width F.reg F.g δ
  have u : Price 0 unit := ⟨.zero, .one, .zero⟩
  exact .pair (SpotSphere.jet (by rw [neg_zero]; exact (exactPrice_ksph_val n).low))
    (.pair (.pair (a _ _) (a _ _)) (.pair (.const u) (.const pc)))

lemma base_sub_jet (ok : Okay p w) (ok' : Okay p' w) (sub : BoundAF w 2 d r (p.g - p'.g))
    (δ : Bool) (c : Pt) (T n) :
    Jet δ r (fun m => base δ c p T m - base δ c p' T m) n := by
  let F := ok.facts
  have a := field_jet F.width (F.reg.sub ok'.facts.reg) sub δ
  simp only [base, Prod.mk_sub_mk, sub_self, ← field_sub F.reg ok'.facts.reg]
  exact .pair .zero (.pair (.pair (a _ _) (a _ _)) .zero)

end

section
variable [TransferTheory] [FilterTheory]
variable {I R : Type} [Reps I R] {H : I → Ten} {s : Set I} {T : I → K} {m : I → KS2}

lemma field_lifts (hw : 0 ≤ w) (rh : ∀ i ∈ s, RegAF w (H i))
    (hh : LiftsOn (fun i => H i.1 i.2) (s ×ˢ extAF w))
    (t : LiftsOn T s) (n : LiftsOn m s) (δ : Bool) :
    LiftsOn (fun i => field δ (H i) (T i) (m i)) s := by
  have f := (t.pair n).post SpotSphere.tight_face.lifts_univ
  refine .pair (hh.comp (.pair .id f) (fun _ h => ⟨h, SpotSphere.face_mem ..⟩)) ?_
  cases δ
  · exact .const _
  refine .pi fun _ => LiftsOn.difZ_family (r := w) (hh.mono ?_) ?_ f (.const _)
  · rintro ⟨i, x⟩ ⟨hi, hx⟩
    refine ⟨hi, discAF_subset hw (SpotSphere.face_mem (T i) (m i)) ?_⟩
    rw [SpotSphere.discAF_face]
    exact hx
  · intro i hi
    have j := (rh i hi).hol _ (SpotSphere.face_mem (T i) (m i))
    rw [SpotSphere.discAF_face] at j
    exact j

end

/-! ## Abstract row estimate -/

abbrev Row (B : Type) := Pilot → Ten → Knob → K → KS2 → B

section
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Reps B S]

/-- A constitutive map whose differential gives a screen row. -/
structure Law (δ : Bool) (R : Row B) where
  c : Pt
  s : Set Data
  f : Data → B
  price : Price 0 c
  domain : CapDomain s
  cap : Capsule s f
  mem {p : Pilot} {w : ℝ} : Okay p w → ∀ T n, base δ c p T n ∈ s
  eq {p : Pilot} {w : ℝ} {h : Ten} : Okay p w → RegAF w h → ∀ b T,
    R p h b T = fun n => difZ f (base δ c p T n) (variation δ h b T n)

namespace Law

variable [Cart B]
variable {R : Row B} (l : Law δ R)
include l

section
variable [ArcTheory] [KGeom] [ToolsTheory]

lemma bound (ok : Okay p w) (rh : RegAF w h) (rb : RegularZ w b.1 Set.univ)
    (ah : BoundAF w 2 d q h) (bb : BoundK 2 q b) (T : K) :
    BoundS (count δ) q (R p h b T) := by
  rw [l.eq ok rh]
  exact .of_jet fun n => l.cap.jet_difZ l.domain (base_jet ok l.price δ T n) (l.mem ok ..)
    (variation_jet ok.facts.width rh rb ah bb δ T n)

lemma bound_sub (ok : Okay p w) (ok' : Okay p' w)
    (sub : BoundAF w 2 d' r (p.g - p'.g))
    (rh : RegAF w h) (rb : RegularZ w b.1 Set.univ)
    (ah : BoundAF w 2 d q h) (bb : BoundK 2 q b) (T : K) :
    BoundS (count δ) (q+r) (R p h b T - R p' h b T) := by
  rw [l.eq ok rh, l.eq ok' rh]
  exact .of_jet fun n => l.cap.jet_difZ_sub l.domain
    (base_jet ok l.price δ T n) (base_jet ok' l.price δ T n)
    (l.mem ok ..) (l.mem ok' ..) (variation_jet ok.facts.width rh rb ah bb δ T n)
    (base_sub_jet ok ok' sub δ l.c T n)

end

section
variable [ArcTheory]

lemma add (ok : Okay p w) (rh : RegAF w h) (rj : RegAF w j) (b b' T) :
    R p (h+j) (b+b') T = R p h b T + R p j b' T := by
  rw [l.eq ok (rh.add rj), l.eq ok rh, l.eq ok rj]
  funext n
  rw [Pi.add_apply, ← (l.cap.holAt l.domain (l.mem ok T n)).difZ_dir_add]
  simp only [variation, field_add rh rj, Prod.mk_add_mk, add_zero]
  rfl

lemma smul (ok : Okay p w) (rh : RegAF w h) (z : K) (b T) :
    R p (z • h) (z • b) T = z • R p h b T := by
  rw [l.eq ok (rh.const_smul z), l.eq ok rh]
  funext n
  rw [Pi.smul_apply, ← (l.cap.holAt l.domain (l.mem ok T n)).difZ_dir_smul]
  simp only [variation, field_smul rh, Prod.smul_mk, smul_zero]
  rfl

end

variable [ToolsTheory] [KGeom]
variable [TransferTheory] [FilterTheory] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

lemma reg [ArcTheory] (ok : Okay p w) (rh : RegAF w h) (rb : RegularZ w b.1 Set.univ)
    (T : K) :
    RegularZ w (R p h b T) Set.univ := by
  rw [l.eq ok rh]
  let F := ok.facts
  have g := field_reg F.width F.reg δ
  apply l.cap.regular_difZ l.domain _ _ (l.mem ok T)
  · exact .pair ((tightZ_ksph_val _).regularZ F.width)
      (.pair (.pair (g _) (g _)) (.const _))
  · exact .pair (.const _) (.pair (.pair (.const _) (field_reg F.width rh δ T))
      (.pair (rb.pair (.const _)) (.const _)))

lemma lifts {I A : Type} [Reps I A] {s : Set I} {H : I → Ten} {K' : I → Knob} {T : I → K}
    (ok : Okay p w) (rh : ∀ i ∈ s, RegAF w (H i))
    (hh : LiftsOn (fun i => H i.1 i.2) (s ×ˢ extAF w))
    (hb : LiftsOn (fun i => (K' i.1).point i.2) (s ×ˢ Set.univ))
    (t : LiftsOn T s) :
    LiftsOn (fun i => R p (H i.1) (K' i.1) (T i.1) i.2) (s ×ˢ Set.univ) := by
  let U := s ×ˢ (Set.univ : Set KS2)
  let F := ok.facts
  have t : LiftsOn (fun i => T i.1) U := t.comp LiftsOn.id.fst (fun _ h => h.1)
  have n : LiftsOn (fun i => i.2) U := LiftsOn.id.snd
  have g {t} (a : LiftsOn t U) : LiftsOn (fun i => field δ p.g (t i) i.2) U :=
    field_lifts F.width (fun _ _ => F.reg) (F.reg.lifts.comp LiftsOn.id.snd (fun _ h => h.2))
      a n δ
  have u : LiftsOn (fun i => base δ l.c p (T i.1) i.2) U :=
    .pair (n.post (tightZ_ksph_val _).lifts_univ)
      (.pair (.pair (g (.const _)) (g t)) (.const _))
  have y : LiftsOn (fun i => field δ (H i.1) (T i.1) i.2) U :=
    field_lifts F.width (fun _ hi => rh _ hi.1)
      (hh.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ h => ⟨h.1.1, h.2⟩)) t n δ
  have v : LiftsOn (fun i => variation δ (H i.1) (K' i.1) (T i.1) i.2) U :=
    .pair (.const _) (.pair (.pair (.const _) y) (hb.pair (.const _)))
  exact (l.cap.lifts_difZ l.domain u v (fun _ _ => l.mem ok ..)).congr
    (fun i hi => congrFun (l.eq ok (rh _ hi.1) (K' i.1) _).symm _)

end Law
end

/-! ## Collecting the work rows -/

def knob (c : Pt) : Knob := (fun _ => c.1, c.2)

def work (c : Pt) : Row K :=
  fun p h b T => Kin.dfield p p.g h Kin.stand b (knob c) T

structure ScreenLaws where
  clin : Law false Kin.clin
  work (c : Pt) (hc : Price 0 c) : Law true (Packet.work c)

namespace Law
variable [ArcTheory] [KGeom] [ToolsTheory] [TransferTheory] [FilterTheory]
  [GenericTheory] [kArea2.Finite]
  {R : Row K} (l : Law δ R) (mass : Price 0 kArea2.mass)

omit [AFTheory] [ArcTheory] [KGeom] [ToolsTheory] [TransferTheory] [FilterTheory] in
lemma price_int (mass : Price 0 kArea2.mass) {f : KS2 → K} {k}
    (r : RegularZ w f Set.univ) (h : BoundS k q f) :
    Price q (integralZ kArea2 f) := by
  have u : LiftsOn f kArea2.set := r.lifts.mono (by rw [kArea_set]; simp)
  simpa only [zero_add] using price_integralZ_finite mass u (fun x _ => SpotSphere.value h x)

include l

include mass in
lemma bound_int (ok : Okay p w) (rh : RegAF w h) (rb : RegularZ w b.1 Set.univ)
    (ah : BoundAF w 2 d q h) (bb : BoundK 2 q b) (T : K) :
    Price q (integralZ kArea2 (R p h b T)) :=
  price_int mass (l.reg ok rh rb T) (l.bound ok rh rb ah bb T)

include mass in
lemma bound_int_sub (ok : Okay p w) (ok' : Okay p' w)
    (sub : BoundAF w 2 d' r (p.g - p'.g))
    (rh : RegAF w h) (rb : RegularZ w b.1 Set.univ)
    (ah : BoundAF w 2 d q h) (bb : BoundK 2 q b) (T : K) :
    Price (q+r) (integralZ kArea2 (R p h b T) - integralZ kArea2 (R p' h b T)) := by
  rw [← integralZ_sub]
  exact price_int mass ((l.reg ok rh rb T).sub (l.reg ok' rh rb T))
    (l.bound_sub ok ok' sub rh rb ah bb T)

omit [ArcTheory] in
lemma lifts_int {I A : Type} [Reps I A] {s : Set I} {H : I → Ten} {K' : I → Knob} {T : I → K}
    (ok : Okay p w) (rh : ∀ i ∈ s, RegAF w (H i))
    (hh : LiftsOn (fun i => H i.1 i.2) (s ×ˢ extAF w))
    (hb : LiftsOn (fun i => (K' i.1).point i.2) (s ×ˢ Set.univ))
    (t : LiftsOn T s) :
    LiftsOn (fun i : I × KS2 => integralZ kArea2 (R p (H i.1) (K' i.1) (T i.1))) (s ×ˢ Set.univ) :=
  (LiftsOn.integralZ_finite (f := fun i => R p (H i) (K' i) (T i))
    (μ := kArea2) (l.lifts ok rh hh hb t)).comp LiftsOn.id.fst (fun _ hi => hi.1)

end Law

namespace ScreenLaws

omit [AFTheory] in
lemma reply (p : Pilot) (h b T) :
    Kin.reply p h b T =
     (Packet.work (1, 0, 0) p h b T, integralZ kArea2 (Packet.work (0, 1, 0) p h b T),
      integralZ kArea2 (Packet.work (0, 0, 1) p h b T)) := rfl

variable (L : ScreenLaws)

abbrev knobLaw := L.work (1, 0, 0) ⟨.one, .zero, .zero⟩
abbrev lapseLaw := L.work (0, 1, 0) ⟨.zero, .one, .zero⟩
abbrev axialLaw := L.work (0, 0, 1) ⟨.zero, .zero, .one⟩

include L

section
variable [ArcTheory]

lemma add (ok : Okay p w) (rh : RegAF w h) (rj : RegAF w j) (b b' T) :
    Kin.reply p (h+j) (b+b') T = Kin.reply p h b T + Kin.reply p j b' T := by
  rw [reply, L.knobLaw.add ok rh rj, L.lapseLaw.add ok rh rj, L.axialLaw.add ok rh rj]
  exact Prod.ext rfl (Prod.ext (integralZ_add ..) (integralZ_add ..))

lemma smul (ok : Okay p w) (rh : RegAF w h) (z : K) (b T) :
    Kin.reply p (z • h) (z • b) T = z • Kin.reply p h b T := by
  rw [reply, L.knobLaw.smul ok rh, L.lapseLaw.smul ok rh, L.axialLaw.smul ok rh]
  exact Prod.ext rfl (Prod.ext (integralZ_smul ..) (integralZ_smul ..))

end

variable [ToolsTheory] [KGeom] [TransferTheory] [FilterTheory]

lemma reg [ArcTheory] (ok : Okay p w) (rh : RegAF w h) (rb : RegularZ w b.1 Set.univ)
    (T : K) :
    RegularZ w (Kin.reply p h b T).1 Set.univ :=
  L.knobLaw.reg ok rh rb T

variable [GenericTheory] [kArea2.Finite]

lemma lifts {I A : Type} [Reps I A] {s : Set I} {H : I → Ten} {K' : I → Knob} {T : I → K}
    (ok : Okay p w) (rh : ∀ i ∈ s, RegAF w (H i))
    (hh : LiftsOn (fun i => H i.1 i.2) (s ×ˢ extAF w))
    (hb : LiftsOn (fun i => (K' i.1).point i.2) (s ×ˢ Set.univ))
    (t : LiftsOn T s) :
    LiftsOn (fun i => (Kin.reply p (H i.1) (K' i.1) (T i.1)).point i.2) (s ×ˢ Set.univ) :=
  (L.knobLaw.lifts ok rh hh hb t).pair ((L.lapseLaw.lifts_int ok rh hh hb t).pair
    (L.axialLaw.lifts_int ok rh hh hb t))

variable [ArcTheory] (mass : Price 0 kArea2.mass)
include mass

lemma bound (ok : Okay p w) (rh : RegAF w h) (rb : RegularZ w b.1 Set.univ)
    (ah : BoundAF w 2 d q h) (bb : BoundK 2 q b) (T : K) :
    BoundS 2 q (Kin.clin p h b T) ∧ BoundK 1 q (Kin.reply p h b T) :=
  ⟨L.clin.bound ok rh rb ah bb T, L.knobLaw.bound ok rh rb ah bb T,
    L.lapseLaw.bound_int mass ok rh rb ah bb T, L.axialLaw.bound_int mass ok rh rb ah bb T⟩

lemma diff (ok : Okay p w) (ok' : Okay p' w)
    (sub : BoundAF w 2 d' r (p.g - p'.g))
    (rh : RegAF w h) (rb : RegularZ w b.1 Set.univ)
    (ah : BoundAF w 2 d q h) (bb : BoundK 2 q b) (T : K) :
    BoundS 2 (q+r) (Kin.clin p h b T - Kin.clin p' h b T) ∧
      BoundK 1 (q+r) (Kin.reply p h b T - Kin.reply p' h b T) :=
  ⟨L.clin.bound_sub ok ok' sub rh rb ah bb T, L.knobLaw.bound_sub ok ok' sub rh rb ah bb T,
    L.lapseLaw.bound_int_sub mass ok ok' sub rh rb ah bb T,
    L.axialLaw.bound_int_sub mass ok ok' sub rh rb ah bb T⟩

end ScreenLaws

/-! ## Building the capsules -/

open Spy

def bank : Set Data := vault ∩ {u | Price 0 u}

section

variable [ArcTheory]

omit [AFTheory] in
lemma domain : CapDomain bank := fun _ h _ k =>
  ⟨vault_near h.1 k, CapDomain.price _ h.2 k⟩

omit [AFTheory] in
lemma cap [ElemTheory] [AxK.Theory] : Capsule bank purse where
  lifts := purse_lifts.mono Set.inter_subset_left
  hol := purse_hol.mono Set.inter_subset_left
  price u hu := by
    have p : Price 0 u := hu.2
    simpa only [neg_zero] using purse_price hu.1 le_rfl
      (by rw [neg_zero]; exact p.snd.fst) p.snd.snd

variable [AxK.Theory] [ToolsTheory]

lemma tender (ok : Okay p w) (T : K) (n : KS2) : Tender n.1 (p.g (Kin.face T n)) := by
  refine (Tender.schwarz T n).near (by rw [sub_self]; exact .zero) ?_
  obtain ⟨q, hq, e⟩ := ok.good.close
  refine ⟨q, hq, ?_⟩
  simpa only [mul_zero, add_zero, Pi.sub_apply] using
    e.val (SpotSphere.face_mem ..) (SpotSphere.face_price T n)

lemma mem [KGeom] (ok : Okay p w) (pc : Price 0 c) (δ : Bool) (T n) :
    base δ c p T n ∈ bank := by
  refine ⟨⟨tender ok .., tender ok ..⟩, ?_⟩
  simpa only [Set.mem_ofPred_eq, KSph.toSph_val_self] using (base_jet ok pc δ T n).val

end

/-! ## Identifying the rows -/

section
variable [ArcTheory]

omit [AFTheory] in
lemma clin_eq (p : Pilot) (h : Ten) (b c T n) :
    difZ (fun u => (purse u).1) (base false c p T n) (variation false h b T n) =
      Kin.clin p h b T n := by
  rw [← difZ_line, Kin.clin, ← dif_gap p p.g h Kin.stand b T n]
  simp only [base, variation, Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero]
  rfl

lemma field_jet_eq (r : RegAF w h) (T n) :
    field true h T n = Spy.jet h (Kin.face T n) := by
  refine Prod.ext rfl ?_
  funext i
  ext a b
  exact (((r.holAt (SpotSphere.face_mem ..)).hasDifZ (Pi.single i 1)).entryZ a b).difZ.symm

variable [Cal.ZoomTheory] [AxK.Theory]

lemma work_face (r : RegAF w p.g) (j : RegAF w h) (b c T n) (t : K) :
    (purse (base true c p T n + t • variation true h b T n)).2 =
      Kin.field p (p.g + t • h) (Kin.stand + t • b) (knob c) T n := by
  simp only [base, variation, Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero]
  rw [← field_smul j, ← field_add r (j.const_smul t), field_jet_eq r,
    field_jet_eq (r.add (j.const_smul t))]
  exact congrArg Prod.snd (purse_face p _ (Kin.stand + t • b) (knob c) T n)

lemma work_eq (r : RegAF w p.g) (j : RegAF w h) (b c T n) :
    difZ (fun u => (purse u).2) (base true c p T n) (variation true h b T n) =
      work c p h b T n := by
  rw [← difZ_line]
  simp only [work_face r j]
  rfl

end

/-! ### Congruence, even for irregular perturbations -/

lemma jet_congr (hw : 0 ≤ w) (e : Set.EqOn h j (extAF w)) (T n) :
    Spy.jet h (Kin.face T n) = Spy.jet j (Kin.face T n) := by
  have m := SpotSphere.face_mem (w := w) T n
  refine Prod.ext (e m) ?_
  funext i
  ext a b
  exact difZ_congr (Filter.eventually_of_mem (extAF_mem hw m)
    (fun _ k => congrArg (fun g => g a b) (e k))) (Pi.single i 1)

variable [Cal.ZoomTheory] [AxK.Theory]

lemma density_congr (hw : 0 ≤ w) (e : Set.EqOn h j (extAF w)) (p : Pilot) (a b T n) :
    Kin.field p h a b T n = Kin.field p j a b T n := by
  have t := congrArg Prod.snd (purse_face p h a b T n)
  rw [jet_congr hw e, purse_face] at t
  exact t.symm

lemma congr (hw : 0 ≤ w) (e : Set.EqOn h j (extAF w)) (p : Pilot) (b T) :
    Kin.clin p h b T = Kin.clin p j b T ∧ Kin.reply p h b T = Kin.reply p j b T := by
  constructor
  · funext n
    rw [Kin.clin, Kin.clin, e (SpotSphere.face_mem T n)]
  unfold Kin.reply Kin.dmsg Kin.dfield
  apply congrArg Kin.collect
  funext c n
  have u (t : K) : Set.EqOn (p.g + t • h) (p.g + t • j) (extAF w) :=
    fun x hx => congrArg (fun a => p.g x + t • a) (e hx)
  simp only [density_congr hw (u _)]

/-! ## Conclusions -/

variable [ToolsTheory] [KmanTheory] [ArcTheory] [ElemTheory]

def laws : ScreenLaws where
  clin := {
    c := 0
    s := bank
    f := fun u => (purse u).1
    price := .zero
    domain := domain
    cap := ⟨cap.lifts.fst, cap.hol.fst, fun u hu => (cap.price u hu).fst⟩
    mem ok := mem ok .zero _
    eq _ _ _ _ := funext fun _ => (clin_eq ..).symm
  }
  work c pc := {
    c := c
    s := bank
    f := fun u => (purse u).2
    price := pc
    domain := domain
    cap := ⟨cap.lifts.snd, cap.hol.snd, fun u hu => (cap.price u hu).snd⟩
    mem ok := mem ok pc _
    eq ok j b T := funext fun n => (work_eq ok.facts.reg j b c T n).symm
  }

variable [TransferTheory] [FilterTheory] [GenericTheory] [KBridgeTheory]
omit [Zoom]

theorem priceTools : KinToolsTheory where
  kin ok := laws.bound (exactPrice_mass_kArea 2).price ok
  kin_diff ok ok' e := laws.diff (exactPrice_mass_kArea 2).price ok ok' e
  face_reg := SpotSphere.face_reg
  face_bound := SpotSphere.face_bound
  val := SpotSphere.value
  of_val := SpotSphere.of_value
  more := SpotSphere.more
  add := SpotSphere.add
  sub := SpotSphere.sub

theorem rows : RowsTheory where
  kin_reg ok := fun j r T => ⟨laws.clin.reg ok j r T, laws.reg ok j r T⟩
  kin_add ok := fun j _ j' _ T => ⟨laws.clin.add ok j j' _ _ T, laws.add ok j j' _ _ T⟩
  kin_smul ok := fun j _ z T => ⟨laws.clin.smul ok j z _ T, laws.smul ok j z _ T⟩
  kin_congr ok := fun e => congr ok.facts.width e _
  kin_lifts ok := fun r hh hb t =>
    ⟨laws.clin.lifts ok (fun i h => (r i h).1) hh hb t,
      laws.lifts ok (fun i h => (r i h).1) hh hb t⟩

end Screen.SS.Packet
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.SS.Packet.priceTools
  SmoothBranching.ADS.Screen.SS.Packet.rows

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
