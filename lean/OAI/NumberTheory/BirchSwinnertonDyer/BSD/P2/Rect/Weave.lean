module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Sensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch

/-!
Assembly of controlled recovery operators, one operator working on
the kernel in each test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc SharedCat
attribute [local instance 2000] Preorder.smallCategory

open Stage _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d e : Stage}
variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
  [∀ d, Length (C d)] [∀ d, Length.Complete (C d)]
variable {F : SensorSystem R C} {rk : Rank R}


variable (F)

abbrev feel {S : ι → Subring R} (j : ι) (z : D) :
    VP L b S ⥤ C z := VP.eval j ⋙ F.eval z

omit [∀ d, Length.Complete (C d)] in
theorem sum_felt [∀ d, Length.Complete (C d)] (F : SensorSystem R C)
    {S : ι → Subring R} {P Q : VP L b S} (β : ι → Type)
    [∀ j, Finite (β j)] (h : ExpLin b.u (fun j => Nat.card (β j)))
    (f : (VP.reindex (Sigma.fst (β := β))).obj P ⟶ (VP.reindex Sigma.fst).obj Q) :
    ∃ g : P ⟶ Q, ∀ j z, (feel F j z).map g = ∑ᶠ t : β j, (feel F ⟨j,t⟩ z).map f := by
  classical
  let : ∀ j, Fintype (β j) := fun j => Fintype.ofFinite _
  have hb : b.Batch β :=
    b.scaledModerate_of_expLin (by simpa only [Nat.card_eq_fintype_card] using! h)
  refine ⟨(VP.adj hb).sum f, fun j z => ?_⟩
  rw [finsum_eq_sum_of_fintype]
  change (F.eval z).map (((VP.adj hb).sum f).raw j) = _
  rw [VP.adj_sum_raw,Functor.map_sum]
  rfl

omit [Finite I] in
theorem atArc_put [Finite I] {b : Budget ι} (j) (i : I) (x : I → Arc (Pv b)) (a) :
    atArc j (put i x a) =
      put i (atArc j x) (arcs (look j).toOrderHom a) :=
  put_map (fun _ => arcs (look j).toOrderHom) i x a

theorem Relay.pass {T B : Type*} [Category* T] [Preorder B]
    {V W : Net B T} {x y p q r s : B} {f : V.obj x ⟶ V.obj y} {g : W.obj x ⟶ W.obj y}
    (h : Relay V p q r s f) (e : V = W) (k : Same f g) :
    Relay W p q r s g := by subst e; rw [← k.eq]; exact h

abbrev view (X : ScalarCore (d.page A r) L M) (k : ι → I ↪ A) (t : d.RowV I b)
    (j : ι) (z) :=
  point X k t j ⋙ F.eval z

/-- Test kernel for one instance of a family. -/
abbrev targetK (X : ScalarCore (d.page A r) L M) (k : ι → I ↪ A) (t : d.RowV I b)
    (B) (s : Sv I b) (j : ι) (z) :
    Subobject ((feel F j z).obj ((pane X k t).obj B)) :=
  seamKernel (view F X k t j z) (atPole j B) (atSeam j s)

namespace WindowLaw

variable {X : ScalarCore (d.page A r) L M} (H : WindowLaw d X)
  (k : ι → I ↪ A) (t : d.RowV I b)

abbrev printDot (j) (z) := H.dot k t j ⋙ F.eval z

omit [∀ d, Length.Complete (C d)] in
theorem pd_arc [∀ d, Length.Complete (C d)] (F : SensorSystem R C)
    {X : ScalarCore (d.page A r) L M} (H : WindowLaw d X)
    (k : ι → I ↪ A) (t : d.RowV I b) (j) (z) : ArcLaw (atSeam j t.val).offset (H.printDot F k t j z) :=
  (H.dot_arc k t j).post _

omit [∀ d, Length.Complete (C d)] in
theorem pd_secs [∀ d, Length.Complete (C d)] (F : SensorSystem R C)
    {X : ScalarCore (d.page A r) L M} (H : WindowLaw d X)
    (k : ι → I ↪ A) (t : d.RowV I b) (j) (z) : secsNet (H.printDot F k t j z) = view F X k t j z :=
  H.dot_restrict ..

omit [∀ d, Length.Complete (C d)] in
theorem pd_ink [∀ d, Length.Complete (C d)] (F : SensorSystem R C)
    {X : ScalarCore (d.page A r) L M} (H : WindowLaw d X)
    (k : ι → I ↪ A) (t : d.RowV I b) (j) (z) :
    H.ink k t ⋙ feel F j z = (atArc j).monotone.functor ⋙ H.printDot F k t j z :=
  congrArg (· ⋙ F.eval z) (H.eval_ink k t j)

theorem pd_read (B) {a} (ha : 0 ≤ a) (j z) :
    (feel F j z).map ((H.ink k t).go (readLE B ha)) =
      (H.printDot F k t j z).go (readLE (atPole j B) (atPole_mono j ha)) :=
  (Same.of_functor_eq (H.pd_ink F k t j z) (readLE B ha)).eq

theorem pd_len (j z) (x) :
    len ((feel F j z).obj ((H.ink k t).obj x)) =
      len ((H.printDot F k t j z).obj (atArc j x)) :=
  congrArg len (Functor.congr_obj (H.pd_ink F k t j z) x)

theorem pd_far (B) (s : Sv I b) (j z T) :
    FarTest (secsNet (H.printDot F k t j z)) (atPole j B) (atSeam j s) T
      (targetK F X k t B s j z) := by
  have e : targetK F X k t B s j z =
      seamKernel (secsNet (H.printDot F k t j z)) (atPole j B) (atSeam j s) := by
    apply eq_of_heq
    change targetK F X k t B s j z ≍ seamKernel (secsNet (H.printDot F k t j z)) (atPole j B) (atSeam j s)
    rw [H.pd_secs]
  rw [e]
  exact (H.pd_arc F k t j z).secs.far ..

variable {k t} {B a a' : I → Pv b}

theorem pd_handoff {i p} {ha : 0 ≤ a} {hb : 0 ≤ a'} {hp : 0 ≤ p} {u} {f}
    (h : Handoff (H.ink k t) B i ha hb hp u f) (j z) :
    Handoff (H.printDot F k t j z) (atPole j B) i
      (atPole_mono j ha) (atPole_mono j hb) (atPole_mono j hp) (u j) ((feel F j z).map f) := by
  have g := Relay.of_pre (atArc j).monotone
    ((Relay.post h (feel F j z)).pass (H.pd_ink F k t j z) .refl)
  rw [atArc_put,atArc_put] at g
  exact g

variable (k t)

/-- Ability to recover sections through the kernel, on indicated readings. -/
def Repair (s : Sv I b) (B : I → Pv b) {a : I → Pv b} (ha : 0 ≤ a) : Prop :=
  ∃ f : (H.ink k t).obj (reading B ha) ⟶ (H.ink k t).obj (sections B),
  ∀ j z, Delivers (H.printDot F k t j z) (atPole j B) (targetK F X k t B s j z)
    (readLE _ (atPole_mono j ha)) le_rfl ((feel F j z).map f)

variable {m : I → Wv b} {s : Sv I b} {T : Wv b}
variable (white : widths t.val B = m + rent s)
include white

theorem repair_full (g : Scan m s T) : H.Repair F k t s B g.full_nonneg := by
  have e := readLE B g.full_nonneg
  have : IsIso ((H.ink k t).go e) := by
    apply (H.ink_arc k t).read_iso
    intro i
    rw [g.mass_full,← Pi.add_apply,← white]; rfl
  refine ⟨inv ((H.ink k t).go e), fun j z => Delivers.of_inverse ?_⟩
  have h := IsIso.hom_inv_id ((H.ink k t).go e)
  apply_fun (feel F j z).map at h
  rw [Functor.map_comp,(feel ..).map_id,H.pd_read] at h
  exact h

variable {g : Scan m s T} {i : I} {σ : I → Bool}

theorem repair_step (h : g.Step i σ a a') (ha : 0 ≤ a) (hb : 0 ≤ a')
    (l : H.Repair F k t s B hb) :
    H.Repair F k t s B ha := by
  -- One handoff for all choices of a cell per spectator, jointly.
  let p := g.pad i σ
  have w : widths (p.row t).val (p.box B) i = p.wid (m i + rent s i) :=
    congrArg p.wid (congrFun white i)
  obtain ⟨f,hf⟩ := (H.ink_arc (p.key k) (p.row t)).handoff
    (B := p.box B) (p.box_nonneg ha) (p.box_nonneg hb) (g.share_nonneg i σ hb)
    h.sp (h.part hb) (h.off ha) (w.le.trans h.w)
  -- Sum the handoffs; recovery operator is this followed by the previous one.
  obtain ⟨u,hu⟩ := sum_felt F (P := (H.ink k t).obj (reading B ha))
    (Q := (H.ink k t).obj (reading B hb)) _ (g.pick_card i σ) f
  obtain ⟨v,hv⟩ := l
  refine ⟨u ≫ v,fun j z => ?_⟩
  rw [Functor.map_comp]
  refine Delivers.comp (q := readLE (atPole j B) (atPole_mono j hb)) ?_ (hv j z)
  rw [hu]
  exact (h j).delivers (H.pd_arc F k t j z) (H.pd_far F k t B s j z _)
    (fun c => H.pd_handoff F hf ⟨j,c⟩ z)

theorem repair_short (g : Scan m s T) :
    H.Repair F k t s B g.short_nonneg :=
  replace_all (fun σ => H.Repair F k t s B (g.inc_nonneg σ))
    (x := fun _ => true) (H.repair_full F k t white g)
    (fun i σ => H.repair_step F k t white (g.step i σ) _ _)

theorem repair_fat (tape : Tape m s) :
    H.Repair F k t s B tape.nn_fat := by
  have l := H.repair_short F k t white tape.scan
  rcases tape.change with e | ⟨i,σ,e⟩
  · simpa only [e] using l
  · exact H.repair_step F k t white e tape.nn_fat _ l

def read (B) {a} (ha : 0 ≤ a) :
    (pane X k t).obj B ⟶ (H.ink k t).obj (reading B ha) :=
  by have f := (H.ink k t).go (readLE B ha); exact f

theorem recover (tape : Tape m s) :
    ∃ l : (H.ink k t).obj (reading B tape.nn_fat) ⟶ (pane X k t).obj B,
      ∀ j z, (targetK F X k t B s j z).arrow ≫
        (feel F j z).map (H.read k t B tape.nn_fat) ≫
        (feel F j z).map l = (targetK F X k t B s j z).arrow := by
  obtain ⟨f,hf⟩ := H.repair_fat F k t white tape
  refine ⟨f, fun j z => ?_⟩
  have e := (hf j z).fixes
  rw [← H.pd_read] at e
  exact e

end WindowLaw

/-- Volume condition on each point diagram here. -/
def Gauge (X : ScalarCore (d.page A r) L M) (k : ι → I ↪ A) (t : d.RowV I b) : Prop :=
  ∀ j z, VolumeLaw (atSeam j t.val).offset (factor I (mass r)) (view F X k t j z)

/-- Length in one test at one point. -/
abbrev heft {S : ι → Subring R} (V : VP L b S) (j : ι) (z : D) :=
  len ((feel F j z).obj V)

variable {F}

theorem span_look (j : ι) (a : Arc (Pv b)) (o : Wv b) :
    (arcs (look j).toOrderHom a).span (o j) = a.span o j := by
  cases a <;> rfl

namespace Gauge

variable {X : ScalarCore (d.page A r) L M}
  {k : ι → I ↪ A} {t : d.RowV I b}
  (g : Gauge F X k t) (H : WindowLaw d X)
include g

omit g [∀ d, Length.Complete (C d)] in
theorem heft_pane [∀ d, Length.Complete (C d)] {F : SensorSystem R C}
    {X : ScalarCore (d.page A r) L M} {k : ι → I ↪ A} {t : d.RowV I b}
    (g : Gauge F X k t) (B) (j z) :
    heft F ((pane X k t).obj B) j z =
      factor I (mass r) * target (widths t.val B) j :=
  g j z (atPole j B)

theorem dots (j z) : VolumeLaw (atSeam j t.val).offset (factor I (mass r))
    (secsNet (H.printDot F k t j z)) := by rw [H.pd_secs]; exact g j z

theorem heft_ink (x) (j z) :
    heft F ((H.ink k t).obj x) j z =
      factor I (mass r) * ∏ᶠ i, (x i).span (rent t.val i) j := by
  rw [heft,H.pd_len,(H.pd_arc F k t j z).length (g.dots H j z)]
  apply congrArg
  exact finprod_congr (fun i => span_look j (x i) (rent t.val i))

theorem heft_read (B) {a} (ha : 0 ≤ a) (j z) :
    heft F ((H.ink k t).obj (reading B ha)) j z =
      factor I (mass r) * bulk (atPole j a) := by
  rw [g.heft_ink]
  simp only [span_reading]
  rfl

end Gauge

namespace WindowLaw

variable {X : ScalarCore (d.page A r) L M}
  (H : WindowLaw d X) (k : ι → I ↪ A) (t : d.RowV I b)

theorem read_share (B) {a c : I → Pv b} (ha : 0 ≤ a) (ac : a ≤ c) :
    H.read k t B ha =
      H.read k t B (ha.trans ac) ≫ (H.ink k t).go (shareLE B ha ac) :=
  ((H.ink k t).go_go (readLE B (ha.trans ac)) (shareLE B ha ac)).symm

end WindowLaw

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
