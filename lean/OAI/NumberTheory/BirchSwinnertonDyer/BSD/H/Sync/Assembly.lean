module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Heat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Supply
import OAI.NumberTheory.BirchSwinnertonDyer.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Stamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Keep

/-!
# Synchronized finite-place data

Combine the portfolio approximation certificates on a finite
set of active places in one system. The anchor conditions, including
the displacement estimate for arbitrary inputs, pass to the mixtures
and then to the cone by scale limit.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync

open CAT H2 CategoryTheory MonoidalCategory Topology _root_.Filter Filter
open BSD.P2.Count (Scale)

set_option maxHeartbeats 40000

variable {σ : Scale}

lemma coil_limit
    {X Y : Device (Label σ)}
    {c : ℝ → X.Family} {d : ℝ → Y.Family}
    (h : Device.Coil (Set.Ici 0) d)
    (f : ℝ → ∀ A, X.pt A → Y.pt A)
    (lim : ∀ ⦃A⦄ (x y : X.pt A),
      Tendsto (fun t => dist (f t A x) (f t A y) / t) atTop (𝓝 (dist x y)))
    (act : ∀ ⦃A B⦄ (e : A ≅ B) x t, f t B (e ◃ x) = e ◃ f t A x)
    (ten : ∀ ⦃A B⦄ x y t, f t (A ⊗ B) (x ⊗ₛ y) = f t A x ⊗ₛ f t B y)
    (fc : ∀ A s, 0 ≤ s → ∀ t, 0 ≤ t → f t A (c s A) = d (t*s) A) :
    Device.Coil (Set.Ici 0) c := by
  have inj {A} {x y : X.pt A}
      (h : ∀ t, 0 ≤ t → f t A x = f t A y) : x = y :=
    dist_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq (lim x y) tendsto_const_nhds
      ((eventually_ge_atTop 0).mono fun t ht => by dsimp; rw [h _ ht, dist_self, zero_div]))
  refine ⟨fun s hs => ⟨fun e => inj fun t ht => ?_,fun A B => inj fun t ht => ?_⟩,?_,?_⟩
  · rw [act,fc _ _ hs _ ht,fc _ _ hs _ ht]
    exact (h.coherent _ (mul_nonneg ht hs)).act e
  · rw [ten,fc _ _ hs _ ht,fc _ _ hs _ ht,fc _ _ hs _ ht]
    exact (h.coherent _ (mul_nonneg ht hs)).tensor ..
  · intro s r hs hr hl A B g
    refine inj fun t ht => ?_
    rw [act,ten,fc _ _ hs _ ht,fc _ _ hr _ ht]
    exact h.control (mul_nonneg ht hs) (mul_nonneg ht hr)
      (mul_le_mul_of_nonneg_left hl ht) g
  · intro s hs A B C a b x
    apply le_of_tendsto_of_tendsto (lim _ _) ((lim _ _).const_mul 4)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [act,act,ten,ten,fc _ _ hs _ ht,fc _ _ hs _ ht,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.ea _ (mul_nonneg ht hs) a b _) ht

namespace Bowl

variable {R : Rig} (D : Bowl R) (m : D.Ink) (L : Assignment R σ)

lemma coil
    {c : ℝ → (L.dev (D.mixSpace m)).Family}
    (d : ∀ i w, ℝ → (L.dev (D.X i w)).Family)
    (hd : ∀ i w, Device.Coil (Set.Ici 0) (d i w))
    (hc : ∀ t, 0 ≤ t → ∀ A, Sung (c t A) (fun i w => d i w t A)) :
    Device.Coil (Set.Ici 0) c where
  coherent t ht := {
    act := fun {A B} e =>
      ((hc _ ht A).act (L.F.mapIso e)).eq_of_ae (hc _ ht B) <|
        .of_forall fun i w _ => ((hd i w).coherent t ht).act e
    tensor A B :=
      (hc _ ht (A ⊗ B)).eq_of_ae
        (((hc _ ht A).ten (hc _ ht B)).act (Functor.Monoidal.μIso L.F A B)) <|
        .of_forall fun i w _ => ((hd i w).coherent t ht).tensor ..
  }
  control := by
    intro s t hs ht hl A B g
    have h := ((hc _ hs A).ten (hc _ ht B)).act (Functor.Monoidal.μIso L.F A B)
    exact (h.act (L.F.mapIso _)).eq_of_ae h (.of_forall fun i w _ =>
      (hd i w).control hs ht hl g)
  ea := by
    intro t ht A B C f g x
    have hb := ((sung x).ten (hc _ ht B)).act (Functor.Monoidal.μIso L.F A B)
    have hc := ((sung x).ten (hc _ ht C)).act (Functor.Monoidal.μIso L.F A C)
    have lf := (hb.act (L.F.mapIso (Label.S f))).dist_lim hb
    have lg := (hc.act (L.F.mapIso (Label.S (fun n => g n ∘ f n)))).dist_lim hc
    unfold displacement
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) dist_nonneg)
    rw [mul_pow]
    refine le_of_tendsto_of_tendsto' lg (lf.const_mul _) (fun i => ?_)
    rw [← Ash.cmul]
    refine (m i).mono fun w => ?_
    dsimp
    rw [← mul_pow]
    exact pow_le_pow_left₀ dist_nonneg ((hd i w).ea _ ht f g _) _

end Bowl

open Approx Row
open BSD.P2 (Level)
open Raw

namespace Stock

variable {F : Level} (D : Stock F)

abbrev slot : Assignment (G F) D.σ where
  F := labels D.σ F
  count _ := cnt_labels ..

abbrev dot (A : Label D.σ) := D.slot.F.obj A

structure Kindling where
  trail (A : Label D.σ) : D.Path (D.dot A)
  gen (A) : Gen (trail A) 0
  coil (v : D.Spot) (z : Site v.val) :
    Device.Coil (X := D.slot.dev (stage D.σ z).geo) (Set.Ici 0)
      (fun t A => trail A v z t)
  centered (A) : ∀ᶠ n in D.σ.f, ∀ v s, vol (trail A v ⟨n,s⟩ 1) = 0
  norm (A) : ∃ f : ℕ → ℝ, Tendsto f D.σ.f (𝓝 A.rate) ∧
    ∀ᶠ n in D.σ.f, ∀ v s, dist 0 (trail A v ⟨n,s⟩ 1)^2 = f n

namespace Kindling

variable {D} (k : Kindling D) (A : Label D.σ)

def heat : D.hall.gen.pt (D.dot A) :=
  (D.hovers_gen (k.gen A)).choose

lemma hovers : D.Hovers (k.heat A) (k.trail A) :=
  (D.hovers_gen (k.gen A)).choose_spec

lemma speed : dist 0 (k.heat A) = √A.rate := by
  obtain ⟨f,lf,hf⟩ := k.norm A
  rw [← (k.hovers A).norm_sq lf hf,Real.sqrt_sq dist_nonneg]

lemma free : D.hall.h (k.heat A) = 0 :=
  le_antisymm ((k.hovers A).price (k.gen A)) (D.hall.h_nonneg _)

lemma heart (t) : Centered (scale t (k.heat A)) :=
  ((k.hovers A).centered (k.centered A)).scale t

lemma coil_dock (s : D.Color) :
    Device.Coil (X := D.slot.dev (D.dock s).loc) (Set.Ici 0)
      (fun t A => (D.dock s).R (scale t (k.heat A))) :=
  D.pot.coil s.ink D.slot
    (fun i w t A => k.trail A w.1 ⟨i.1,w.2⟩ t)
    (fun i w => k.coil w.1 ⟨i.1,w.2⟩)
    (fun _ ht A => D.dock_has s (k.hovers A) ht)

lemma coil_heat :
    Device.Coil (X := D.slot.dev D.norms) (Set.Ici 0)
      (fun t A => (scale t (k.heat A) : D.norms.pt (D.dot A))) := by
  let s := D.spot (Classical.arbitrary D.Spot)
  refine coil_limit (k.coil_dock s)
    (fun t _ x => (D.dock s).R (scale t x)) ?_ ?_ ?_ ?_
  · intro A x y
    have z := limit_dist_ev ((D.project s).map x.1) ((D.project s).map y.1)
    rw [D.full.isometry_on D.strong s x.2 y.2] at z
    refine z.congr' (.of_forall fun t => ?_)
    exact congrArg₂ (fun a b => dist a b / t)
      (D.dock_scale s t (A := D.dot A) x).symm
      (D.dock_scale s t (A := D.dot A) y).symm
  · intro A B e x t
    rw [Assignment.dev_act,Assignment.dev_act,← D.slot.act_scale]
    exact (D.dock s).R_act _ _
  · intro A B x y t
    rw [Assignment.dev_ten,Assignment.dev_ten,← D.slot.ten_scale]
    rw [Assignment.ten,Assignment.ten,(D.dock s).R_act,(D.dock s).R_ten]
  · intro A r hr t ht
    rw [scale_scale ht hr]

lemma coil_port (v : FPlace F) :
    Device.Coil (X := D.slot.dev (D.port v).loc) (Set.Ici 0)
      (fun t A => (D.port v).R (scale t (k.heat A))) := by
  by_cases h : v ∈ D.s
  · rw [show D.port v = _ from D.port_spot ⟨v,h⟩]
    exact k.coil_dock _
  · rw [D.port_out h]
    exact k.coil_heat

abbrev pre : PRE (places F) (G F) D.σ where
  toHSystem := D.hall
  toAssignment := D.slot
  c := Option.rec
    (fun t A => (scale t (k.heat A) : D.norms.pt (D.dot A)))
    (fun v t A => D.hall.R v (scale t (k.heat A)))
  c_zero := by
    rintro (_|v) A
    · exact scale_zero _
    · exact (congrArg _ (scale_zero _)).trans (D.hall.R_zero _ _)
  coil := by
    rintro (_|v)
    · exact k.coil_heat
    · exact k.coil_port v
  ray_c := by
    rintro (_|v) A <;> rw [← k.speed]
    · exact ray_scale _
    · exact (D.hall.solar _ v).ray _
  centered_c := by
    rintro (_|v) t _ A
    · exact k.heart A t
    · exact (D.hall.centered_R _ _).mpr (k.heart A t)
  h_c := by
    intro t ht A
    exact (D.hall.h_scale ht (k.heat A)).trans (by rw [k.free,smul_zero])
  R_c _ _ _ := rfl

lemma anchor (v : D.Spot) {t} (ht : 0 ≤ t) :
    D.Heard v (k.pre.c (some v.val) t A) (D.stop (k.trail A) t v) :=
  (k.hovers A).hears_scale v ht

end Kindling

variable {D}

lemma Heard.emits {A B : Label D.σ} {v : D.Spot}
    {a : (D.port v.val).loc.pt (D.dot A)}
    {b : (D.port v.val).loc.pt (D.dot B)}
    {u : D.Bar v (D.dot A)} {w : D.Bar v (D.dot B)}
    (ha : D.Heard v a u) (hb : D.Heard v b w)
    {f : Label.Map A B}
    (h : ∀ᶠ n in D.σ.f, ∀ s, D.slot.emits (u ⟨n,s⟩) f (w ⟨n,s⟩)) :
    D.slot.emits a f b :=
  let j := (ha.ten hb).act (Functor.Monoidal.μIso D.slot.F A B)
  (j.act (D.slot.F.mapIso _)).eq j h

/-! ### Sketches and boxes -/

open Model P2.Count

lemma norm_law {A : Label D.σ} {x : D.Path (D.dot A)} {r : ℝ}
    (h : Loops.Law (A := A) x r) :
    ∃ f : ℕ → ℝ, Tendsto f D.σ.f (𝓝 r) ∧
      ∀ᶠ n in D.σ.f, ∀ v s, dist 0 (x v ⟨n,s⟩ 1)^2 = f n := by
  obtain ⟨f,hf,e⟩ := h.dist
  refine ⟨f,hf,.of_forall fun n v s => ?_⟩
  simpa [h.zero] using e v ⟨n,s⟩ 0 1 le_rfl zero_le_one

variable (D) {t : Tariff} (p : Loops.Portfolio t D.σ F D.s)

abbrev kindle : D.Kindling where
  trail := p.anchor
  gen := p.anchor_gen
  coil := p.coil
  centered A := .of_forall fun _ v _ => (p.anchor_law A).vol v _ _ zero_le_one
  norm A := norm_law (p.anchor_law A)

section
variable (v : D.Spot) {E : P2.CountCat D.σ} (f : Trace v.val.p E)

lemma page : ∃ x, D.Heard v x (fun z => p.page v z f) := by
  obtain ⟨a,ha,e⟩ := p.page_dist v (.full f.dies 0) f
  refine D.exists_heard v _ (c := (Trace.full f.dies 0).energy f + 1) ?_
  filter_upwards [ha.eventually (ge_mem_nhds (lt_add_one _))] with n hn s
  have b := e ⟨n,s⟩
  rw [p.page_full _ _ _ le_rfl,(p.anchor_law _).zero] at b
  exact b.trans_le hn

def leaf := (D.page p v f).choose

lemma leaf_heard :
    D.Heard v (D.leaf p v f) (fun z => p.page v z f) :=
  (D.page p v f).choose_spec

def sketch : Sketch (D.kindle p).pre v.val where
  mark f := D.leaf p v f
  centered f := (D.leaf_heard p v f).centered (.of_forall fun _ _ => p.page_vol ..)
  full {E} d _ ht := (D.leaf_heard p v _).eq ((D.kindle p).anchor _ v ht)
    (.of_forall fun _ _ => p.page_full v _ d ht)
  dist_mark f g := by
    obtain ⟨_,ha,e⟩ := p.page_dist v f g
    exact (D.leaf_heard p v f).dist_sq (D.leaf_heard p v g) ha (.of_forall fun _ _ => e _)
  emits f g e h :=
    (D.leaf_heard p v f).emits (D.leaf_heard p v g)
      (h.mono fun _ hn _ => p.page_emit _ _ f g e hn)

end

abbrev palette : Palette (D.kindle p).pre D.s where
  sketch v hv := D.sketch p ⟨v,hv⟩

lemma broad : (D.palette p).Broad t := by
  intro r w
  obtain ⟨M,b,x,hx,g,e⟩ := p.box r w
  obtain ⟨a,ha⟩ := D.hovers_gen g
  obtain ⟨f,hf,ef⟩ := norm_law (D := D) hx
  refine ⟨M,b,a,
    ha.centered (.of_forall fun _ v _ => hx.vol v _ _ zero_le_one),
    (ha.norm_sq hf ef).le,
    ha.price g,?_⟩
  intro v hv h hp
  let q : D.Spot := ⟨v,hv⟩
  have m := ha.hears_scale q hp.le
  exact ⟨m.emits ((D.kindle p).anchor _ q le_rfl) (.of_forall fun _ _ => (e q _ h hp).1),
    m.emits (D.leaf_heard p q _) (.of_forall fun _ _ => (e q _ h hp).2)⟩

lemma bordered : (border (F := F) (code F) D.s).On D.hall :=
  ⟨D.markable,fun _ h => D.obeys (fun _ _ => h _ _ _ _)⟩

lemma finite_data (p : Loops.Portfolio t D.σ F D.s) :
    FD t D.σ F D.s (border (code F) D.s) :=
  ⟨G F,(D.kindle p).pre,D.bordered,D.palette p,D.broad p⟩

end Stock

public theorem do_input : Model.Input := by
  obtain ⟨t,port⟩ := Loops.exists_portfolio
  refine ⟨t,fun F => ⟨border (code F), warm_code F, fun _ h => h.1,?_,?_⟩⟩
  · intro u s hs G S h
    exact border_ul u h (fun v _ => hs v)
  · intro σ s hs
    exact Stock.finite_data (F := F) ⟨σ,s,hs⟩ (port σ F s hs).some

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
