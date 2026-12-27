module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Certificate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Use


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Short
open P2 Log SharedCat

variable {α I : Type} {b : Budget α}
variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}

def unary (w : α → Wrd Unit) : Yarn α Unit where
  word := w
  dry := Germ.base w
  keys := {()}
  wash := Germ.wipe w

lemma tuned_unary {C : Catalog R M n} {A w} (p : Germ.Boot C b A w) :
    Tuned C b A (unary w) := ⟨p.ok⟩

def place (i : I) : Unit ↪ I := ⟨fun _ => i, fun _ _ _ => rfl⟩

@[simp]
lemma place_apply (i : I) (u) : place i u = i := rfl

variable {C : Catalog R M n}

lemma boot_unary {A : α → AxBlock ℝ Unit} {w : α → Wrd Unit}
    (p : Tuned C b A (unary w)) : Germ.Boot C b A w :=
  ⟨p.ok⟩

namespace Net

/-- Duration. -/
abbrev Duration (b : Budget α) := Cut (Ctrl b.u ℝ)

variable {N : Net b}

abbrev Pt.dur (i : N.Pt) (t : Duration b.bump) : Duration i.full :=
  Germ.durPull i.rr i.lift t

lemma Pt.pinCut_iarch (i : N.Pt) (j : I) (t : Duration b.bump) :
    i.pinCut (iarch j t) = iarch j (i.dur t) := rfl

lemma Pt.see_iarch (i : N.Pt) (j : I) (t : Duration b.bump) :
    i.see [iarch j t] = .ofList [iarch j (i.dur t)] := rfl

lemma shelter_iarch [Finite I] [LinearOrder I] (N : Net b) (j : I) (t : Duration b.bump) :
    N.Shelter {j} [iarch j t] := by
  have h {β : Type} (c : Budget β) (u : Duration c) :
      Chamber {j} (.ofList (b:=c) [iarch j u]) := by
    rw [iarch_eq]
    exact ⟨Panel.safe_one _, Panel.Guard.armed (s:=u) (Panel.guard_mem (by simp))⟩
  exact ⟨h _ _, fun i => h _ (i.dur t)⟩

structure Ferry (N : Net b) where
  word : α × ℕ → Wrd Unit
  fixed : Germ.Fixed word
  baton : Germ.Baton word := 0
  ring : N.Link → Bool := fun _ => false

namespace Ferry
variable (p : N.Ferry)

abbrev quiet (w : α × ℕ → Wrd Unit) (hw : Germ.Fixed w) : N.Ferry :=
  { word := w, fixed := hw }

def action (e : N.Link) :
    BrushAll ∅ (e.tgt.pre p.word) (e.tgt.pre p.word) :=
  if p.ring e then fun i => p.baton.brush (e.tgt.rr i)
  else fun _ => .id _ _

abbrev fabric : N.Fabric Unit :=
  ⟨unary p.word, p.action⟩

lemma isQuiet (h : ∀ e, p.ring e = false) : p.fabric.Quiet := by
  intro e i q g
  simp [fabric, action, h]
  rfl

lemma quiet_isQuiet (w : α × ℕ → Wrd Unit) (hw : Germ.Fixed w) :
    (quiet (N:=N) w hw).fabric.Quiet :=
  isQuiet _ fun _ => rfl

abbrev atAxis (i : I) : N.Fabric I := p.fabric.reaxis (place i)

abbrev withAt (i : I) (w : N.Fabric I) := (p.atAxis i).times w

abbrev withNew (w : N.Fabric I) : N.Fabric (Plus I) := p.fabric.outer w

lemma keys_atAxis (i : I) : (p.atAxis i).keys = {i} := Set.image_singleton

lemma keys_withAt (i : I) (w : N.Fabric I) : (p.withAt i w).keys = {i} ∪ w.keys :=
  congrArg (· ∪ w.keys) (p.keys_atAxis i)

lemma keys_withNew (w : N.Fabric I) :
    (p.withNew w).keys = {Plus.new} ∪ Plus.old '' w.keys :=
  p.keys_withAt Plus.new (w.reaxis Plus.old)

variable {A : Walls α Unit}

lemma boot (C : Catalog R M n) (h : ∀ i, M.Allows (A i)) :
    Germ.Boot C b.bump A p.word := p.fixed.boot C _ h

lemma ready (C : Catalog R M n) (h : ∀ i, M.Allows (A i)) :
    Ready C A p.fabric :=
  ⟨tuned_unary (p.boot C h)⟩

lemma ready_withAt {w : N.Fabric I} {B : Walls α I} (hw : Ready C B w) (i : I) :
    Ready C B (p.withAt i w) := by
  obtain ⟨s,h⟩ := p.fixed
  have e : (p.withAt i w).dry = fun j => WW.base s * w.dry j := by
    funext j
    change (WW.base (p.word j).ι).reaxis (place i) * w.dry j = _
    rw [h]
    rfl
  exact ⟨⟨e.symm ▸ hw.tuned.ok.base_mul s⟩⟩

lemma ready_withNew {w : N.Fabric I} {B : Walls α I} {D : Walls α (Plus I)}
    (hw : Ready C B w) (hd : ∀ i, M.Allows (D i)) :
    Ready C D (p.withNew w) :=
  p.ready_withAt (w := w.reaxis Plus.old)
    ⟨⟨hw.tuned.ok.reaxis hd (fun _ => Plus.old)⟩⟩ Plus.new

lemma sheltered (t : Duration b.bump) :
    N.Shelter p.fabric.keys [iarch () t] :=
  shelter_iarch ..

variable (R A)

abbrev Wire (x) := p.fabric.fixed R A x []
abbrev Pin (x) (t : Duration b.bump) := p.fabric.fixed R A x [iarch () t]

abbrev knock (x) (ps : N.Ps Unit) :
    p.fabric.base R A x ps ⟶ p.fabric.base R A x ps :=
  p.baton.arrow R A x (.ofList ps)

lemma spin_ring (e : N.Link) (he : p.ring e) (x) (ps : N.Ps Unit) :
    p.fabric.spin R A x ps e = e.tgt.still.map (p.knock R A x ps) := by
  unfold Fabric.spin
  change (openOn_empty _ _ _).arrow (p.action e) _ = _
  rw [action, ite_eq_left he]
  rfl

lemma spin_quiet (e : N.Link) (he : ¬p.ring e) (x) (ps : N.Ps Unit) :
    p.fabric.spin R A x ps e = 𝟙 _ := by
  unfold Fabric.spin
  change (openOn_empty _ _ _).arrow (p.action e) _ = _
  rw [action, ite_eq_right he]
  exact OpenOn.arrow_id ..

def read (x) (t : Duration b.bump) :
    p.Wire R A x ⟶ p.Pin R A x t :=
  p.fabric.ride (.sub (List.nil_subset _))

lemma track_read (x) (t : Duration b.bump) :
    p.fabric.Track (Germ.read R A p.word x t) (p.read R A x t) :=
  p.fabric.track_ride (.sub (List.nil_subset _)) (.sub (List.nil_subset _))

variable {R A} {x y : OTb b.bump Unit} {ps qs : N.Ps Unit}

lemma coaxial (f : p.fabric.base R A x ps ⟶ p.fabric.base R A y qs)
    (h : f ≫ p.knock R A y qs = p.knock R A x ps ≫ f) :
    p.fabric.Coaxial f := by
  constructor
  intro e
  by_cases he : p.ring e
  · rw [p.spin_ring R A e he, p.spin_ring R A e he,
      ← Functor.map_comp,h,Functor.map_comp]
  · rw [p.spin_quiet R A e he, p.spin_quiet R A e he, Category.comp_id,Category.id_comp]

variable (c : Germ.Boot C b.bump A p.word)

include c in
/-- The ready datum by a boot. -/
lemma armedReady : Ready C A p.fabric :=
  ⟨tuned_unary c⟩

variable {s m l : Duration b.bump} (a : Germ.Cert c p.baton x s m l)

lemma reel_ready : p.fabric.Coaxial (x:=x) (ps:=[iarch () m])
    (y:=x) (qs:=[]) (R:=R) (A:=A) a.r :=
  p.coaxial _ a.comm

def reel : p.Pin R A x m ⟶ p.Wire R A x :=
  (p.reel_ready c a).go

lemma track_reel : p.fabric.Track a.r (p.reel c a) :=
  (p.reel_ready c a).track

lemma reel_ret : p.read R A x m ≫ p.reel c a = 𝟙 _ :=
  ((p.track_read R A x m).comp (p.track_reel c a)).eq p.fabric.track_id a.ret

variable (t : Audience N)

/-- Mural on a pin given by its rig. -/
abbrev pinMural (x) (u : Duration b.bump) : Mural t (p.Pin R A x u) :=
  (p.armedReady c).mural (p.sheltered u).pure (.fixed x)

/-- Mural on a wire given by reading a pin. -/
abbrev pane (x) (u : Duration b.bump) : Mural t (p.Wire R A x) :=
  (p.armedReady c).mural ((p.sheltered u).read (List.nil_subset _)) (.fixed x)

lemma full_pinMural (x) (u : Duration b.bump) : (p.pinMural c t x u).Full :=
  (p.armedReady c).full_all fun i _ => Germ.armed (i.dur u)

lemma full_pane (x) (u : Duration b.bump) : (p.pane c t x u).Full :=
  p.full_pinMural c t x u

lemma frost_pin (x) (u : Duration b.bump) :
    p.fabric.Frost (Paint.pure (c.rig x u)) (p.pinMural c t x u) :=
  (p.armedReady c).frost_pure _ x

lemma frost_pane (x) (u : Duration b.bump) :
    p.fabric.Frost ⟨_,Germ.read R A p.word x u,c.rig x u⟩ (p.pane c t x u) :=
  (p.armedReady c).frost (p.sheltered u) x (List.nil_subset _)

lemma pane_clear (x) (u : Duration b.bump) :
    (p.pane c t x u).Clear (p.pinMural c t x u) (p.read R A x u) :=
  (p.armedReady c).less _ _

abbrev wireMural : Mural t (p.Wire R A x) :=
  p.fabric.freeze (Paint.pure a.rig)

lemma full_wireMural : (p.wireMural c a t).Full :=
  p.fabric.full_freeze _ a.represented

lemma frost_wire : p.fabric.Frost (Paint.pure a.rig) (p.wireMural c a t) :=
  p.fabric.frost_freeze _

lemma reel_reads :
    (p.pinMural c t x m).Reads (p.wireMural c a t) (p.reel c a) :=
  (p.track_reel c a).reads (p.frost_pin c t x _) (p.frost_wire c a t)
    (Paint.reads_pure a.lift_r)

lemma wire_pane {u : Duration b.bump} (hu : u ≤ l) :
    (p.wireMural c a t).Reads (p.pane c t x u) (𝟙 _) :=
  p.fabric.track_id.reads (p.frost_wire c a t) (p.frost_pane c t x _)
    ⟨_, a.lift hu, rfl⟩

lemma wire_clear {u : Duration b.bump} (hm : m ≤ u) (hu : u ≤ l) :
    (p.wireMural c a t).Clear (p.pinMural c t x u) (p.read R A x u) :=
  (p.track_read R A x u).clear (p.frost_wire c a t) (p.frost_pin c t x _)
    (Paint.clear_pure (a.lsm hm hu))

lemma wire_reads {u : Duration b.bump} (hu : u ≤ l) :
    (p.wireMural c a t).Reads (p.pinMural c t x u) (p.read R A x u) :=
  (p.track_read R A x u).reads (p.frost_wire c a t) (p.frost_pin c t x _)
    (Paint.reads_pure (a.lift hu))
lemma section_read (hq : p.fabric.Quiet) {u : Duration b.bump} (hu : u ≤ s) :
    ∃ f : p.Pin R A x u ⟶ p.Wire R A x, f ≫ p.read R A x u = 𝟙 _ ∧
      (p.pinMural c t x u).Reads (p.wireMural c a t) f := by
  obtain ⟨f,h,e⟩ := (a.lse hu).exists_sec
  have g := hq.track (ps:=[iarch () u]) (qs:=[]) (x:=x) (y:=x) f
  exact ⟨_, (g.comp (p.track_read ..)).eq p.fabric.track_id e,
    g.reads (p.frost_pin c t x _) (p.frost_wire c a t) (Paint.reads_pure h)⟩

end Ferry
end Net
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
