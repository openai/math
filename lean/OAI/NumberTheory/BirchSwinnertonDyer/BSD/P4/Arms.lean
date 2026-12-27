module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Vest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiasPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GermRig


@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Factor
open P2 Log _root_.CategoryTheory CategoryTheory ShelfSpot

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R} (j : Job R M n b I S)

def Job.pQ : Trail (ShelfSpot b I) (S.Dias b) :=
  (j.bump.p.along lift).map (S.haze b j.bump.B)

@[instance_reducible]
def Job.up (D : OTb b I) : OTb b I := D + j.π.val

omit [Finite I] [LinearOrder I] in
lemma Job.le_up (D) : D ≤ j.up D := le_add_of_nonneg_right j.π.2

omit [Finite I] [LinearOrder I] in
lemma Job.up_mono : Monotone j.up := fun _ _ h => add_le_add_left h _

structure Sail where
  piece : Seen R b.bump j.bump.Y

variable {j}

@[instance_reducible]
def Vest.sail (v : Vest j.bump) : Sail j := ⟨v.U⟩

variable (v : Sail j)

@[instance_reducible]
def Sail.pull (r : β → α) : Sail (j.pull r) :=
  ⟨without_expected_type (Seen.pull (b.comp r).bump (Prod.map r id)).obj v.piece⟩

def Sail.wQ : Trail (ShelfSpot b I) (S.Dias b) :=
  let w := j.bump.o.map (j.bump.box.left v.piece)
  (w.along ShelfSpot.lift).map (S.haze b j.bump.B)

structure Wing where
  F {D} (h : j.Wide D) : j.pQ (wire D) ⟶ v.wQ (wire D)
  G {D} (h : j.Wide D) : v.wQ (wire D) ⟶ j.pQ (wire (j.up D))
  shift {D} (h : j.Wide D) : F h ≫ G h = j.pQ.hop (wi (j.le_up D))
  natF {D E} (h : j.Wide D) (k : j.Wide E) (e : D ≤ E) :
    j.pQ.hop (wi e) ≫ F k = F h ≫ v.wQ.hop (wi e)
  natG {D E} (h : j.Wide D) (k : j.Wide E) (e : D ≤ E) :
    v.wQ.hop (wi e) ≫ G k = G h ≫ j.pQ.hop (wi (j.up_mono e))

variable {v} (u : Wing v)

namespace Wing
attribute [reassoc] shift natF natG

structure Comm (d : j.pQ.Hom j.pQ) (e : v.wQ.Hom v.wQ) : Prop where
  commF {D} (h : j.Wide D) :
    d.app (wire D) ≫ u.F h = u.F h ≫ e.app (wire D)
  commG {D} (h : j.Wide D) :
    e.app (wire D) ≫ u.G h = u.G h ≫ d.app (wire (j.up D))

variable (r : β → α) (u' : Wing (v.pull r))

def PullF : Prop :=
  ∀ {D} (h : j.Wide D), (S.pull r).map (u.F h) = u'.F (h.pull r)

def PullG : Prop :=
  ∀ {D} (h : j.Wide D), (S.pull r).map (u.G h) = u'.G (h.pull r)

structure Pull : Prop where
  pullF : u.PullF r u'
  pullG : u.PullG r u'

end Wing

structure Flight (v : Sail j) where
  wing {β : Type} (r : β → α) : Wing (v.pull r)
  compat {β γ : Type} (r : β → α) (s : γ → β) :
    (wing r).Pull s (wing (r ∘ s))

namespace Flight
variable (f : Flight v) (r : β → α)

def base : Wing v := f.wing id

def pull : Flight (v.pull r) where
  wing s := f.wing (r ∘ s)
  compat _ _ := f.compat _ _

lemma base_pull : f.base.Pull r (f.pull r).base := f.compat id r

end Flight
end BSD.P4.Factor

namespace BSD.P4
open P2 Log Short SharedCat _root_.CategoryTheory CategoryTheory
open scoped NNReal

variable {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}

namespace ShelfSpot

variable (R) (B : α → AxBlock ℝ I)
variable (x : I) (D : OTb b I) (s : Cut (Ctrl b.u ℝ))

lemma mark_safe : (mark x D s).panel.Safe := Panel.safe_one _

lemma mark_armed : (mark x D s).panel.Armed {x} := by
  unfold mark
  rw [iarch_eq]
  exact (Panel.guard_mem (List.mem_singleton.mpr (Eq.refl (archMark x s)))).armed

lemma mark_openOn : OpenOn R B (mark x D s).panel {x} :=
  (mark_armed x D s).openOn R B

def seatsBrush {w v : α → Wrd I} (f : BrushAll ∅ w v) :
    (seats (b := b) R B w).Hom (seats R B v) where
  app z := (openOn_empty R B z.panel).arrow f z.twist
  nat h := (openOn_empty R B _).step (openOn_empty R B _) f (step R B h)

end ShelfSpot

namespace Factor
open ShelfSpot

variable (C : Catalog R M n) {S : Drapery.{u,v,w,h} R} (j : Job R M n b I S)

namespace Job

def actP (f : BrushAll ∅ j.P j.P) : j.p.Hom j.p :=
  seatsBrush R j.B f

def actQ (f : BrushAll ∅ j.P j.P) : j.pQ.Hom j.pQ :=
  ((j.bump.actP (fun i => f i.1)).along lift).map (S.haze b j.bump.B)

def actO (f : BrushAll ∅ j.O j.O) : j.o.Hom j.o :=
  (seatsBrush R j.A f).along _

variable (z : ShelfSpot b I)

def popRig (hs : z.panel.Safe) (ha : z.panel.Armed {j.x}) :
    Rig (saw R b j.B) (j.p z) :=
  (ha.openOn R j.B).washRig j.pop (hs.slot C j.ok₀) z.twist

def oldRig (hs : z.panel.Safe) : Rig (saw R b j.A) (j.o z) :=
  (hs.slot C j.okA).seatRig z.panel (z.twist + j.Δ.val)

def wRig (hs : z.panel.Safe) {U : Seen R b j.Y} (r : Rig (saw R b j.Y) U) :
    Rig (saw R b j.B) (j.box.obj U (j.o z)) :=
  r.tensor (tensorSquare j.fork) (j.oldRig C z hs)

def pm (D s) : Rig (saw R b j.B) (j.p (mark j.x D s)) :=
  j.popRig C _ (mark_safe _ _ _) (mark_armed _ _ _)

abbrev via := S.via b j.bump.B

end Job

variable {j}

def Vest.bg (v : Vest j) (f : BrushAll ∅ j.O j.O) : v.w.Hom v.w :=
  (j.actO f).map v.ext

namespace Vest
variable (v : Vest j.bump)

abbrev wQ := v.sail.wQ

def dwQ : v.wQ.Hom v.wQ :=
  (v.dw.along ShelfSpot.lift).map (S.haze b j.bump.B)

def bgQ (f : BrushAll ∅ j.O j.O) : v.wQ.Hom v.wQ :=
  ((v.bg (fun i => f i.1)).along ShelfSpot.lift).map (S.haze b j.bump.B)

end Vest

abbrev higher (D : OTb b I) : OTb b.bump I :=
  D.reindex Prod.fst b.linLe_bump.lin

def longer (s : Cut (Ctrl b.u ℝ)) : Cut (Ctrl b.bump.u ℝ) :=
  ⟨Ctrl.reindex _ b.linLe_bump.lin s.val, fun i => s.2 i.1⟩

omit [Finite I] [LinearOrder I] in
lemma lift_mark (x : I) (D : OTb b I) s :
    lift (mark x D s) = mark x (higher D) (longer s) := rfl

variable (j) in
def Job.pmQ (D s) : Rig j.via (j.pQ (mark j.x D s)) :=
  S.hazy (j.bump.pm C (higher D) (longer s))

variable (v : Sail j)

abbrev Sail.Coat := Rig (saw R b.bump j.bump.Y) v.piece

def Sail.wmQ (r : v.Coat) (D s) : Rig j.via (v.wQ (mark j.x D s)) :=
  S.hazy (j.bump.wRig C (lift (mark j.x D s)) (Panel.safe_one _) r)

def Sail.wireQ (r : v.Coat) (D) : Rig j.via (v.wQ (wire D)) :=
  S.hazy (j.bump.wRig C (lift (wire D)) Panel.safe_nil r)

def Sail.recoat (r : v.Coat) (q : β → α) : (v.pull q).Coat :=
  r.pull (Prod.map q id) (.refl _)

omit [Finite I] [LinearOrder I] in
lemma Sail.recoat_id (r : v.Coat) : v.recoat r id = r := r.pull_id

omit [Finite I] [LinearOrder I] in
lemma Sail.recoat_comp (r : v.Coat) (q : β → α) {γ : Type} (s : γ → β) :
    v.recoat r (q ∘ s) = (v.pull q).recoat (v.recoat r q) s :=
  r.pull_comp (Prod.map q id) _ (Prod.map s id) _ _

variable {v} (r : v.Coat) (L : ℝ≥0)

structure Wing.Ready (u : Wing v) {D} (h : j.Wide D) (s) : Prop where
  readF : (j.pmQ C D s).Reads (v.wmQ C r D s)
    (j.pQ.hop (rd ..)) (u.F h ≫ v.wQ.hop (rd ..))
  readG : (v.wmQ C r D s).Reads (j.pmQ C (j.up D) s)
    (v.wQ.hop (rd ..)) (u.G h ≫ j.pQ.hop (rd ..))

def Wing.Feather (u : Wing v) : Prop :=
  ∀ {D} (h : j.Wide D), j.Wide (D - (j.X L).val) →
    u.Ready C r h (j.dur L)

def Flight.Feather (f : Flight v) : Prop :=
  ∀ {β : Type} (q : β → α), (f.wing q).Feather C (v.recoat r q) L

variable {C r L} {f : Flight v}

lemma Flight.Feather.base (h : f.Feather C r L) : f.base.Feather C r L :=
  (v.recoat_id r) ▸ h id

lemma Flight.Feather.pull (h : f.Feather C r L) (q : β → α) :
    (f.pull q).Feather C (v.recoat r q) L :=
  fun s => (v.recoat_comp r q s) ▸ h (q ∘ s)

variable (C j L)

def Arms : Prop :=
  ∃ (w : Vest j.bump) (g : Flight w.sail),
    g.Feather C w.rig L ∧
    g.base.Comm (j.actQ j.dP) w.dwQ ∧
    ∀ a, g.base.Comm (j.actQ (j.bgP a)) (w.bgQ a)

end Factor
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
