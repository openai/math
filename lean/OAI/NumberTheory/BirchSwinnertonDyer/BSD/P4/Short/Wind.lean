module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Reprise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Dispatch

/-!
# Return from a reel
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short
open P2 Log SharedCat

variable {α I : Type} [Finite I] {u v : α → ℝ}
    {D : Tw u I} {V : Set I} {m : Profile u I} {ps : List (Cut (Tw u I))}

lemma Hot.pin (h : Hot v V D m ps) {i} (hi : i ∈ V)
    {d : Span u} (hd : Small v d.val) :
    Hot v V D m (iarch i d :: ps) :=
  iarch_eq i d ▸ h.mark hi hd


variable {b : Budget α} [LinearOrder I]

lemma Chamber.nil : Chamber ∅ (Panel.nil (b:=b) (I:=I)) :=
  ⟨Panel.safe_nil, fun _ hi => hi.elim⟩

variable {R : Realization} [R.World] {D : OTb b.bump I}
    {B : α × ℕ → AxBlock ℝ I} {w : α × ℕ → Wrd I} {m : Cost b I}

lemma Meter.lit_nil (h : Meter b w m) (hx : Room (rate₀ b) ∅ D m) :
    Lit R B w D .nil :=
  h.lit .nil (Hot.nil.mpr hx)

end BSD.P4.Short

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I K : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {s : Audience N} {X : Focus s} {D : N.Weft I} {m : Cost b I}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {A : Walls α K} {B : Walls α I}

lemma Tier.focus_epi (t : Tier N Φ A B) (w : N.Fabric I) (paid : Meter b w.word m) (x : I)
    (i : N.Pt) (a : s i)
    (minus : Room i.v ∅ (D i - (iarch x (X i a)).val) (i.profile m)) :
    Epi (t.fade w (X.mark x) i a D []) := by
  have h : Stripe (D i - (iarch x (X i a)).val) (D i) .nil .nil
      ((X.mark x).panel i a) :=
    QSlot.Stripe.cut (sub_add_cancel ..)
  exact ((h.ses ((X.nil x i a).safe.regular R (i.pre B))
    ((paid.point i).lit_nil minus)).map (t.echo i).F).epi


variable {w : N.Fabric I} {o : Ends I} {L : Duration b.bump}
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}

lemma Ready.focus_fever (h : Ready C B w) (hp : PaidFor M w m)
    (hr : ∀ i, Room i.v o.set (D i) (i.profile m))
    (tidy : X.Tidy) (hl : Small (rate₀ b) L.val) :
    h.Fever (X.mark o.x) D [iarch o.y L] :=
  h.fever hp (X.duo o.ne L) fun i a =>
    ((Hot.nil.mpr (hr i)).pin (.inl rfl) (tidy i a)).pin
      (d:=i.dur L) (.inr rfl) (i.amt_small hl)

end BSD.P4.Short.Net


namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I K : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {s : Audience N} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {A : Walls α K} {B : Walls α I}

variable {r L : Duration b.bump}

def firstStop (r L : Duration b.bump) : Set.Iic (L+r) :=
  ⟨r,show r.val ≤ L.val+r.val from le_add_of_nonneg_left L.2⟩

def secondStop (r L : Duration b.bump) : Set.Iic (L+r) :=
  ⟨L,show L.val ≤ L.val+r.val from le_add_of_nonneg_right r.2⟩

lemma stops (d : r ≤ L) : firstStop r L ≤ secondStop r L := d

/-- Carries the needed reel (length L retaining r). -/
def Spools (w : Window (scene Φ A s) (Set.Iic (L+r))) : Prop :=
  ∃ d : r ≤ L, Nonempty (w.Reel (stops d) ⊤)

lemma Spools.change {u v : Window (scene Φ A s) (Set.Iic (L+r))}
    (h : Spools v) (e : u ≅ v) : Spools u :=
  let ⟨d,⟨f⟩⟩ := h; ⟨d,⟨f.change e⟩⟩

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {w : N.Fabric I} {X : Focus s} {o : Ends I}
    {S : Cut (OTb b.bump I)} {H : Duration b.bump} {T F D : N.Weft I} {m : Cost b I}

namespace Lane
variable (c : Lane o S H L r T F D X)
include c


lemma stops_le : r ≤ L := by rw [c.more]; exact (firstStop _ _).2

abbrev top (_c : Lane o S H L r T F D X) := T.up (iarch o.y L).val

lemma up : UpBy D c.top S := by
  intro i
  rw [c.residual, sub_add_cancel]; rfl

lemma full : UpBy T c.top (iarch o.y L) := fun _ => rfl

lemma trim : UpBy F c.top (iarch o.y r) := by
  intro i
  have e : i.pinCut (iarch o.y L) =
      i.pinCut (iarch o.y H) + i.pinCut (iarch o.y r) := by
    rw [c.more,iarch_add,map_add]
  calc
    _ = T i + ((i.pinCut (iarch o.y H)).val + (i.pinCut (iarch o.y r)).val) := by
      rw [← add_assoc, ← c.shift]; rfl
    _ = _ := congrArg (T i + ·.val) e.symm

variable (h : Ready C B w) (t : Tier N Φ A B) (k : w.keys ⊆ o.set)
    (hpay : PaidFor M w m)
    (width : ∀ i, Room i.v ∅ (D i) (i.profile m))
    (below : ∀ i a, Room i.v ∅ (D i - (iarch o.x (X i a)).val) (i.profile m))
    (output : ∀ i, Room i.v o.set (F i) (i.profile m))

include k hpay width below in
lemma lighted (d : Reprise t w D c.top (iarch o.y L) S) :
    Reprise.Lighted d h (X.mark o.x) where
  fitsS := c.enter k
  fitsP := c.leave k
  guard := c.snag.guard
  lit i a := by
    have hot := (Hot.nil.mpr (width i)).enlarge (Set.empty_subset ({o.x} : Set I))
    exact (hpay.meter.point i).lit (X.nil o.x i a) (hot.pin rfl (c.tidy i a))
  detect i a := t.focus_epi w hpay.meter _ i a (below i a)
  fever := h.focus_fever hpay (o:=o)
    (fun i => (width i).enlarge (Set.empty_subset _)) c.tidy c.small

include hpay width below output

theorem opens
    (spool : Spools (h.window t
      ((X.glass o.ne (through (L+r))).mono k) D)) :
    c.Opens h t k := by
  obtain ⟨d,⟨f⟩⟩ := spool
  let p : Reprise t w D c.top (iarch o.y L) S :=
    ⟨c.up, fun i => (hpay.meter.point i).lit_nil (width i), f.pull, f.retract⟩

  refine p.hoist h (c.lighted h t k hpay width below p) ((X.duo o.ne r).mono k)
    (iarch_mono _ d) c.full c.trim c.shift.le f.short
    (h.focus_fever hpay output c.tidy c.small) ?_
  have eq : ∀ {p q : Cut (OTb b.bump I)} (_ : p=q)
      (g : (X.mark o.x).Fits w.keys [p]) (g' : (X.mark o.x).Fits w.keys [q]),
      h.scope t g D = h.scope t g' D := by rintro _ _ rfl; intros; rfl
  rw [eq (iarch_add o.y L r).symm _ ((X.duo o.ne _).mono k)]
  exact h.reel_eye t _ f

end Lane
end BSD.P4.Short.Net

namespace BSD.P4.Short
open P2 Plus

lemma Gate.space {α I : Type} [Fintype I] {u v : α → ℝ} {E : Edge u} {x : I} {D m}
    (h : Gate v E x D m) : Room v ∅ D m :=
  let ⟨_,ha,hm,_⟩ := h.room
  ha.room_of_le fun i _ => hm i


namespace Net
open _root_.CategoryTheory CategoryTheory Log SharedCat

variable {α I K : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {A : Walls α K} {B : Walls α (Plus I)} {Z : Walls α Unit}
    {x : I} {X : Focus s} {D : N.Weft (Plus I)}
    {m : Cost b I} {e : Amount b}
    {E : Edge b.bump.u} {v : Amount b}

namespace Runway
variable (r : Runway x X m e D E v)
include r
omit [LinearOrder I]

lemma room (i) : Room i.v ∅ (D i) (i.profile (append m e)) := by
  rw [Pt.profile_append]
  exact (r.transit i).gate.space

lemma below (i a) : Room i.v ∅ (D i - (iarch (old x) (X i a)).val)
    (i.profile (append m e)) := by
  rw [Pt.profile_append]
  exact (r.marked i a).gate.space

end Runway

theorem Lane.of_spool
    {T F : N.Weft (Plus I)} {S : Cut (OTb b.bump (Plus I))}
    {H L r : Duration b.bump}
    (c : Lane (ends x) S H L r T F D X)
    {p : N.Ferry} {w : N.Fabric I}
    (h : Ready C B (p.withNew w))
    (k : w.keys ⊆ {x})
    (t : Tier N Φ A B)
    (bg : PaidFor M w m)
    (rate : p.Rate e)
    (output : ∀ i, Room i.v (ends x).set (F i) (i.profile (append m e)))
    (rwy : Runway x X m e D E v)
    (spool : Spools (h.window t
      ((X.glass (old_ne_new x) (through (L+r))).mono (p.withNew_keys_le k)) D)) :
    c.Opens h t (p.withNew_keys_le k) :=
  c.opens h t _ (rate.withNew bg) rwy.room rwy.below output spool

end Net
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
