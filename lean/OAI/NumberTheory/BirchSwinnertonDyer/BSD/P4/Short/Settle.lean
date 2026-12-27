module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Ribbon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Stamina

/-!
# Vanishing by length
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short
open _root_.CategoryTheory CategoryTheory Limits P2 Log BSD.Bound SharedCat


variable {α I K : Type} {b : Budget α} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R}
    {B : Net.Walls α I} {A : Net.Walls α K} {n : α × ℕ → ℕ}

lemma tiny_iff (z : Seen R b.bump B) : Tiny n z ↔
    Dust b n Sonde.i (fun (s : Sonde R b.bump B) => s.sense.len (z s)) :=
  Iff.rfl

variable [Finite I] [LinearOrder I]

lemma plate_eval {α I : Type} {b : Budget α} {R : Realization} [R.World]
    {B : Net.Walls α I} [Finite I] [LinearOrder I]
    (s : Sonde R b.bump B) (x : OTb b.bump I) :
    plate s x = singleRail s.p (x.eval s.i) := rfl

variable {x : OTb b.bump I} {w : α × ℕ → Wrd I} {E : Edge b.bump.u} {m : Cost b I}

namespace Meter

lemma mild {α I : Type} {b : Budget α} {R : Realization} [R.World]
    {B : Net.Walls α I} [Finite I] [LinearOrder I]
    {w : α × ℕ → Wrd I} {m : Cost b I}
    (h : Meter b w m) (r : Sonde R b.bump B → Rates) :
    Charge.Mild (rate₀ b ∘ Sonde.i) (fun s => price s.sense (r s) (w s.i)) :=
  price_mild _ _ (h.ctrl.comp _)

lemma thin (h : Meter b w m) (g : Gust b n E)
    (hx : Room (rate₀ b) ∅ x m)
    (i : I) (hw : x.width i + m i ≤ 4*E.ε*E.w) :
    Tiny n (seat R B w x .nil) := by
  choose r hr using fun s : Sonde R b.bump B => stamina s.sense
  rw [tiny_iff]
  have hbox := (h.mild r).box {i} (fun j _ => hx.width j)
  refine g.weigh ((Bound.ExpLin.const _ 4).mul hbox) fun s => ?_
  refine (hr s).thin (w s.i) (D:=x.eval s.i) ?_ i ?_
  · exact (hx.wide.eval s.i).mono (fun j => h.covers j s.i)
  · rw [Charge.wd,Twist.width_eval]
    exact (add_le_add le_rfl (((le_abs_self _).trans (abs_margin_le ..)).trans
      (h.covers i s.i))).trans (hw s.i)

end Meter


/-!
## Silence after Echo

Propagation from wide vertices to the panels we care about.
-/

open Filter
open scoped List

abbrev Rise (b : Budget α) := Dose b.bump.u (rate₀ b)

variable {V : Set I} {P Q : Panel b.bump I}
    {p : Cut (OTb b.bump I)} (e : Echo Φ b A B n)

lemma Chamber.empty (h : P.Safe) : Chamber ∅ P :=
  ⟨h,fun _ hi => hi.elim⟩

lemma Chamber.raise (h : Chamber V P) (d : Rise b) :
    P.Clears (d.raise V) :=
  h.armed.raise h.safe d

namespace Echo

/-- The slot vanishes, e.g. by negligible length. -/
def Hush (w : α × ℕ → Wrd I) (x : OTb b.bump I) (P : Panel b.bump I) : Prop :=
  IsZero (e.F.obj (seat R B w x P))

lemma hush_raise (c : Chamber V P) (hot : Hot (rate₀ b) V x m P.cuts)
    (tem : Temper (rate₀ b) m)
    (hw : ∀ d : Rise b, Hot (rate₀ b) ∅ (x+(d.raise V).val) m P.cuts →
      e.Hush w (x+(d.raise V).val) P) :
    e.Hush w x P := by
  obtain ⟨d,hd⟩ := (hot.raise tem).exists
  exact IsZero.of_iso (hw d hd) (e.F.mapIso ((c.raise d).iso
    (.inc (le_add_of_nonneg_right (d.raise V).2)) rfl w))

lemma hush_cons (h : Meter b w m) (hp : (P.cons p).Safe)
    (hot : Hot (rate₀ b) ∅ x m (p :: P.cuts)) (hx : e.Hush w x P) :
    e.Hush w x (P.cons p) := by
  have f : Stripe (x-p.val) x P P (P.cons p) :=
    QSlot.Stripe.cut (sub_add_cancel ..)
  have safe : P.Safe := hp.subperm (List.sublist_cons_self _ _).subperm
  have := ((f.ses (hp.regular R B) (h.lit (.empty safe) hot.sub)).map e.F).epi
  exact IsZero.of_epi (e.F.map ((f.snd R B).arrow w)) hx


lemma hush_perm (hpq : P.cuts.Perm Q.cuts) (hx : e.Hush w x P) :
    e.Hush w x Q := by
  have f : Step R B x Q x P := .sub hpq.symm.subset
  have := f.isIso (.sub hpq.subset) w
  exact IsZero.of_iso hx (e.F.mapIso (asIso (f.arrow w)))

lemma hush_more (h : Meter b w m) (hq : Q.Safe)
    (hpq : P.cuts <+~ Q.cuts) (hot : Hot (rate₀ b) ∅ x m Q.cuts)
    (hx : e.Hush w x P) :
    e.Hush w x Q := by
  have core (ps) (sub : ps ++ P.cuts <+~ Q.cuts) :
      e.Hush w x (.ofList (ps ++ P.cuts)) := by
    induction ps with
    | nil => exact e.hush_perm (P:=P) (.refl _) hx
    | cons p ps ih =>
      exact e.hush_cons (P:=.ofList (ps ++ P.cuts)) (p:=p) h (hq.subperm sub) (hot.subperm sub)
        (ih ((List.sublist_cons_self _ _).subperm.trans sub))
  obtain ⟨_,hr,hs⟩ := List.subperm_iff.mp hpq
  obtain ⟨ps,t⟩ := hs.exists_perm_append
  have hp : (ps ++ P.cuts).Perm Q.cuts :=
    List.perm_append_comm.trans (t.symm.trans hr)
  exact e.hush_perm (P:=.ofList _) hp (core ps hp.subperm)

lemma hush_above (h : Meter b w m) (hq : Chamber V Q)
    (hpq : P.cuts <+~ Q.cuts) (hot : Hot (rate₀ b) V x m Q.cuts)
    (zero : ∀ d : Rise b, Hot (rate₀ b) ∅ (x+(d.raise V).val) m P.cuts →
      e.Hush w (x+(d.raise V).val) P) :
    e.Hush w x Q :=
  e.hush_raise hq hot h.temper fun d hd =>
    e.hush_more h hq.safe hpq hd (zero d (hd.subperm hpq))


lemma hush_thin (h : Meter b w m) (g : Gust b n E) (hp : Chamber V P)
    (hot : Hot (rate₀ b) V x m P.cuts)
    (i : I) (hi : i ∉ V) (hw : x.width i + m i ≤ 4*E.ε*E.w) :
    e.Hush w x P := by
  apply e.hush_above (P:=.nil) h hp List.nil_subperm hot
  intro d hd
  apply e.zero (h.thin g hd.room i ?_)
  simpa [Dose.width_out hi]

end Echo

/-!
## Warm silence

Exhibiting a slot as concentrated with negligible length. We use this
to invert a stripe with this slot as kernel; if the dry reading is also
available, we lift the inverse.
-/

def Body (m : Cost b I) (x : OTb b.bump I) (P : Panel b.bump I) : Prop :=
  ∃ V : Set I, Chamber V P ∧ Hot (rate₀ b) V x m P.cuts

namespace Body

lemma lit (h : Body m x P) (hm : Meter b w m) :
    Lit R B w x P :=
  let ⟨_,c,t⟩ := h; hm.lit c t

variable {M : ModelPlan} {j : ℕ∞} {C : Catalog R M j} {y : Yarn (α × ℕ) I}

lemma warm (h : Body m x P) (c : Tuned C b.bump B y) (hp : Paid b M y m) :
    c.Warm x P :=
  let ⟨_,a,t⟩ := h; hp.warm c a t

lemma safe (h : Body m x P) : P.Safe :=
  let ⟨_,c,_⟩ := h; c.safe

end Body

namespace Echo

structure Spent (w : α × ℕ → Wrd I) (m : Cost b I) (x : OTb b.bump I)
    (P : Panel b.bump I) : Prop where
  body : Body m x P
  hush : e.Hush w x P

variable {z : OTb b.bump I} {Z : Panel b.bump I}

variable {e}
lemma Spent.last_iso (h : e.Spent w m x P) (hm : Meter b w m)
    (r : Stripe x z P Q Z) (hz : Z.Safe) :
    IsIso (e.F.map ((r.snd R B).arrow w)) :=
  ((r.ses (hz.regular R B) (h.body.lit hm)).map e.F).isIso_g_iff.mpr h.hush

end Echo
end BSD.P4.Short

/-!
## Stencils with spent source
-/

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

private lemma strength {D C : Type*} [Category* D] [Category* C] {F : D ⥤ C}
    {A B : C} {a : Rig F A} {b : Rig F B} {f : A ⟶ B}
    (h : a.LSE b f) (iso : IsIso f) : a.LSM b f := by
  obtain ⟨s,hs,e⟩ := h.exists_sec
  exact ⟨h.lift, s, hs, by rw [← cancel_mono f, Category.assoc, e]; simp⟩

variable {α I K : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {B : Walls α I} {A : Walls α K}
    {x y : N.Weft I} {ps qs rs : N.Ps I}
    (t : Tier N Φ A B) {w : N.Fabric I} {m : Cost b I}

namespace Tier

def Spent (w : N.Fabric I) (m : Cost b I) (x : N.Weft I) (ps : N.Ps I) : Prop :=
  ∀ i, (t.echo i).Spent (i.pre w.word) (i.profile m) (x i) (i.see ps)

lemma last_iso (r : Ribbon x y ps qs rs) (g : N.Secure rs)
    (hp : Meter b w.word m)
    (h : t.Spent w m x ps) :
    IsIso (t.hop w r.last) :=
  t.iso _ fun i => (h i).last_iso (hp.point i) (r.stripe i) (g i)

variable {s : Audience N}

def Bare (w : N.Fabric I) (m : Cost b I) (k : Stencil s I) (x : N.Weft I)
    (ps : N.Ps I) : Prop :=
  ∀ i a, (t.echo i).Spent (i.pre w.word) (i.profile m) (x i) (k.add ps i a)

end Tier

namespace Ready

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {s : Audience N} {k : Stencil s I}

lemma last_strong (c : Ready C B w) (r : Ribbon x y ps qs rs)
    (u : k.Fits w.keys ps) (v : k.Fits w.keys qs) (z : k.Fits w.keys rs)
    (hp : PaidFor M w m)
    (h : t.Bare w m k x ps) :
    (c.port t v y).Strong (c.port t z y) (t.hop w r.last) := by
  rintro ⟨i,a⟩
  refine ⟨_,strength (c.dim_lse t i a v z r ?_ u) ?_, c.dim_covers t i a v z _⟩
  · exact fun i a => (h i a).body.warm _ (hp.point i)
  · exact (h i a).last_iso (hp.meter.point i) (r.stripe_shadow k i a) (z i a).safe

end Ready
end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
