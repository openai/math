module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Gas

/-!
# Marker calculations

We lift both local maps everywhere (on payable markers) via
a clear finite pin boost. We package their properties as
naturality on the table of stops and compatibility with reading
at funded stops; this makes independence of the pin used concrete.
Then we use these properties to get compatibility with reading on
all relevant wires (even for G in the early range) and the shift
identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

namespace Job.Wide
omit [Finite I] [LinearOrder I] in section

lemma earlier (w : j.Wide (j.before D s)) (le : t ≤ s) : j.Wide (j.before D t) := by
  obtain ⟨a,rfl⟩ := exists_add_of_le le
  have := w.arch a
  rw [Job.before,iarch_add] at this
  change j.Wide (D - ((iarch j.x t).val + _) + _) at this
  rwa [← sub_sub,sub_add_cancel] at this

lemma now (w : j.Wide (j.before D s)) : j.Wide D := by
  simpa [Job.before] using w.arch s

end
end Job.Wide

variable {l : Span b.u}
namespace Job.Stop

omit [Finite I] [LinearOrder I] in
lemma Funded.wide {i : j.Stop l} (h : i.Funded) : j.Wide i.D := Wide.now h

omit [Finite I] [LinearOrder I] in
lemma Funded.atMark {i : j.Stop l} (h : i.Funded) : j.Wide (j.before i.D i.s) :=
  Wide.earlier h i.le

end Job.Stop

namespace Job.Stop

lemma squareP {i k : j.Stop l} (e : i ≤ k) :
    j.pq.hop (wi (le_tw e)) ≫ j.pq.hop (rd j.x k.D k.s) =
      j.pq.hop (rd j.x i.D i.s) ≫ (j.stopP l).hop e :=
  (Trail.hop_hop ..).trans (Trail.hop_hop ..).symm

lemma squareW (v : Sail j) {i k : j.Stop l} (e : i ≤ k) :
    v.wq.hop (wi (le_tw e)) ≫ v.wq.hop (rd j.x k.D k.s) =
      v.wq.hop (rd j.x i.D i.s) ≫ (v.stopW l).hop e :=
  (Trail.hop_hop ..).trans (Trail.hop_hop ..).symm

lemma squareNext {i k : j.Stop l} (e : i ≤ k) :
    j.pq.hop (wi (j.up_mono (le_tw e))) ≫ j.pq.hop (rd j.x (j.up k.D) k.s) =
      j.pq.hop (rd j.x (j.up i.D) i.s) ≫ (j.stopNext l).hop e :=
  (Trail.hop_hop ..).trans (Trail.hop_hop ..).symm

end Job.Stop

namespace Wing
open Job.Stop

variable {v : Sail j} (r : Suit v) (u : Wing v)

def SendsBack (d : j.Early D) (s : Span b.u) : Prop :=
  (r.wm X C d s).Reads (j.pmark X C d.ok s) (v.wq.hop (rd ..))
    (u.back d ≫ j.pq.hop (rd ..))

def BothWays (d : j.Wide D) (s : Span b.u) : Prop :=
  ∃ f g,
    (j.pmark X C d s).Lift (r.wm X C d.early s) f ∧
    (r.wm X C d.early s).Lift (j.pmark X C d.shift s) g ∧
    j.pq.hop (rd ..) ≫ f = u.f d ≫ v.wq.hop (rd ..) ∧
    v.wq.hop (rd ..) ≫ g = u.g d ≫ j.pq.hop (rd ..) ∧
    f ≫ g = j.pq.hop (mi j.x (j.le_up D) s)

variable {X C u r} {d : j.Wide D}

lemma Signal.shorter (k : u.Signal X C r d s) (w : j.Wide (j.before D s)) (le : t ≤ s) :
    u.Signal X C r d t := by
  have w' := w.earlier le
  have a : j.before D s + (iarch j.x s).val = D := sub_add_cancel ..
  have b : j.before D t + (iarch j.x t).val = D := sub_add_cancel ..
  have e : j.before D t ≤ D := sub_le_self _ (iarch j.x t).2
  have c : j.up (j.before D t) + (iarch j.x t).val = j.up D := by
    rw [Job.up,add_right_comm,b]; rfl
  exact
    ⟨k.f.shorter (w.pq_ses a).epi (w'.pq_ses b) (w'.early.wq_ses C v b).zero
      _ (u.nat_f w' d e)
      (j.pm_less X C d b le w') (by rw [Trail.hop_hop])
      (r.mark_inc X C d.early d.early (short j.x D le)) (by rw [Trail.hop_hop]),
     k.g.shorter (w.early.wq_ses C v a).epi (w'.early.wq_ses C v b) (w'.shift.pq_ses c).zero
      _ (u.nat_g w' d e)
      (r.less X C w'.early d.early b le) (by rw [Trail.hop_hop])
      (j.pm_inc X C d.shift d.shift (short j.x (j.up D) le)) (by rw [Trail.hop_hop])⟩

variable (X C r u)

/-- Natural local maps, recovering the factor maps at funded stops. -/
structure Pane (l : Span b.u) where
  f : (j.stopP l).Hom (v.stopW l)
  g : (v.stopW l).Hom (j.stopNext l)
  rf (i : j.Stop l) (h : i.Funded) :
    j.pq.hop (rd j.x i.D i.s) ≫ f.app i = u.f h.wide ≫ v.wq.hop (rd j.x i.D i.s)
  rg (i : j.Stop l) (h : i.Funded) :
    v.wq.hop (rd j.x i.D i.s) ≫ g.app i = u.g h.wide ≫ j.pq.hop (rd j.x (j.up i.D) i.s)
  lf (i : j.Stop l) :
    ((j.ptab X C l).rig i).Lift ((r.wtab X C l).rig i) (f.app i)
  lg (i : j.Stop l) :
    ((r.wtab X C l).rig i).Lift ((j.ntab X C l).rig i) (g.app i)

/-- Coherent maps on markers through the specified length. -/
def Through (l : Span b.u) : Prop := Nonempty (u.Pane X C r l)

variable {X C u r}

include C in
private lemma epi_w {i : j.Stop l} (h : i.Funded) :
    Epi (v.wq.hop (rd j.x i.D i.s)) :=
  (h.atMark.early.wq_ses C v (sub_add_cancel ..)).epi

private lemma epi_p {i : j.Stop l} (h : i.Funded) :
    Epi (j.pq.hop (rd j.x i.D i.s)) :=
  (h.atMark.pq_ses (sub_add_cancel ..)).epi

section cube
variable {C' : Type*} [Category* C'] {P Q R S P' Q' R' S' : C'}
variable {a : P ⟶ Q} {c : R ⟶ S} {b : P ⟶ R} {d : Q ⟶ S}
  {a' : P' ⟶ Q'} {c' : R' ⟶ S'} {b' : P' ⟶ R'} {d' : Q' ⟶ S'}
  {p : P ⟶ P'} {q : Q ⟶ Q'} {r : R ⟶ R'} {s : S ⟶ S'}
  (back : b' ≫ c' = a' ≫ d') (top : p ≫ a' = a ≫ q)
  (left : p ≫ b' = b ≫ r) (right : q ≫ d' = d ≫ s)
include back top left right

private lemma bottom (front : b ≫ c = a ≫ d) (epi : Epi b) : c ≫ s = r ≫ c' := by
  rw [← cancel_epi b, reassoc_of% front, ← right, ← Category.assoc, ← top,
    ← Category.assoc b, ← left, Category.assoc, Category.assoc, back]

private lemma front (base : r ≫ c' = c ≫ s) (mono : IsIso s) : b ≫ c = a ≫ d := by
  rw [← cancel_mono s, Category.assoc, Category.assoc, ← base, ← right,
    ← Category.assoc, ← Category.assoc a, ← left, ← top, Category.assoc,
    Category.assoc, back]

end cube

variable (C) in
private lemma hasPane (hi : ∀ (i : j.Stop l) (h : i.Funded), u.Signal X C r h.wide i.s) :
    u.Through X C r l := by
  choose f lf rf using fun i h => (hi i h).f
  choose g lg rg using fun i h => (hi i h).g
  obtain ⟨F,e⟩ := Trail.extend (A := j.stopP l) (B := v.stopW l) _ f
    (fun i => i.braceW X C r)
    (fun i k h p t =>
      bottom (rf k p) (u.nat_f h.wide p.wide (Job.Stop.le_tw t))
        (squareP t) (squareW v t) (rf i h) (epi_p h))
  obtain ⟨G,e'⟩ := Trail.extend (A := v.stopW l) (B := j.stopNext l) _ g
    (fun i => i.braceN X C)
    (fun i k h p t =>
      bottom (rg k p) (u.nat_g h.wide p.wide (Job.Stop.le_tw t))
        (squareW v t) (squareNext t) (rg i h) (epi_w (C := C) h))
  refine ⟨F,G,
    fun i h => by rw [e i h]; exact rf i h,
    fun i h => by rw [e' i h]; exact rg i h, ?_, ?_⟩
  · intro i; obtain ⟨d,h⟩ := i.reaches
    refine F.restore (i.p_go X C d) (i.w_go X C r d) ?_
    rw [e _ h]; exact lf _ h
  · intro i; obtain ⟨d,h⟩ := i.reaches
    refine G.restore (i.w_go X C r d) (i.n_go X C d) ?_
    rw [e' _ h]; exact lg _ h

namespace Pane

variable (z : u.Pane X C r l) (i : j.Stop l)

lemma left (h : j.Wide i.D) :
    j.pq.hop (rd j.x i.D i.s) ≫ z.f.app i = u.f h ≫ v.wq.hop (rd j.x i.D i.s) :=
  let ⟨d,k⟩ := i.reaches
  front (z.rf _ k) (u.nat_f h k.wide (i.safe_bump d).le)
    (squareP (i.le_bump d)) (squareW v (i.le_bump d)) (z.f.nat (i.le_bump d)) (i.w_go X C r d).iso

lemma right (h : j.Early i.D) :
    v.wq.hop (rd j.x i.D i.s) ≫ z.g.app i = u.back h ≫ j.pq.hop (rd j.x (j.up i.D) i.s) :=
  let ⟨d,k⟩ := i.reaches
  front (z.rg _ k) (u.fence h k.wide (i.safe_bump d).le).symm
    (squareW v (i.le_bump d)) (squareNext (i.le_bump d)) (z.g.nat (i.le_bump d)) (i.n_go X C d).iso

section cascade
variable {C' : Type*} [Category* C'] {P Q R P' Q' R' : C'}
  {a : P ⟶ Q} {a' : P' ⟶ Q'} {b : Q ⟶ R} {b' : Q' ⟶ R'}
  {c : P ⟶ R} {c' : P' ⟶ R'}
  {p : P ⟶ P'} {q : Q ⟶ Q'} {r₁ : R ⟶ R'}
  (x : p ≫ a' = a ≫ q) (y : q ≫ b' = b ≫ r₁) (z₁ : p ≫ c' = c ≫ r₁)
include x y z₁

private lemma descend (e : a ≫ b = c) (h : Epi p) : a' ≫ b' = c' := by
  rw [← cancel_epi p, z₁, reassoc_of% x, y, reassoc_of% e]

private lemma ascend (e : a' ≫ b' = c') (h : IsIso r₁) : a ≫ b = c := by
  rw [← cancel_mono r₁, Category.assoc, ← z₁, ← y, ← reassoc_of% x, e]

end cascade

lemma turn_funded (h : i.Funded) :
    z.f.app i ≫ z.g.app i = j.pq.hop (mi j.x (j.le_up i.D) i.s) :=
  descend (z.rf i h) (z.rg i h)
    ((Trail.hop_hop ..).trans (Trail.hop_hop ..).symm) (u.fg h.wide) (epi_p h)

lemma turn :
    z.f.app i ≫ z.g.app i = j.pq.hop (mi j.x (j.le_up i.D) i.s) :=
  let ⟨d,k⟩ := i.reaches
  ascend (z.f.nat (i.le_bump d)) (z.g.nat (i.le_bump d))
    ((j.pq.hop_hop ((Order j l).monotone (i.le_bump d)) (mi _ (j.le_up _) _)).trans
      (j.pq.hop_hop (mi _ (j.le_up _) _) _).symm)
    (z.turn_funded _ k) (i.n_go X C d).iso

end Pane

lemma Feather.through {L : ℝ≥0} (h : u.Feather C r.coat L) (fits : X.Fits (S := S)) :
    u.Through X C r (j.dur L) :=
  hasPane C (fun i k => ((h k.wide k).signal X fits).shorter k i.le)

lemma Through.both (p : u.Through X C r l) (h : j.Wide D) (le : s ≤ l) :
    u.BothWays X C r h s :=
  let ⟨z⟩ := p
  let i := Job.Stop.mk D h.roomy s le
  ⟨_,_,z.lf i,z.lg i,z.left i h,
    (z.right i h.early).trans (by rw [u.back_eq h]),z.turn i⟩

lemma Through.sends (p : u.Through X C r l) (h : j.Early D) (le : s ≤ l) :
    u.SendsBack X C r h s :=
  let ⟨z⟩ := p
  let i := Job.Stop.mk D h.roomy s le
  ⟨_,z.lg i,z.right i h⟩

end Wing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
