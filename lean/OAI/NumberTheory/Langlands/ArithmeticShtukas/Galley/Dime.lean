module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mainsail
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.LowSale
import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade.LensMat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

/-!
# Whiskering a bud sail
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications PIT Emission Filter
open scoped Ac

variable {K : Ac} [Tensor K] {I J : Type} [Serre.Available.{0}]
    {x : Cruise K I} {y : Cruise K J} {b : x.U.Branch y.U} {H : Helm x y b}

namespace Palm
omit [Serre.Available] in
private lemma seq_heq {B : Bench} {X Y Z W V T : B.N}
    {f : B.Arr X Y} {m : B.Arr Y Z} {g : B.Arr W V} {n : B.Arr V T}
    (a : X=W) (b : Y=V) (c : Z=T) (p : f ≍ g) (q : m ≍ n) :
    (f ≫ₐ m) ≍ (g ≫ₐ n) := by subst a b c p q; rfl

theorem Sail.seq {X Y Z X' Y' Z'}
    {p : Palm H X X'} {q : Palm H Y Y'} {r : Palm H Z Z'}
    {f k g m n} (h : p.Sail q f k g) (s : q.Rel r m n) :
    p.Sail r (fun i => f i ≫ₐ m i) k (fun j => g j ≫ₐ n j) := by
  filter_upwards [h, s, p.hit, q.hit, r.hit] with i hf hm a b c
  intro z
  obtain ⟨_, _, _, s₁, l₁, u₁⟩ := hf z
  obtain ⟨_, _, s₂, l₂, u₂⟩ := hm z
  refine ⟨_, _, _, s₁.seq s₂, seq_heq (a z).1 (b z).1 (c z).1 l₁ l₂, ?_⟩
  filter_upwards [u₁, u₂, (a z).2, (b z).2, (c z).2] with j v w e t d
  exact ⟨v.1, seq_heq e t d v.2 w⟩

end Palm

open Cache.Freight

namespace Folio
variable {p q r : Batch x.M.N} {p' q' r' : Batch y.M.N}

def Sail (P : Folio H p p') (Q : Folio H q q')
    (f : Tape x.M p q) (k : Tape y.M p' p') (g : Tape y.M p' q') :=
  P.wire.Sail Q.wire f.fire k.fire g.fire

theorem Sail.seq
    {P : Folio H p p'} {Q : Folio H q q'} {R : Folio H r r'}
    {f k g m n} (h : P.Sail Q f k g) (s : Q.Trades R m n) :
    P.Sail R (f.seq m) k (g.seq n) := by
  unfold Sail
  rw [funext (f.fire_seq m), funext (g.fire_seq n)]
  exact Palm.Sail.seq h s.fire

abbrev pile (P : Folio H p p') (Q : Folio H q q') (R : Folio H r r') :=
  (P.mul Q).mul R
end Folio

namespace Day
omit [Serre.Available]
variable (d : Day)

private abbrev pkt := Pkt d.N Grade
private abbrev atm := Atom d.N Grade

private abbrev chip {a c : d.atm} (f : Ent d.R d.bench.A a c) :
    Mat d.R d.bench.A (.single a) (.single c) := fun _ _ => f

private abbrev flip (s t : d.pkt) {a c : d.atm} (f : Ent d.R d.bench.A a c) :=
  d.M.fire d.i (((d.chip f).wl s).wr t)

private abbrev mill {a : d.atm} (f : d.bench.Arr a.aux a.aux) : Ent d.R d.bench.A a a :=
  Ent.ofEq _ _ rfl f

private lemma flip_heq {s t s' t' : d.pkt} {a c a' c' : d.atm}
    {f : Ent d.R d.bench.A a c} {g : Ent d.R d.bench.A a' c'}
    (es : s=s') (et : t=t') (e : a=a') (k : c=c') (h : f ≍ g) :
    d.flip s t f ≍ d.flip s' t' g := by subst es et e k h; rfl

private lemma mill_heq {a a' : d.atm} {f : d.bench.Arr a.aux a.aux}
    {g : d.bench.Arr a'.aux a'.aux} (e : a=a') (h : f ≍ g) :
    d.mill (a := a) f ≍ d.mill (a := a') g := by subst e h; rfl

private lemma shank (a : d.atm) (f : d.bench.Arr a.aux a.aux) :
    (d.chip (d.mill (a := a) f)).Shank (fun _ => f) :=
  ⟨fun _ => rfl, fun _ _ h => (h rfl).elim⟩
end Day

private lemma via_sail (i : I) (z : H.Fair i)
    (P Q : (H.foot i z).lens.Pkt Grade) (f k g) :
    (H.foot i z).lens.Sail
      ((H.foot i z).grade.via z.closed P)
      ((H.foot i z).grade.via z.closed Q)
      f k g ↔
    ((H.foot i z).grade.clasp P).Sail
      ((H.foot i z).grade.clasp Q) ((x.rod i).eye.map f)
      (fun j => (y.rod j).eye.map (k j)) (fun j => (y.rod j).eye.map (g j)) := by
  rw [Lens.sail_iff, Lens.Grade.clasp_via, Lens.Grade.clasp_via]

namespace Bud
variable {a c : Grain x.M.N} {a' c' : Grain y.M.N}
    {s t : Batch x.M.N} {s' t' : Batch y.M.N}
    {p : Bud H a a'} {q : Bud H c c'}
    (S : Folio H s s') (T : Folio H t t')

theorem Sail.flip {f k g} (h : p.Sail q f k g) :
    (S.pile p.box T).Sail (S.pile q.box T)
      (swing s t f) (swing s' t' (Shoot.fromWire _ _ _ rfl k)) (swing s' t' g) := by
  filter_upwards [h, p.hit, q.hit, S.hit, T.hit] with i hf a₀ c₀ s₀ t₀
  intro z
  obtain ⟨f₀, k₀, g₀, w, l, r⟩ := hf z
  let P := p.row i z
  let A := S.row i z
  let B := T.row i z
  let D := x.day i
  let m j := (y.day j).mill (a := P.right j) (k₀ j)
  let F := D.flip A.left B.left f₀
  let K j := (y.day j).flip (A.right j) (B.right j) (m j)
  let G j := (y.day j).flip (A.right j) (B.right j) (g₀ j)
  refine ⟨F, K, G, ?_, ?_, ?_⟩
  · refine (via_sail i z
      ((A.mul (.single P)).mul B) ((A.mul (.single (q.row i z))).mul B) ..).mpr ?_
    exact ((w.single.wl A).wr B).fire _ fun j =>
      (((y.day j).shank (P.right j) (k₀ j)).wl _).wr _
  · have u := D.flip_heq (s₀ z).1 (t₀ z).1 (a₀ z).1 (c₀ z).1 l
    exact u
  · filter_upwards [r, (s₀ z).2, (t₀ z).2, (a₀ z).2, (c₀ z).2] with j v es et ea ec
    exact ⟨(y.day j).flip_heq es et ea ea ((y.day j).mill_heq ea v.1),
      (y.day j).flip_heq es et ea ec v.2⟩

end Bud
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
