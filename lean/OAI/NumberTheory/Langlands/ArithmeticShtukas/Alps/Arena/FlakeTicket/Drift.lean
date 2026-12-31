module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneRill

/-! Diagonalization of literal tickets. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)


/-- Candidate pulse with lifts to ports, at a stair fee. -/
structure FlakeTicket {d : Term I D} (c : Challenge a.engine d) (x : Term I D) where
  v : PIT.Pulse a.engine (together x.text d.text)
  y : ∀ j, Shot a.engine (x.sheet a.engine * c.port j).box

namespace FlakeTicket

variable {a}

/-- Condition of issuing this ticket at leak depth n. -/
def Issued {d : Term I D} {c : Challenge a.engine d} {x : Term I D}
    (t : a.FlakeTicket c x) (r : Region a.engine) (n : I → ℕ) :=
  a.Screened r a.H (PIT.Pulse.shot t.v) ∧
    (∀ j, a.Screened r a.H (t.y j) ∧ a.LitRow r n false (x.sheet a.engine * c.port j) (t.y j)) ∧
    ∀ k, a.LitRow r n true (x.sheet a.engine * c.dest k) (c.residual x t.v t.y k)

variable {d : Term I D} {c : Challenge a.engine d} {z : Term I D}

instance : Nonempty (a.FlakeTicket c z) :=
  ⟨⟨fun _ _ => 0,fun _ => 0⟩⟩

variable (a) (r : Region a.engine)

def ClearAt (i : I) {x y} (f : MX a.engine x y) :=
  (∀ j k l, (a.engine.bench i).s.Supports (r i) ((f.val i j).at k l).arr) ∧
    ∀ j k l, (a.rd.guard a.v a.H).accepts i ((f.val i j).at k l)

def RowAt (i : I) (n : ℕ) (b : Bool) (x : Sheet a.engine.N D) (f : Shot a.engine x.box) :=
  (a.office.map f i).range ≤ a.office.slice x b (padlock r x.box) i ⊔ (a.office.ink i).foot _ n

variable {a}

def FiledAt (t : a.FlakeTicket c z) (i : I) (n : ℕ) :=
  ClearAt a r i (PIT.Pulse.shot t.v) ∧
    (∀ j, ClearAt a r i (t.y j) ∧ RowAt a r i n false (z.sheet a.engine * c.port j) (t.y j)) ∧
    ∀ k, RowAt a r i n true (z.sheet a.engine * c.dest k) (c.residual z t.v t.y k)

lemma issued_iff (t : a.FlakeTicket c z) (n : I → ℕ) :
    t.Issued r n ↔ ∀ᶠ i in U.f, t.FiledAt r i (n i) := by
  simp only [FiledAt, ClearAt, eventually_and, eventually_all]
  rfl

variable {β : a.Ballot}
variable (p : Rill (a.edict β) a.office) (s : Stair a.engine)

abbrev annual (d : Term I D) (n) := (s.sample (p.d d.tag n)).caster
abbrev moving (d : Term I D) (k) := (s.sample (p.dx d.tag k)).caster

variable (t : ∀ n, a.FlakeTicket c (annual p s d n))

def run (k : I → ℕ) : a.FlakeTicket c (moving p s d k) :=
  ⟨fun i => (t (k i)).v i, fun j i => ((t (k i)).y j).val i⟩

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
private lemma residual_val {I D : Type} {M : Machine I} [AddCommGroup D]
    {d : Term I D} (c : Challenge M d) (z : Term I D)
    (v : PIT.Pulse M (together z.text d.text))
    (y : ∀ j, Shot M (z.sheet M * c.port j).box)
    (k) (i : I) (j : M.Mask i) :
    (c.residual z v y k).val i j =
      ((toPair v).val i j).seq (((c.aim k).val i j).wl ((z.sheet M).box i)) -
      ∑ l, ((y l).val i j).seq (((c.via l k).val i j).wl ((z.sheet M).box i)) := by
  let f : Shot M (z.sheet M * c.dest k).box →+ _ :=
    ⟨⟨(·.val i j),rfl⟩,fun _ _ => rfl⟩
  change f (c.residual z v y k) = _
  rw [Challenge.residual,map_sub,map_sum]
  rfl

private lemma run_residual (k : I → ℕ) (i : I) (l) (j : a.engine.Mask i) :
    let u := run p s t k
    (c.residual (moving p s d k) u.v u.y l).val i j =
      (c.residual (annual p s d (k i)) (t (k i)).v (t (k i)).y l).val i j := by
  dsimp only
  rw [residual_val,residual_val]
  rfl

-- Expose pointwise comparison of a row condition: global ticket and
-- sheet arguments change on the diagonal, local data do not.
private def RowLocal (i : I) (n : ℕ) (b : Bool)
    (yaw : D) {x : Pkt (a.engine.N i) PIT.Grade}
    (f : Mat (a.engine.R i) (a.engine.bench i).A (.unit _ _) x) :=
  ((a.office.lamp i).eye.map (a.engine.fire i f)).range ≤
    (a.office.duo.cut yaw b).packet i x (fun j => ticket _ _ (r i) (PIT.word (x.term j))) ⊔
      (a.office.ink i).foot _ n

omit [AddCommGroup D] in
private lemma local_iff (i : I) (n : ℕ) (b : Bool) (x : Sheet a.engine.N D)
    (f : Shot a.engine x.box) :
    RowAt a r i n b x f ↔ RowLocal r i n b x.tag.yaw (f.val i (a.office.mask i)) := Iff.rfl

lemma sluggish [U.CI] (h : ∀ᶠ n in atTop, (t n).Issued r (fun _ => n)) :
    Sluggish U (fun k => (run p s t k).Issued r k) := by
  have g : ∀ᶠ n in atTop, ∀ᶠ i in U.f, (t n).FiledAt r i n :=
    h.mono fun n w => ((t n).issued_iff r _).mp w
  refine (Sluggish.yearly g).mono ?_
  intro k _ good
  rw [issued_iff]
  filter_upwards [good] with i w
  refine ⟨?_,?_,?_⟩
  · have he :
        (PIT.Pulse.shot (run p s t k).v).val i = (PIT.Pulse.shot (t (k i)).v).val i :=
      rfl
    rw [ClearAt,he]
    exact w.1
  · intro j
    have he : ((run p s t k).y j).val i = ((t (k i)).y j).val i := rfl
    constructor
    · rw [ClearAt,he]
      exact (w.2.1 j).1
    · rw [local_iff,he]
      have h := (local_iff ..).mp (w.2.1 j).2
      exact h
  intro l
  rw [local_iff,run_residual]
  have h := (local_iff ..).mp (w.2.2 l)
  exact h

end FlakeTicket

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
