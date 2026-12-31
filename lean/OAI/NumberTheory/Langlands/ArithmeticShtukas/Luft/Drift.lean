module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Pattern
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Breeze
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen

/-!
# Kites from annual templates

`sepia`: criterion for fluent office.
`neutral`: the part we transfer at a specialisation.
Only needs genuine layers on a large set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft

open LatticeModifications Supply PIT Kite Kite.Draw
open scoped Ac

open Haul

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {a b : Stamp M} {r : Region M} {d : Reel s a b} {t : ℝ}

def Coherent (d : Reel s a b) (r : Region M) :=
  ∀ᶠ i in s.U.f, (d i).Good (annual _ (M.R i)) () (r i)

/-- Apply the kite-range law to just one drawn kite.
Compare `Reaches.arrive` in Reach for a full provider. -/
private theorem hover [Trace] [Crosswind]
    (hp : Aboard s p) (u : a.Scaled s t) (v : b.Scaled s t) (h : Coherent d r) :
    ((kite d).Rig fun f => f.Uses s.U r) ∧
    ∀ (x e), Draftable s x e → a.Fits s e → b.Fits s e →
      (kite d).Rig fun {y z} f =>
        Swarm s x (y.mul e) ∧ Swarm s x (z.mul e) ∧ (f.wr e).Neutral s p ∧
        ∀ P : Plate p, Squeeze s x x P P → (f.wr e).Fills s P P := by
  obtain ⟨F,g,R⟩ := Trace.range hp u.ticket v.ticket u.high (.inl v.high)
    (r := r) (d := d) (h.mono fun _ => Layer.annual_good.mp)
  refine ⟨R.support, fun x e he l j => ?_⟩
  obtain ⟨w,n,hf⟩ := he.freight
  have m := R.field l j he.regular
  have ok {y z : Sack M} {f : Tape M y.box z.box}
      (c : Arc s F y z f) (sy : y.Sailed s 0 t) (sz : z.Sailed s 0 t)
      (ey : y.year = 0) (ez : z.year = 0) :=
    let l := sy.wr hf (c.left m) (by simpa [ey] using n : Near s _ x)
    let k := sz.wr hf (c.right m) (by simpa [ez] using n : Near s _ x)
    And.intro (l.swarm he.white) (And.intro (k.swarm he.white)
      ((c.wr sy.clean sz.clean hf m).arrives hp he.white l k))
  exact ⟨ok R.la (u.ticket.sailed hp.pad) R.left rfl rfl,
    ok R.lm R.center R.left rfl rfl,
    ok R.rb (v.ticket.sailed hp.pad) R.right rfl rfl,
    ok R.rm R.center R.right rfl rfl⟩

theorem sepia [Trace] [Crosswind] [OpenWater]
    {D ι : Type} [AddCommGroup D] {o : Office M D} {c : Edict M D ι} {d : Reel c.st a b}
    (hp : o.Fluent c.st c.head)
    (u : a.Scaled c.st t) (v : b.Scaled c.st t) (h : Coherent d r) :
    (kite d).Sepia o c r := by
  have sq {x a} (g : c.head.live x a) i :=
    let z := hp.regular.zone g
    (hp.regular.stretch x a z x (hp.regular.white z) le_rfl).2 i
  obtain ⟨sup,blow⟩ := hover hp.aboard u v h
  refine ⟨⟨sup,?_⟩,?_,?_⟩
  · intro x e k l r
    exact (blow _ _ k l r).map fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  · intro z hz i x y hx hy b m
    have T := hp.aboard.sail.tight (sq hz i)
    exact ⟨T hx hy _, T hy hx _⟩
  · intro z hz i e k l r
    have f := sq hz i
    exact (blow _ _ k l r).map fun _ h =>
      ⟨hp.aboard.sail.tight f h.1 h.2.1 _, h.2.2.2 _ f⟩

variable (a b) in
abbrev Roller := (i : I) → Model _ (M.R i) (a.batch i) (b.batch i)

@[instance_reducible]
def roll (w : Roller a b) : Kite M a b :=
  ⟨fun i => (w i).mid, fun i => (w i).left, fun i => (w i).right,
   fun i => (w i).la, fun i => (w i).lm, fun i => (w i).rb, fun i => (w i).rm⟩

def Worthy (s : Station I) (w : Roller a b) (r : Region M) :=
  ∀ᶠ i in s.U.f, Genuine (reserve s a b i) (a.mark i) (b.mark i) (s.s i) (w i) (r i)

private theorem carry {C : I → Type} {x y : ∀ i, C i}
    (h : ∀ᶠ i in s.U.f, x i = y i) (e : Batch M.N) {u v : ∀ i, C i → Pkt (M.N i) Grade}
    (f : ∀ i c, Mat (M.R i) (M.bench i).A (u i c) (v i c)) :
    let g (x : ∀ i, C i) : Tape M (fun i => u i (x i)) (fun i => v i (x i)) := fun i => f i _
    ((g x).wr e).Neutral s p → ((g y).wr e).Neutral s p := by
  intro g z
  refine ⟨z.1.congr' ?_,z.2.congr' ?_⟩
  all_goals
    filter_upwards [h] with i hi
    let a c := (p i).eye.map (M.fire i ((f i c).wr (e i)))
  · exact congrArg (fun c => (p i).ν (a c).ker.obj) hi
  · exact congrArg (fun c => (p i).ν (a c).range.quot) hi

theorem neutral [Trace] [Crosswind] {w : Roller a b}
    (hp : Aboard s p) (u : a.Scaled s t) (v : b.Scaled s t)
    (h : Worthy s w r) {e x} (he : Draftable s x e) (l : a.Fits s e) (k : b.Fits s e) :
    (roll w).Rig fun f => (f.wr e).Neutral s p := by
  let d : Reel s a b := fun i => Classical.epsilon fun z =>
    z.Good (annual _ (M.R i)) () (r i) ∧ z.model = w i
  have g : ∀ᶠ i in s.U.f, (d i).Good (annual _ (M.R i)) () (r i) ∧ (d i).model = w i :=
    h.mono fun i hi => Classical.epsilon_spec hi
  have hd : Coherent d r := g.mono fun _ => And.left
  have q := ((hover hp u v hd).2 x e he l k)
  let y : Roller a b := fun i => (d i).model
  have eq : ∀ᶠ i in s.U.f, y i = w i := g.mono fun _ => And.right
  exact ⟨carry eq e (fun _ => Model.la) q.1.2.2.1,
    carry eq e (fun _ => Model.lm) q.2.1.2.2.1,
    carry eq e (fun _ => Model.rb) q.2.2.1.2.2.1,
    carry eq e (fun _ => Model.rm) q.2.2.2.2.2.1⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft
