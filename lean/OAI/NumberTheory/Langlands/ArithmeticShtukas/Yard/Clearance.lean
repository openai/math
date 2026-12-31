module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Mooring
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Strand
public import OAI.NumberTheory.Langlands.LatticeModifications.Ideal

/-!
# Clearance veil

The two low cuts generate ideals under the full active endpoint
structure, not just under multiplication by lifted columns.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

namespace Boat
open Filter

variable {q : Boat} {w : Height} {X Y : q.N}

lemma SeesD.inc {f : q.D.B.Arr X Y} {u : q.HE w X Y} (h : q.SeesD w f u)
    {p r} (s : ((q.D.eye w).map f).push p ≤ r) :
    u.push (q.wash w X p) ≤ q.wash w Y r :=
  h.follows.inc s

lemma SeesD.range {f : q.D.B.Arr X Y} {u : q.HE w X Y} (h : q.SeesD w f u)
    {p} (s : ((q.D.eye w).map f).range ≤ p) :
    u.range ≤ q.wash w Y p :=
  h.follows.range.trans ((q.wash w Y).monotone s)

lemma SeesA.inc {f : q.Fam X Y} {u : q.HE w X Y} (h : q.SeesA w f u)
    {p : q.Bags w X} {r : q.Bags w Y}
    (s : ∀ᶠ i in q.U.f, ((q.A.eye w).map (f i)).push (p i) ≤ r i) :
    u.push (q.ship w X p) ≤ q.ship w Y r := by
  rw [← h.eq]
  exact ((q.ferry w).push X Y (fun i => (q.A.eye w).map (f i)) p).ge.trans
    ((q.ferry w).mono Y s)

lemma SeesA.range {f : q.Fam X Y} {u : q.HE w X Y} (h : q.SeesA w f u)
    {p : q.Bags w Y} (s : ∀ᶠ i in q.U.f, ((q.A.eye w).map (f i)).range ≤ p i) :
    u.range ≤ q.ship w Y p := by
  erw [← Mor.push_top, ← (q.ferry w).top X]
  exact h.inc (s.mono fun _ a => by rwa [Mor.push_top])

end Boat

namespace Fleet

variable {g h k : PIT.Grade}

omit [Wires.ExtensionKit] in
private lemma join_cut {B : Bench} {r : Graded B.N PIT.Grade} (c : Coat r)
    (s : Socket B) (X : B.N) (e : g + h = k) :
    (s.eye.eval.map (c.B.join X e)).push
      (c.chart s.eye.eval (X ⊗ₒ c.B.v h) g).lo ≤
        (c.chart s.eye.eval X k).lo := by
  rw [Coat.chart_lo, Coat.chart_lo]
  rintro _ ⟨x,p,rfl⟩
  rw [Mor.mem_ker, ← Mor.seq_apply, ← AF.map_seq, c.π.join, ← wl_seq_wr,
    Mor.seq_assoc, AF.map_seq, Mor.seq_apply, Mor.mem_ker.mp p]
  simp

variable (q : Fleet) (w : Height)

lemma loD_join (X : q.N) (e : g + h = k) :
    ((q.E.eye w).eval.map (q.R.join X e)).push
      (q.loD w (X ⊗ₒ q.coeff h) g) ≤ q.loD w X k :=
  ((q.link_join X e).seesD w).inc
    (join_cut q.CD (q.D.socket w) X e)

@[instance_reducible]
def filmD : Graded.Veil.Film q.R (q.E.eye w).active where
  cut := q.loD w
  join X _ _ _ e _ hx := q.loD_join w X e ⟨_,hx,rfl⟩
  tester g _ _ f := by
    obtain ⟨t,h,r⟩ := fresh_column (q.E.socket w) (q.E.rich w)
      f (q.rootLoD w g) (q.rootLoD_supported w g)
    refine ⟨_,t,h,fun Z => (q.loD_stake w Z g).trans ?_⟩
    rw [r]
    exact (q.E.socket w).lcyl_range Z t

@[instance_reducible]
def veilD := (q.filmD w).veil (q.E.rich w).lifts


lemma loA_join (X : q.N) (e : g + h = k) :
    ((q.E.eye w).eval.map (q.R.join X e)).push
      (q.loA w (X ⊗ₒ q.coeff h) g) ≤ q.loA w X k :=
  ((q.link_join X e).seesA w).inc
    (.of_forall fun i => join_cut (q.CA i) (q.A.socket w) (q.each X i) e)

@[instance_reducible]
def filmA : Graded.Veil.Film q.R (q.E.eye w).active where
  cut := q.loA w
  join X _ _ _ e _ hx := q.loA_join w X e ⟨_,hx,rfl⟩
  tester g _ _ f := by
    obtain ⟨t,h,r⟩ := fresh_column (q.E.socket w) (q.E.rich w)
      f (q.rootLoA w g) (q.rootLoA_supported w g)
    refine ⟨_,t,h,fun Z => (q.loA_stake w Z g).trans ?_⟩
    rw [r]
    exact (q.E.socket w).lcyl_range Z t

@[instance_reducible]
def veilA := (q.filmA w).veil (q.E.rich w).lifts

@[instance_reducible]
def veil := Graded.Veil.plus (q.E.rich w).spleen (q.veilD w) (q.veilA w)

lemma veil_cut (X) (g) : (q.veil w).cut X g = q.J w X g := rfl

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
