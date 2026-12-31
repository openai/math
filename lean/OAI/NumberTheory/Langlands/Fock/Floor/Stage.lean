module

public import OAI.NumberTheory.Langlands.Fock.Stamp
public import OAI.NumberTheory.Langlands.Fock.Floor.Window
public import OAI.CategoryTheory.Langlands.TensorBifunctor
import OAI.NumberTheory.Langlands.Fock.Floor.Deck

/-!
A finite stage, its numerical data, formulas on atoms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fock.Floor

open CategoryTheory.Langlands

open scoped Ac

variable {E D : Ac.{0}} [Abel E] [Abel D] {σ : Type} {U : Duo E D σ}
  {V : Ac.{0}} [Abel V] [QLinear V]
  {P : Grade → Ac.{0}} {M : Grade → ℕ → Ac.{0}}
  [∀ u, Abel (P u)] [∀ u b, Abel (M u b)]

variable (R : Rack P M U) (S : Scalars V) (w : Grade)

structure Stage [Tensor (Loft w V P)] where
  eq : tUnit (Loft w V P) = point w P S
  shell : Shell R.prod (tensorBi (Loft w V P)) (post w V P)
  W : Backstage (Loft w V P) (Deck w M)
  good : W.Good
  dress : Dressing R.toTrunk W.act W.see (post w V P) (dock w M)

lemma staging (v : R.Valid) :
    ∃ (_ : Tensor (Loft w V P)) (_ : TensorExact (Loft w V P)), Nonempty (Stage R S w) := by
  let := v.linP
  let := v.linM
  obtain ⟨m,e,⟨s⟩,⟨o⟩⟩ := multiply w S R.prod v.exact_prod
  obtain ⟨n,F,en,eF,⟨l⟩,⟨i⟩⟩ := action w R.toTrunk
    (fun p => v.exact_act p _) S (fun _ => v.exact_see _)
  obtain ⟨d,f,δ,a,u⟩ := l.coherent s v.toValid (posts_basis w P S) (dock_basis w M) o i
  let := d.tensor f
  refine ⟨inferInstance, ⟨e.left, e.right⟩, ⟨⟨rfl, s, ⟨F,n,δ.app⟩, ?_, l⟩⟩⟩
  exact ⟨eF, en, fun f g => δ.natural f g, a, fun Z => ⟨_, u Z⟩⟩

@[instance_reducible] def seatRank : ∀ i, Length (payload V P i) ℝ
  | none => S.dim
  | some u => R.rp u

@[instance_reducible] def purse : Loft w V P → Ink :=
  stamp (openP w) grade (fun i => seatRank R S i)

abbrev spots (f : ∀ u b, M u b → ℝ) :=
  stamp (P := spotted M) (openM w) Spot.u (fun s => f s.u s.b)

abbrev bill :=
  stampBill (P := spotted M) (openM w) Spot.u (fun s => R.rm s.u s.b) (fun s => R.belt s.u s.b)

abbrev note :=
  stampRead (P := spotted M) (openM w) Spot.u (fun s => R.read s.u s.b)

lemma purse_span : Span (purse R S w) :=
  stamp.span _ _ (seatRank R S)

abbrev seat (w u) := openP w (some u)

variable {w}

lemma seat_of {s} (a : openM w s) : seat w s.u :=
  ⟨⟨_,s.mem⟩,a⟩

lemma seat.add {u v z} (a : seat w u) (b : seat w v) (p : PCut u v z) : seat w z :=
  ⟨p.pos, fun _ h => (p.mem.mp h).elim (fun x => a.2 x) (fun x => b.2 x)⟩

lemma seat.spot {u s z} (a : seat w u) (b : openM w s) (p : PCut u s.u z) :
    openM w (s.add p) :=
  (a.add (seat_of b) p).2

lemma seat.dead {u v} (a : seat w u) (b : seat w v) (h : ¬ ∃ z, PCut u v z) (x y) :
    conv (spike u x) (spike v y) = 0 :=
  spike_conv_dead (fun z p => h ⟨z,p,a.1,b.1⟩) x y

private lemma purse_seat {i} (h : openP w i) (X) :
    purse R S w (mark _ _ i X) = spike (grade i) (seatRank R S i X) :=
  stamp.mark_value _ (fun i => (length_counts (seatRank R S i)).tally) h X

lemma purse_post {u} (a : seat w u) (X) :
    purse R S w (post w V P u X) = spike u (R.rp u X) :=
  purse_seat R S a X

lemma purse_point (w) : purse R S w (point w P S) = spike ∅ 1 :=
  (purse_seat R S (show openP w none from trivial) S.one).trans
    (congrArg (spike ∅) S.dim_one)

variable {g : ∀ u b, M u b → ℝ}

omit [∀ u b, Abel (M u b)] in
lemma spots_dock (t : ∀ u b, Tally (g u b)) {s} (a : openM w s) (X) :
    spots w g (dock w M s X) = spike s.u (g s.u s.b X) :=
  stamp.mark_value (P := spotted M) _ (fun _ => t _ _) a X

omit [∀ u b, Abel (M u b)] in
lemma spots_tally (w) (t : ∀ u b, Tally (g u b)) : Tally (spots w g) :=
  stamp.tally (P := spotted M) _ _ (fun _ => t _ _)

lemma rank_dock {s} (a : openM w s) (X) :
    (bill R w).rank (dock w M s X) = spike s.u (R.rm _ _ X) :=
  spots_dock (g := fun u b => R.rm u b) (fun _ _ => (length_counts _).tally) a X

variable {R} (v : R.Valid)

section
include v

lemma bill_valid (w) : (bill R w).Valid :=
  stampBill.valid (P := spotted M) _ _ (fun _ => v.belt_ok _ _) (fun _ => v.tame _ _)

lemma deg_dock {s} (a : openM w s) (X) :
    (bill R w).deg (dock w M s X) = spike s.u ((R.belt _ _).deg X) :=
  spots_dock (g := fun u b => (R.belt u b).deg)
    (fun _ _ => (v.belt_ok _ _).adds.counts.tally) a X

lemma mass_dock {s} (a : openM w s) (X) :
    (bill R w).mass (dock w M s X) = spike s.u ((R.belt _ _).mass X) :=
  spots_dock (g := fun u b => (R.belt u b).mass)
    (fun _ _ => (v.belt_ok _ _).tally) a X

lemma on_dock {s : Spot} {d t X} (x : (R.belt s.u s.b).on d t X) :
    (bill R w).on d t (dock w M s X) :=
  stampBill.insert (P := spotted M) _ _ (fun _ => v.belt_ok _ _) x

variable {f k} (h : U.Good f k)
include h

lemma note_dock {s} (a : openM w s) (X) :
    note R w f (dock w M s X) = spike s.u (R.read _ _ f X) :=
  spots_dock (g := fun u b => R.read u b f)
    (fun _ _ => (v.read_adds _ _ h).counts.tally) a X

lemma note_counts (w) : Counts (note R w f) :=
  stamp.counts (P := spotted M) (openM w) Spot.u
    (f := fun _ => R.read _ _ f) (fun _ => (v.read_adds _ _ h).counts)

lemma note_bound (X) : |note R w f X| ≤ k • (bill R w).mass X :=
  stamp.abs_le_smul (P := spotted M) (openM w) Spot.u
    (f := fun _ => R.read _ _ f) (f' := fun _ => (R.belt _ _).mass)
    (fun _ => v.read_bound _ _ h) X

end

section

variable (w P M)

@[instance_reducible] def loAtoms : Option (Σ i : Subtype (seat w), P i) → Loft w V P
  | none => point w P S
  | some ⟨i,X⟩ => post w V P i X

abbrev deAtoms (x : Σ i : Subtype (openM w), spotted M i) : Deck w M :=
  dock w M x.1 x.2

omit [∀ u, Abel (P u)] in
lemma lo_gen : Generates (loAtoms P S w) := by
  intro p a h X
  apply mark.build a
  rintro ⟨(_|u),q⟩
  · exact S.gen _ (a.af (loftV w V P)) (fun _ => h none) _
  · exact h (some ⟨⟨u,q⟩,_⟩)

omit [∀ u b, Abel (M u b)] in
lemma de_gen : Generates (deAtoms M w) := by
  intro p a h X
  apply mark.build a
  exact fun i => h ⟨i,_⟩

end

end OAI.NumberTheory.Langlands.Fock.Floor
