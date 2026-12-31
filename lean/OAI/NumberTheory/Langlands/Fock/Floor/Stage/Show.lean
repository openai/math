module

public import OAI.NumberTheory.Langlands.Fock.Floor.Stage

/-!
Convolution formulas at a finite stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fock.Floor.Stage

open CategoryTheory.Langlands

open scoped Ac

variable {E D : Ac.{0}} [Abel E] [Abel D] {σ : Type} {U : Duo E D σ}
  {V : Ac.{0}} [Abel V] [QLinear V]
  {P : Grade → Ac.{0}} {M : Grade → ℕ → Ac.{0}}
  [∀ u, Abel (P u)] [∀ u b, Abel (M u b)]

variable {w : Grade} {R : Rack P M U} {S : Scalars V} [Tensor (Loft w V P)]
  (d : Stage R S w)

include d

lemma unit : purse R S w (tUnit (Loft w V P)) = spike ∅ 1 := by
  rw [d.eq, purse_point]

variable (v : R.Valid)
include v

private lemma prodPost {u z} (a : seat w u) (b : seat w z) (X Y) :
    purse R S w (post w V P u X ⊗ₒ post w V P z Y) =
      conv (purse R S w (post w V P u X)) (purse R S w (post w V P z Y)) := by
  have T := (purse_span R S w).tally
  rw [purse_post _ _ a, purse_post _ _ b]
  by_cases h : ∃ y, PCut u z y
  · obtain ⟨y,p⟩ := h
    let e : IsoA (post w V P u X ⊗ₒ post w V P z Y)
        (post w V P y (R.prod p X Y)) := (d.shell.fit p).app X Y
    rw [T.iso e, purse_post _ _ (a.add b p), spike_conv p.toCut, v.rp_prod]
  rw [a.dead b h]
  apply T.isZero
  by_contra n
  exact h (d.shell.live n)

lemma prod (X Y) : purse R S w (X ⊗ₒ Y) = conv (purse R S w X) (purse R S w Y) := by
  have T := (purse_span R S w).tally
  refine detect_conv (w := false) (lo_gen P S w) (lo_gen P S w) (tensorBi _) T T T ?_ X Y
  have l (Y) : purse R S w (point w P S ⊗ₒ Y) =
      conv (purse R S w (point w P S)) (purse R S w Y) := by
    rw [← d.eq, T.iso (tLUnit Y), d.unit, spike_conv_one]
  have r (X) : purse R S w (X ⊗ₒ point w P S) =
      conv (purse R S w X) (purse R S w (point w P S)) := by
    rw [← d.eq, T.iso (tRUnit X), d.unit, conv_spike_one]
  rintro (_ | ⟨⟨u,a⟩,x⟩)
  · exact fun _ => l _
  rintro (_ | ⟨⟨z,b⟩,y⟩)
  · exact r _
  exact prodPost d v a b x y

lemma see (Y) : purse R S w (d.W.see Y) = (bill R w).rank Y := by
  have T := (purse_span R S w).tally
  refine de_gen M w _ ((T.af _).eq (bill_valid v w).span.tally) ?_ Y
  rintro ⟨⟨s,a⟩,X⟩
  change purse R S w (d.W.see (dock w M s X)) = (bill R w).rank (dock w M s X)
  let e : IsoA (d.W.see (dock w M s X)) (post w V P _ (R.see s.mem X)) := (d.dress.see s).app X
  rw [T.iso e, purse_post _ _ (seat_of a), v.rp_see, rank_dock _ a]

omit v in
private lemma act {weak} (f : ∀ u b, M u b → ℝ) (t : ∀ u b, Tally (f u b))
    (ok : ∀ {u} {s : Spot} {z} (p : PCut u s.u z) X Y,
      Check weak (f _ _ (R.act p s.mem X Y)) (R.rp u X * f s.u s.b Y)) (X Y) :
    Check weak (spots w f (d.W.act X Y)) (conv (purse R S w X) (spots w f Y)) := by
  have T := spots_tally w t
  refine detect_conv (lo_gen P S w) (de_gen M w) d.W.act T (purse_span R S w).tally T ?_ X Y
  rintro (_ | ⟨⟨u,a⟩,x⟩)
  · intro i
    obtain ⟨e,_⟩ := d.good.unit (deAtoms M w i)
    simp only [loAtoms]
    rw [← d.eq, T.iso e, d.unit, spike_conv_one]
    exact .refl _
  rintro ⟨⟨s,b⟩,y⟩
  simp only [loAtoms, deAtoms]
  rw [purse_post _ _ a, spots_dock t b]
  by_cases h : ∃ z, PCut u s.u z
  · obtain ⟨z,p⟩ := h
    let e : IsoA (d.W.act (post w V P u x) (dock w M s y))
        (dock w M (s.add p) (R.act p s.mem x y)) := (d.dress.fit p).app x y
    erw [T.iso e, spots_dock t (a.spot b p), spike_conv p.toCut]
    exact (ok p x y).spike z
  have q : IsZeroA (d.W.act (post w V P u x) (dock w M s y)) := by
    by_contra n; exact h (d.dress.live n)
  rw [a.dead (seat_of b) h, T.isZero q]
  exact .refl _

private lemma on (X) {s t Y} (h : (bill R w).on s t Y) :
    (bill R w).on s t (d.W.act X Y) := by
  have c := (bill_valid v w).closed s t
  refine lo_gen P S w _ (c.af (d.W.act.right Y)) ?_ X
  rintro (_ | ⟨⟨u,_⟩,x⟩)
  · obtain ⟨e,_⟩ := d.good.unit Y
    change (bill R w).on s t (d.W.act (point w P S) Y)
    rw [← d.eq]
    exact c.iso e h
  have k : ∀ i : Subtype (openM w), (R.belt _ _).on s t (Y i) :=
    (stampBill.on _ _ _ _ _).mp h
  refine mark.build (c.af (d.W.act.left (post w V P u x))) Y (fun i => ?_)
  by_cases q : IsZeroA (d.W.act (post w V P u x) (dock w M i (Y i)))
  · exact c.isZero q
  obtain ⟨z,p⟩ := d.dress.live q
  exact c.iso ((d.dress.fit p).app x (Y i))
    (on_dock v (s := i.val.add p) ((v.scales p i.val.mem x).on (k i)))

@[instance_reducible] def showData : Projection (Loft w V P) (Deck w M) σ :=
  ⟨d.W, purse R S w, bill R w, note R w⟩

lemma valid : d.showData.Valid U where
  good := d.good
  span := purse_span R S w
  bill := bill_valid v w
  unit := d.unit
  prod := d.prod v
  see := d.see v
  deg X Y := act d (weak := false) (fun u b => (R.belt u b).deg)
    (fun _ _ => (v.belt_ok _ _).adds.counts.tally)
    (fun p x y => (v.scales p _ x).deg y) X Y
  mass X Y := act d (weak := true) (fun u b => (R.belt u b).mass)
    (fun _ _ => (v.belt_ok _ _).tally)
    (fun p x y => (v.scales p _ x).mass_le y) X Y
  hi X _ _ := on d v X (s := .hi)
  lo X _ _ := on d v X (s := .lo)
  adds h := note_counts v h w
  bound h := note_bound v h
  act {f _} h X Y := act d (weak := false) (fun u b => R.read u b f)
    (fun _ _ => (v.read_adds _ _ h).counts.tally)
    (fun p x y => v.read_act p _ h x y) X Y

end OAI.NumberTheory.Langlands.Fock.Floor.Stage
