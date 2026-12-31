module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Survey
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Fire
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.OpenTicket

/-!
# Dispatch from deep inputs

Build the relation of the finite ticket and send vectors
from the deep system.
- Vertex witness via reserve and ignition; then restrict.
- Edge witness by the mooring construction. Mutate (with pay)
  to cross at root.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G]
variable {I : Batch}

open _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
variable {p : Panel G} {S : Finset (Place ℚ)} {π : I.Blocks}
variable {E : Point} {U P X : Hull E I G} {D ι : Type}
variable {x x' y z : ℕ} {K : Set (HD I G)}
variable {l : Lantern U P X D ι} {c : Cable I G}
local notation "s" => c.fuse S x y z

variable {e : Seam G}

omit [Stabilizers G] [SecondCountableTopology G] [HasContact G] in
theorem base_site (p : Panel G) (room : Room x y z) :
    Outpost (I := I) p x y z ∅ ∅ :=
  ⟨room, .nil, by simp⟩

section
variable [PaletteAPI G] (p : Panel G)

theorem root_site (post : Postcard e)
    (ne : x' ≠ x) (left : Room x y z) (right : Room x' y z) :
    Outpost (I := I) p x' y z {x} (edge x' x e) :=
  let h := post.trial I p.P
  ⟨right, Fanout.singleton ne left.xy.symm h.flat h.familiar, by simp [left.xz.symm]⟩

theorem leaf_site (post : Postcard e)
    (ne : x' ≠ x) (left : Room x y z) (right : Room x' y z) :
    Outpost (I := I) p x y z {x'} (edge x' x e) :=
  edge_turn x' x e ▸ root_site p post.turn ne.symm right left

theorem site {active : ℕ → Prop} (room : ∀ i, active i → Room i y z)
    (star : Arc.Star active x K) :
    ∃ T, Outpost p x y z T K := by
  cases star with
  | vertex _ h => exact ⟨_, base_site _ (room _ h)⟩
  | root _ _ _ h g ne post =>
    obtain ⟨_, hp, rfl⟩ := post
    exact ⟨_, root_site _ hp ne (room _ g) (room _ h)⟩
  | leaf _ _ _ h g ne post =>
    obtain ⟨_, hp, rfl⟩ := post
    exact ⟨_, leaf_site _ hp ne (room _ g) (room _ h)⟩

end

private theorem pair_up {R M : Type} [Ring R] [AddCommGroup M] [PartialOrder M]
    [IsOrderedAddMonoid M] {A B : Node R M} {d d' : M}
    {u : (A.duet B).obj d} {v : (A.duet B).obj d'}
    (p : Lands (unit A) u.1 v.1) (q : Lands (unit B) u.2 v.2) :
    Lands (unit (A.duet B)) u v :=
  p.zip q rfl

section
omit [Stabilizers G] [SecondCountableTopology G] [HasContact G]
variable {R J : Type} [Ring R] {F : Fabric R (HD I G)} {H : HS I G}
local notation "h₀" => inspect S x z H

private theorem test_lands (t : Roll F MonoT) (u : Arc.Wharf F J S x K) (a b : ℝ) :
    Lands ((Path.cut F ((h₀).sub K) d1 ≫ₛ (h₀).atom t _ d1).pow J)
      u (Arc.test S t x z K H a b u) := by
  rw [Trip.atom, Trip.bar_eq _ _ ((h₀).added F K)]
  exact (((cut_runs ..).seq
    (op_runs _ _ (Arc.port_tax_le_float S x a b))).pow J).lands u

private theorem up_lands (u : Arc.Cell F J S x' x K) :
    Lands (unit (idx F K J)) u (Arc.wUp S x' x K u) :=
  Lands.slot _ (Arc.cellar_le ..)

private theorem move_lands [Fintype J] (v : Roll F J)
    (u : Arc.Cell F J S x' x (edge x' x e)) :
    Lands ((mail S x' x e).ride v (edge x' x e) d1)
      u (Arc.wMove S v x' x (HS.const I e) u) :=
  (mail_runs x' x e (Arc.cellar_tax_le S x' x)).lands u

end

variable [Fintype ι] [Fintype D] [DecidableEq D] [DecidableEq ι]
variable {active : ℕ → Prop} {α : Head X.F (Band D ι) S}

namespace Permit

theorem nonempty (r : Permit p S π y l) : S.Nonempty :=
  ⟨_, r.broad default⟩

variable [Fabric.ForestTheorem] [PaletteAPI G]

private theorem vertex_seed (r : Permit p S π y l)
    (h : SinglePort X.spin α x)
    (rich : c.Rich p) (room : Room x y z) :
    ∃ v : l.V ∅ (bay S x) d1, l.Seed s v ∧ v.2 = spray S α x := by
  -- Lift the deep input with extra reserve for ignition.
  have bank := ((sounding_basin r.ok r.nonempty x).bank (S := S)
    r.ok r.nat.xUse r.nat.xWin room.xz).pow rfl (Band D ι)
  rw [unit_pow] at bank
  obtain ⟨u, lock, dip⟩ := bank.lift (Lantern.single_lock (l := l) h)
  have due :
      basin S x - purse S z + 0 ≤ (bay S x - purse S z : HD I G) := by
    rw [add_zero]
    exact sub_le_sub (basin_le ..) le_rfl
  obtain ⟨w, raise⟩ := (unit (l.lane X ∅ d1)).land due u
  have start : Locks (l.spot X ∅ d1) w :=
    lock.forward raise rfl (by simp [Lantern.spot, Hull.clip])
  obtain ⟨v, seed, out⟩ := r.fire (base_site p room) rich
    (bay_chart room.xy) (bay_laid ..) w start
  exact ⟨_, seed, (raise.seq out).uniq (dip.seq (spray_lands α x))⟩

private theorem edge_pair (r : Permit p S π y l)
    (h : SinglePort X.spin α x') (j : RideOne l.vX α x x' (turn e))
    (rich : c.Rich p)
    (left : Room x y z) (right : Room x' y z)
    (post : Postcard e) (ne : x' ≠ x)
    {m : l.Bill (reward x')} (con : Contract p S π x' y m) :
    ∃ v : l.V (edge x' x e) (Arc.cellar S x' x) d1,
      l.Primed s m (portBoth S x' x - reward x') v ∧
        BothEnds l.vX (spray S α) x' x e v.2 := by
  -- Mooring ignites at the leaf with the bill cost subtracted,
  -- so there's room to pay later. Even that depth is affordable.
  have root : x' ∈ insert x ({x'} : Finset ℕ) := by simp
  have price : Chart p y (insert x {x'}) HB.wide
      (portBoth S x' x - reward x' : HD I G) :=
    ((low_chart right.xy root).neg.sub
      (low_chart left.xy (Finset.mem_insert_self ..))).sub
        ((reward_waged x').chart right.xy root)
  have fire := r.fire (leaf_site p post ne left right) rich price
    ((cellar_laid ..).sub (reward_laid _))
  obtain ⟨mon, f, rel⟩ := mail_relay S rfl r.nat.xUse post ne
  have bank := bank_reward r.ok r.nat.xUse r.nat.xWin right.xz r.nonempty con.epic
  obtain ⟨_, _, ready⟩ := r.ready
  exact ready.moor con.ok fire h j rfl rel mon
    (mail_ok S p post ne) (mail_ok S p post.turn ne.symm)
    (bank.pow rfl _) (due_base ..) (due_basin ..)
    (sub_add_cancel ..).le (Arc.cellar_le ..) (Arc.cellar_tax_le ..)

variable [HitchAPI G]

theorem vertex (r : Permit p S π y l)
    (room : ∀ i, active i → Room i y z) (rich : c.Rich p)
    (h : SinglePort X.spin α x) (hx : active x) :
    ∃ u : Arc.Wharf P.F (Band D ι) S x ∅,
      (∀ i, u i ∈ P.dot ∅ (bay S x) 1) ∧
      ∀ K, Arc.Star active x K →
        (inc K u, inc K (spray S α x)) ∈ survey p S π l y z x K := by
  obtain ⟨v, seed, snd⟩ := vertex_seed r h rich (room _ hx)
  refine ⟨v.1, fun i => (P.lock_iff _).mp ((locks_zip.mp seed.lock).1.coeff i), ?_⟩
  intro K star
  have origin := base_site (I := I) p (room _ hx)
  obtain ⟨_, o⟩ := site p room star
  rw [← snd]
  apply r.pass o rich
  exact seed.snip (r.fit origin rich.ok) (r.here origin.fan)
    (r.fit o rich.ok) (r.here o.fan)
    ((inc_lands K v.1).zip (inc_lands K v.2) rfl)

theorem on_edge (r : Permit p S π y l)
    (room : ∀ i, active i → Room i y z) (rich : c.Rich p)
    (h : SinglePort X.spin α x') (j : RideOne l.vX α x x' (turn e))
    (hx' : active x') (hx : active x)
    (ne : x' ≠ x) (post : Postcard e) :
    ∃ u : Arc.Cell P.F (Band D ι) S x' x (edge x' x e),
      (Arc.wMove S l.vP x' x (HS.const I e) u, inc _ (spray S α x')) ∈
        survey p S π l y z x' (edge x' x e) ∧
      (Arc.wUp S x' x _ u, inc _ (spray S α x)) ∈
        survey p S π l y z x (edge x' x e) := by
  have left := room _ hx
  have right := room _ hx'
  have leaf := leaf_site (I := I) p post ne left right
  obtain ⟨m, con⟩ := r.pays x'
  obtain ⟨v, primed, both⟩ := edge_pair r h j rich left right post ne con
  refine ⟨v.1, ?_, ?_⟩
  · obtain ⟨_, _, ready⟩ := r.ready
    obtain ⟨_, hop, rate⟩ := rich.hop post
    -- After the hop to the root we may have a broad generator;
    -- here being primed (paid bill) is critical.
    exact r.paid (root_site p post ne left right) hop.right rate con
      (primed.mutate (f := truck S x' x e) ready con.ok (mail_ok S p post ne) rfl (toll_two ..)
        (r.step hop ne left right rfl) (r.here leaf.fan) (due_tab ..)
        ((move_lands l.vP v.1).zip both.root rfl))
  · have seed := primed.seed (r.fit leaf rich.ok) (r.here leaf.fan)
      con.ok con.still
    exact r.pass leaf rich (seed.up (pair_up (up_lands v.1) both.leaf))

theorem sharp_ticket (r : Permit p S π y l)
    (room : ∀ i, active i → Room i y z) :
    ∃ q, Sharp p S π l.dock l.gP l.gX active y z q ∧
      Arc.OpenPass S active l.vP P.spin
        {ζ | OpenSurf S active X.spin ζ} (OpenEdge S l.vX X.spin) q := by
  refine ⟨survey p S π l y z, ?_, ?_⟩
  · intro x K star u v good H trial a b
    obtain ⟨_, o⟩ := site p room star
    exact r.test o good trial
      ((test_lands (H := H) (z := z) l.gP.t u a b).zip
        (test_lands (H := H) (z := z) l.gX.t v a b) rfl)
  · intro ζ deep
    obtain ⟨b, hb⟩ := PaletteAPI.sample I p.P
    obtain ⟨g, hg⟩ := PaletteAPI.noiseStrong I p.P
    have rich : Cable.Rich ⟨b, g, HB.cubeFee⟩ p := ⟨hb, hg, rfl⟩
    constructor
    · obtain ⟨α, rfl, h⟩ := deep
      exact fun x hx => vertex r room rich (h x hx) hx
    · rintro x' x a hx' hx ne _ ⟨α, _, post, rfl, rfl, h, j⟩
      exact on_edge r room rich h j hx' hx ne post

end Permit
end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
