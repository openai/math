module

public import OAI.NumberTheory.Langlands.BlochKato.Least.Delivery
public import OAI.NumberTheory.Langlands.BlochKato.Least.RepFerry
public import OAI.NumberTheory.Langlands.BlochKato.Embedded
import OAI.NumberTheory.Langlands.EN.Tables

/-!
# Expansion into replica

Instantiate Delivery on the replica. Lifted tank entries, both single and twin receipts,
and local itineraries by projecting meets through a bridge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN ALab GaloisReciprocity.Passive Filter Topology

/-!
## Sensor family transport
-/

namespace Least.Ferry

open GaloisReciprocity

variable {p ℓ m : ℕ} {T : ℝ} {G H : Geo finiteKit}
  {q : Passive.Family G} (h : FamilyOK p ℓ m T q)
  {A Y Z : ALab finiteKit}

include h

theorem emit_map (hy : Killed (ℓ^m) Y) (hz : Killed (ℓ^m) Z) (f : Y.Hom Z) :
    Emit Z f.toMap (q Y) (q Z) := by
  let e : (Y.prod Z) ≃+ (Y.prod Z) :=
    ⟨(shear Z f.toMap).toEquiv, fun x y => Prod.ext rfl <| by
      change x.2+y.2 + f (x.1+y.1) = (x.2 + f x.1) + (y.2 + f y.1)
      rw [map_add, add_add_add_comm]⟩
  rw [Emit,← h.prod hy hz]
  exact h.iso e (hy.prod hz)

omit h in
def fuelEm (hh : FamilyOK p ℓ m T q) (ha : Killed (ℓ^m) A) : Em G A :=
  ⟨q A,⟨_,_,hh.caps ha⟩,hh.emits ha⟩

variable [EmCore H] {F : Ferry G H} {d : ℝ} (hs : F.Like d)

include hs

theorem fuel_grade (ha : Killed (ℓ^m) A) (f : Flag Y A Z) :
    f.ker (F.lift (q A)) = F.lift (q Y) ∧
    f.quot (F.lift (q A)) = F.lift (q Z) := by
  have hy := ha.of_injective f.i.addHom f.injective
  have hz := ha.of_surjective f.p.addHom f.surjective
  have e := hs.grade_of_emit f (fuelEm h ha) (fuelEm h hy) (fuelEm h hz)
    (h.ker f ha) (h.quot f ha)
    (emit_map h hy ha f.i) (emit_map h ha hz f.p)
  exact ⟨congrArg Em.state e.1, congrArg Em.state e.2⟩

theorem fuel_shell (ha : Killed (ℓ^m) A) : ShellCaps ℓ T A (F.lift (q A)) := by
  intro X x g hx
  have e : Killed (ℓ^m) X ∧ x = F.lift (q X) := by
    clear hx
    induction g with
    | here => exact ⟨ha,rfl⟩
    | ker _ f ih =>
      rcases ih with ⟨u,rfl⟩
      exact ⟨u.of_injective f.i.addHom f.injective,(fuel_grade h hs u f).1⟩
    | quot _ f ih =>
      rcases ih with ⟨u,rfl⟩
      exact ⟨u.of_surjective f.p.addHom f.surjective,(fuel_grade h hs u f).2⟩
  rw [e.2]
  exact F.caps (h.cap hx)

end Least.Ferry

/-!
## Expansion into replica. Lifting tank entries, receipts
for both single and twin tests, as well as local itineraries.
-/

namespace Least

variable [ReplicaAPI]
variable {ℓ k : ℕ} {Y Z : ALab finiteKit}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {R : Remote B X} {i : Bool}
  {V : R.Tank i} (h : V.Embedded)

def inclusion (p : B.Bad) := (h.shaped p).choose

variable (d : PosReal)

def grown : (R.repl d).Tank i where
  big p := replica d (V.big p)
  inlay p := ((inclusion h p).rep d).app
  project p := ((inclusion h p).rep d).project
  fuel p Y := (lower d _).lift (V.fuel p Y)

variable {T : ℝ} (stock : V.Stocked ℓ k T)

include stock in
theorem itineraries [FlipAPI] [EmHeatTheorem]
    (swap : ∀ p, Swap (R.H i p)) (hY : WordFree ℓ k Y) :
    Nonempty (Logbook (grown h d) ℓ k T Y) := by
  have main (p : B.Bad) :
      ∃ a : Path ℓ k T ((R.repl d).H i p) Y,
        a.Correct ((grown h d).inlay p) ((grown h d).project p)
          ((grown h d).fuel p Y) := by
    have : Split (replica d (V.big p)) := FlipAPI.replica_split (h.swap p)
    have : Split (replica d (R.H i p)) := FlipAPI.replica_split (swap p)
    have := control_finiteKit (replica d (V.big p))
    have := control_finiteKit (replica d (R.H i p))
    exact (upper d (inclusion h p) (swap p) (h.shaped p).choose_spec.1).path
      ((lower d _).em (Ferry.fuelEm (stock.ok p) (killed_free hY)))
      ((lower d _).caps ((stock.ok p).caps (killed_free hY)))
      (Ferry.fuel_shell (stock.ok p) (lower_like d _) (killed_free hY))
  choose a ok using main
  exact ⟨⟨a,ok⟩⟩

variable {d}

omit [ReplicaAPI] in
theorem up (p) (A) (x : State (R.H i p) A) : V.inlay p x = inclusion h p x :=
  (h.shaped p).choose_spec.2.1 A x

omit [ReplicaAPI] in
theorem down (p) (A) (x : State (V.big p) A) :
    V.project p x = (inclusion h p).project x :=
  (h.shaped p).choose_spec.2.2 A x

include stock in
theorem fuel (hY : WordFree ℓ k Y) (p) :
    RepTo (A := Y.lab) (G := V.big p) (d := d)
      (fun n => V.fuel p (many n Y)) ((grown h d).fuel p Y) := by
  refine tendsto_const_nhds.congr (fun n => Eq.symm ?_)
  induction n with
  | zero => rfl
  | succ n ih =>
    have hk := killed_free (free_many n hY)
    -- fuel repeat
    refine (congrArg (repEmbed (n := n+1) (A := Y.lab) d)
      ((stock.ok p).prod hk hk)).trans ?_
    exact (repEmbed_next d (n := n) (A := Y.lab) (V.fuel p (many n Y))).trans ih

include stock

theorem rep_solo (hY : WordFree ℓ k Y) :
    R.RepRefs (A := Y.lab)
      (fun n => R.fillSide i fun p => V.project p (V.fuel p (many n Y)))
      ((R.repl d).fillSide i fun p => (grown h d).project p ((grown h d).fuel p Y)) := by
  intro j p
  by_cases e : i = j
  · subst j
    simp_rw [Remote.fillSide_own, down h]
    exact (inclusion h p).repTo_project (fuel h stock hY p)
  · simpa [Remote.fillSide,e] using (repTo_zero d (R.H j p) Y.lab)

theorem rep_pair (hY : WordFree ℓ k Y) (Z : ALab finiteKit)
    {t : ℝ} (ht : 0 ≤ t)
    {u : ∀ n, R.Refs (rep n Y.lab)} {x}
    (hx : R.RepRefs (d := d) u x) :
    R.RepRefs (A := double (Y.prod Z).lab)
      (fun n => R.push (repack n Y Z)
        (V.returnTrip (many n Y) (many n Z) (backwash ((many n Y).prod (many n Z))) t
          (marker R (many n Z) (u n))))
      ((grown h d).returnTrip Y Z (backwash (Y.prod Z)) t (marker _ Z x)) := by
  intro j p
  by_cases e : i = j
  swap
  · simpa [Remote.push, Remote.Tank.returnTrip, Remote.fillSide,e]
      using (repTo_zero d (R.H j p) (double (Y.prod Z).lab))
  subst j
  simp only [Remote.push, Remote.Tank.returnTrip, Remote.fillSide_own,
    marker,Remote.tens,Pi.zero_apply,draft_eq,down h,up h,
    ← Geo.Embed.project_push]
  apply (inclusion h p).repTo_project
  apply rep_travel _ ht
  simp only [repack,push_trans,push_prod, ← Geo.Embed.map_push]
  exact ((inclusion h p).repTo_rep ((hx i p).tens (repTo_zero _ _ Z.lab))).tens
    ((fuel h stock hY p).tens (repTo_zero _ _ Z.lab))

end Least

/-!
## Two tests at the replica level, by passage
-/

namespace Least
variable [ReplicaAPI]

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {R : Remote B X} {i : Bool}
  {d : PosReal} {A : Lab finiteKit}

theorem exists_one_sided {x : (R.repl d).Refs A} (hx : (R.repl d).OneSide i x) :
    ∃ u, R.RepRefs u x ∧ ∀ n, R.OneSide i (u n) := by
  refine ⟨fun n => R.fillSide i fun p => repRealizer (x i p) n, ?_,fun n => one_fill _ _⟩
  intro j p
  have e : j = i ∨ j = (!i) := by cases j <;> cases i <;> simp
  rcases e with rfl | rfl
  · simp only [Remote.fillSide_own]
    exact repTo_realizer _
  · simp only [Remote.fillSide_off,hx p]
    exact repTo_zero ..

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B : Surface (C.G k)}
  {ℓ : Nat.Primes} {E : Engine B} {D : ℕ → C.Encoder ℓ} {r : ℕ → ℝ} {L : ℝ}
  {d : PosReal}

theorem replica_refuels (rel : Relabel E) (pay : E.Pays d)
    {i} {V : E.remote.Tank i} {T} (h : V.Embedded)
    (stock : V.Stocked ℓ.val k T) (hr : E.Refuels D r L V) :
    (E.repl d).Refuels D r L (grown h d) where
  single {Y Z} hy hz {N p} hp := by
    refine ge_of_tendsto' (rep_mask rel pay hp.slot (rep_solo h stock hy)) ?_
    intro n
    rw [← rep_face E d n]
    exact mul_le_mul_of_nonneg_left
      (hr.single (free_many n hy) (card_many n hz) (eligible_duplicate n hp)) (sq_nonneg _)
  twin {Y Z} hy hz {N p} hp {_} hx {t} ht := by
    obtain ⟨u,hu,hu'⟩ := exists_one_sided hx
    refine le_of_tendsto_of_tendsto' ((rep_mask rel pay hp.slot hu).add_const _)
      (rep_twin rel pay hp.slot (rep_pair h stock hy Z ht hu)) ?_
    intro n
    rw [← rep_face E d n, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (hr.twin (free_many n hy) (card_many n hz) (eligible_duplicate n hp) (hu' n) ht)
      (sq_nonneg _)

theorem replica_permit [FlipAPI] [EmHeatTheorem]
    (swap : ∀ i p, Swap (E.remote.H i p))
    (ra : ∀ i p A, rate (E.remote.H i p) A = rate E.X A)
    (rel : Relabel E) (pay : E.Pays d)
    (law : (E.repl d).YieldLaw (C.stencil k))
    (up : Upper (E.repl d) (C.stencil k)) (sm : Smooth (E.repl d) (C.stencil k))
    (pos : ∀ N, 0 < r N) (tanks : E.Tanks D r) :
    (E.repl d).Permit D r where
  toYieldLaw := law
  radius_pos := pos
  grants hk {L} hL {Y} hY := by
    have := E.remote.finite
    have core (i p) : EmCore ((E.repl d).remote.H i p) := by
      have := control_finiteKit (replica d (E.remote.H i p))
      have : Split (replica d (E.remote.H i p)) := FlipAPI.replica_split (swap i p)
      exact inferInstanceAs (EmCore (replica d (E.remote.H i p)))
    refine shipment law.toPayLaw ?_ up sm hY ?_
    · intro i p A
      change rate (replica d (E.remote.H i p)) A = rate (replica d E.X) A
      rw [rate_replica,rate_replica,ra]
    · intro i
      obtain ⟨T,hT,b,V,stock,hr,h⟩ := tanks hk _ hL i
      exact ⟨T,grown h d,(itineraries h d stock (swap i) hY).some,hT,b,
        replica_refuels rel pay h stock hr⟩

end Least


end OAI.NumberTheory.Langlands.BlochKato
