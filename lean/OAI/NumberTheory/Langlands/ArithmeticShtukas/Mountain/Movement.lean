module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Bandpass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Rights

/-!
# Movement receipt

For uniformity, roads tabulate arrows on *all* faces and kits,
but we can use them on just one or two faces.
Full receipts use simultaneous returns, but the little receipts
they're built up from are for one task at a time.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo Filter _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {b : U.Branch V}
variable [Serre.Available.{0}] {σ : Shift c.years b d.years}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}

variable {t : Twin} {F : Face} {s : ℕ → ℕ} {m : S.Records} {n : T.Records}
    {k : Kit}
variable {π : (W.bind R).Reindex V}
    {G : Face} {z : Ridge T V} {r : Route G z} {p : Pack S U}

structure Road (c : Crew K S) (U : UFrame I) (m : S.Records)
    (d : Crew K T) (V : UFrame J) (n : T.Records) where
  arr (F : Face) (k : Kit) : (k.venue c U F m).C ⟶ (k.venue d V F n).C

structure Voyage (c : Crew K S) (U : UFrame I) (m : S.Records)
    (d : Crew K T) (π : (W.bind R).Reindex V) (n : T.Records) where
  arr (F : Face) (k : Kit) : (k.venue c U F m).C ⟶ (k.crowd d π F n).book.C

namespace Road

abbrev incl (c : Crew K S) (U : UFrame I) (m n) : Road c U m c U n :=
  ⟨fun F k => k.incl c U F m n⟩

abbrev back (c : Crew K S) (U : UFrame I) (m n) : Road c U n c U m :=
  ⟨fun F k => k.back c U F m n⟩

abbrev emit (σ : Shift c.years b d.years) (m n) : Road c U m d V n :=
  ⟨fun F k => k.emit σ F m n⟩

/-- Commutes with workspace growth. -/
def Thick (v : Road c U m d V n) (F : Face) : Prop :=
  ∀ k j : Kit, k.Edge j → CommSq (v.arr F k) (k.grow j c U F m) (k.grow j d V F n) (v.arr F j)

end Road

namespace Voyage

abbrev scan (d : Crew K T) (π : (W.bind R).Reindex V) (n) : Voyage d V n d π n :=
  ⟨fun F k => k.scan d π F n⟩

abbrev mail (d : Crew K T) (π : (W.bind R).Reindex V) (r : Route G z) (i) :
    Voyage d V (r.m i) d π z.data :=
  ⟨fun F k => k.mail d π r F i⟩

abbrev parcel (σ : Shift c.years b d.years) (π : (W.bind R).Reindex V) (r : Route G z) (m) :
    Voyage c U m d π z.data :=
  ⟨fun F k => k.parcel σ π r F m⟩

abbrev sendOff (σ : Shift c.years b d.years) (Q : T.Patch) (π : (W.bind R).Reindex V)
    (G : Face) (p : Ridge S U) (z : Ridge T V) :
    Voyage c U p.data d π z.data :=
  ⟨fun F k => k.sendOff σ Q π F G p z⟩

def Thick (v : Voyage c U m d π n) (F : Face) : Prop :=
  ∀ k j : Kit, k.Edge j → CommSq (v.arr F k) (k.grow j c U F m) (k.growBook j d π F n) (v.arr F j)

/-- Agree at fitted kits. -/
def Agree (v w : Voyage c U m d π n) (F : Face) : Prop :=
  ∀ k : Kit, k.Fits → v.arr F k = w.arr F k

lemma Thick.congr {v w : Voyage c U m d π n} (h : v.Thick F) (e : v.Agree w F) :
    w.Thick F := by
  intro k j u
  rw [← e k u.src, ← e j u.tgt]
  exact h k j u

section
variable {I' : Type} {S' : Theme I'} {U' : UFrame I'} {c' : Crew K S'} {m' : S'.Records}

abbrev via (a : Road c U m c' U' m') (v : Voyage c' U' m' d π n) :
    Voyage c U m d π n :=
  ⟨fun F k => a.arr F k ≫ v.arr F k⟩

lemma thick_via {a : Road c U m c' U' m'} {v : Voyage c' U' m' d π n}
    (ha : a.Thick F) (hv : v.Thick F) :
    (via a v).Thick F :=
  fun k j u => (ha k j u).horiz_comp (hv k j u)

end

lemma mail_up {i j} (l : Camp.Up i j) :
    mail d π r i = via (.incl d V (r.m i) (r.m j)) (mail d π r j) := by
  cases l <;> rfl

lemma mail_down {i j} (l : Camp.Down i j) :
    mail d π r j = via (.back d V (r.m i) (r.m j)) (mail d π r i) := by
  cases l <;> rfl

lemma direct [BareLaw] [Theme.GrowLaw] [CableKit] {y : Ridge S U} {q : Face → ℝ}
    {β : TempoBand U} {γ : TempoBand V} {P : S.Patch} {Q : T.Patch}
    (l : σ.Adjusts c.streets d.streets) (a : σ.Crossing β γ c.p d.p s P Q F G q)
    (e : r.Fits b β γ P Q σ.cable (y.pack G)) :
    (parcel σ π r y.data).Agree (sendOff σ Q π G y z) F :=
  fun _ h => h.direct l (bareLaw K _).toBasicLaw a e

end Voyage

abbrev RowGrants (Z : Type) (d : Crew K T) (π : (W.bind R).Reindex V) (n : T.Records) :=
  ∀ i, Grant Z (d.pull (π.piece i)).years (R i) (n.pull (π.piece i))

abbrev Bids (Z : Type) (c : Crew K S) (U : UFrame I) (m : S.Records) :=
  Task Z → Grant Z c.years U m

abbrev RowBids (Z : Type) (d : Crew K T) (π : (W.bind R).Reindex V) (n : T.Records) :=
  ∀ i, Bids Z (d.pull (π.piece i)) (R i) (n.pull (π.piece i))

variable {Z : Type} [GeneralizedBooleanAlgebra Z] [MintLaw]

namespace Thermo

abbrev pack (o : Thermo t) (k : Knapsack) (c : Crew K S)
    (U : UFrame I) (m : S.Records) (g : Bids Z c U m) :
    Parcel Z (k.X.dial c U o.X m) (k.Y.dial c U o.Y m) :=
  fun τ => o.gift (k.perch c U t m) (g τ) τ

/-- Across a single step, for every packing. -/
def Walk (o : Thermo t) (a : Road c U m d V n)
    (g : Grant Z c.years U m) (h : Grant Z d.years V n) (τ : Task Z) : Prop :=
  ∀ k : Knapsack, k.Sound →
    (o.gift (k.perch c U t m) g τ).Step
      (Z := k.next.X.dial d V o.X n)
      (o.gift (k.perch d V t n) h τ)
      (a.arr t.fx k.X) (a.arr t.fy k.Y) (k.X.grow k.next.X d V t.fx n)

/-- One sample (with possibly a change of tickets before sampling). -/
def Hop (o : Thermo t) (v : Voyage c U m d π n)
    (g : Grant Z c.years U m) (q : RowGrants Z d π n) (τ : Task Z) : Prop :=
  ∀ k : Knapsack, k.Sound →
    (o.gift (k.perch c U t m) g τ).Jump
      (Z := k.next.X.dial c U o.X m)
      (fun i => o.gift (k.perch (d.pull (π.piece i)) (R i) t (n.pull (π.piece i))) (q i) τ)
      (k.X.crowd d π t.fx n).bup (k.Y.crowd d π t.fy n).bup
      (v.arr t.fx k.X) (v.arr t.fy k.Y) (k.X.grow k.next.X c U t.fx m)

/-- Through many steps then a sample. The returns are simultaneous
over all tasks (but not over all knapsacks). -/
def Arrives (o : Thermo t) (v : Voyage c U m d π n) (D : Set (Task Z))
    (g : Bids Z c U m) (q : RowBids Z d π n) : Prop :=
  ∀ k : Knapsack, k.Sound →
    Returns D (fun i => o.pack k (d.pull (π.piece i)) (R i) (n.pull (π.piece i)) (q i))
      (k.X.crowd d π t.fx n).bup (k.Y.crowd d π t.fy n).bup
      (k.X.growBook k.next.X d π t.fx n)
      (o.pack k c U m g) (v.arr t.fx k.X) (v.arr t.fy k.Y)

variable {o : Thermo t} {D : Set (Task Z)}
    {g : Bids Z c U m} {q : RowBids Z d π n}

lemma arrives {v : Voyage c U m d π n} (h : v.Thick t.fx)
    (f : ∀ τ ∈ D, o.Hop v (g τ) (fun i => q i τ) τ) :
    o.Arrives v D g q :=
  fun k l => Returns.jump (fun τ b => f τ b k l) _ (h _ _ l.toFits.edge).w

lemma Arrives.congr {v w : Voyage c U m d π n} (f : o.Arrives v D g q)
    (x : v.Agree w t.fx) (y : v.Agree w t.fy) :
    o.Arrives w D g q := by
  intro k l
  rw [← x _ l.x, ← y _ l.y]
  exact f k l

section
variable {I' : Type} {S' : Theme I'} {U' : UFrame I'} {c' : Crew K S'} {m' : S'.Records}

lemma arrives_via {a : Road c U m c' U' m'} {v : Voyage c' U' m' d π n}
    (h : v.Thick t.fx) {g' : Bids Z c' U' m'}
    (f : ∀ τ ∈ D, o.Walk a (g τ) (g' τ) τ) (f' : o.Arrives v D g' q) :
    o.Arrives (.via a v) D g q :=
  fun k l => Returns.step _ _ _ _ (h _ _ l.toFits.edge).w (fun τ b => f τ b k l) (f' k l)

end

end Thermo

abbrev Stages (Z : Type) (d : Crew K T) (r : Route G z) :=
  ∀ i, Grant Z d.years V (r.m i)

namespace Thermo

structure Trail (o : Thermo t) (σ : Shift c.years b d.years)
    (π : (W.bind R).Reindex V) (r : Route G z)
    (g : Grant Z c.years U m) (u : Stages Z d r)
    (q : RowGrants Z d π z.data) (τ : Task Z) : Prop where
  emit : o.Walk (.emit σ m (r.m .w)) g (u .w) τ
  up {i j} : Camp.Up i j → o.Walk (.incl d V (r.m i) (r.m j)) (u i) (u j) τ
  down {i j} : Camp.Down i j → o.Walk (.back d V (r.m i) (r.m j)) (u j) (u i) τ
  scan : o.Hop (.scan d π z.data) (u .e) q τ

omit [GeneralizedBooleanAlgebra Z] [MintLaw] in
lemma nonempty_grant : Nonempty (Grant Z d.years V n) :=
  ⟨⟨fun _ _ _ => ⊥⟩, 0⟩

lemma arrives_parcel
    {o : Thermo t} {D : Set (Task Z)}
    {g : Bids Z c U m} {q : RowBids Z d π z.data}
    (h : ∀ i, (Voyage.mail d π r i).Thick t.fx)
    (e : ∀ τ ∈ D, ∃ u, o.Trail σ π r (g τ) u (fun i => q i τ) τ) :
    o.Arrives (.parcel σ π r m) D g q := by
  have extend τ : ∃ u, τ ∈ D → o.Trail σ π r (g τ) u (fun i => q i τ) τ := by
    by_cases b : τ ∈ D
    · exact (e τ b).imp fun _ w _ => w
    · exact ⟨fun _ => nonempty_grant.some, fun v => (b v).elim⟩
  choose u w using extend
  have mail : ∀ i, o.Arrives (.mail d π r i) D (fun τ => u τ i) q := by
    apply Camp.backward
    · exact arrives (h _) fun τ b => (w τ b).scan
    · intro i j l y
      rw [Voyage.mail_up l]
      exact arrives_via (h _) (fun τ b => (w τ b).up l) y
    · intro i j l y
      rw [Voyage.mail_down l]
      exact arrives_via (h _) (fun τ b => (w τ b).down l) y
  exact arrives_via (a := .emit σ m _) (h _) (fun τ b => (w τ b).emit) (mail .w)

end Thermo
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
