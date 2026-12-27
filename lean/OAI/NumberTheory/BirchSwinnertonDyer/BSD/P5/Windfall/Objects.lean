module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CatalogPort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep

/-!
# The ordinary growth and stacking comparisons
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I J K : Type} [Finite I] [LinearOrder I]
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {C : Context} {P : Primary} {a b : Budget α} {a' b' : Budget β}
variable {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
variable {x : I} {c : α → ℝ} {e : I ↪ K} {f : J ↪ K}
variable {w : α → Wrd I}


abbrev GuestRoom (C : Context) (a : Budget α) (B : α → AxBlock ℝ J) :=
  C.model.X a B (fun _ => 1)

/-- Freeze the spectator factor of a Day product. -/
structure Guest (C : Context) (a : Budget α) (B : α → AxBlock ℝ J) where
  ok : ∀ i, C.model.Allows (B i)
  d : OTb a J
  Y : House C.R a B
  read : RepAt (GuestRoom C a B) d Y
  conc : Concentrated (GuestRoom C a B) d
  wide : d.WideWith 0

namespace Guest
variable (g : Guest C a B)

include g in
lemma valid : C.model.Valid a B (fun _ => 1) := .one _ g.ok

def reindex (q : β → α) (m : (a.comp q).LinLe a') :
    Guest C a' (fun i => B (q i)) where
  ok i := g.ok (q i)
  d := g.d.reindex q m.lin
  Y := (House.pull B q m.le).obj g.Y
  read := g.read.viaTxn (C.model.reindex g.valid q m)
  conc := (C.model.reindex g.valid q m).conc g.conc
  wide := g.wide.reindex q m.lin

abbrev pull (q : β → α) := g.reindex q .rfl
abbrev ease := g.reindex id a.linLe_loose

end Guest

abbrev refit (w : α → Wrd I) (e : I ↪ K) := fun i => (w i).reaxis e

/-- Grow the model with new axes. Allows also a scale increase. -/
structure Stretch (C : Context) (A : α → AxBlock ℝ I) (D : α → AxBlock ℝ K)
    (e : I ↪ K) (a b : Budget α) : Prop where
  ok : ∀ i, C.model.Allows (D i)

  sub : ∀ i, (A i).Sub e (D i)
  rate : a.LinLe b

namespace Stretch
variable (s : Stretch C A D e a b)
omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K]

include s in
theorem reindex (q : β → α) (le : a'.LinLe b') :
    Stretch C (fun i => A (q i)) (fun i => D (q i)) e a' b' :=
  ⟨fun _ => s.ok _,fun _ => s.sub _,le⟩

include s in
lemma valid (hw : C.model.Valid a A w) : C.model.Valid b D (refit w e) :=
  (hw.reindex id s.rate).reaxis s.ok (fun _ => e)

abbrev F := House.grow (R := C.R) id s.rate.le (fun i => (s.sub i).subset)

abbrev τ := growTw C.R id s.rate e

abbrev txn (hw : C.model.Valid a A w) :
    Txn (Obj.change s.F) s.τ (C.model.X a A w) (C.model.X b D (refit w e)) :=
  C.model.grow hw id s.rate e s.sub s.ok

end Stretch

/-- Configuration to hitch a spectator to the active factor. -/
structure Hitch (C : Context) (A : α → AxBlock ℝ I) (B : α → AxBlock ℝ J)
    (D : α → AxBlock ℝ K) (e : I ↪ K) (f : J ↪ K) : Prop where
  ok : ∀ i, C.model.Allows (D i)
  h : ∀ i, (A i).Sub e (D i)
  k : ∀ i, (B i).Sub f (D i)
  sep : ∀ i, Disjoint (A i).s (B i).s

namespace Hitch
variable (t : Hitch C A B D e f) (g : Guest C a B)
section
omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
include t

theorem pull (q : β → α) : Hitch C (fun i => A (q i)) (fun i => B (q i)) (fun i => D (q i)) e f :=
  ⟨fun _ => t.ok _,fun _ => t.h _,fun _ => t.k _,fun _ => t.sep _⟩

lemma fork (i) : Forked (A i).s (B i).s (D i).s :=
  ⟨(t.h i).subset,(t.k i).subset,t.sep i⟩

lemma valid (hw : C.model.Valid a A w) : C.model.Valid a D (refit w e) :=
  hw.reaxis t.ok (fun _ => e)

abbrev pair (w : α → Wrd I) (e : I ↪ K) := fun i => refit w e i * 1

lemma pair_valid (hw : C.model.Valid a A w) : C.model.Valid a D (pair w e) :=
  (t.valid hw).mul (.one _ t.ok)
end

abbrev μ := House.tensor (R := C.R) (b := a) t.fork

abbrev F := t.μ.right g.Y

abbrev τ (_t : Hitch C A B D e f) (g : Guest C a B) := (joinTw C.R a e f).right g.d

variable (hw : C.model.Valid a A w)

abbrev weave : C.model.X a D (pair w e) ≅ C.model.X a D (refit w e) :=
  (C.model.station ..).weaveIso (t.pair_valid hw) (t.valid hw) (fun _ => .rUnit _)

abbrev stack : Stack t.μ.day (joinTw C.R a e f) (C.model.X a A w)
    (GuestRoom C a B) (C.model.X a D (pair w e)) :=
  C.model.stack hw g.valid e f t.h t.k t.sep t.ok

abbrev txn :
    Txn (Obj.change (t.F g)) (t.τ g) (C.model.X a A w) (C.model.X a D (refit w e)) :=
  ((t.stack g hw).rightRep g.read g.conc).trans (Txn.ofIso (t.weave hw))

end Hitch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
