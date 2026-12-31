module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.OnBoard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Updraft

/-!
Maker motion gives an authentic travel itinerary, under license laws.
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable {G : GGov g L}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable [Evaluators K] [Serre.Available.{0}]
variable {R : RGov g K L} {u : Traffic R G (loose g)} {S : Finset Nat.Primes} {q : Fuel}

variable {D : Depot L}
variable {n : ℕ} {x y : Parlor g} {i j : G.Pad mainU}

lemma Commuting.ends {f} (h : Commuting G D n x y i j f) :
    OpenPad G x i ∧ OpenPad G y j := by
  induction h with
  | entry _ _ e => exact ⟨e.src,e.dst⟩
  | trans _ _ a b => exact ⟨a.1,b.2⟩
  | symm _ a => exact a.symm

private lemma speed_road {f}
    (h : G.ByRoad D (g.district (loose g) _) n x y i j f) :
    i.tempo = j.tempo := by
  induction h with
  | inc _ _ _ t => exact t
  | trans _ _ a b => exact a.trans b
  | symm _ a => exact a.symm

variable [Theme.GrowLaw] (l : D.BasicLaw) (high : GUp G q (loose g)) (s : FullLicense G D)
include l high s

lemma commuting_road {f}
    (h : G.ByRoad D (g.district (loose g) _) n x y i j f)
    (t : j.tempo = mainTempo) :
    Commuting G D n x y i j f := by
  induction h with
  | inc a b e u => exact .entry a.pal b.pal (enters_full l high s a b e (u.trans t) t)
  | trans _ b k m => exact .trans (k ((speed_road b).trans t)) (m t)
  | symm a k => exact .symm (k ((speed_road a).symm.trans t))

lemma maker_board (t : Maker G) :
    OnBoard G D t.p t.j t.i (t.enter D) :=
  enters_hub l high s t.short t.core t.full t.core_speed t.speed

theorem legitimate (a : u.Open S) {t : Maker G} {η}
    (w : t.Legitimate D u η) (z : Fin g.n → ZF K g.ι) :
    Travels G D t.p t.j t.i (t.enter D) z
      (Maker.shift u (g.start z)) (η (g.start z)) := by
  have b := maker_board l high s t
  obtain ⟨_,⟨m,bm,h,road,rfl⟩,eq⟩ := w.motion _ (g.fixes_start z)
  have r := commuting_road l high s road t.speed
  exact ⟨b,t.short,w.iso _ (g.fixes_start z),_,r.ends.1,rfl,
    motion_air high a b.dst r.ends.1.allowed bm,h,r,eq⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
