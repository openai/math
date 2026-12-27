module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CalcCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Baskets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Build
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Scan
open P2 SharedCat Log _root_.CategoryTheory CategoryTheory Limits Filter

variable {R : Realization} [R.World]
variable {α I : Type} [Finite I] [LinearOrder I]
    {a : Budget α} {A : α → AxBlock ℝ I}
variable {X : Room R A (.ord a I)} {Y : ∀ s : Sonde R a A, s.Room}
variable {p : OTb a I → Prop}

/-- Rigs on some twists. -/
structure Net (p : OTb a I → Prop) (Y : ∀ s : Sonde R a A, s.Room) where
  rig (d) (hd : p d) : Rig (saw R a A) (shelf (.ord a I) Y d)
  represented (d) (hd : p d) : (rig d hd).Represented
  conc (s : Sonde R a A) (d) (hd : p d) : Concentrated (Y s) (s.tw (.ord a I) d)
  pm (s : Sonde R a A) : IsPMat s.sense.rays (Y s)
  lift {d e} (hd : p d) (he : p e) (l : d ≤ e) :
    (rig d hd).Lift (rig e he) (up _ _ l)

namespace Net

variable (N : Net p Y)
variable {d e : Subtype p}

abbrev dot (d : Subtype p) := N.rig d d.property

lemma dot_repr (d : Subtype p) : (N.dot d).Represented := N.represented ..

lemma ap_injective (d e) : Function.Injective ((N.dot d).ap (N.dot e)) :=
  (N.dot_repr d).ap_injective (N.dot_repr e)

/-- The diagram of high sections, in Obj coefficients. -/
@[instance_reducible]
def V : Subtype p ⥤ Obj (House R a A) where
  obj d := (N.dot d).rep
  map {d e} f := (N.lift d.property e.property f.le).pick
  map_id d := N.ap_injective d d (by
    rw [Rig.Lift.ap_pick, Rig.ap_id]
    exact funext fun _ => CategoryTheory.Functor.map_id ..)
  map_comp {d e k} f g := N.ap_injective d k (by
    rw [Rig.Lift.ap_pick, Rig.ap_comp _ (N.dot e), Rig.Lift.ap_pick, Rig.Lift.ap_pick, up_up])

lemma ap_V (f : d ⟶ e) :
    (N.dot d).ap (N.dot e) (N.V.map f) =
      up _ _ (show d.val ≤ e.val from f.le) :=
  Rig.Lift.ap_pick _

/-- High sections in ground category. -/
def ground : Subtype p ⥤ House R a A :=
  CategoryTheory.Functor.essImage.liftFunctor N.V (reps _) N.dot_repr

def groundIso : N.ground ⋙ reps _ ≅ N.V :=
  CategoryTheory.Functor.essImage.liftFunctorCompIso ..

/-- Dot identification realized by a section iso. -/
structure Exhibits (S : Scan (.ord a I) X Y) : Prop where
  conc (x) (h : p x) : Concentrated X x
  matchDots (x) (h : p x) : (S.rig x).LIso (N.rig x h) (.refl _)
  outputs : Outputs N.V (RΓ X)

variable {N}

theorem exhibits_of_outputs (hp : ∀ᶠ d in (Dial.ord a I).rays.high, p d)
    (sh : (Dial.ord a I).rays.IsSheaf X) (o : Outputs N.V (RΓ X)) :
    ∃ S : Scan (.ord a I) X Y, N.Exhibits S := by
  let e (x) (h : p x) : (Γ X).obj x ≅ (N.rig x h).rep := o.Γiso.app ⟨x,h⟩
  have en {x y} (hx : p x) (hy : p y) (l : x ≤ y) :
      (Γ X).map (homOfLE l) ≫ (e y hy).hom =
        (e x hx).hom ≫ N.V.map (homOfLE (show (⟨x,hx⟩ : Subtype p) ≤ ⟨y,hy⟩ from l)) :=
    o.Γiso.hom.naturality (homOfLE (show (⟨x,hx⟩ : Subtype p) ≤ ⟨y,hy⟩ from l))
  have pm : IsPMat (Dial.ord a I).rays X :=
    ⟨sh, o.high hp, hp.mono fun x h => by
      obtain ⟨z, ⟨i⟩⟩ := N.represented x h
      exact ⟨z, ⟨i ≪≫ (e x h).symm⟩⟩⟩
  let aIso (x) (h : p x) :
      (saw R a A).obj ((Γ X).obj x) ≅ shelf (.ord a I) Y x :=
    (saw ..).mapIso (e x h) ≪≫ (N.rig x h).iso
  have nat {x y} (hx : p x) (hy : p y) (l : x ≤ y) :
      (saw ..).map ((Γ X).map (homOfLE l)) ≫ (aIso y hy).hom =
        (aIso x hx).hom ≫ up _ _ l := by
    simp only [aIso, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Functor.map_comp_assoc, en hx hy, Functor.map_comp_assoc, Category.assoc]
    congr 1
    exact (Rig.ap_eq_iff ..).mp (N.ap_V _)
  let seed (s : Sonde R a A) : Txn.Seed (Obj.change s.change) (s.tw (.ord a I)) (Dial.ord a I).rays
      s.sense.rays X (Y s) :=
    { p := p
      hp := hp
      rays := s.rays_tw _
      weakX := sh.toIsWeak
      weakY := (N.pm s).toIsWeak
      highX := pm.conc_high
      conc := N.conc s _
      app := fun h => (Pi.eval _ s).mapIso (aIso _ h)
      naturality := fun hx hy l => congrFun (nat hx hy l) s }
  choose test good using fun s => Txn.extendable (seed s)
  let S : Scan (.ord a I) X Y := ⟨pm, N.pm, test⟩
  refine ⟨S, o.conc, fun x h => Rig.LIso.of_iso (e x h) ?_, o⟩
  rw [Rig.ap_eq_iff, Iso.refl_hom, Category.comp_id]
  exact funext fun s => congrArg Iso.hom (good s h).symm

open scoped Cut in
lemma construct (tp : (Dial.ord a I).rays.Tail p) (sq : (Dial.ord a I).rays.Squares N.V) :
    ∃ (X : Room R A (.ord a I)) (S : Scan (.ord a I) X Y), N.Exhibits S := by
  obtain ⟨X, sh, o⟩ := sq.exists_outputs tp
  exact ⟨X, exhibits_of_outputs tp.high sh o⟩

variable {β : Type} {b : Budget β} {r : β → α} {le : (a.comp r).LinLe b}
variable {Z : Room R (A ∘ r) (.ord b I)}
variable {H : Scan (.ord b I) Z (fun t => Y (t.over a A r))}
variable {S : Scan (.ord a I) X Y}

/-- The net matches another scan after reindexing. -/
structure Meets (N : Net p Y) (le : (a.comp r).LinLe b)
    (H : Scan (.ord b I) Z (fun t => Y (t.over a A r))) : Prop where
  conc (x) (h : p x) : Concentrated Z (Twist.reindexMap r le.lin x)
  dots (x) (h : p x) :
    ((N.rig x h).pull r le.le).LIso (H.rig (Twist.reindexMap r le.lin x)) (.refl _)

lemma Meets.pulls (m : N.Meets le H) (hp : ∀ᶠ x in (Dial.ord a I).rays.high, p x)
    (ex : N.Exhibits S) :
    S.Pulls r le H :=
  .of_high (hp.mono m.conc)
    (hp.mono fun x h => ((ex.matchDots x h).pull r le.le).same_trans (m.dots x h))

lemma Meets.iso (m : N.Meets le H) :
    Nonempty (N.V ⋙ Obj.change (House.pull A r le.le) ≅
      includePred p ⋙ (Twist.reindexMap r le.lin).functor ⋙ Γ Z) := by
  choose e he using fun d : Subtype p => (m.dots d d.property).iso
    ((N.dot_repr d).pull r le.le) (H.repr (m.conc d d.property))
  refine ⟨NatIso.ofComponents e (fun {d k} f => ?_)⟩
  exact Rig.of_ap_square
    (((N.dot_repr d).pull r le.le).ap_injective (H.repr (m.conc k k.property)))
    ((Rig.ap_pull (u := N.dot d) (v := N.dot k) r le.le (N.V.map f)).trans
      (congrArg _ (N.ap_V f)))
    (he k) (he d)
    (H.ap_up ((Twist.reindexMap r le.lin).monotone (show d.val ≤ k.val from f.le)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end Net
end BSD.P4.Scan
end

/-!
# Vector compatibility under reduction

A rig has tone e if its implicit transition between two precisions
agrees with e, tested on vectors. This exactly matches the
requirement on a scan upon taking wires.

In particular tone inherits along mono arrows.
-/

@[expose] public noncomputable section

namespace BSD.P4
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {α I : Type} {b : Budget α}
variable {R : Realization} [R.World] {B : α → AxBlock ℝ I}
variable {X Y : Seen R b B}

namespace Sonde
variable (s : Sonde R b B) {n : ℕ} (hn : n ≤ s.n)

abbrev dialDown := Obj.change (s.sense.redOver hn)

abbrev Drop (X : Seen R b B) :=
  (s.dialDown hn).obj (X s) ≅ X (s.power n)

end Sonde

variable {s : Sonde R b B} {n : ℕ} {hn : n ≤ s.n}

namespace Sonde.Drop

/-- Compatibility from the two views of an arrow. -/
def Square (e : s.Drop hn X) (d : s.Drop hn Y) (f : X ⟶ Y) : Prop :=
  (s.dialDown hn).map (f s) ≫ d.hom = e.hom ≫ f (s.power n)

def lower (e : s.Drop hn X) (x : Vec (X s)) : Vec (X (s.power n)) :=
  (Vec.push (s.dialDown hn) x).ap e.hom

variable {e : s.Drop hn X}

lemma Square.lower_ap {d : s.Drop hn Y} {f} (h : e.Square d f) (x : Vec (X s)) :
    d.lower (x.ap (f s)) = (e.lower x).ap (f (s.power n)) := by
  rw [lower, ← Vec.push_ap, ← Vec.ap_comp]
  unfold Square at h
  rw [h, Vec.ap_comp]
  rfl

end Sonde.Drop

namespace Rig

def Tone (u : Rig (saw R b B) X) (e : s.Drop hn X) : Prop :=
  ∀ x, e.lower (u.flash s x) = u.flash (s.power n) x

variable {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y}
variable {e : s.Drop hn X} {d : s.Drop hn Y}

lemma Tone.of_mono {f} (h : v.Tone d) (hf : u.Lift v f) (sq : e.Square d f)
    (m : Mono (f (s.power n))) :
    u.Tone e := by
  obtain ⟨g,rfl⟩ := hf
  intro x
  apply Vec.ap_injective (u.ap v g (s.power n))
  rw [← sq.lower_ap, flash_ap, flash_ap, h]

lemma Tone.same {w : Rig (saw R b B) X} (h : w.Tone e) (k : u.Same w) :
    u.Tone e := by
  apply Tone.of_mono (f := 𝟙 X) h k.hom
  · exact (show (s.dialDown hn).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _ by simp)
  · exact inferInstanceAs (Mono (𝟙 (X _)))

end Rig

namespace Scan

open Filter

variable [Finite I] [LinearOrder I] {T : Type} [AddCommGroup T] [PartialOrder T]
    [IsOrderedAddMonoid T] {D : Dial b I T}
    {U : Room R B D} {V : ∀ s : Sonde R b B, s.Room}
    {S : Scan D U V}
variable {g : Txn (s.dialDown hn) (.id _) (V s) (V (s.power n))}

abbrev shelfDrop (g : Txn (s.dialDown hn) (.id _) (V s) (V (s.power n))) (d : T) :
    s.Drop hn (shelf D V d) :=
  g.app (s.tw D d)

lemma Red.tone (h : S.Red s hn g) (d : T) :
    (S.rig d).Tone (shelfDrop g d) :=
  fun x => Pt.mk_eq_mk.mp (h.pt ⟨d,x⟩).symm

lemma Red.of_tone (h : ∀ᶠ d in D.rays.high, (S.rig d).Tone (shelfDrop g d)) :
    S.Red s hn g :=
  .of_high (h.mono fun _ t x => Pt.mk_eq_mk.mpr (t x).symm)

end Scan
end BSD.P4

end
end OAI.NumberTheory.BirchSwinnertonDyer
