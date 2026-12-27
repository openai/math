module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Sensors jointly detect vectors

Even with only one prime per index.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]


namespace Sonde

def Hits (P : Sonde R b B → Prop) : Prop :=
  ∀ i : α, ∃ p, ∀ n, P ⟨i,p,n⟩

variable {P : Sonde R b B → Prop}

omit [R.World] in
lemma Hits.all : Hits (fun _ : Sonde R b B => True) :=
  fun _ => ⟨⟨2,Nat.prime_two⟩, fun _ => trivial⟩

omit [R.World] in
lemma Hits.fixed (p : Nat.Primes) : Hits (fun s : Sonde R b B => s.p = p) :=
  fun _ => ⟨p, fun _ => rfl⟩


set_option backward.isDefEq.respectTransparency false in
lemma Hits.jointly (h : Hits P) {X Y : House R b B} {f g : X ⟶ Y}
    (e : ∀ s, P s → s.change.map f = s.change.map g) :
    f = g := by
  apply VP.Hom.ext
  intro i
  obtain ⟨p,hp⟩ := h i
  have hi : (VP.evalOver i).map f = (VP.evalOver i).map g :=
    (R.refine p).jointly_point ((B i).map phy) (fun n => e ⟨i,p,n⟩ (hp n))
  exact congrArg (fun k => k.raw) hi


set_option backward.isDefEq.respectTransparency false in
lemma Hits.jointly_obj (h : Hits P) {X Y : Obj (House R b B)} {f g : X ⟶ Y}
    (hx : (reps _).essImage X) (hy : (reps _).essImage Y)
    (e : ∀ s, P s → (Obj.change s.change).map f = (Obj.change s.change).map g) :
    f = g := by
  obtain ⟨x,⟨i⟩⟩ := hx
  obtain ⟨y,⟨j⟩⟩ := hy
  obtain ⟨k,hk⟩ := (reps _).map_surjective (i.hom ≫ f ≫ j.inv)
  obtain ⟨l,hl⟩ := (reps _).map_surjective (i.hom ≫ g ≫ j.inv)
  rw [← cancel_mono j.inv, ← cancel_epi i.hom, ← hk, ← hl]
  congr 1
  apply h.jointly
  intro s hs
  apply (reps _).map_injective
  change (Obj.change s.change).map ((reps _).map k) = (Obj.change s.change).map ((reps _).map l)
  simp [hk,hl,e s hs]

lemma Hits.jointly_vec (h : Hits P) {X : Obj (House R b B)} {v w : Vec X}
    (hx : (reps _).essImage X)
    (e : ∀ s, P s → v.push (Obj.change s.change) = w.push (Obj.change s.change)) :
    v = w := by
  apply Vec.ext
  apply h.jointly_obj ⟨_,⟨.refl _⟩⟩ hx
  intro s hs
  simpa [Vec.hom_push] using congrArg Vec.hom (e s hs)

end Sonde


variable [Finite I] [LinearOrder I] {D : Dial b I T}

namespace Scan

variable {X : Room R B D} {Y : ∀ s : Sonde R b B, s.Room}
variable (S : Scan D X Y) {P : Sonde R b B → Prop} {x y : Pt X}

private lemma ext_mk_hits (hp : Sonde.Hits P)
    {d : T} {v w : Vec ((Γ X).obj d)}
    (hd : (reps _).essImage ((Γ X).obj d))
    (h : ∀ s, P s → (S.test s).pt ⟨d,v⟩ = (S.test s).pt ⟨d,w⟩) :
    (Pt.mk d v : Pt X) = ⟨d,w⟩ := by
  rw [Pt.mk_eq_mk]
  apply hp.jointly_vec hd
  intro s hs
  have k := Pt.mk_eq_mk.mp (h s hs)
  simpa [Txn.vec, ← Vec.ap_comp] using congrArg (Vec.ap ((S.test s).app d).inv) k

lemma le_pt_hits (hp : Sonde.Hits P) (deg : x.deg ≤ y.deg)
    (h : ∀ s, P s → (S.test s).pt x ≤ (S.test s).pt y) : x ≤ y := by
  apply (Pt.Flow.id D.rays).ge_of_high S.pm.toIsWeak deg
  filter_upwards [S.pm.repr_high] with d hd
  intro k
  have eq : x.raise (deg.trans k) = y.raise k :=
    S.ext_mk_hits hp hd fun s hs =>
      Pt.eq_of_common ((S.test s).pt_mono (x.le_raise (deg.trans k)))
        ((h s hs).trans ((S.test s).pt_mono (y.le_raise k))) rfl
  exact (x.le_raise _).trans eq.le


lemma ext_pt_hits (hp : Sonde.Hits P) (deg : x.deg = y.deg)
    (h : ∀ s, P s → (S.test s).pt x = (S.test s).pt y) : x = y :=
  Pt.eq_of_le (S.le_pt_hits hp deg.le (fun s hs => (h s hs).le)) deg

lemma le_pt (deg : x.deg ≤ y.deg)
    (h : ∀ s, (S.test s).pt x ≤ (S.test s).pt y) : x ≤ y :=
  S.le_pt_hits .all deg (fun s _ => h s)

lemma ext_pt (deg : x.deg = y.deg)
    (h : ∀ s, (S.test s).pt x = (S.test s).pt y) : x = y :=
  S.ext_pt_hits .all deg (fun s _ => h s)

variable {X' : Room R B D} {Y' : ∀ s : Sonde R b B, s.Room}
variable (S' : Scan D X' Y') {d : T}
include S S'

/-- Integral saturated arrows are determined by their action on vectors. -/
lemma sat_ext {f g : Sat X X' d} (h : ∀ x, f.pt x = g.pt x) : f = g :=
  Sat.ext_pt S.pm.toIsSheaf S'.pm.toIsSheaf S.pm.spannedHigh S'.pm.spannedHigh h

lemma nat_ext {f g : X ⟶ X'} (h : ∀ x, Pt.ap f x = Pt.ap g x) : f = g := by
  have : Sat.ofNat f = Sat.ofNat g := S.sat_ext S' (by simpa)
  simpa using congrArg Sat.nat this


lemma rel_of_pt (s : Sonde R b B)
    {f : Sat X X' d} {e : STw s.p I} {g : Sat (Y s) (Y' s) e}
    (h : ∀ x, g.pt ((S.test s).pt x) ≤ (S'.test s).pt (f.pt x)) :
    (S.test s).Rel (S'.test s) f g :=
  Txn.rel_pt (s.rays_tw D) (S'.pmSense s).toIsWeak S.pm.spannedHigh S'.pm.spannedHigh h

lemma natRel_of_pt (s : Sonde R b B)
    {f : X ⟶ X'} {g : Y s ⟶ Y' s}
    (h : ∀ x, ((S.test s).pt x).ap g = (S'.test s).pt (x.ap f)) :
    (S.test s).NatRel (S'.test s) f g :=
  Txn.natRel_pt (s.rays_tw D) (S'.pmSense s).toIsWeak S.pm.spannedHigh S'.pm.spannedHigh h

end Scan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
