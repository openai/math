module
public import OAI.NumberTheory.HeckeWeil.G.Latitude
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Fixed
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Algebra

/-!
# Atomic fixed families

Families represented by one rational box in fixed row coordinates.
They have such representatives in *any* fixed row coordinates,
by rigidity; are closed under all wire, tensor, row operations;
have common distances; and have scalar bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge.Raise

open OAI.NumberTheory.HeckeWeil G AR C02 Mark Web Lat Loose Filter
open scoped Classical Topology

variable {F : Frame} [Copies F] {S : Signals F}
  {τ : Type} {σ : Type 1} {r : σ → Meter S τ}
  {X Y : Mark.frame F τ}

structure Ink (r : σ → Meter S τ) where
  α : τ → Type
  [fin : ∀ t, Fintype (α t)]
  pt : ∀ a, Paint (r a).W α
  box (a) : BoxLaws (pt a)
  rigid : Rigid (fun a => (r a).W)
  common : Common (fun a => (r a).W) pt
  fuse (a) : FuseMix (r a).W
  tight (a) : AllTight (r a).W
  center (a) : TrivialCenter (r a).W
  clear : Clear (fun a => (r a).room)

attribute [instance] Ink.fin

def Atom (d : Ink r) (x : Family r X) : Prop :=
  ∃ (I : Slots) (g : F.copy I ⟶ᵍ X.1) (q : QBox I (X.2.Letters d.α)),
    q.Good ∧ x = fun a => rowOnly g X.2 ▷ᵍ d.pt a X.2 I q

variable {d : Ink r} {x : Family r X}

lemma Atom.tiny (hx : Atom d x) : Tiny X.1 :=
  let ⟨I,g,_⟩ := hx; ⟨I,⟨g⟩⟩

lemma Atom.any (hx : Atom d x) (I : Slots) (g : F.copy I ⟶ᵍ X.1) :
    ∃ q : QBox I (X.2.Letters d.α), q.Good ∧
      x = fun a => rowOnly g X.2 ▷ᵍ d.pt a X.2 I q := by
  obtain ⟨J,h,q,hq,rfl⟩ := hx
  obtain ⟨e,he⟩ := d.rigid J I (h ≫ᵍ g⁻¹ᵍ)
  refine ⟨q.perm e, hq.perm _, funext fun a => ?_⟩
  rw [(d.box a).perm _ _ _ _ _ hq, ← he, ← act_seq]
  congr 1
  mark_chase

lemma Atom.common (hx : Atom d x) {y} (hy : Atom d y) (a b) :
    dist (x a) (y a) = dist (x b) (y b) := by
  obtain ⟨I,g,q,hq,rfl⟩ := hx
  obtain ⟨p,hp,rfl⟩ := hy.any I g
  rw [dist_act, dist_act]
  exact d.common a b _ _ _ _ hq hp

lemma Atom.act (hx : Atom d x) (g : X ⟶ᵍ Y) : Atom d (fun a => g ▷ᵍ x a) := by
  obtain ⟨I,h,q,hq,rfl⟩ := hx
  refine ⟨I, h ≫ᵍ g.1, _, hq.relabel (g.2.relabel _), funext fun a => ?_⟩
  rw [(d.box a).relabel _ _ _ _ _ hq, ← act_seq, ← act_seq]
  congr 1
  mark_chase

lemma Atom.capped (hx : Atom d x) (a) : Capped (x a) := by
  obtain ⟨I,g,q,hq,rfl⟩ := hx
  obtain ⟨l,h,lo,hi⟩ := q.units_bound hq
  have p := (d.box a).mono _ _ _ _ ((QBox.good_units ..).shift _) hq lo
  have v := (d.box a).mono _ _ _ _ hq ((QBox.good_units ..).shift _) hi
  rw [(d.box a).shift _ _ _ _ (QBox.good_units ..), (d.box a).units] at p v
  exact Capped.gact ⟨l,h,p,v⟩ _

lemma Atom.slide (hx : Atom d x) (t : ℝ) : Atom d (fun a => shift (x a) t) := by
  obtain ⟨I,g,q,hq,rfl⟩ := hx
  refine ⟨I,g,_,hq.shift t,funext fun a => ?_⟩
  rw [(d.box a).shift _ _ _ _ hq, act_shift]

lemma atom_zero (d : Ink r) (X) (ht : Tiny X.1) : Atom d (0 : Family r X) := by
  obtain ⟨I,⟨g⟩⟩ := ht
  refine ⟨I,g,_,QBox.good_units ..,funext fun a => ?_⟩
  rw [(d.box a).units, act_zero]
  rfl

lemma atom_anchor (d : Ink r) (X) (ht : Tiny X.1) (t : ℝ) :
    Atom d (fun a => (anchor t : (r a).W X)) :=
  (atom_zero d X ht).slide t

lemma atom_box (d : Ink r) (L : Layout τ) (I : Slots) (q : QBox I (L.Letters d.α))
    (hq : q.Good) : Atom d (fun a => d.pt a L I q) :=
  ⟨I,F.id _,q,hq,funext fun _ => (act_id ..).symm⟩

lemma Atom.prod {y : Family r Y} (hx : Atom d x) (hy : Atom d y) :
    Atom d (fun a => x a ⊗ᵍ y a) := by
  obtain ⟨I,g,q,hq,rfl⟩ := hx
  obtain ⟨J,h,p,hp,rfl⟩ := hy
  refine ⟨I.prod J,(F.fuse I J)⁻¹ᵍ ≫ᵍ g ⊠ᵍ h, _,
    (hq.prod hp).relabel (Layout.pack _ _ _), funext fun a => ?_⟩
  erw [(d.box a).prod _ _ _ _ _ _ hq hp, ← act_par, ← act_seq]
  congr 1
  mark_chase

lemma atom_stack (K : Slots) {x : K → Family r X} (hx : ∀ i, Atom d (x i)) :
    Atom d (fun a => lstk K (x · a)) := by
  obtain ⟨I,⟨g⟩⟩ := (hx (Classical.choice K.ne)).tiny
  choose q hq eq using fun i => (hx i).any I g
  refine ⟨K.prod I,(F.fuse K I)⁻¹ᵍ ≫ᵍ F.id _ ⊠ᵍ g,_,QBox.good_stack hq,funext fun a => ?_⟩
  rw [(d.box a).stack _ _ _ _ hq, funext eq, ← act_lstk, ← act_seq]
  congr 1
  mark_chase

lemma atom_mix (K : Slots) (ht : Tiny X.1) (g : K.GLQ)
    {x : Family r (K ▤ X)} (hx : Atom d x) :
    Atom d (fun a => lmix K g (x a)) := by
  obtain ⟨I,⟨h⟩⟩ := ht
  let P := K.prod I
  let Z := F.unit ⌢ₘ X.2
  let c := cancel F P X.2
  let f := arrayFuse K I Z
  let e : I ▤ Z ⟶ᵍ X := cancel F I X.2 ≫ᵍ rowOnly h _
  let path := c⁻¹ᵍ ≫ᵍ f⁻¹ᵍ ≫ᵍ arrayMap K e
  have path_eq : rowOnly path.1 X.2 = path := Prod.ext rfl rfl
  obtain ⟨q,hq,rfl⟩ := hx.any P path.1
  refine ⟨P,path.1,_,hq.mix (extendGL K I g),funext fun a => ?_⟩
  dsimp only
  rw [path_eq]
  unfold path
  rw [act_seq, act_seq, act_seq, act_seq, lmix_act,
    (d.box a).mix _ _ _ _ hq]
  congr 1
  symm
  rw [inv_act_eq_iff, d.fuse a K I Z g, act_inv]

end OAI.NumberTheory.BSD.RADCOM.Enlarge.Raise
