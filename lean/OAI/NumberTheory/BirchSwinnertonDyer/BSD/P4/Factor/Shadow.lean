module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Wrap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Build
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor

open SharedCat P2 _root_.CategoryTheory CategoryTheory Limits Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I C E : Type*} [Category* C] [Abelian C] [Category* E] [Abelian E]
variable [Finite I] [LinearOrder I]

section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

def Keeps (p : T → Prop) (d : T) : Prop :=
  ∀ ⦃x⦄, p x → p (x + d)

abbrev slope (X : Sh I T C) (d : T) : Sh I T C :=
  (TMap.translate d).functor ⋙ X

namespace Keeps
variable {p : T → Prop} {d : T} (h : Keeps p d)

@[instance_reducible] def hop (h : Keeps p d) : Subtype p ⥤ Subtype p :=
  Monotone.functor (f := fun x => ⟨_, h x.prop⟩)
    (fun _ _ le => add_le_add_left (α := T) le _)

abbrev shift (h : Keeps p d) (V : Subtype p ⥤ C) : Subtype p ⥤ C :=
  h.hop ⋙ V

lemma outputs {V : Subtype p ⥤ C} {X : Sh I T C} (hv : Outputs V (RΓ X)) :
    Outputs (h.shift V) (RΓ (slope X d)) :=
  ⟨fun _ hx => hv.conc _ (h hx), ⟨Functor.isoWhiskerLeft h.hop hv.iso.some⟩⟩
end Keeps

private abbrev point (X : Sh I T C) (ps : List (Cut T)) (x : T) :=
  (KSlot (RΓ X) ps).obj x

private def pointSlope (X : Sh I T C) (d : T) (ps : List (Cut T)) (x : T) :
    point (slope X d) ps x ≅ point X ps (x + d) :=
  (KSlot.precomp (TMap.translate d) (RΓ X) ps).app x ≪≫
    eqToIso (congrArg (fun qs => point X qs (x+d)) (List.map_id ps))

end

variable {P S : Type*} {L : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [Mass P L] [Mass S L]
local notation "Ω" => Twist I P S
variable {G : Rules (Twist I P S)} {m n : I → L} {Δ π : Twist I P S}

structure Bordered (n : I → L) (G : Rules Ω) (R : ChDiagram Ω C) : Prop
    extends Inertia n n R where
  cr : Chinese R
  single {p} (h : OneCut p) : Expected R [p]
  contact {p q} (h : Contact p q) : Expected R [p,q]
  pair {p q g} (h : G p q g) : Expected R [p,q]

section
omit [Finite I] [LinearOrder I] [IsOrderedAddMonoid L]

lemma Bordered.frame {R : ChDiagram Ω C} (h : Bordered n G R)
    (guard : ∀ {p q g}, G p q g → SlotNonneg R [p,q] → IsGuard R [p,q] g) :
    IsFrame n n G R :=
  ⟨h.toInertia,h.cr,h.single,h.contact,h.pair,fun g => guard g (h.pair g).ge⟩

lemma Bordered.send {R : ChDiagram Ω C} {R' : ChDiagram Ω E}
    (h : Bordered n G R) (e : SendsBounds R R') : Bordered n G R' :=
  ⟨e.inertia h.toInertia, e.chinese h.cr,
    (fun g => e.expected (h.single g)), (fun g => e.expected (h.contact g)),
    (fun g => e.expected (h.pair g))⟩

end

structure Payment (m n : I → L) (Δ π : Ω) : Prop where
  half : π = Δ + Δ
  nonneg : 0 ≤ Δ
  silent : Δ.Null
  margin : Δ.width + m ≤ n

namespace Payment
omit [LinearOrder I] [IsOrderedAddMonoid P] [Apart P]
variable (h : Payment m n Δ π) {x : Twist I P S} {U : Set I}
include h

private lemma step (g : x.BigOn U m) : (x+Δ).BigOn U m :=
  g.add_null h.silent (fun i _ => Twist.width_nonneg h.nonneg i)

private lemma start (g : x.BigOn U n) : (x-Δ).BigOn U m := by
  apply g.change
  · intro i _ j _
    simpa using (nulls S).neg_mem (h.silent i j)
  · intro i _
    rw [Twist.width_sub, Pi.sub_apply, sub_sub]
    exact sub_le_sub_left (h.margin i) _

variable {τ : Twist I P S}

lemma upper (e : τ.width = Δ.width) (s : τ.Null) (g : (x+π).BigOn U n) :
    (x+Δ).BigOn U m ∧ (x+τ).BigOn U m ∧ (x+τ+π).BigOn U m := by
  have a := h.start g
  rw [h.half, ← add_assoc, add_sub_cancel_right] at a
  have b : (x+τ).BigOn U m := a.mono_width
    (fun i _ j _ => by simpa using (nulls S).sub_mem (s i j) (h.silent i j))
    (fun _ _ => by rw [Twist.width_add,Twist.width_add,e])
  exact ⟨a,b,by rw [h.half, ← add_assoc]; exact h.step (h.step b)⟩

lemma lower (e : τ.width = Δ.width) (s : τ.Null) (g : (-x).BigOn U n) :
    (-(x+Δ)).BigOn U m ∧ (-(x-τ)).BigOn U m ∧ (-(x-τ+π)).BigOn U m := by
  have a : (-x-π+π).BigOn U n := by rwa [sub_add_cancel]
  obtain ⟨b,c,d⟩ := h.upper e s a
  rw [show -x-π+Δ = -(x+Δ) by rw [h.half]; abel] at b
  rw [show -x-π+τ = -(x-τ+π) by abel] at c
  rw [show -x-π+τ+π = -(x-τ) by abel] at d
  exact ⟨b,d,c⟩

end Payment

def Swings (Δ : Ω) (K : Sh I Ω C) : Prop :=
  ∃ τ : Ω, τ.width = Δ.width ∧ τ.Null ∧ Nonempty (K ≅ slope K τ)

section
variable {X Y Z K : Sh I (Twist I P S) C}
variable (h : Wrap X (slope Y Δ) (slope X π) K)
variable (k : Wrap Z (slope Z π) (slope Z π) K)
include h k

omit [Apart P] in
private lemma inertia (pay : Payment m n Δ π) (swing : Swings Δ K)
    (y : Inertia m m (RΓ Y)) (z : Inertia m m (RΓ Z)) : Inertia n n (RΓ X) where
  lower {D U} hw := by
    obtain ⟨τ,e,s,⟨i⟩⟩ := swing
    obtain ⟨a,b,c⟩ := pay.lower e s hw
    let l := ((RΓiso i).app (D-τ)) ≪≫ eqToIso (congrArg (RΓ K).obj (sub_add_cancel D τ))
    exact (h.point D).ge ((k.point (D-τ)).of_iso (.refl _) (.refl _) (.refl _) l)
      (y.lower a) (z.lower b) (z.lower c)
  upper {D U} hw := by
    obtain ⟨d,rfl⟩ : ∃ d, D = d + π := ⟨_, (sub_add_cancel D π).symm⟩
    obtain ⟨τ,e,s,⟨i⟩⟩ := swing
    obtain ⟨a,b,c⟩ := pay.upper e s hw
    exact (h.point d).le ((k.point (d+τ)).of_iso (.refl _) (.refl _) (.refl _) ((RΓiso i).app d).symm)
      (y.upper a) (z.upper b) (z.upper c)

section
omit [Apart P] [Apart S] [Nulls S]

variable {ps : List (Cut (Twist I P S))} {i : ℤ}

private lemma bounds (x : Ω) :
    Wrap (point X ps x) (point Y ps (x+Δ)) (point X ps (x+π)) (point K ps x) ∧
    Wrap (point Z ps x) (point Z ps (x+π)) (point Z ps (x+π)) (point K ps x) :=
  ⟨(h.kslot ps x).of_iso (.refl _) (pointSlope ..) (pointSlope ..) (.refl _),
   (k.kslot ps x).of_iso (.refl _) (pointSlope ..) (pointSlope ..) (.refl _)⟩

private lemma expected (y : Expected (RΓ Y) ps) (z : Expected (RΓ Z) ps) :
    Expected (RΓ X) ps where
  ge x :=
    let ⟨w,v⟩ := bounds (ps := ps) h k x
    w.ge v (y.ge _) (z.ge _) (z.ge _)
  le x := by
    obtain ⟨d,rfl⟩ : ∃ d, x = d + π := ⟨_, (sub_add_cancel x π).symm⟩
    obtain ⟨w,v⟩ := bounds (ps := ps) h k d
    exact w.le v (y.le _) (z.le _) (z.le _)

private lemma acyclic_of (y : SlotAcyclic (RΓ Y) ps) (z : SlotAcyclic (RΓ Z) ps) :
    SlotAcyclic (RΓ X) ps := by
  intro x
  obtain ⟨w,v⟩ := bounds (ps := ps) h k x
  exact w.acyclic (y _) (fun j =>
    (HomologicalComplex.exactAt_iff_isZero_homology ..).mpr
      (v.right rfl (z _ _).isZero_homology (z _ _).isZero_homology))

end

lemma Wrap.bordered (pay : Payment m n Δ π) (swing : Swings Δ K)
    (y : IsFrame m m G (RΓ Y)) (z : IsFrame m m G (RΓ Z)) :
    Bordered n G (RΓ X) where
  toInertia := inertia h k pay swing y.toInertia z.toInertia
  cr i _ _ g := acyclic_of h k (y.cr i g) (z.cr i g)
  single s := expected h k (y.single s) (z.single s)
  contact s := expected h k (y.contact s) (z.contact s)
  pair s := expected h k (y.pair s) (z.pair s)

end

variable {p : Twist I P S → Prop} {r : RayData I L (Twist I P S)}
variable [HasColimitsOfShape (Cut L) C]

section
variable (r G m Δ π n)

def Plume (W : Subtype p ⥤ C) : Prop :=
  ∃ Y : Sh I Ω C, r.IsSheaf Y ∧ IsFrame m m G (RΓ Y) ∧ Outputs W (RΓ (slope Y Δ))

def Tip (K : Subtype p ⥤ C) : Prop :=
  ∃ Z U : Sh I Ω C, r.IsSheaf U ∧ IsFrame m m G (RΓ Z) ∧
    Outputs K (RΓ U) ∧ Wrap Z (slope Z π) (slope Z π) U ∧ Swings Δ U

def Shadow (V : Subtype p ⥤ C) : Prop :=
  ∃ m Δ π W K, ∃ h : Keeps p π,
    Payment m n Δ π ∧ Plume G m Δ r W ∧ Tip G m Δ π r K ∧ Wrap V W (h.shift V) K

end

variable {V W K : Subtype p ⥤ C}

section
omit [IsOrderedAddMonoid L]
variable [HasColimitsOfShape (Cut L) E]
variable (F : C ⥤ E) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [PreservesColimitsOfShape (Cut L) F]

lemma Plume.push (h : Plume G m Δ r W) : Plume G m Δ r (W ⋙ F) := by
  obtain ⟨_,y,u,v⟩ := h
  exact ⟨_, y.push F, u.push F, v.push F⟩

lemma Tip.push (h : Tip G m Δ π r K) : Tip G m Δ π r (K ⋙ F) := by
  obtain ⟨_,_,y,u,v,w,_,e,s,⟨i⟩⟩ := h
  exact ⟨_, _, y.push F, u.push F, v.push F, w.map (Sh.push F), _,e,s,⟨(Sh.push F).mapIso i⟩⟩

end

section
omit [IsOrderedAddMonoid L]

lemma Plume.squares (h : Plume G m Δ r W) : r.Squares W :=
  let ⟨_,y,_,v⟩ := h
  v.squares (y.translate Δ).toIsWeak.recovers

lemma Tip.squares (h : Tip G m Δ π r K) : r.Squares K :=
  let ⟨_,_,y,_,v,_⟩ := h
  v.squares y.toIsWeak.recovers

lemma Shadow.squares (h : Shadow G n r V) : r.Squares V :=
  let ⟨_,_,_,_,_,_,_,w,k,e⟩ := h
  e.squares w.squares k.squares

end

variable [IsDirectedOrder L] [HasExactColimitsOfShape (Cut L) C]

lemma Shadow.bordered (h : Shadow G n r V) (hp : ∀ᶠ x in r.high, p x)
    {X : Sh I Ω C} (hx : r.IsSheaf X) (ox : Outputs V (RΓ X)) :
    Bordered n G (RΓ X) :=
  let ⟨_,Δ,π,_,_,shift,pay,⟨_,hy,y,ow⟩,⟨_,_,hu,z,ok,w,s⟩,v⟩ := h
  (v.outputs hp hx (hy.translate Δ) (hx.translate π) hu
    ox ow (shift.outputs ox) ok).bordered w pay s y z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
