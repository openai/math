module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThetaHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh

/-!
# Comparing theta actions along transactions

Along a transaction S covering an additive functor F, given a
bimodule map over F we ask whether S matches a theta action on
the source with one on the target. This can be phrased simply
as a Txn.NatRel after rebase to the delta extensions. In particular
we can test high.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter

universe v
variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]

section Reflection

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma Concentrated.push_split {F : C ⥤ D} {G : D ⥤ C} (e : F ⋙ G ≅ 𝟭 C)
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {X : Sh I T C} {t : T} (h : Concentrated ((Sh.push F).obj X) t) :
    Concentrated X t :=
  (h.push G).of_iso (Functor.isoWhiskerLeft X ((Functor.whiskeringRight _ _ _).mapIso e))

end Reflection

variable {P Q : Type*} [Category.{v} P] [Category.{v} Q]
  [Preadditive P] [Preadditive Q]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {t : T} {x : P} {y : Q}
variable {B : Bimod.{v} P} {E : Bimod.{v} Q}

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma concentrated_delta_iff :
    Concentrated ((Sh.push (Obj.change B.inc)).obj X) t ↔ Concentrated X t :=
  ⟨fun h => h.push_split ((Obj.changeComp B.inc B.proj).symm ≪≫ Obj.changeId P),
   fun h => h.push _⟩

namespace Txn

variable {F : P ⥤ Q} [F.Additive] {τ : TMap T U}
variable (S : Txn (Obj.change F) τ X Y)
variable (m : Bimod.Map B E F)

def deltaSq : B.inc ⋙ m.delta ≅ F ⋙ E.inc :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => (Category.comp_id _).trans
    ((m.delta_map_inc f).trans (Category.id_comp _).symm))

/-- Rebase to delta extensions. -/
def delta :
    Txn (Obj.change m.delta) τ
      ((Sh.push (Obj.change B.inc)).obj X)
      ((Sh.push (Obj.change E.inc)).obj Y) :=
  S.rebase (push _ _) (push _ _) (Obj.changeSq (deltaSq m))
    (fun _ h => concentrated_delta_iff.mpr (S.conc (concentrated_delta_iff.mp h)))

lemma delta_repIso (r : RepAt X t x) (s : RepAt Y (τ t) y) :
    (S.delta m).repIso (r.viaPush B.inc) (s.viaPush E.inc) =
      E.inc.mapIso (S.repIso r s) := by
  erw [delta, S.repIso_rebase r s]
  exact Iso.refl_trans _

variable {S} in
lemma Rel.delta {X' : Sh I T (Obj P)} {Y' : Sh J U (Obj Q)} {τ' : TMap T U}
    {S' : Txn (Obj.change F) τ' X' Y'} {d e}
    {f : Sat X X' d} {g : Sat Y Y' e} (h : S.Rel S' f g) :
    (S.delta m).Rel (S'.delta m) (f.push (Obj.change B.inc)) (g.push (Obj.change E.inc)) :=
  h.rebase (rel_push ..) (rel_push ..)

lemma repIso_sq_iff {X₁ : Sh I T (Obj P)} {Y₁ : Sh J U (Obj Q)} {τ₁ : TMap T U}
    (S₁ : Txn (Obj.change F) τ₁ X₁ Y₁)
    {t' x₁ y₁} (r : RepAt X t x) (r₁ : RepAt X₁ t' x₁)
    (s : RepAt Y (τ t) y) (s₁ : RepAt Y₁ (τ₁ t') y₁) {f g} :
    F.map (r.send r₁ f) ≫ (S₁.repIso r₁ s₁).hom = (S.repIso r s).hom ≫ s.send s₁ g ↔
      (Obj.change F).map f ≫ (S₁.app t').hom = (S.app t).hom ≫ g := by
  refine ⟨fun h => ?_, S.repIso_sq S₁ r r₁ s s₁⟩
  have hx := ((r.rel_send r₁ f).change F).comp (S₁.rel_repIso r₁ s₁)
  rw [h] at hx
  exact hx.inject ((S.rel_repIso r s).comp (s.rel_send s₁ g))

variable (θ : Theta B X) (φ : Theta E Y)

/-- Compatibility of theta actions. -/
def Matches : Prop :=
  (S.delta m).NatRel (S.delta m) θ.hom φ.hom

lemma matches_at_iff (r : RepAt X t x) (s : RepAt Y (τ t) y) :
    (Obj.change m.delta).map ((Γmap θ.hom).app t) ≫ ((S.delta m).app t).hom =
      ((S.delta m).app t).hom ≫ (Γmap φ.hom).app (τ t) ↔
      E.Equivar (S.repIso r s).hom (m.edge (θ.act r)) (φ.act s) := by
  rw [← repIso_sq_iff _ _ (r.viaPush B.inc) (r.viaPush B.inc)
    (s.viaPush E.inc) (s.viaPush E.inc), θ.send, φ.send, m.delta_map_edge, delta_repIso]
  exact (E.square_iff ..).symm

lemma matches_via_iff (r : RepAt X t x) :
    (Obj.change m.delta).map ((Γmap θ.hom).app t) ≫ ((S.delta m).app t).hom =
      ((S.delta m).app t).hom ≫ (Γmap φ.hom).app (τ t) ↔
      φ.act (r.viaTxn S) = m.edge (θ.act r) := by
  rw [S.matches_at_iff m θ φ r (r.viaTxn S)]
  simp [Bimod.Equivar, Bimod.Square, eq_comm]

variable {W V : Type} [AddCommGroup W] [PartialOrder W]
  [IsOrderedAddMonoid W] [IsDirectedOrder W]
  [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [IsDirectedOrder V]
variable {R : RayData I W T} {R' : RayData J V U}

variable {S m θ φ}

lemma Matches.act (h : S.Matches m θ φ) (r : RepAt X t x) (s : RepAt Y (τ t) y) :
    E.Equivar (S.repIso r s).hom (m.edge (θ.act r)) (φ.act s) :=
  (S.matches_at_iff ..).mp (h t)

lemma Matches.via (h : S.Matches m θ φ) (r : RepAt X t x) :
    φ.act (r.viaTxn S) = m.edge (θ.act r) :=
  (S.matches_via_iff ..).mp (h t)

lemma matches_high (hy : IsPMat R' Y) (rays : τ.Rays R R')
    (h : ∀ᶠ t in R.high, ∃ (x : P) (y : Q) (r : RepAt X t x) (s : RepAt Y (τ t) y),
      E.Equivar (S.repIso r s).hom (m.edge (θ.act r)) (φ.act s)) :
    S.Matches m θ φ :=
  natRel_high rays (hy.change E.inc).toIsWeak
    (h.mono (by rintro _ ⟨_,_,_,_,e⟩; exact (matches_at_iff ..).mpr e))

lemma matches_via_high (hy : IsPMat R' Y) (rays : τ.Rays R R')
    (h : ∀ᶠ t in R.high, ∃ (x : P) (r : RepAt X t x),
      φ.act (r.viaTxn S) = m.edge (θ.act r)) : S.Matches m θ φ :=
  natRel_high rays (hy.change E.inc).toIsWeak
    (h.mono (by rintro _ ⟨_,_,e⟩; exact (matches_via_iff ..).mpr e))

end Txn

/-! ## Pushing along transactions with unchanged twists and ray data -/

namespace Theta
variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable {R : RayData I W T}
variable {Y : Sh I T (Obj Q)} {F : P ⥤ Q} [F.Additive]

variable (θ : Theta B X) (m : Bimod.Map B E F)
    (S : Txn (Obj.change F) (TMap.id T) X Y)
variable (hx : IsPMat R X) (hy : IsPMat R Y)

include hx hy in
lemma exists_matches : ∃ φ, S.Matches m θ φ := by
  choose x r using fun t (h : (reps P).essImage ((Γ X).obj t)) =>
    (RepBy.exists_repBy h).imp fun _ hx => hx
  obtain ⟨φ,e⟩ := extend (B := E) hy hx.repr_high
    (fun t ht => (r t ht).some.viaTxn S)
    (fun t ht => m.edge (θ.act (r t ht).some))
    (by
      intro t u ht hu h
      erw [S.viaTxn_send S _ _ (S.naturality h)]
      exact m.square (θ.act_le _ _ h))
  exact ⟨φ, Txn.matches_via_high hy (.id _) (hx.repr_high.mono fun t ht => ⟨_,_,e t ht⟩)⟩

def viaTxn : Theta E Y :=
  (θ.exists_matches m S hx hy).choose

lemma matches_viaTxn : S.Matches m θ (θ.viaTxn m S hx hy) :=
  (θ.exists_matches m S hx hy).choose_spec

include hx hy in
lemma matches_uniq {φ ψ : Theta E Y} (h : S.Matches m θ φ) (h' : S.Matches m θ ψ) :
    φ = ψ := by
  apply Theta.ext_high hy
  filter_upwards [hx.repr_high] with t ht
  obtain ⟨_,⟨r⟩⟩ := RepBy.exists_repBy ht
  exact ⟨_,_,(h.via r).trans (h'.via r).symm⟩

end Theta

namespace Txn
variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable {R : RayData I W T}
variable {X' : Sh I T (Obj P)} {Y Y' : Sh I T (Obj Q)} {F : P ⥤ Q} [F.Additive]
variable {S : Txn (Obj.change F) (TMap.id T) X Y} {S' : Txn (Obj.change F) (TMap.id T) X' Y'}
variable {m : Bimod.Map B E F}
variable {θ : Theta B X} {θ' : Theta B X'} {φ : Theta E Y} {φ' : Theta E Y'}

/-- Transfer Sat commutation. -/
lemma Matches.respects {d} {f : Sat X X' d} {g : Sat Y Y' d}
    (h : S.Matches m θ φ) (h' : S'.Matches m θ' φ')
    (hy : IsPMat R Y) (hy' : IsPMat R Y')
    (rel : S.Rel S' f g) (hf : θ.Respects θ' f) : φ.Respects φ' g := by
  have l := (rel.delta m).prepend h
  rw [hf] at l
  apply Sat.ext_Γ_high (hy.change E.inc).toIsSheaf (hy'.change E.inc).toIsSheaf
  exact Eventually.of_forall fun t => (cancel_epi _).mp
    ((l.comm t (t+d) le_rfl).symm.trans (((rel.delta m).append h').comm t (t+d) le_rfl))

end Txn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
