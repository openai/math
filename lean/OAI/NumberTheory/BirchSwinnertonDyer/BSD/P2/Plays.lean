module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThetaSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Clear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend

/-!
# Equivariance after paying a nominal fee
-/

@[expose] public noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Theta
open _root_.CategoryTheory CategoryTheory SharedCat

universe v

variable {I : Type*}
variable {T U : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {P : Type*} [Category.{v} P] [Preadditive P] {B : Bimod.{v} P}
variable {X X' Y Y' Z : Sh I U (Obj P)}
variable (a : TMap T U) {d e : U}
variable (θ : Theta B (a.functor ⋙ X)) (φ : Theta B (a.functor ⋙ Y))
variable (d₀ : T)

/-- Equivariant paying `d₀`, including the fee inequality. -/
structure Plays (a : TMap T U) (θ : Theta B (a.functor ⋙ X))
    (φ : Theta B (a.functor ⋙ Y)) (d₀ : T) (f : Sat X Y d) : Prop where
  le : d ≤ a.lin d₀
  respects : θ.Respects φ (f.trunc a le)

namespace Plays

lemma id : Plays a θ θ 0 (.id X) :=
  ⟨by simp,Respects.id θ⟩

lemma zero (le : d ≤ a.lin d₀) : Plays a θ φ d₀ (0 : Sat X Y d) :=
  ⟨le, Respects.zero θ φ⟩

lemma ofNat_iff (i : X ⟶ Y) :
    Plays a θ φ 0 (Sat.ofNat i) ↔
      θ.Natural φ (Functor.whiskerLeft a.functor i) :=
  (Iff.intro respects (fun h => ⟨by simp,h⟩)).trans (respects_ofNat ..)

variable {a θ φ d₀}
variable {θ' : Theta B (a.functor ⋙ X')} {φ' : Theta B (a.functor ⋙ Y')}
  {ψ : Theta B (a.functor ⋙ Z)}
variable {f f' : Sat X Y d} {g : Sat Y Z e} {e₀ : T}

lemma add (hf : Plays a θ φ d₀ f) (hf' : Plays a θ φ d₀ f') :
    Plays a θ φ d₀ (f+f') :=
  ⟨hf.le, Sat.trunc_add a f f' hf.le ▸ hf.respects.add hf'.respects⟩

lemma neg (hf : Plays a θ φ d₀ f) : Plays a θ φ d₀ (-f) :=
  ⟨hf.le,hf.respects.neg⟩

lemma sub (hf : Plays a θ φ d₀ f) (hf' : Plays a θ φ d₀ f') :
    Plays a θ φ d₀ (f-f') :=
  sub_eq_add_neg f f' ▸ hf.add hf'.neg

lemma sum {κ : Type*} {s : Finset κ} {f : κ → Sat X Y d}
    (le : d ≤ a.lin d₀) (hf : ∀ i ∈ s, Plays a θ φ d₀ (f i)) :
    Plays a θ φ d₀ (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero _ _ _ _ le) hf

lemma mono (hf : Plays a θ φ d₀ f) (le : d₀ ≤ e₀) :
    Plays a θ φ e₀ f :=
  ⟨hf.le.trans (a.lin.monotone' le),hf.respects.relax le⟩

lemma relax (hf : Plays a θ φ d₀ f) (le : d ≤ e) (le' : e ≤ a.lin d₀) :
    Plays a θ φ d₀ (f.relax le) :=
  ⟨le',hf.respects⟩

lemma of_relax {le : d ≤ e} (hf : Plays a θ φ d₀ (f.relax le)) :
    Plays a θ φ d₀ f :=
  ⟨le.trans hf.le,hf.respects⟩

lemma comp (hf : Plays a θ φ d₀ f) (hg : Plays a φ ψ e₀ g) :
    Plays a θ ψ (d₀+e₀) (f.comp g) :=
  ⟨by rw [map_add]; exact add_le_add hf.le hg.le,
    Sat.trunc_comp a f g hf.le hg.le ▸ hf.respects.comp hg.respects⟩

lemma prepend (hf : Plays a θ φ d₀ f) {π : X' ⟶ X}
    (hπ : θ'.Natural θ (Functor.whiskerLeft a.functor π)) :
    Plays a θ' φ d₀ (f.prepend π) :=
  ⟨hf.le, Sat.trunc_prepend a π f hf.le ▸ respects_prepend hπ hf.respects⟩

lemma append (hf : Plays a θ φ d₀ f) {ι : Y ⟶ Y'}
    (hι : φ.Natural φ' (Functor.whiskerLeft a.functor ι)) :
    Plays a θ φ' d₀ (f.append ι) :=
  ⟨hf.le, Sat.trunc_append a f ι hf.le ▸ respects_append hf.respects hι⟩

lemma desc {π : X' ⟶ X} [Epi π]
    (hπ : θ'.Natural θ (Functor.whiskerLeft a.functor π))
    (hf : Plays a θ' φ d₀ (f.prepend π)) :
    Plays a θ φ d₀ f :=
  have : Epi (Functor.whiskerLeft a.functor π) :=
    inferInstanceAs (Epi (((Functor.whiskeringLeft _ _ _).obj _).map π))
  ⟨hf.le,respects_desc hπ (Sat.trunc_prepend a π f hf.le ▸ hf.respects)⟩

lemma lift {ι : Y ⟶ Y'} [Mono ι]
    (hι : φ.Natural φ' (Functor.whiskerLeft a.functor ι))
    (hf : Plays a θ φ' d₀ (f.append ι)) :
    Plays a θ φ d₀ f :=
  have : Mono (Functor.whiskerLeft a.functor ι) :=
    inferInstanceAs (Mono (((Functor.whiskeringLeft _ _ _).obj _).map ι))
  ⟨hf.le,respects_lift hι (Sat.trunc_append a f ι hf.le ▸ hf.respects)⟩

lemma clear (q : Cut T) (reg : QSlot.Reg (a.functor ⋙ Y) q)
    (le : d ≤ a.lin d₀)
    (hf : Plays a θ φ (d₀+q.val) f) :
    Plays a θ φ d₀ f := by
  refine ⟨le, respects_of_relax_mono
    (le_add_of_nonneg_right q.property) (fun y => reg.mono_map _ ?_) hf.respects⟩
  simp

lemma clear_of (hf : Plays a θ φ e₀ f)
    (le : d ≤ a.lin d₀)
    (q : Cut T) (reg : QSlot.Reg (a.functor ⋙ Y) q)
    (cost : e₀ ≤ d₀ + q.val) :
    Plays a θ φ d₀ f :=
  clear q reg le (hf.mono cost)

lemma of_refines {g : Sat X Y e} {p : Cut U}
    (r : f.Refines g p) (reg : QSlot.Reg Y p)
    (le : d ≤ a.lin d₀) (hg : Plays a θ φ d₀ g) :
    Plays a θ φ d₀ f := by
  refine ⟨le,?_⟩
  have eq : f.trunc a le = g.trunc a hg.le :=
    Sat.ext fun x y h =>
      (r _ _ (Txn.fee_iff.mpr le h)).exact (Txn.fee_iff.mpr hg.le h) reg
  exact eq ▸ hg.respects

lemma of_refines_clear {g : Sat X Y e} {p : Cut U}
    (r : f.Refines g p) (reg : QSlot.Reg Y p)
    (hg : Plays a θ φ e₀ g)
    (le : d ≤ a.lin d₀)
    (q : Cut T) (reg' : QSlot.Reg (a.functor ⋙ Y) q)
    (cost : e₀ ≤ d₀ + q.val) :
    Plays a θ φ d₀ f :=
  clear q reg' le (of_refines r reg
    (le.trans (a.lin.monotone' (le_add_of_nonneg_right q.property))) (hg.mono cost))

lemma reg_of_scaled {q : Cut T}
    (reg : QSlot.Reg Y (a.cut q)) :
    QSlot.Reg (a.functor ⋙ Y) q := by
  intro x
  refine reg.mono_map _ ?_
  change a x ≤ a (x-q.val) + a.lin q.val
  rw [← a.add,sub_add_cancel]

open QSlot

lemma descend {ps qs : List (Cut U)}
    {θ : Theta B (a.functor ⋙ QSlot X ps)} {φ : Theta B (a.functor ⋙ QSlot Y ps)}
    {θ' : Theta B (a.functor ⋙ QSlot X qs)} {φ' : Theta B (a.functor ⋙ QSlot Y qs)}
    {f : Sat (QSlot X ps) (QSlot Y ps) d} (hf : Plays a θ φ d₀ f)
    (hx : Restr X ps qs) (hy : Restr Y ps qs)
    (sx : θ.Natural θ' (Functor.whiskerLeft a.functor (res _ _ _ hx)))
    (sy : φ.Natural φ' (Functor.whiskerLeft a.functor (res _ _ _ hy))) :
    Plays a θ' φ' d₀ (f.descend hx hy) := by
  apply desc sx
  have eq : (f.descend hx hy).prepend (res X ps qs hx) = f.append (res Y ps qs hy) :=
    Sat.ext fun x y h => f.res_descend hx hy x y h
  exact eq ▸ hf.append sy


variable [Finite I] [LinearOrder I]

lemma act (hf : Plays a θ φ d₀ f)
    {A D : P} {x y : T} (r : RepAt (a.functor ⋙ X) x A)
    (s : RepAt (a.functor ⋙ Y) y D) (le : x + d₀ ≤ y) :
    B.Equivar
      (r.send s (f.Γ.app (a x) (a y) (Txn.fee_iff.mpr hf.le le)))
      (θ.act r) (φ.act s) :=
  hf.respects.act r s le

variable {W : Type} [AddCommGroup W] [PartialOrder W]
  [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable {c : RayData I W T}

open Filter

lemma high
    (hx : IsPMat c (a.functor ⋙ X)) (hy : IsPMat c (a.functor ⋙ Y))
    (le : d ≤ a.lin d₀)
    (h : ∀ᶠ x in c.high, ∃ (A D : P) (r : RepAt (a.functor ⋙ X) x A)
      (s : RepAt (a.functor ⋙ Y) (x+d₀) D),
      B.Equivar (r.send s (f.Γ.app (a x) (a (x+d₀)) (Txn.fee_iff.mpr le le_rfl)))
        (θ.act r) (φ.act s)) :
    Plays a θ φ d₀ f :=
  ⟨le,respects_high hx hy h⟩

end Plays
end BSD.P2.Theta

namespace BSD.P2.Txn
open _root_.CategoryTheory CategoryTheory SharedCat Theta

universe v'

variable {I : Type*} [Finite I] [LinearOrder I]
variable {T U : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {P : Type*} [Category.{v'} P] [Preadditive P] {B : Bimod.{v'} P}
  {Q : Type*} [Category.{v'} Q] [Preadditive Q] {D : Bimod.{v'} Q}
variable {X X' : Sh I U (Obj P)} {Y Y' : Sh I U (Obj Q)}
variable {a : TMap T U} {d : U} {d₀ : T}
variable {F : P ⥤ Q} [F.Additive]
variable {S : Txn (Obj.change F) (TMap.id U) X Y}
  {S' : Txn (Obj.change F) (TMap.id U) X' Y'}

variable {m : Bimod.Map B D F}
variable {θ : Theta B (a.functor ⋙ X)} {θ' : Theta B (a.functor ⋙ X')}
variable {φ : Theta D (a.functor ⋙ Y)} {φ' : Theta D (a.functor ⋙ Y')}
variable {W : Type} [AddCommGroup W] [PartialOrder W]
  [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable {c : RayData I W T}

lemma Matches.plays {f : Sat X X' d} {g : Sat Y Y' d}
    (h : (S.vtrunc a).Matches m θ φ) (h' : (S'.vtrunc a).Matches m θ' φ')
    (hy : IsPMat c (a.functor ⋙ Y)) (hy' : IsPMat c (a.functor ⋙ Y'))
    (r : S.Rel S' f g) (hf : Plays a θ θ' d₀ f) :
    Plays a φ φ' d₀ g :=
  ⟨hf.le, h.respects h' hy hy'
    (r.trunc a a (.id T) (.id T) (fun _ => rfl) (fun _ => rfl) (fun _ _ le => le) hf.le hf.le)
    hf.respects⟩

end BSD.P2.Txn

end OAI.NumberTheory.BirchSwinnertonDyer
