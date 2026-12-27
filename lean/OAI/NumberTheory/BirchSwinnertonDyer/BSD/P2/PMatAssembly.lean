module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.Sections
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter

/-!
# Assembling Sat operations

Suppose a family of marking maps `m` out of `Y` detects on high sections:
at any sufficiently high twist, at least one of the maps there is split mono.
We can then assemble unique Sat maps `X → Y` given the composites with
all `m i`. The criterion is that on high sections, for any *pair* of
marks, there is a solution on sections inducing both given composites.
Also, we can test compatibility with a transaction after all marks.

For descent to precision: we perform this assembly in a realization after
coefficient change (push) where we can lift pairs, obtaining a Sat arrow
even if the analogous lift would be impossible before that change.
-/

variable {I J : Type*} [Finite I] [Finite J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {A B : Type} [AddCommGroup A] [PartialOrder A] [AddCommGroup B] [PartialOrder B]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {ι : Type*} {r : RayData I A T}
variable {X Y : Sh I T C} {Z : ι → Sh I T C} {m : ∀ i, Y ⟶ Z i} {p : T}

/-- On each high section, at least one of these maps out is split mono. -/
def AssemblyCover (r : RayData I A T) (m : ∀ i, Y ⟶ Z i) : Prop :=
  ∀ᶠ d in r.high, ∃ i, IsSplitMono ((Γmap (m i)).app d)

variable [LinearOrder I] [LinearOrder J]

variable {s : RayData J B U} {F : C ⥤ D} {τ σ : TMap T U}
variable {X' Y' : Sh J U D} {Z' : ι → Sh J U D}
variable {q : U}

lemma Txn.NatRel.splitTransfer {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {tx : Txn F τ X X'} {ty : Txn F τ Y Y'}
    (h : tx.NatRel ty f f') {d : T}
    (s : IsSplitMono ((Γmap f).app d)) : IsSplitMono ((Γmap f').app (τ d)) := by
  rw [← (tx.app d).inv_hom_id_assoc ((Γmap f').app (τ d)),← h.comm]
  infer_instance

namespace AssemblyCover

lemma push (h : AssemblyCover r m)
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    AssemblyCover r (fun i => (Sh.push F).map (m i)) :=
  h.mono fun _ ⟨i,hi⟩ => ⟨i,(Txn.natRel_push F _).splitTransfer hi⟩

omit [LinearOrder I] in
lemma shifted (h : AssemblyCover r m) (p : T) :
    ∀ᶠ d in r.high, ∃ i, IsSplitMono ((Γmap (m i)).app (d+p)) :=
  (r.high_shift p).eventually h

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [IsOrderedAddMonoid B] [IsDirectedOrder B]

/-- Transaction compatibility test, for Sat arrows whose targets have
corresponding marking families. The assembly cover hypothesis is needed
only on the source of the transaction. -/
lemma rel (h : AssemblyCover r m)
    (rays : σ.Rays r s) (hy : s.IsWeak Y')
    {tx : Txn F τ X X'} {ty : Txn F σ Y Y'}
    {f : Sat X Y p} {f' : Sat X' Y' q} (fee : Txn.Fee τ σ p q)
    (m' : ∀ i, Y' ⟶ Z' i) (tz : ∀ i, Txn F σ (Z i) (Z' i))
    (nat : ∀ i, ty.NatRel (tz i) (m i) (m' i))
    (sq : ∀ i, tx.Rel (tz i) (f.append (m i)) (f'.append (m' i))) :
    tx.Rel ty f f' := by
  refine Txn.rel_high rays hy fee ((h.shifted p).mono ?_)
  intro d ⟨i,hi⟩
  have := (nat i).splitTransfer hi
  rw [← cancel_mono ((Γmap (m' i)).app (σ (d+p))),Category.assoc,← (nat i).comm]
  simpa only [Sat.Γ_append,Sat.append_app,F.map_comp_assoc,Category.assoc]
    using (sq i).comm d _ le_rfl

variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] [HasColimitsOfShape (Cut A) C]

lemma sat_ext (h : AssemblyCover r m) (hx : r.IsSheaf X) (hy : r.IsSheaf Y)
    {f g : Sat X Y p} (sq : ∀ i, f.append (m i) = g.append (m i)) :
    f = g := by
  refine Sat.ext_Γ_high hx hy ((h.shifted p).mono ?_)
  intro d ⟨i,hi⟩
  rw [← cancel_mono ((Γmap (m i)).app (d+p))]
  simpa only [Sat.Γ_append,Sat.append_app] using congrArg (fun k => k.Γ.app d _ le_rfl) (sq i)

/-- Assemble when the local lifting problem on high sections has a
solution for any two marks simultaneously. -/
lemma assemble (h : AssemblyCover r m)
    (hx : r.IsSheaf X) (hy : r.IsSheaf Y) (hz : ∀ i, r.IsSheaf (Z i))
    (f : ∀ i, Sat X (Z i) p)
    (lift : ∀ᶠ d in r.high, ∀ i j, ∃ a,
      a ≫ (Γmap (m i)).app _ = (f i).Γ.app d _ le_rfl ∧
      a ≫ (Γmap (m j)).app _ = (f j).Γ.app d _ le_rfl) :
    ∃ g : Sat X Y p, ∀ i, g.append (m i) = f i := by
  let P d :=
    (∃ i, IsSplitMono ((Γmap (m i)).app (d+p))) ∧
    ∃ a, ∀ i, a ≫ (Γmap (m i)).app _ = (f i).Γ.app d _ le_rfl
  have high : ∀ᶠ d in r.high, P d := by
    refine ((h.shifted p).and lift).mono ?_
    intro d ⟨⟨i,hi⟩,hl⟩
    obtain ⟨a,ha,-⟩ := hl i i
    refine ⟨⟨i,hi⟩, a, fun j => ?_⟩
    obtain ⟨b,bi,bj⟩ := hl i j
    have : a = b := (cancel_mono _).mp (ha.trans bi.symm)
    exact this.symm ▸ bj
  choose a ha using (fun d (hd : P d) => hd.2)
  obtain ⟨g,hg⟩ := hx.sat_lift_high hy high a (by
    intro d e hd he de
    obtain ⟨i,hi⟩ := he.1
    rw [← cancel_mono ((Γmap (m i)).app (e+p)),Category.assoc,ha,
      Category.assoc,(Γmap _).naturality,← Category.assoc (a ..),ha,
      Sat.pre,Sat.post])
  refine ⟨g,fun i => Sat.ext_Γ_high hx (hz i) (high.mono ?_)⟩
  intro d hd
  rw [Sat.Γ_append, Sat.append_app,hg d hd,ha]

/-- Assemble using common refinements (`R i k` means k refines i). -/
lemma assemble_directed (h : AssemblyCover r m)
    (hx : r.IsSheaf X) (hy : r.IsSheaf Y) (hz : ∀ i, r.IsSheaf (Z i))
    (f : ∀ i, Sat X (Z i) p)
    (R : ι → ι → Prop)
    (compat : ∀ {i k}, R i k → ∃ a, m k ≫ a = m i ∧ (f k).append a = f i)
    (lift : ∀ᶠ d in r.high, ∀ i j, ∃ k, R i k ∧ R j k ∧ ∃ b,
      b ≫ (Γmap (m k)).app _ = (f k).Γ.app d _ le_rfl) :
    ∃ g : Sat X Y p, ∀ i, g.append (m i) = f i := by
  refine h.assemble hx hy hz f (lift.mono ?_)
  intro d hd i j
  obtain ⟨k,ik,jk,b,hb⟩ := hd i j
  suffices h : ∀ {l}, R l k → b ≫ (Γmap (m l)).app _ = (f l).Γ.app d _ le_rfl from
    ⟨b,h ik,h jk⟩
  intro l lk
  obtain ⟨a,hm,hf⟩ := compat lk
  rw [← hm,← hf,Sat.Γ_append,Sat.append_app,Γmap_comp,NatTrans.comp_app,← Category.assoc,hb]

end AssemblyCover

/-! ## Prescription by ordinary maps, pushed and then relaxed to a fee -/

section

variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable (hp : 0 ≤ p)

/-- Paid lift criterion, before commuting the push with taking sections. -/
def PaidLiftAt {S : Sh I T C} (hp : 0 ≤ p) (m : Y ⟶ S) (f : X ⟶ S) (d : T) : Prop :=
  ∃ a, a ≫ F.map ((Γmap m).app (d+p)) =
    F.map ((Γ X).map (homOfLE (le_add_of_nonneg_right hp)) ≫ (Γmap f).app _)

private lemma pay_lift {S : Sh I T C} (m : Y ⟶ S) (f : X ⟶ S) (d : T)
    (fac : PaidLiftAt F hp m f d) :
    ∃ b, b ≫ (Γmap ((Sh.push F).map m)).app _ =
      ((Sat.ofNat ((Sh.push F).map f)).relax hp).Γ.app d _ le_rfl := by
  obtain ⟨a,ha⟩ := fac
  refine ⟨((Txn.push F X).app d).inv ≫ a ≫ ((Txn.push F Y).app _).hom, ?_⟩
  erw [Category.assoc,Category.assoc,← (Txn.natRel_push F m).comm,
    ← Category.assoc a,ha,F.map_comp_assoc,(Txn.natRel_push F f).comm,
    (Txn.push F X).naturality_assoc,Iso.inv_hom_id_assoc,Sat.Γ_relax,Sat.Γ_ofNat,
    Sat.relax_app,Sat.ofNat_app]
  exact (Γmap _).naturality _

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [HasFilteredColimitsOfSize.{0,0} D] [AB5OfSize.{0,0} D] [HasColimitsOfShape (Cut A) D]

lemma AssemblyCover.assemble_paid (h : AssemblyCover r m)
    (hx : r.IsSheaf ((Sh.push F).obj X)) (hy : r.IsSheaf ((Sh.push F).obj Y))
    (hz : ∀ i, r.IsSheaf ((Sh.push F).obj (Z i)))
    (f : ∀ i, X ⟶ Z i)
    (R : ι → ι → Prop)
    (compat : ∀ {i k}, R i k → ∃ a, m k ≫ a = m i ∧ f k ≫ a = f i)
    (lift : ∀ᶠ d in r.high, ∀ i j, ∃ k, R i k ∧ R j k ∧ PaidLiftAt F hp (m k) (f k) d) :
    ∃ g : Sat ((Sh.push F).obj X) ((Sh.push F).obj Y) p,
      ∀ i, g.append ((Sh.push F).map (m i)) = (Sat.ofNat ((Sh.push F).map (f i))).relax hp := by
  refine (h.push F).assemble_directed hx hy hz _ R ?_ (lift.mono ?_)
  · intro i k ik
    obtain ⟨a,hm,hf⟩ := compat ik
    refine ⟨(Sh.push F).map a, by rw [← Functor.map_comp,hm], ?_⟩
    rw [← hf,Functor.map_comp]
    ext d e he
    simp only [Sat.append_app, Sat.relax_app, Sat.ofNat_app, NatTrans.comp_app,
      Category.assoc,NatTrans.naturality]
  · intro d hd i j
    obtain ⟨k,ik,jk,hk⟩ := hd i j
    exact ⟨k,ik,jk,pay_lift F hp _ _ _ hk⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
