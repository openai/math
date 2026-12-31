module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Flint
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Ladle
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Molten
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Invoice
import OAI.NumberTheory.Langlands.BlochKato.Eye.Law.Measurable
import OAI.NumberTheory.Langlands.Mark.Exists

/-!
# Core laws for the machine
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

namespace Kit

variable (i : Bool)
  {ι : Type} [Fintype ι] {d : ι → B.D} (hd : B.Slots d)
  [Fam.OrdinaryAPI] [Scope.SunAPI] [Scope.RoomAPI]
include hd

private theorem concave_raw [F.Sound]
    (w : Place A) (z : (K.remote.test i).Refs A) (y : (K.engine.test i d).Refs A) :
    GeoConcaveOn (F.free.pot i).dom (fun x =>
      F.free.pot i x + (K.pit w i z x + K.stack w i d y x)) := by
  let := K.finite
  let := Fintype.ofFinite B.Bad
  have r : Section.Split Finset.univ (B.far i) :=
    ⟨fun _ _ => B.far_nonneg .., fun _ _ _ _ h =>
      B.separate_far (fun e => h (congrArg Prod.snd e))⟩
  have s : Section.Split Finset.univ d :=
    ⟨fun j _ => (hd.slot j).nonneg, fun _ _ _ _ h => hd.sep h⟩
  have h : Separate (∑ p, B.far i p) (∑ j, d j) :=
    Separate.sum r.total fun j _ =>
      (Separate.sum (hd.slot j).nonneg fun _ _ => (hd.slot j).separate_far ..).symm
  have a : F.Molten i _ (K.pit w i z) :=
    Fam.Molten.sum r fun _ _ => Fam.Molten.local_J (B.far_nonneg ..) _
  have b : F.Molten i _ (K.stack w i d y) :=
    Fam.Molten.sum s fun j _ => Fam.Molten.local_J (hd.slot j).nonneg _
  exact (a.add b h).concave

variable [SiteAPI] [StabilizeAPI] [Fam.SweepAPI] [Cart.WindowAPI] [Cart.FreeAPI]

private theorem admits (k : K.Basic) :
    (K.free.side i).Admits ((K.remote.test i).append (K.engine.test i d)) := by
  have := k.toValid.sound
  intro A v
  obtain ⟨w⟩ : Nonempty (Place A) := inferInstance
  let z : (K.remote.test i).Refs A := fun p => v (.inl p)
  let y : (K.engine.test i d).Refs A := fun j => v (.inr j)
  have e := (k.pit w i z).add (k.stack w i (fun j => (hd.slot j).nonneg) y)
  have val x : ((K.remote.test i).append (K.engine.test i d)).value v x =
      K.pit w i z (K.draw w x) + K.stack w i d y (K.draw w x) :=
    Eq.trans (Fintype.sum_sum_type _) (e.eq x).symm

  simp_rw [val]
  exact (k.toValid.free.draw A i).concave (k.toValid.isometry_draw w)
    (concave_raw i hd w z y)

omit hd
variable [ViewsAPI] [Radar.BlendAPI]

theorem Valid.core (k : K.Valid) (i : K.Invoice) : K.engine.CoreLaw :=
  letI := k.cart.cone
  { cone := k.cart.cone
    free := k.cart.free.law
    zero := i.zero
    remote j p := (k.far j p).law
    site j _ _ := (k.site j _).law
    admits j _ _ _ hd := admits j hd k.toBasic
    rel := k.eyes.rel.basic
    axis j p := (k.eyes.axis j p).basic
    ray hp _ hr := (k.eyes.ray hp hr).basic
    single j _ hd _ _ ht x := k.value_site j hd ht x }

end Kit
end OAI.NumberTheory.Langlands.BlochKato
