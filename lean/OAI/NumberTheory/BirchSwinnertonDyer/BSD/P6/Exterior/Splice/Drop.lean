module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior.Tacks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PCat.Spool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Exact drop maps

For a Splice, descend corner comparisons to an isomorphism at
each sufficiently deep prefix. These are compatible downwards in
depth. This file also shows that the family construction agrees with
that on individual points, via proving more generally that it
commutes with steps.
-/

set_option maxHeartbeats 30000

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Vol P4 BSD.Bound Log Epoch

variable {I J : Type}
variable {e : Epoch} {s t z : Finset ℝ}
variable {hs : e.Zone s} {hz : e.Zone z}
variable {u : I → ℝ} {w : J → ℝ} {r : J → I}
variable {k l : I → Docking}
variable {p : I → End e.R.W.arch}

namespace Splice

variable {X : e.Roster hs (Bgt.basic u) k} {Z : e.Roster hz (Bgt.basic u) l}
variable (g : Splice X Z p)

abbrev extend := g.toGrows.extend u

abbrev extY := g.extend.obj X.y

variable {d h : Rise u}

namespace Allows
variable {g}
variable {D : SplitZone s t z} {n : I → Docking} (v : g.Allows D n)
variable (x : X.Gate d h) (z' : Z.Gate d h)

abbrev unit (d : PLevel u) :
    (hz.exactTensor D u).obj (X.y.cut d) ((D.zoneR hz).image u n) ≅
      g.extY.cut d :=
  (v.adds.unit X.y d).iso

abbrev Pins (f : g.extY.cut d ⟶ Z.y.cut d) : Prop :=
  Tacks (hz.exactTensor D u) (X.ready.pin x) (Z.ready.pin z')
    (v.corner x z' Finset.univ_nonempty).hom (v.unit d).hom f


lemma pin_exists : ∃ f : g.extY.cut d ≅ Z.y.cut d, v.Pins x z' f.hom :=
  Tacks.exists_iso (X.ready.twine x) (Z.ready.twine z')
    (v.corner x z' (Finset.singleton_nonempty false))
    (v.corner x z' (Finset.singleton_nonempty true))
    (v.corner x z' Finset.univ_nonempty)
    (v.unit d)
    (v.corner_inc _ _ _ v _ _ _ (e.square_mono le_rfl le_rfl (Finset.subset_univ _)))
    (v.corner_inc _ _ _ v _ _ _ (e.square_mono le_rfl le_rfl (Finset.subset_univ _)))

lemma Pins.pull {f} (hf : v.Pins x z' f)
    (a : (Bgt.basic u).Change (Bgt.basic w) r) :
    (v.pull a).Pins (x.pull a) (z'.pull a) ((e.exactPull z a.param).map f) :=
  hf.push (hz.exactReCmp D a.param)
    ((Category.id_comp _).trans (v.corner_pull x z' _ a))
    (Category.id_comp _)


private lemma unitAux
    {V V' : (e.region t).Vacuum u}
    (hv : (e.region s).Adds V (e.region z) p)
    (hv' : (e.region s).Adds V' (e.region z) p)
    (e' : V = V') (d d') (X : PCat ((e.region s).base u)) :
    (hv.joint.kBase u).map (X.cutπ d d')
        (eqToHom (congrArg Motion.Region.Vacuum.obj e')) ≫
      (hv'.unit X d').hom =
    (hv.unit X d).hom ≫ (hv.extend.obj X).cutπ d d' := by
  cases e'
  exact hv.unit_π ..

namespace Pins
variable {v x z'}
variable {f} (hf : v.Pins x z' f)
include hf

lemma shift
    {n'} {v' : g.Allows D n'}
    {d' h' : Rise u} {x' : X.Gate d' h'} {z'' : Z.Gate d' h'}
    {f'} (hf' : v'.Pins x' z'' f') (hd : d' ≤ d) (hh : h ≤ h') :
    f ≫ Z.y.cutπ d d' = g.extY.cutπ d d' ≫ f' :=
  hf.comm hf'
    (X.ready.pin_shift x x' hd hh)
    (Z.ready.pin_shift z' z'' hd hh)
    (v.corner_inc _ _ _ v' _ _ _ (e.square_mono hd hh (Finset.subset_univ _)))
    (unitAux _ _ (v.vac.trans v'.vac.symm) _ _ _)


variable {n'} {v' : g.Allows D n'}
    {h' : Rise u} {x' : X.Gate d h'} {z'' : Z.Gate d h'} {f'}

lemma eq_rise (hf' : v'.Pins x' z'' f') (hh : h ≤ h') : f = f' := by
  simpa only [PCat.cutπ_self,Category.comp_id, Category.id_comp]
    using hf.shift hf' le_rfl hh

lemma eq (hf' : v'.Pins x' z'' f') : f = f' := by
  have hh : h ≤ h ⊔ h' := le_sup_left
  obtain ⟨_,hs⟩ := v.pin_exists (x.rise hh) (z'.rise hh)
  exact (hf.eq_rise hs hh).trans (hf'.eq_rise hs le_sup_right).symm

end Pins
end Allows

abbrev head (_g : Splice X Z p) : Rise u :=
  X.head ⊔ Z.head

lemma deep (x : X.Gate d h) (z' : Z.Gate d h) : g.head ≤ d :=
  sup_le x.deep z'.deep

abbrev diff := SplitZone.sdiff g.sub

lemma gate (hd : g.head ≤ d) :
    ∃ h, X.Gate d h ∧ Z.Gate d h :=
  ⟨X.override d ⊔ Z.override d,
    X.gate (le_sup_left.trans hd) le_sup_left,
    Z.gate (le_sup_right.trans hd) le_sup_right⟩

lemma canDrop (hd : g.head ≤ d) :
    ∃ f : g.extY.cut d ≅ Z.y.cut d, ∃ (h : Rise u) (x : X.Gate d h) (z' : Z.Gate d h),
      (g.allows g.diff).Pins x z' f.hom := by
  obtain ⟨h,x,z'⟩ := g.gate hd
  obtain ⟨f,hf⟩ := (g.allows g.diff).pin_exists x z'
  exact ⟨f,h,x,z',hf⟩


/-- Canonical exterior comparison at depth d. -/
def drop (hd : g.head ≤ d) :
    g.extY.cut d ≅ Z.y.cut d :=
  (g.canDrop hd).choose

lemma Allows.pins_drop {g : Splice X Z p} {D : SplitZone s t z} {n}
    (v : g.Allows D n)
    (x : X.Gate d h) (z' : Z.Gate d h) :
    v.Pins x z' (g.drop (g.deep x z')).hom := by
  obtain rfl := D.sdiff_left
  obtain ⟨_,_,_,p⟩ := (g.canDrop (g.deep x z')).choose_spec
  obtain ⟨_,hf⟩ := v.pin_exists x z'
  exact (p.eq hf).symm ▸ hf

lemma drop_shift
    (hd : g.head ≤ d) {d' : Rise u} (hle : d ≤ d') :
    (g.drop (hd.trans hle)).hom ≫ Z.y.cutπ d' d =
      g.extY.cutπ d' d ≫ (g.drop hd).hom := by
  obtain ⟨h,x,z'⟩ := g.gate hd
  obtain ⟨h',x',z''⟩ := g.gate (hd.trans hle)
  have le : h ≤ h ⊔ h' := le_sup_left
  let v := g.allows g.diff
  exact (v.pins_drop x' z'').shift (v.pins_drop (x.rise le) (z'.rise le)) hle le_sup_right


lemma drop_pull
    (a : (Bgt.basic u).Change (Bgt.basic w) r) (hd : g.head ≤ d) :
    (e.exactPull z a.param).mapIso (g.drop hd) =
      (g.pull a).drop (d := d.pull _ a.param) (fun _ => hd _) := by
  obtain ⟨_,x,z'⟩ := g.gate hd
  apply Iso.ext
  exact (((g.allows g.diff).pins_drop x z').pull _ _ _ a).eq
    (((g.allows g.diff).pull a).pins_drop (x.pull a) (z'.pull a))


@[instance_reducible] def spool : PCat.CableSpool g.extY Z.y where
  h := g.head
  wire i :=
    { atLevel := fun {m} hm =>
        (g.point i).drop (d := Rise.const _ m) (fun _ => hm)
      proj := fun {m n} hm hn =>
        (g.point i).drop_shift (d := Rise.const _ m) (d' := Rise.const _ n)
          (fun _ => hm) (fun _ => hn) }

lemma wireDrop (hd : g.head ≤ d) (i : I) :
    (((e.region z).base u).can_point i).arch.functor.mapIso (g.drop hd) =
      (g.spool.wire i).atLevel (hd i) :=
  g.drop_pull ((Bgt.basic u).change_point i) hd

lemma head_bound : ∃ c : ℝ, ∀ i, (g.head i : ℝ) ≤ c := by
  obtain ⟨a,_,ha⟩ := X.head_bound
  obtain ⟨b,_,hb⟩ := Z.head_bound
  refine ⟨max (a * 1) (b * 1), fun i => ?_⟩
  rw [head,Rise.sup_apply,Nat.cast_max]
  exact max_le_max (ha i) (hb i)


lemma light : g.spool.Light := by
  let w (j : I × ℕ) := |u j.1| + ell j.2
  have hr : Lin w (fun j => u j.1) := by unfold w; growth_bound
  have a : (Bgt.basic u).Change (Bgt.basic w) Prod.fst :=
    Bgt.change_basic u hr
  let d : Rise w := (g.pull a).head ⊔ ⟨Prod.snd, by unfold w; growth_bound⟩
  have hd : (g.pull a).head ≤ d := le_sup_left
  refine g.spool.packed ?_ (d := d) hd (fun _ => le_max_right ..)
    ((g.pull a).drop hd) ((g.pull a).wireDrop hd)
  change Poly u (fun i => (g.head i : ℝ) / 1)
  obtain ⟨c,hc⟩ := g.head_bound
  exact (Poly.const u c).of_le' (fun i => by rw [div_one,abs_of_nonneg (by positivity)]; exact hc i)

/-- Static isomorphism reconstructed at all depths. -/
def pass : g.extY ≅ Z.y := g.light.wind

lemma static : g.pass.hom.Static := g.light.hom.static

lemma forward : Forward g.pass.hom := g.light.hom.forward

lemma inverse_forward : Forward g.pass.inv := g.light.inv.forward

lemma respects (d : PLevel u) (hd : g.head.level ≤ d) :
    g.pass.hom.floor.Respects d d :=
  g.light.hom.respects hd

lemma cut_pass (hd : g.head ≤ d) :
    g.pass.hom.cut d d = (g.drop hd).hom :=
  g.light.cut hd _ (g.wireDrop hd)


lemma pass_pull (a : (Bgt.basic u).Change (Bgt.basic w) r) :
    (PCat.reindex (a.can e z)).mapIso g.pass = (g.pull a).pass := rfl

lemma Allows.pins_pass {g : Splice X Z p} {D : SplitZone s t z} {n}
    (v : g.Allows D n)
    (x : X.Gate d h) (z' : Z.Gate d h) :
    v.Pins x z' (g.pass.hom.cut d d) := by
  rw [g.cut_pass (g.deep x z')]
  exact v.pins_drop x z'

end Splice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior
