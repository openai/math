module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Weather
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Fuse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Fuse

/-!
# Wage stability along a disk corridor
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

open ArcRY Supply Cyc Nub Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {p : Nat.Primes} {l : g.setup.Scope p}
    {floor : ℕ} (r : Sash g l floor)
    (ff : Crown.Fuse) (hp : ¬ p.val ∣ g.setup.n)
    {j : ℕ} {Z : Finset ℕ}

namespace Sash

variable {v : Vesper l (fun _ => g.slot l)}

private lemma blends {z z' : (g.arcRise l).Tags}
    (h : ∀ i, Pale (z () i)) (h' : ∀ i, Pale (z' () i)) :
    (g.ribbon (l.twilight floor)).stamp.Blends z z' := by
  have hd : ((1 : ℕ+) : ℝ) * (g.ribbon (l.twilight floor)).stamp.depth ≤ Real.log p := by
    have e := g.ribbon_depth (l.twilight floor) (l.twilight_sq floor)
    norm_num at e ⊢
    linarith [logpos p]
  exact fun _ i => .inr ⟨rfl,1,rfl,Tags.integralDepth_antitone hd (h i),
    Tags.integralDepth_antitone hd (h' i)⟩

lemma loc_eq (hj : j ∈ Z) {t : Venue l (fun _ => g.slot l)} (x : t.Pose Z) :
    (r.legend j).loc x = r.k.loc (fun _ => t.tag j) (fun _ => x.pair ⟨j,hj⟩) :=
  (r.k.province.loc_mem x hj).trans (r.k.province_site (z:=fun _ => t.tag j) (x.pair ⟨j,hj⟩))

variable (hv : ∀ z : v.b.End, ∀ i, Pale ((v.point z.val).tag j i))
include ff hv

lemma fused (hj : j ∈ Z) :
    v.Fused (r.legend j).O (r.legend j).loc Z := by
  intro z z' P P' _ h a _
  refine congrArg a ((loc_eq r hj P).trans (Eq.trans ?_ (loc_eq r hj P').symm))
  refine (ff r.k).still ?_ zero_lt_one (fun _ => h ⟨j,hj⟩)
  exact blends (hv z) (hv z')

include hp in
lemma anchor (hj : j ∈ Z) {t : Venue l (fun _ => g.slot l)} {z : v.a.End}
    (ht : ∀ i, Pale (t.tag j i))
    (hg : v.Like z.val j (t.tag j)) :
    v.Anchor (r.legend j).O (r.legend j).loc Z z t := by
  refine v.anchor (r.legend j).O (r.legend j).loc Z (r.fused ff hv hj) ?_
  intro P P' _ h a _
  refine (congrArg a ((loc_eq r hj P').trans (Eq.trans ?_ (loc_eq r hj P).symm))).symm
  refine (ff r.k).touch hp ?_ (fun _ => hg) (fun _ => h ⟨j,hj⟩)
  exact blends (hv (v.inc z)) ht

end Sash

namespace ArcRY.Stride

variable {s : Stage g.d.N} {y : s.Packet}
    {d : Stride p y} (X : Col → g.clock.Color)

lemma Thick.pale (h : d.Thick) (z : d.band.a.End) (j) :
    g.PaleAt l (d.t g l X z.val) j :=
  g.coast_pale l X h.high
    (h.2.trans ((half_lt_self d.band.mine_pos).le.trans z.prop.1.le)) j

set_option backward.isDefEq.respectTransparency.types false in
lemma Thick.points (h : d.Thick) (j) (z : d.band.b.End) (i) :
    Pale (((d.ves g l X).point z.val).tag j i) := by
  change Pale ((g.stringsAlong y p d.k i).tag _)
  rcases i with ((i|i)|i)
  · exact pale_beta p
  · simp only [Config.stringsAlong, Sum.elim_inl, Sum.elim_inr]
    split
    · change Pale (Tag.F 0 _)
      rw [Tag.F_zero,Pale,tag_α _ z.val.prop.disk]
      exact ideal_anti (h.2.trans z.prop.1.le) z.val.prop.tall
    · rename_i e
      exact diskTag_deep _ (h.high _ e)
  · exact Fin.elim0 i

end ArcRY.Stride

lemma Config.PaleAt.eventually {t} (h : g.PaleAt l t j)
    {I : Type} {U : UFrame I} {f} {T}
    (c : Terrain.Climate U f T t) (hj : j ∈ f.slots) :
    ∀ᶠ i in U.f, g.PaleAt l (T i) j := by
  refine eventually_all.mpr fun k => ?_
  filter_upwards [c.venue j hj k (Real.log p)] with i hi
  rw [Pale,← sub_add_sub_cancel _ (t.venue.tag j k).α]
  exact add_mem hi (h k)

namespace ArcRY.Stride

open Wall

variable {s : Stage g.d.N} {y : s.Packet}
    {d : Stride p y} (h : d.Thick)
    {X : Col → g.clock.Color} {f : Face}
    (hx : ∀ a ∈ f, g.d.Range g.clock (Real.log p) (X a))
    {a : Census} [Bunker.EstateAPI l.ground]
    {r} (hr : r.Accepted a)

include ff hp h hx hr

lemma palm (hj : j ∈ f.slots) {I : Type} (U : UFrame I) :
    Vesper.Delight U f (fun _ => d.ves g l X)
      (fun t => t.Fits f ∧ (a.emblem l).OpenAt (r.legend j) t.venue)
      (fun _ => (d.ves g l X).Anchor (r.legend j).O (r.legend j).loc {j}) where
  tunes i _ := .of_forall fun _ => d.tunes _ _ _ h i
  trap := by
    intro J V ρ z hz
    obtain ⟨w,o,c⟩ := harbor l hx (d := d) (.of_forall fun _ => rfl) hz
    have pale := h.pale (l:=l) X o j
    refine ⟨w,_,c,⟨fits l hx _,hr.openAt (g.bay_standard _ _ _) pale⟩,?_⟩
    exact ((pale.eventually c.climate hj).and c.stays).mono fun _ ha =>
      r.anchor ff hp (h.points X j) (Finset.mem_singleton_self j) ha.1 (ha.2 j hj)

end ArcRY.Stride
end OAI.NumberTheory.Langlands.ArithmeticShtukas
