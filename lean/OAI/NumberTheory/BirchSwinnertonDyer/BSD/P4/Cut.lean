module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Helm

/-! # Arithmetic sector projections on shore ribbons -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open Ribbon Wide Depth Shore

namespace Ribbon.Valid

variable {C : Context} {X Y : Ribbon}
variable (hx : X.Valid C) (hy : Y.Valid C) (A : Primary)
variable {s t : Set (ℝ → ℝ)}

/-- Cutoff sector projection -/
abbrev clock (q : ℝ) := C.helm.clock hx A q

abbrev cutSight (s : Set (ℝ → ℝ)) : (hx.shore A).B ⟶ (hx.shore A).B :=
  ((hx.clock (.template A.obj) 0).cut s).localMap Shore.arch

lemma cut_links (q) (s : Set (ℝ → ℝ)) :
    Links (hx.cutSight A s) ((hx.clock A q).cut s) := by
  by_cases h : IsSector X.star.face s
  · exact C.helm.beta hx A q h
  · unfold cutSight clock
    rw [C.helm.junk hx _ _ h,C.helm.junk hx _ _ h]
    exact Links.zero

def cut (s : Set (ℝ → ℝ)) : hx.shore A ⟶ hx.shore A where
  betti := hx.cutSight A s
  lift q := ⟨q,_,hx.cut_links A q s⟩

lemma cut_betti (s : Set (ℝ → ℝ)) : (hx.cut A s).betti = hx.cutSight A s := rfl

lemma rep_cut (s : Set (ℝ → ℝ)) (q) : (hx.cut A s).Rep ((hx.clock A q).cut s) :=
  hx.cut_links A q s

lemma reaches_cut (s : Set (ℝ → ℝ)) (q) : (hx.cut A s).Reaches q q :=
  (hx.rep_cut A s q).reaches

lemma cut_junk (h : ¬ IsSector X.star.face s) : hx.cut A s = 0 :=
  ((hx.rep_cut A s 0).injective .zero).mp (C.helm.junk hx A 0 h)

abbrev rays : SectorProj X.star.face (hx.shore A) where
  cut := hx.cut A
  empty := ((hx.rep_cut A _ 0).injective .zero).mp (hx.clock A 0).empty
  univ := ((hx.rep_cut A _ 0).injective (.id _ _)).mp (hx.clock A 0).univ
  inter hs ht := ((hx.rep_cut A _ 0).injective
    ((hx.rep_cut A _ 0).comp (hx.rep_cut A _ 0))).mp ((hx.clock A 0).inter hs ht)
  compl hs := ((hx.rep_cut A _ 0).injective
    ((hx.rep_cut A _ 0).sub (hx.rep_cut A _ 0))).mp ((hx.clock A 0).compl hs)

lemma rays_support : (hx.rays A).SupportedOn X.times :=
  fun _ hs d =>
    ((hx.rep_cut A _ 0).injective .zero).mp (C.helm.support hx A 0 hs d)

lemma allows_cut {p} (h : X.ShortAt p) (s : Set (ℝ → ℝ)) (i) :
    (hx.cut A s).Allows p i i := by
  by_cases hs : IsSector X.star.face s
  · exact (hx.rep_cut A s 0).allows.mpr ((C.helm.strict hx A 0 h hs).refl i)
  · rw [hx.cut_junk A hs]; exact .zero

@[reassoc] lemma ferry_cut (h : X.Via Y) (hs : IsSector X.star.face s) :
    hx.ferry hy h A ≫ hy.cut A s = hx.cut A s ≫ hx.ferry hy h A := by
  obtain ⟨r,e⟩ := (hy.arithmetic.switch_eventually h.star 0).exists
  have w := hx.rep_ferry hy h (A := A) (.inl e)
  exact ((w.comp (hy.rep_cut A s r)).injective ((hx.rep_cut A s 0).comp w)).mp
    (C.helm.ferry hx hy h A e hs)


@[reassoc] lemma coeff_cut {A B : Primary} (f : A ⟶ B) (hs : IsSector X.star.face s) :
    (hx.coeff f).carry ≫ hx.cut B s = hx.cut A s ≫ (hx.coeff f).carry :=
  let w := (hx.coeff f).rep 0
  ((w.comp (hx.rep_cut B s 0)).injective ((hx.rep_cut A s 0).comp w)).mp
    (C.helm.coeff hx f 0 hs)

/-- A clip section at cutoff. -/
abbrev undo (h : X.Clip Y s) (q) :=
  C.helm.undo hx hy h A q

abbrev undoSight (h : X.Clip Y s) :
    (hy.shore A).B ⟶ (hx.shore A).B :=
  (hx.undo hy (.template A.obj) h 0).localMap Shore.arch

lemma undo_links (h : X.Clip Y s) (q) :
    Links (hx.undoSight hy A h) (hx.undo hy A h q) := by
  let f := hx.steer hy h.steer A
  have w : f.carry.betti ≫ hx.undoSight hy A h = (hx.cut A s).betti := by
    dsimp only [f]
    rw [← hx.ferry_steer hy h.steer, ferry_betti]
    exact congrArg (fun m => m.localMap Shore.arch)
      (C.helm.undo_src hx hy h (.template A.obj) 0)
  have z : f.sea q ≫ hx.undo hy A h q = (hx.clock A q).cut s :=
    C.helm.undo_src hx hy h A q
  have : IsSplitEpi ((f.sea q).localMap Shore.arch) :=
    (h.swell hx hy A).localMap q Shore.arch
  rw [Links, ← cancel_epi ((f.sea q).localMap Shore.arch),
    ← (f.rep q).beta_assoc,w,(hx.rep_cut A s q).beta,
    ← Category.assoc, ← Atlantic.Hom.localMap_comp,z]


def unclipShip (h : X.Clip Y s) : hy.shore A ⟶ hx.shore A where
  betti := hx.undoSight hy A h
  lift q := ⟨q,_,hx.undo_links hy A h q⟩

lemma unclip_betti (h : X.Clip Y s) :
    (hx.unclipShip hy A h).betti = hx.undoSight hy A h := rfl

lemma rep_unclip (h : X.Clip Y s) (q) :
    (hx.unclipShip hy A h).Rep (hx.undo hy A h q) :=
  hx.undo_links hy A h q

lemma reaches_unclip (h : X.Clip Y s) (q) :
    (hx.unclipShip hy A h).Reaches q q :=
  (hx.rep_unclip hy A h q).reaches

lemma allows_unclip (h : X.Clip Y s) {p} (k : X.ShortAt p) (i) :
    (hx.unclipShip hy A h).Allows p i i :=
  (hx.rep_unclip hy A h 0).allows.mpr ((C.helm.undo_strict hx hy h A 0 k).refl i)

@[reassoc] lemma ferry_unclip (h : X.Clip Y s) :
    hx.ferry hy h.via A ≫ hx.unclipShip hy A h = hx.cut A s := by
  rw [hx.ferry_steer hy h.steer]
  exact ((((hx.steer hy h.steer A).rep 0).comp (hx.rep_unclip hy A h 0)).injective
    (hx.rep_cut A s 0)).mp (C.helm.undo_src hx hy h A 0)


@[reassoc] lemma unclip_ferry (h : X.Clip Y s) :
    hx.unclipShip hy A h ≫ hx.ferry hy h.via A = hy.cut A s := by
  rw [hx.ferry_steer hy h.steer]
  exact (((hx.rep_unclip hy A h 0).comp ((hx.steer hy h.steer A).rep 0)).injective
    (hy.rep_cut A s 0)).mp (C.helm.undo_tgt hx hy h A 0)

@[reassoc] lemma coeff_unclip {A B : Primary} (f : A ⟶ B) (h : X.Clip Y s) :
    (hy.coeff f).carry ≫ hx.unclipShip hy B h = hx.unclipShip hy A h ≫ (hx.coeff f).carry := by
  have := (h.crest hx hy A).epi
  rw [← cancel_epi (hx.ferry hy h.via A), ferry_coeff_assoc, ferry_unclip,
    ferry_unclip_assoc, coeff_cut _ _ h.sector]

end Ribbon.Valid

@[reassoc] lemma Branch.Run.prune_cut {C : Context} {X Y : Ribbon} {b : Branch}
    (g : b.Run C X Y) (A : Primary) {s} (hs : IsSector Y.star.face s) :
    (g.prune A).carry ≫ g.tgt.cut A s = g.src.cut A s ≫ (g.prune A).carry :=
  let w := (g.prune A).rep 0
  ((w.comp (g.tgt.rep_cut A s 0)).injective ((g.src.rep_cut A s 0).comp w)).mp
    (C.helm.prune g A 0 hs)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
