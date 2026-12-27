module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Reassembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Span
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.ReadThread

/-!
# Filtered readings on threads

Realize each reading by a kernel in systems. Piece projections detect
lifting and delay. Thus geometric delay estimates on threads imply
(strict) delay estimates on readings by guarded reassembly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Stars
open Model

universe v u

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
  {C : Type u} [Category.{v} C] [Abelian C]
  [HasCofilteredLimitsOfSize.{v,v} C]
  {X : Subtype p ⥤ Pro C}
  (D : Filtered X)

attribute [local instance] Abelian.hasFiniteBiproducts

set_option backward.isDefEq.respectTransparency false

variable (t : Thread p)

/-- The zigzag, at its fixed root. -/
def fixedRail : Rail t.len (Subtype (Fixed p t.root)) where
  piece i := ⟨_, (t.piece i).property, t.weave.piece_root i⟩
  overlap i := ⟨_, (t.overlap i).property, t.weave.overlap_root i⟩
  left i := homOfLE (leOfHom (t.rail.left i))
  right i := homOfLE (leOfHom (t.rail.right i))

def piece (i) : Model (X.obj (t.piece i)) :=
  D.rooted t.root _ (t.weave.piece_root i)

def overlap (i) : Model (X.obj (t.overlap i)) :=
  D.rooted t.root _ (t.weave.overlap_root i)

def rail : Rail t.len (Sys C) :=
  (fixedRail t).post (D.root t.root)

section
omit [Abelian C]
lemma piece_eq (i) : D.piece t i = D.model (t.piece i) := D.rooted_eq ..

lemma left_tracks (i) : Tracks (D.piece t _) (D.overlap t i)
    (X.map (t.rail.left i)) ((D.rail t).left i) :=
  D.rooted_tracks _ _ _ _

lemma right_tracks (i) : Tracks (D.piece t _) (D.overlap t i)
    (X.map (t.rail.right i)) ((D.rail t).right i) :=
  D.rooted_tracks _ _ _ _

end

variable {t}

/-- Model of a reading by compatible legs (kernel) in systems. -/
structure Cover (r : Reading X t) where
  carrier : Model r.obj
  legs : (D.rail t).Legs carrier.sys
  core : Rail.Core legs
  track i : Tracks carrier (D.piece t i) (r.π i) (legs.π i)

variable {D} {r : Reading X t}

namespace Cover

variable (M : D.Cover r)

omit [Abelian C] in
lemma lifts_π (i) : Lifts M.carrier (D.model (t.piece i)) (r.π i) := by
  rw [← piece_eq]
  exact (M.track i).lifts

lemma detect {Y : Pro C} (N : Model Y) (f : Y ⟶ r.obj)
    (h : ∀ i, Lifts N (D.model (t.piece i)) (f ≫ r.π i)) :
    Lifts N M.carrier f := by
  have H i : Lifts N (D.piece t i) (f ≫ r.π i) := by rw [piece_eq]; exact h i
  let c : (D.rail t).Legs N.sys := {
    π := fun i => (H i).map
    eq := fun i => ((H _).tracks.square (D.left_tracks t i)
      (H _).tracks (D.right_tracks t i)).mpr (by simp [Reading.π_map])
  }
  refine ⟨M.core.lift c, tracks_iff.mpr (r.hom_ext fun i => ?_)⟩
  rw [← ((tracks_germ _).comp (M.track i)).germ_eq, M.core.lift_π]
  exact (H i).tracks.germ_eq

lemma delay {Y : Pro C} (N : Model Y) (f : Y ⟶ r.obj) (d : ℝ)
    (h : ∀ i, Delay N (D.model (t.piece i)) (f ≫ r.π i) d) :
    Delay N M.carrier f d :=
  delay_source_iff.mpr (M.detect _ _ fun i => delay_source_iff.mp (h i))

variable {u : Thread p}

section
variable {s : Reading X u}

variable {b : Base ι G}
  (hp : Habitat b p) (hx : D.Cuts) (hs : D.Speed)

include hp hx hs

lemma approaches_proj (d : ℝ) (A : Subtype p) (a : t.Sends A.val)
    (h : ∀ z ∈ A.val.mask, d ≤ z.t t.root - z.t A.val.root) :
    Approaches M.carrier (D.model A) (r.proj A a) d :=
  r.propagation hp A a (fun B f => Approaches M.carrier (D.model B) f d)
    (fun _ k i f _ lt => by
      have v := (hx.approaches hs d f (fun z hz => by
        rw [t.weave.piece_root, ← k.root]
        exact h z (k.le.2 hz))) _ lt
      simpa using (M.lifts_π i).delay.comp v)
    (fun c k _ g => hx.reassemble M.carrier d c k g)

/-- Geometric delay gives a strict estimate on reading restriction. -/
lemma approaches_res (N : D.Cover s) (h : t ≤ u) (d : ℝ) (hd : t.Delay d u) :
    Approaches M.carrier N.carrier (r.res s h) d := by
  intro a lt
  refine N.delay _ _ _ fun j => ?_
  rw [r.res_π]
  exact M.approaches_proj hp hx hs d _ _ (fun z hz => by
    rw [u.weave.piece_root]
    exact hd z ⟨j, hz⟩) _ lt

end

/-- Change thread by equality. -/
def adjust (h : t = u) : D.Cover (r.adjust h) where
  carrier := M.carrier
  legs := by cases h; exact M.legs
  core := by cases h; exact M.core
  track := by cases h; exact M.track

end Cover

variable (D) (r)

/-- Any reading has a model from the kernel in systems. -/
lemma exists_cover [AB5StarOfSize.{v,v} C] : Nonempty (D.Cover r) := by
  let q := D.rail t
  obtain ⟨K,d,hd⟩ := q.exists_core
  have good : K.Good := by
    let f : K ⟶ ⨁ q.piece := biproduct.lift d.π
    have : Mono f := ⟨fun a b h => hd.hom_ext fun i => by
      simpa [f] using h =≫ biproduct.π _ i⟩
    exact Sys.Good.of_mono f (Sys.Good.biproduct _ fun _ => D.good _ _)
  let k := d.post Sys.run
  have hk : Rail.Core k := hd.post Sys.run
  let a : q.post Sys.run ⟶ t.eval X := (fixedRail t).change (D.iso t.root).hom
  let b : t.eval X ⟶ q.post Sys.run := (fixedRail t).change (D.iso t.root).inv
  obtain ⟨f, hf⟩ := r.core.lift_exists (k.map a)
  obtain ⟨g, hg⟩ := hk.lift_exists (r.legs.map b)
  change ∀ i, f ≫ r.legs.π i = k.π i ≫ (D.piece t i).iso.hom at hf
  change ∀ i, g ≫ k.π i = r.legs.π i ≫ (D.piece t i).iso.inv at hg
  have hfg : f ≫ g = 𝟙 _ := hk.hom_ext fun i => by
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]

  have hgf : g ≫ f = 𝟙 _ := r.core.hom_ext fun i => by
    rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  exact ⟨⟨⟨K, good, ⟨f,g,hfg,hgf⟩⟩, d, hd, fun i => (hf i).symm⟩⟩

variable {D} {r}

lemma Cuts.epi_right (h : D.Cuts) (t : Thread p) (i) :
    Epi ((D.rail t).right i) :=
  h.epic t.root ((fixedRail t).right i)
    ((t.weave.piece_face _).trans (t.weave.overlap_face _).symm)
    ((t.weave.piece_root _).trans (t.weave.overlap_root _).symm)

omit [HasCofilteredLimitsOfSize.{v,v} C] in
lemma gr_core {n : ℕ} {q : Rail n (Sys C)} {K} {d : q.Legs K}
    (core : Rail.Core d) (epi : ∀ i, Epi (q.right i))
    (pieces : ∀ i, (q.piece i).Strict) (overlaps : ∀ i, (q.overlap i).Strict) :
    Rail.Core (d.post Sys.gr) := by
  let e : Parts q.piece _ := Parts.product .finite
  let o : Parts q.overlap _ := Parts.product .finite
  have s : IsSES ((d.post Sys.gr).ι (e.map Sys.gr))
      ((q.post Sys.gr).diff (e.map Sys.gr) (o.map Sys.gr)) := by
    rw [Rail.Legs.ι_post, Rail.diff_post]
    exact Sys.gr_ses (core.ses e o epi)
      (Sys.strict_of_limit _ (limit.isLimit _) (fun i => pieces _))
      (Sys.strict_of_limit _ (limit.isLimit _) (fun i => overlaps _))
  exact .of_kernel _ _ s.isKernel

lemma Cover.gr (M : D.Cover r) (h : D.Cuts) :
    Rail.Core (M.legs.post Sys.gr) :=
  gr_core M.core (h.epi_right t) (fun _ => (D.good _ _).strict)
    (fun _ => (D.good _ _).strict)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered
