module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit

/-!
# Pins and incidence on stars

Includes the domination rule for stars in scenes
(`Venue.inc_of_domination`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P2 P4 SharedCat

open P3.Stars

variable {s : Setting} {P : Platform s} {i j : ℝ}

namespace Venue

variable (S : Venue s.k)

lemma cuts_eq_rails (h : P.Has S.face) : P.cuts S.scene = P.rails S := by
  rw [P.rails_edge S h]
  simp only [Platform.cuts,scene,List.reverse_append,List.reverse_singleton,
    ← List.map_reverse,List.singleton_append,List.map_cons,List.map_map]
  rfl

lemma cuts_rails (h : P.Has S.face) : (P.cuts S.scene).Perm (P.rails S) := by
  rw [S.cuts_eq_rails h]

lemma coat_cell (c) : (S.coat c).cell = S.scene.cell (.lead S.root c) := by
  have h := S.scene.tight.has
  rw [← S.scene.table.addr_stage S h]
  unfold Platform.stage
  rw [← S.cuts_eq_rails h]
  exact Platform.addr_cuts (q := .lead S.root c) h S.root_mem

/-- Root dress (deck presentation). -/
@[instance_reducible] def medal (c) : Blank S.scene (.lead S.root c) :=
  ⟨S.root_mem,S.coat c,S.valid_coat c,S.support c,S.coat_cell c⟩

abbrev lining := (S.base.wire s.C).dressB s.v (0:ℤ) S.rim

lemma lining_cell : S.lining.cell = S.scene.cell .stripe :=
  let a := congrArg TCell.ps (S.coat_cell 0)
  let b := congrArg TCell.d (S.coat_cell 0)
  TCell.ext rfl a b

lemma lining_support : S.lining.support = S.face := s.C.live_nominal _

@[instance_reducible] def plain : Blank S.scene .stripe :=
  ⟨True.intro,S.lining,S.valid.dressB ..,S.lining_support,S.lining_cell⟩

lemma rim_pin : S.scene.Pin S.root S.rim := S.pin_iff.mpr ⟨rfl,rfl⟩

/-- Use the venue depth already chosen. -/
lemma drops_deep (hi : i ∈ S.face) : S.scene.Drops (.pin i S.deep) := by
  have d := Scene.drops S.rim_pin
  by_cases e : i = S.root
  · subst i
    exact d.pin_mono S.enough.rim
  · exact d.next (S.leaf_edge ⟨hi,e⟩) (S.enough.buys i hi)

lemma Ready.inc {B : Desk s.k} {S : Venue s.k}
    (p : Ready B S S.deep) : B.scene.Inc S.house := by
  apply Scene.inc p.face.subset
  rintro (⟨i,t⟩|_) m
  · obtain ⟨hi,rfl⟩ := B.chest.pin_iff.mp m
    by_cases e : i ∈ S.face
    · exact ((S.drops_deep e).pin_mono (p.deep e)).inc (S.scene.light_inc _)
    have : i = s.k.o :=
      (Finset.mem_insert.mp (p.face.subset hi)).resolve_right e
    subst i
    have q : S.house.Pin s.k.o s.R.b :=
      (S.scene.light_pin _).mpr (.inr ⟨e,rfl,rfl⟩)
    exact (Scene.drops q).pin_mono (B.basic _)
  exact (B.chest.no_edge m).elim

end Venue

namespace Platform
variable {S T : Venue s.k}

lemma outfit_rails (h : P.Has S.face) : P.Outfit S.face (P.rails S) := by
  rw [← S.cuts_eq_rails h]
  exact S.scene.outfit h

lemma safe_rails (h : P.Has S.face) :
    P.Safe S.face (P.rails S) (fun _ => S.deep) := by
  refine ⟨h,(outfit_rails h).solid,(outfit_rails h).bare,fun i m => ?_⟩
  rw [← S.cuts_eq_rails h]
  exact S.drops_deep m h

lemma film_stage (h : P.Has S.face) (c) :
    (P.stage S c).Film P.i (S.coat c) := by
  unfold stage
  rw [← S.cuts_eq_rails h]
  exact (S.medal c).medal h

lemma mem_leaves {q} (h : P.Has S.face) :
    q ∈ P.leaves S ↔ ∃ i j w, S.scene.Edge i j w ∧ P.edge i j w = q := by
  have e := P.rails_edge S h
  rw [P.rails_eq,List.cons.injEq] at e
  rw [e.2]
  simp [S.edge_iff,Aster.Leaf,Finset.mem_erase,and_comm]

lemma restr_domination (le : S.toAster ≤ T.toAster) (h : P.Has T.face) :
    P.Restr (P.leaves S) (P.leaves T) :=
  (P.lays S (h.mono le.1) 0).spokes_restr_probe (P.lays T h 0)
    (fun _ => (Aster.uniform_le ..).mpr le)

end Platform

variable {S T : Venue s.k} {X Y : Scene s}

namespace Scene

/-- Every spoke of the first (edge more generally) occurs in the second,
in one orientation or the other. -/
def EdgesIn (X Y : Scene s) : Prop :=
  ∀ ⦃i j w⦄, X.Edge i j w →
    Y.Edge i j w ∨ ∃ v, Y.Edge j i v ∧ w = v.transpose

lemma EdgesIn.refl (X : Scene s) : X.EdgesIn X := fun _ _ _ => Or.inl

lemma EdgesIn.carry (h : X.EdgesIn Y) {w} (e : X.Edge i j w) (P : Platform s) :
    ∃ a b v, Y.Edge a b v ∧ P.edge a b v = P.edge i j w := by
  rcases h e with f|⟨v,f,rfl⟩
  · exact ⟨_,_,_,f,rfl⟩
  exact ⟨_,_,_,f,(P.edge_flip i j v).symm⟩

end Scene

namespace Venue

lemma inc_of_domination (le : S.toAster ≤ T.toAster)
    (src : X.EdgesIn S.scene) (tgt : T.scene.EdgesIn Y)
    (sub : X.face ⊆ Y.face) (tsub : T.face ⊆ Y.face)
    (pin : ∀ i t, X.Pin i t → Y.Drops (.pin i t)) :
    X.Inc Y := by
  apply Scene.inc sub
  rintro (_|⟨i,j,w⟩) m
  · exact pin _ _ m
  intro P h
  have a := h.mono tsub
  have b : P.leaves T ⊆ P.cuts Y := by
    intro q k
    obtain ⟨_,_,_,e,rfl⟩ := (Platform.mem_leaves a).mp k
    obtain ⟨_,_,_,m',eq⟩ := tgt.carry e P
    rw [← eq]
    exact P.edge_cuts m'
  have d : P.edge i j w ∈ P.leaves S :=
    (Platform.mem_leaves (a.mono le.1)).mpr (src.carry m P)
  exact ((Platform.restr_domination le a).trans (P.W.station.restr b)).kills d

/-- Root pin condition from payment, to restrict in an actual deck
arrow without charging an unnecessarily large duration. -/
lemma drops_paid (le : S.toAster ≤ T.toAster)
    (pay : S.base.star.Buys T.base.star s.v (-(S.rim : ℝ)) (-(T.rim : ℝ))) :
    T.scene.Drops (.pin S.root S.rim) := by
  have d := Scene.drops T.rim_pin
  by_cases e : S.root = T.root
  · rw [e]
    exact d.pin_mono (neg_le_neg_iff.mp (pay.same e))
  · exact d.next (T.leaf_edge ⟨le.1 S.root_mem,e⟩) (pay.move e)

lemma inc_paid (le : S.toAster ≤ T.toAster)
    (pay : S.base.star.Buys T.base.star s.v (-(S.rim : ℝ)) (-(T.rim : ℝ))) :
    S.scene.Inc T.scene := by
  apply inc_of_domination le (.refl _) (.refl _) le.1 Finset.Subset.rfl
  intro i t m
  obtain ⟨rfl,rfl⟩ := S.pin_iff.mp m
  exact drops_paid le pay

lemma Shrink.inc (e : S.Shrink T) : S.scene.Inc T.scene :=
  inc_paid e.le ((Aster.buys_same e.root).mpr (by rw [e.rim]))

lemma Strike.buys (u : S.Strike T) :
    S.base.star.Buys T.base.star s.v (-(S.rim : ℝ)) (-(T.rim : ℝ)) := by
  apply Aster.Buys.shift
  have h : S.base.star.shiftFee T.base.star s.v (-(S.rim : ℝ)) +
      S.base.star.cost T.base.star s.Y s.v ≤ -(T.rim : ℝ) := u.pay
  rwa [u.turn.cost,add_zero] at h

lemma Strike.inc (e : S.Strike T) : S.scene.Inc T.scene :=
  inc_paid e.turn.le e.buys

lemma Strike.house_inc (e : S.Strike T) : S.house.Inc T.house := e.inc.light _ e.turn.kin

end Venue

/-! ## The empty box

No active axes: no cuts and scalar coefficient. So the projective
is already the bare unit. It only serves as a possible source here.
-/

open Platform

namespace Platform

lemma bare_medal (P : Platform s) : P.Medal 1 [] s.C.bare := by
  apply show_film ((Outfit.empty P).solid _) s.C.bare_valid
  · rw [s.C.bare_support]; exact Set.empty_subset _
  · rw [s.C.bare_cell]
    exact TCell.ext (by
      change (1 : P.Word).reaxis P.k = 1
      simp) rfl P.stamp_d

lemma bare_restr (P : Platform s) (X : Scene s) :
    P.Restr [] (P.cuts X) := P.W.station.restr (by simp)

end Platform

namespace Blank

variable (A : Blank X .stripe)

/-- Activating from the empty box. -/
abbrev start : s.C.bare.raw ⟶ A.raw := s.C.bare.res A.dress

lemma pass_start (h : P.Has X.face) :
    Pass P.bare_medal (A.medal h) (P.bare_restr X) A.start := by
  have r : CanPass s.C.bare A.dress :=
    canPass_of X.block X.nonempty fun Q g =>
      ⟨_,_,_,Q.bare_medal,A.medal g,Q.bare_restr X⟩
  exact r _ _ _

lemma over_start : s.Over X.face A.start :=
  (A.pass_start X.tight.has).over (confined_table X)

lemma start_res (e : X.Inc Y) (B : Blank Y .stripe) :
    A.start ≫ A.res B = B.start :=
  let h := Y.tight.has
  ((A.pass_start (h.mono e.sub)).comp (e.pass A B h)).unique (B.pass_start h)

end Blank

namespace Chest

variable (B : Chest s)

lemma unit_start (h : ∀ i ∈ B.face, B.time i = s.R.b) (A : Blank B.scene .stripe) :
    s.UnitOver B.face A.start := by
  have has := B.scene.tight.has
  apply (A.pass_start has).unit (confined_table _)
  apply grows _ has B.face (Outfit.empty _) (places_one _ _)
  · rw [Finset.empty_union]; exact Finset.Subset.refl _
  · simp
  · intro i m
    exact B.scene.table.pin_cuts (B.pin_iff.mpr ⟨m,h i m⟩)
  · intro q m
    obtain ⟨(⟨i,t⟩|_),p,rfl⟩ := (B.scene.table.mem_cuts _).mp m
    · obtain ⟨n,rfl⟩ := B.pin_iff.mp p
      exact .inr ⟨_,n,by rw [h i n]; rfl⟩
    exact (B.no_edge p).elim

lemma critical_unit (h : ∀ i ∈ B.face, B.time i = s.R.b)
    (A : Blank B.scene .stripe) :
    ∃ e : Log.Raw.unit s.R.A ≅ A.raw, s.Over B.face e.hom ∧ s.Over B.face e.inv := by
  have bare : ∃ e : Log.Raw.unit s.R.A ≅ s.C.bare.raw,
      s.Over B.face e.hom ∧ s.Over B.face e.inv := by
    have t : B.scene.table.W.support B.scene.table.i = s.B.model.spread B.face :=
      WX.support_basis B.scene.block
    have g := B.scene.table.bare_medal.sees.cmp_over (B.scene.table.W.unitRep (.clear _))
    rw [t] at g
    exact ⟨_,g⟩
  obtain ⟨e,a,b⟩ := bare
  have u := B.unit_start h A
  have : IsIso A.start := u.1
  exact ⟨e ≪≫ asIso A.start, a.comp A.over_start, u.inv.comp b⟩

end Chest

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
