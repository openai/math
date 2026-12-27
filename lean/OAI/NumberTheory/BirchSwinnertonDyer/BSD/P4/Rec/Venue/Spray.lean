module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Venue.Rig

/-! # Hanging the compact object and testing on meromorphic kites -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive
open scoped BSD.P4.Rect.TopWeight



namespace BSD.P4.Rec.Venue
open SharedCat SplitCube Rect Shore Rope P3.Stars

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

attribute [local instance_reducible] IP.const PIP.const Pro.const

variable {I J K : Slab} {i : Face}

abbrev tent := E.B.along ⋙ E.Ra
abbrev foam := E.B.foamX E.J E.y

lemma epi_foam {i} (s : E.B.Rim) (h : s.val.face = i) :
    Epi (E.foam.proj s h.ge) := by
  refine Slice.Completion.eval_epi
    (l:=((E.B.fringes_laws E.p.guard E.y.good).toLaws.map E.spring))
    E.foam E.B.rim_domain ?_ s h
  intro a b k
  let f := (E.B.fringes E.p.guard E.y.good).arr k.le
  have := Restrict.waters_crest E.weak f (E.B.shortPond_crest _ _ _ _ k)
  exact inferInstanceAs (Epi (Pro.const.map ((Restrict.waters E.weak _).map f)))

def drop (h : Tall I) : E.tent ⟶ E.foil I :=
  Functor.whiskerLeft _ E.raw.RA ≫ E.gloss h

def spray (h : Tall I) : E.blue.F.diagram ⟶ E.foil I :=
  Functor.whiskerLeft E.B.along (E.B.wake E.J E.y).k ≫ E.drop h

lemma hang_eq (h : Tall I) :
    E.hang h = box.cochainFunctor.map (E.drop h) := by
  rw [drop,Functor.map_comp]; rfl

lemma mer_hang (h : Tall I) :
    E.merIn ≫ E.hang h = box.cochainFunctor.map (E.spray h) := by
  rw [E.hang_eq,spray,Functor.map_comp]; rfl

variable (s : E.B.Rim)

abbrev vessel (I) := E.vqa.obj (E.B.canopy.step E.Y s.val I)

def gauge (I) : Pro.const.obj (E.vod.obj s) ⟶ E.vessel s I :=
  (E.horn s).vRead I ≫ (E.dial s I).hom

instance (I) : Epi (E.gauge s I) := by
  obtain ⟨g,e,_⟩ := (E.horn s).bare I
  have t : Epi ((E.horn s).read I) := epi_of_epi_fac e
  have : Epi ((E.horn s).vRead I) :=
    inferInstanceAs (Epi (Pro.const.map ((E.horn s).read I)))
  unfold gauge
  infer_instance

abbrev disembark {A} (g : Thick E.Y.height s.val A) :
    E.vessel s (A.slab s.val.root) ⟶ E.look A :=
  E.vqa.map (E.B.canopy.showCell E.Y g)

/-- Transport of an IP step arrow across the visor. -/
def whistle {U : IP C} {A : Fog E.B.R} (f : U ⟶ (mist E.weak).obj A) :
    Pro.const.obj U ⟶ E.visor.obj A :=
  Pro.const.map f ≫ E.rotate.hom.app _

lemma whistle_square {U V : IP C} {A B}
    {f : U ⟶ (mist E.weak).obj A} {g : V ⟶ (mist E.weak).obj B}
    {a b} (e : f ≫ (mist E.weak).map a = b ≫ g) :
    E.whistle f ≫ E.visor.map a = Pro.const.map b ≫ E.whistle g := by
  erw [whistle,assoc, ← E.rotate.hom.naturality a,Functor.comp_map,← Functor.map_comp_assoc,e,
    Functor.map_comp_assoc]; rfl

lemma gauge_turn {s t : E.B.Rim} (p : Pass s t I J) :
    E.gauge s I ≫ E.vqa.map (E.B.canopy.turn E.Y p) =
      E.rimMap (s:=s) (t:=t) p.le ≫ E.gauge t J :=
  E.whistle_square (f := E.read s I) (a := (cabinAQ _).map (E.B.canopy.turn E.Y p))
    (g := E.read t J) (E.ghost.turn (s:=s) (t:=t) p)

private lemma lower_thick (h : Tall I) {s t : E.B.Rim} (f : Elem s t)
    (g : Thick E.Y.height s.val (E.sail I i)) (k : Thick E.Y.height t.val (E.sail I i)) :
    ((E.spray h).app i = E.foam.proj s ((E.B.anchor_sub i).trans g.face.ge) ≫
      E.gauge s _ ≫ E.disembark s g) →
    (E.spray h).app i = E.foam.proj t ((E.B.anchor_sub i).trans k.face.ge) ≫
      E.gauge t _ ≫ E.disembark t k := by
  let p := f.pass (show (E.sail I i).slab s.val.root ≤
    (E.sail I i).slab t.val.root from (congrArg _ f.root).le)
  have d : E.disembark s g = E.vqa.map (E.B.canopy.turn E.Y p) ≫ E.disembark t k :=
    (congrArg E.vqa.map (E.B.canopy.go_go ..).symm).trans (E.vqa.map_comp ..)
  intro e
  rw [e,d,← assoc (E.gauge ..),gauge_turn,assoc]
  exact E.foam.proj_map_assoc (homOfLE (show s ≤ t from f.le)) _ _

lemma strengthen {A : Plate} {n : ℕ} (hn : 1 ≤ n)
    (g : Thick n s.val A) (m : ℕ) :
    ∃ t : E.B.Rim, Elem t s ∧ Thick m t.val A := by
  let t : Scene := {s.val with wind := fun i x => (m+1) • s.val.wind i x}
  have ok : E.B.rim t := by
    refine ⟨(E.B.stars_valid _).mpr ((E.B.stars_valid s.val).mp s.prop.1), fun i hi => ?_⟩
    obtain ⟨l,r,width,z⟩ := s.property.2 i hi
    refine ⟨l,r,width,fun x a h => z x a ?_⟩
    simpa [t,nsmul_eq_mul,mul_pos_iff_of_pos_left (show (0 : ℝ) < m+1 by positivity)] using h
  have e : Elem t s := by
    refine ⟨Aster.le_root Finset.Subset.rfl rfl (fun i hi x a => ?_), rfl⟩
    simpa [t,nsmul_eq_mul] using le_mul_of_one_le_left ((s.val.wind i x).nonneg a)
      (show (1 : ℝ) ≤ m + 1 by simp)
  refine ⟨⟨t,ok⟩,e,show Thick m t A from ⟨g.face, fun i hi u hu v hv => ?_⟩⟩
  have h := g.lt i hi u hu v hv
  simp only [t,Window.nsmul_apply,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h (show (0 : ℝ) < m+1 by positivity))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [this, Nat.cast_nonneg (α := ℝ) m,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr this)]

lemma spray_thick (h : Tall I) (g : Thick E.Y.height s.val (E.sail I i)) :
    (E.spray h).app i = E.foam.proj s ((E.B.anchor_sub i).trans g.face.ge) ≫
      E.gauge s _ ≫ E.disembark s g := by
  obtain ⟨t,e,l⟩ := E.strengthen s E.Y.one_le_height g E.p.cfg.height
  apply E.lower_thick h (s:=t) (t:=s) e (l.weaken E.y.height_le) g
  rw [gauge,assoc,E.align_show t l]
  exact (E.B.wake_cell_assoc E.J E.y _ t _ l _ _)

lemma epi_disembark {A} (g : Thick E.Y.height s.val A) : Epi (E.disembark s g) := by
  have := E.B.canopy.show_splitEpi E.Y g
  have : IsSplitEpi (E.disembark s g) := by unfold disembark; infer_instance
  exact epi_of_epi_fac (IsSplitEpi.id (E.disembark s g))

variable {s}

abbrev Modest (I : Slab) := I.hi - I.lo < 100*T₀

lemma epi_spray (h : Tall I) (m : Modest I) : Epi (E.spray h) := by
  have hs (i : Face) : Epi ((E.spray h).app i) := by
    rcases i.eq_empty_or_nonempty with rfl|n
    · constructor; exact fun _ _ _ => (E.foil_empty I).eq_of_src ..
    have small : (E.sail I i).Small (I.hi-I.lo) := by
      intro j _
      change (Basin.liftSlab I i).hi - (Basin.liftSlab I i).lo ≤ _
      rw [Basin.liftSlab_eq n]
    obtain ⟨j,hj⟩ := (E.sail I i).nonempty
    obtain ⟨s,_,g⟩ := small.exists_thick_root (p := E.p.cfg) m hj
    have here : Here E.B.toContext s.val.face := by
      rw [g.face]
      exact (E.B.anchor_park i).trans E.B.park_axes
    let t : E.B.Rim := ⟨s.val,(E.B.rim_iff s).mpr here⟩
    have := E.epi_foam t (g.face.trans (E.B.anchor_eq n))
    have := E.epi_disembark t (g.weaken E.y.height_le)
    rw [E.spray_thick t h (g.weaken E.y.height_le)]
    infer_instance
  exact NatTrans.epi_of_epi_app _

attribute [local instance] ab4

lemma epi_mer_hang (h : Tall I) (m : Modest I) : Epi (E.merIn ≫ E.hang h) := by
  have := box.cochain_preserves_finite_colimits (C:=PIP C)
  have := E.epi_spray h m
  rw [E.mer_hang]
  exact box.cochainFunctor.map_epi (E.spray h)

/-! ## Front view -/

variable {A B : Plate} {n : ℤ}

structure Bare (n : ℤ) (A : Plate) : Prop where
  above : A.Above (fun _ => 100*T₀)
  face : E.B.curb n ⊆ A.face

def haul (g : E.Bare n A) : E.R.X n ⟶ E.look A :=
  E.B.bowView E.Ra n ≫ E.raw.RA.app _ ≫ E.raw.cell A g.above g.face ≫ (E.align A).hom

@[reassoc] lemma haul_act (g : E.Bare n A) (k : E.Bare n B) (l : A ≤ B) :
    E.haul g ≫ E.vqa.map (E.B.canopy.act E.Y l) = E.haul k := by
  rw [haul,haul,assoc,assoc,assoc,E.align_act, rawAct,E.raw.cell_act_assoc]

def peek (h : Tall I) (n) : E.R.X n ⟶ (E.foil I).obj (front n) :=
  (E.hang h).f n ≫ Rec.peek (E.foil I) n

lemma bare_sail (h : Tall I) (n) : E.Bare n (E.sail I (front n)) :=
  ⟨E.B.sail_above h _,E.B.anchor_sub _⟩

lemma peek_haul (h : Tall I) (n) :
    E.peek h n = E.haul (E.bare_sail h n) := by
  rw [peek,E.hang_eq]
  exact box.cochainMap_π (E.drop h) ..

abbrev pole (n j) := E.B.dock 1 n j

/-- Axis row in the visor. -/
def bearing (I n j) : E.vessel (E.pole n j) I ⟶ E.D.A n :=
  (E.dial _ _).inv ≫ E.wakeRow I n j

def flag (h : r₀.z ≤ I.lo) (n j) : E.R.X n ⟶ E.vessel (E.pole n j) I :=
  E.mark h n j ≫ (E.dial _ _).hom

lemma part_sighting (h : r₀.z ≤ I.lo) (k : I.lo ≤ I.hi) (n) :
    E.optic.part I.lo I.hi n = ∑ j, E.flag h n j ≫ E.bearing I n j := by
  rw [E.part h k]
  simp only [flag,bearing,assoc,Iso.hom_inv_id_assoc]

lemma haul_skim (n j) (g : E.Bare n A) (f : Gen (E.pole n j).val A)
    (h : r₀.z ≤ (A.slab (E.pole n j).val.root).lo) :
    E.haul g ≫ E.vqa.map (E.B.canopy.skim E.Y f) = E.flag h n j := by
  erw [haul,assoc,assoc,assoc,E.align_skim (E.pole _ _),flag,
    E.mark_cell n j f h g.above,assoc,assoc,assoc]

abbrev zone (n) (j : Center n) := P₀.zone (front n) j
abbrev stop (k n j I) := E.shutter (P₀.cell k n j) (zone n j) I

abbrev mistStep (s : E.B.Rim) (I) := (cabinAQ E.B.R).obj (E.B.canopy.step E.Y s.val I)

lemma visor_dial (s t : E.B.Rim) (f : E.mistStep s I ⟶ E.mistStep t J) :
    E.visor.map f ≫ (E.dial t J).inv = (E.dial s I).inv ≫ E.ice.map f :=
  E.rotate.inv.naturality f

lemma bearing_stop (h : 0 ≤ I.lo) (k : I.lo ≤ I.hi) (n j) :
    E.visor.map (E.stop 1 n j I) ≫ E.bearing I n j = E.bearing I n j := by
  erw [bearing, ← assoc, E.visor_dial (E.pole n j), assoc]
  exact congrArg ((E.dial (E.pole n j) I).inv ≫ ·) (E.wakeRow_zone n j h k _ (E.through_cut ..))

end BSD.P4.Rec.Venue

end OAI.NumberTheory.BirchSwinnertonDyer
