module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.SpecModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Play
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Heartbeat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Average

/-! # Descending an extension from its lift on the heart -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory

open Ripple Function Common TruncPath Cord
open scoped Common.Analytic
open BSD.P6.PathMark

namespace Cord.Seq

variable {G : Mesh} {X U : Cord G}
variable {i p} (s : X.Seq U (unit G) i p)

include s

variable {M : Cord G} {j} (hj : U.Hom M j)
include hj

lemma split_or_embed (hub : Hub G)
    (rel : ∀ v x, j v (i v x) = 0 → x = 0) :
    (∃ u, U.Fixed u ∧ ∀ v, p v (u v) = (1:ℚ)) ∨ ∀ v, Injective (j v) := by
  have ker := hj.ker
  let K := U.sub _ ker
  let r v : K v →ₗ[ℚ] (unit G) v := p v ∘ₗ (j v).ker.subtype
  have hr : K.Hom (unit G) r := s.right.comp ker.subtype
  have mono (v) : Injective (r v) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨x,hx⟩ h
    obtain ⟨y,rfl⟩ := (s.ex v x).mp h
    have e := rel v y hx
    subst y
    exact Subtype.ext (map_zero _)
  obtain ⟨w,hw⟩ := hub
  have dim (v) : Module.finrank ℚ (j v).ker = Module.finrank ℚ (j w).ker := by
    obtain ⟨e⟩ := hw v
    simpa only [Module.finrank_baseChange] using! (K.fly e).finrank_eq.symm
  by_cases hit : Module.finrank ℚ (j w).ker = 0
  · exact .inr fun v => LinearMap.ker_eq_bot.mp
      (Submodule.finrank_eq_zero.mp ((dim v).trans hit))
  have surj (v) : Surjective (r v) := by
    refine ((r v).injective_iff_surjective_of_finrank_eq_finrank
      ((LinearMap.finrank_le_finrank_of_injective (mono v)).antisymm ?_)).mp (mono v)
    change Module.finrank ℚ ℚ ≤ Module.finrank ℚ (j v).ker
    rw [Module.finrank_self, dim]
    omega
  choose u hu using fun v => surj v (1:ℚ)
  have : K.Fixed u := (hr.fixed_iff mono _).mp (by simp_rw [hu]; constructor; intros; rfl)
  exact .inl ⟨_, ker.subtype.fixed this, hu⟩

/-- Given an embedding into an ambient with readable retraction to X,
use the complementary summand (kernel of retraction) to lift 1:
project U there, descend to a map on the unit,
factor back through the embedding. -/
lemma lift_retraction (inj : ∀ v, Injective (j v))
    {B : Board G} {b} (hb : B.Reads M X b)
    (rel : ∀ v t x, b v t (j v (i v x)) = x) :
    ∃ f, B.Views U f ∧ ∀ v t, p v (f v t) = (1:ℚ) := by
  have proj := (B.hom (hom_id _)).sub (hb.post (hj.comp s.left))
  obtain ⟨g,r,e⟩ := Board.descend s.right s.surj (proj.pre hj) (by
    intro v t x h
    obtain ⟨y,rfl⟩ := (s.ex v x).mp h
    simp [rel])
  have one : (unit G).Fixed (fun _ => (1 : ℚ)) := by constructor; intros; rfl
  have live (v t) : ∃ u, j v u = g v t (1 : ℚ) ∧ p v u = (1 : ℚ) := by
    obtain ⟨u,hu⟩ := s.surj v (1 : ℚ)
    rw [← hu,e]
    exact ⟨_,map_sub ..,by rw [map_sub,s.zero,sub_zero]⟩
  choose f h k using live
  refine ⟨f, Board.embed hj inj ?_, k⟩
  simp_rw [h]
  exact Board.Views.post r ((pair_eval _ _).flip.left one)

end Cord.Seq

namespace Shuttle
variable (A : Shuttle) {U : Cord meshQ} {p : U.space →ₗ[ℚ] ℚ}

lemma ticket (hu : U.Honest) {e f} (hf : (A.cord e).Hom U.algRes f)
    (h : ∀ v z, p (f v z) = aug z) :
    Nonempty (Ticket U p e) := by
  obtain ⟨g,hg,hg'⟩ := A.transition e
  obtain ⟨t,ht,ht'⟩ := (hf.comp hg).descend_lift (A.C.pathQ_honest e A.x A.y) hu p
    (c := aug) (fun v => LinearMap.ext fun z => (h v _).trans (hg' v z))
  exact ⟨⟨A.C,A.x,A.y,A.apart,t,ht,DFunLike.congr_fun ht'⟩⟩

end Shuttle

namespace QP
variable (Y : QP ℚ)

local notation "q" => placeQ ()

/-- Change of mesh for degree-one cords. -/
abbrev crossOne (v) :=
  Sing.ribbonN (Y.seam q (r := placeAlg v) (s := placeQ ()) (Subsingleton.elim _ _)) 1

lemma cross_one (m : ℤ) :
    (Y.cordOne.twist m).algRes.Over ((Y.bc q).vOne placeAlg m) Y.crossOne :=
  (Y.cordN_along q placeAlg placeQ (fun _ => ()) (fun _ => Subsingleton.elim _ _) 1).twistAcross m

abbrev evalCord {G : Mesh} (T : Cord G) (v) := Module.evalEquiv ℚ (T v)

abbrev compEquiv (v) :=
  let e := evalCord ((Y.bc q).cordN placeAlg 1) v
  (Y.crossOne v).trans e

lemma comparing (m : ℤ) :
    (Y.cordOne.twist m).algRes.Over ((Y.bc q).rudder.homObj (tate meshAlg m))
      Y.compEquiv :=
  (((over_evalEquiv ((Y.bc q).cordN placeAlg 1)).uncurry.twistLeft m).pre (Y.cross_one m)).curry

variable {Y} {X : QP Qbar} [X.AffCurve] (f : X ⟶ Y.bc q)
variable (x : X.Seat) {d} (hd : 1 ≤ d) (m : ℤ)

abbrev readHead (v) :=
  ((Y.compEquiv v).toLinearMap).compl₂ (bearing f x hd v)

lemma readHead_hom :
    (Y.cordOne.twist m).algRes.Pair (X.path placeAlg d x x)
      (tate meshAlg m) (readHead f x hd) :=
  (Y.comparing m).uncurry.compl₂ (bearing_hom ..)

/-- Lift of the handle projection to the twisted dual. -/
def Raised (f : X ⟶ Y.bc q) (x : X.Seat) {d} (hd : 1 ≤ d) (m : ℤ)
    (U : Cord meshQ) (i : Y.cordOne.space →ₗ[ℚ] U.space) : Prop :=
  ∃ c, U.algRes.Pair (X.Heart placeAlg d x) (tate meshAlg m) c ∧
    ∀ v z p, c v (i z) p = readHead f x hd v z p.val

section

variable {k k' : Type} [CommRing k] [CommRing k'] {Z Y : QP k}
    (g : Z ⟶ Y) (σ : k →+* k') {r : k →+* Qbar} {r' : k' →+* Qbar} (h : r'.comp σ = r)

lemma seamOne_natural (z) :
    Sing.ribbonN (Z.seam σ h) 1 (g.pullHOne (arch r) z) =
      (g.bc σ).pullHOne (arch r') (Sing.ribbonN (Y.seam σ h) 1 z) := by
  subst r
  unfold seam
  rw [ptTransport_rfl]
  change Hom.pullHOne (𝟙 Z) _ _ = g.pullHOne (arch (r'.comp σ)) (Hom.pullHOne (𝟙 Y) _ z)
  rw [Hom.pullHOne_id, Hom.pullHOne_id]; rfl

end

variable {U : Cord meshQ} {i : Y.cordOne.space →ₗ[ℚ] U.space}

section
variable {Z : QP Qbar} [Z.AffCurve] (g : Z ⟶ X) {z : Z.Seat}

lemma readHead_comp (eg : z ≫ g = x) (v a p) :
    readHead (g ≫ f) z hd v a p =
      readHead f x hd v a (mapTo (g.pt _).hom (g.tip_eq eg _) (g.tip_eq eg _) p) := by
  change Sing.head _ hd _ (Hom.pullHOne (g ≫ f) _ _) = _
  rw [Hom.pullHOne_comp]
  exact (Sing.head_map _ hd _ (g.pt _).hom (g.tip_eq eg _) p _).symm

lemma raised_comp (eg : z ≫ g = x) (h : Raised f x hd m U i) :
    Raised (g ≫ f) z hd m U i := by
  obtain ⟨c,hc,l⟩ := h
  exact ⟨_, hc.compl₂ (heartMap_hom placeAlg g d eg), fun v a p =>
    (l v a _).trans (readHead_comp f x hd g eg v a p.val).symm⟩

end

def loops (X : QP Qbar) [X.AffCurve] (x : X.Seat) (d : ℕ) :
    Drum.Loop (X.path placeAlg d x x) where
  μ _ := comp
  ε _ := aug
  aug _ := heart_aug
  hub := by
    refine ⟨(1 : GalAbs ℚ), fun (v : GalAbs ℚ) => ⟨.gal default v ?_⟩⟩
    simpa using joinsAlg 1 v

variable {p} (s : (Y.cordOne.twist m).SeqQ U (unit meshQ) i p)

open Rig

theorem raised_of_audible {b : Beat m} {k : ℚ} (ne : k ≠ 0)
    (a : Audible b (loops X x d).diff
      ((Drum.mark (s.restrict (Mesh.toQ placeAlg))).hue (readHead f x hd) k)) :
    Raised f x hd m U i := by
  obtain ⟨η,tn⟩ := a
  obtain ⟨c,h,r,-⟩ := Drum.lift (s.restrict (Mesh.toQ placeAlg))
    (readHead_hom ..) ne tn
  exact ⟨c,h,r⟩

variable (c : Y.Pool) {b : Beat m} {k : ℚ}
variable (h : ReadyQ c.a c.smooth b k (Y.cordOne.twist m) U i p c.ι.pullOneBQ)

include h

section
variable {R : Type} [CommRing R] {a : Qbar →+* R} (ha : a.Smooth) [(spec a ha).AffCurve]
    (g : spec a ha ⟶ c.obj.bc q)

lemma sound_spec (x : (Sch.spec a).pt (.id Qbar)) (hm : 1 ≤ m.toNat) :
    Audible b (loops _ ((spec a ha).seat x) m.toNat).diff
      ((Drum.mark (s.restrict (Mesh.toQ placeAlg))).hue
        (readHead (g ≫ c.ι.bc q) ((spec a ha).seat x) hm) k) := by
  obtain ⟨r,rfl⟩ := BaseRect.exists_base g
  have sq (v) : (placeAlg v).comp q = q := Subsingleton.elim _ _
  have eq : readHead (r.base c.smooth ha ≫ c.ι.bc q) ((spec a ha).seat x) hm =
      fun v => (Sing.head _ hm).flip ∘ₗ
        r.pullBase (e' := arch (placeAlg v)) (congrArg arch (sq v)) ∘ₗ c.ι.pullOneBQ := by
    funext v
    refine LinearMap.ext fun z => LinearMap.ext fun p => ?_
    change Sing.head _ hm p (Hom.pullHOne _ _ (Y.crossOne v z)) =
      Sing.head _ hm p (r.pullBase _ (c.ι.pullHOne _ z))
    rw [r.pullBase_eq c.smooth ha (sq v), Hom.pullHOne_comp]
    exact congrArg (Sing.head _ hm p)
      (congrArg ((r.base c.smooth ha).pullHOne (arch (placeAlg v)))
        (seamOne_natural c.ι q (sq v) z).symm)
  rw [eq]
  exact play ha h r x hm (Drum.mark (s.restrict (Mesh.toQ placeAlg)))

end

include s in
theorem raised (g : X ⟶ c.obj.bc q) (hm : 1 ≤ m.toNat) (ne : k ≠ 0) :
    Raised (g ≫ c.ι.bc q) x hm m U i := by
  obtain ⟨R,_,a,ha,_,⟨e⟩⟩ := X.exists_spec_model
  obtain ⟨z,hz⟩ := (spec a ha).seat_surjective (x ≫ e.hom)
  rw [show g ≫ _ = e.hom ≫ (e.inv ≫ g) ≫ c.ι.bc q by simp]
  exact raised_comp _ _ _ _ _ hz.symm
    (raised_of_audible _ _ _ _ s ne (sound_spec m s c h ha _ z hm))

omit h
include s

/-- The subquotient step: either split over the algebraic mesh,
or we have U embedded in the twisted dual of Lie heart,
i.e., the twisted dual of U is a quotient of Lie heart. -/
lemma subquotient (l : Raised f x hd m U i) (reach : Reaches f x hd) :
    (∃ u, U.algRes.Fixed u ∧ ∀ v, p (u v) = (1:ℚ)) ∨
    ∃ c, U.algRes.Pair (X.LieHeart placeAlg d x) (tate meshAlg m) c ∧
      (∀ v, Injective (c v)) ∧
      ∀ v z p, c v (i z) p = readHead f x hd v z p.val := by
  obtain ⟨b,hb,rel⟩ := l
  have j := hb.compl₂ (X.hom_heartIn ..)
  rcases (s.restrict (Mesh.toQ placeAlg)).split_or_embed j.curry (loops X x d).hub (by
    intro v z h
    apply (Y.compEquiv v).injective
    rw [map_zero]
    refine LinearMap.ext fun w => ?_
    obtain ⟨a,rfl⟩ := reach v w
    exact (rel v z (X.heartIn _ _ _ _ a)).symm.trans
      (congrArg (fun g : X.LieHeart placeAlg d x v →ₗ[ℚ] ℚ => g a) h)) with sp|inj
  · exact .inl sp
  · exact .inr ⟨_, j, inj, fun v z p => rel v z (X.heartIn _ _ _ _ p)⟩

lemma ticket_of_reel (slice : Sliceable (Y.bc q)) (hu : U.Honest)
    (l : Raised f x hd m U i) (reach : Reaches f x hd)
    (r : Reel f x hd) :
    ∃ e, Nonempty (Ticket U p e) := by
  let B := board (2*d) (Y.bc q)
  obtain ⟨j,hj,je⟩ : ∃ j, B.Views U.algRes j ∧ ∀ v t, p (j v t) = (1 : ℚ) := by
    rcases subquotient f x hd m s l reach with ⟨_,hu,h⟩ | ⟨c,hc,inj,rel⟩
    · exact ⟨_, B.fixed hu, fun v _ => h v⟩
    obtain ⟨g,hg,ge⟩ := r
    have he := Y.comparing m
    have send := ((pair_comp (Y.bc q).rudder (X.LieHeart placeAlg d x) _).flip.compr₂ he.symm).curry
    refine (s.restrict (Mesh.toQ placeAlg)).lift_retraction hc.curry inj (Board.Views.post hg send) ?_
    intro v t z
    change (Y.compEquiv v).symm (c v (i z) ∘ₗ g v t) = _
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun w => ?_
    refine (rel v z (g v t w)).trans ?_
    change (Y.compEquiv v z) (bearing f x hd v (g v t w).val) = _
    rw [ge]
  obtain ⟨A,e,_,h,k⟩ := Stitch.diagram (slice.cover _) hj (fun _ => p) je
  exact ⟨e, A.ticket hu h k⟩

theorem ticket_of_ready (slice : Sliceable (Y.bc q)) (r : Y.Reelable) (hu : U.Honest) (ready : Ready Y m U i p) :
    ∃ e, Nonempty (Ticket U p e) := by
  obtain ⟨c,b,k,ne,h⟩ := ready
  obtain ⟨X,_,x,g,r⟩ := r c
  have ht : 0 < m := (b.pos _).trans_eq b.top
  have hm : 1 ≤ m.toNat := by omega
  exact ticket_of_reel _ x hm m s slice hu (raised x m s c h g hm ne) (r _ hm).1 (r _ hm).2

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
