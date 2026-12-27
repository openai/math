module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Source

/-!
# Arithmetic side — voices and banners
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent Score Impact Replay

open Raw Common
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {R : Type} [CommRing R] {J : Type 1} [LargeCategory J]
  (A : Atlas K S)

lemma winds : Winds (Hub.lobby A) where
  gl := ⟨inferInstanceAs (IsTopologicalGroup (GalS K S)),
    inferInstanceAs (CompactSpace (GalS K S)),
    inferInstanceAs (TotallyDisconnectedSpace (GalS K S))⟩
  pl v := ⟨inferInstanceAs (IsTopologicalGroup (GalAbs v.val.Completion)),
    inferInstanceAs (CompactSpace (GalAbs v.val.Completion)),
    inferInstanceAs (TotallyDisconnectedSpace (GalAbs v.val.Completion))⟩

lemma leg_eq : (winds A).atLeg = groupAt := rfl
lemma into_eq : (winds A).into = placeInto A.ref := rfl
lemma transfer_eq {a b} (f : a ⟶ b) : (winds A).transfer f = placeMap A.ref f := rfl

lemma asFinitePast (h : HasFinitePast J) : FinitePast J := ⟨h⟩

section
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

abbrev moduleObj (M : CRep R G) : ModCat R :=
  ModuleCat.of _ M

abbrev tone (M : CRep R G) : Tone G (moduleObj M) where
  top := M.top
  add := M.topAdd
  scales := M.constSMul
  ρ := M.ρ
  cont := M.cont

abbrev rep {M : ModCat R} (a : Tone G M) : CRep R G where
  V := M
  mod := M.isModule
  top := a.top
  topAdd := a.add
  constSMul := a.scales
  ρ := a.ρ
  cont := a.cont

lemma small_iff (M : CRep R G) : (tone M).Small S ↔ Good S M :=
  ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.2.finite,h.2⟩⟩

variable {M : CRep R G} {N : CRep R G'} {q : G' →ₜ* G}

abbrev arrow (f : M.res q ⟶ N) : moduleObj M ⟶ moduleObj N :=
  ModuleCat.ofHom f.hom

lemma carries (f : M.res q ⟶ N) : (tone M).Carries (tone N) q (arrow f) :=
  ⟨f.comm,f.cont⟩

variable [IsTopologicalGroup G] [IsTopologicalGroup G']

abbrev notationOf (M : CRep R G) : (tone M).Notation M.cochains where
  negative _ := CRep.cochains_isZero_neg
  read n := {
    toFun := fun c => (M.homogenize n c).val
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by intros; rw [map_smul]; rfl
  }
  injective n _ _ h :=
    (M.homogenize n).injective (Subtype.ext (ContinuousMap.ext (congrFun h)))
  ran n f := by
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨(M.homogenize n c).val.continuous, (M.homogenize n c).property⟩
    · rintro ⟨hc,he⟩
      obtain ⟨c,hc⟩ := (M.homogenize n).surjective ⟨⟨f,hc⟩,he⟩
      exact ⟨c,congrArg (fun x => x.val.toFun) hc⟩
  diff n c x := by
    rw [CRep.cochains_d]
    exact congrArg (fun t => t.val x) (CRep.homogenize_d (M := M) (n := n) c)

lemma writes (f : M.res q ⟶ N) :
    (notationOf M).Writes (notationOf N) q (arrow f) (CRep.map q f) :=
  fun n c x => congrArg (fun t => t.val x) (CRep.homogenize_map q f (n := n) c)

end

variable (z : J ⥤ Arms K S)

abbrev pit := (Replay.world S A.ref).reindex z

abbrev Players (R : Type) [CommRing R] (s : Option (Finset Nat.Primes)) :=
  Banner (pit A z) R s

variable (R) in
def view (s : Option (Finset Nat.Primes)) : Players A z R s ⥤ J ⥤ ModCat R where
  obj M := {
    obj j := moduleObj (M.obj j)
    map f := arrow (M.map f)
    map_id j := ModuleCat.hom_ext (LinearMap.ext (M.map_id j))
    map_comp f g := ModuleCat.hom_ext (LinearMap.ext (M.map_comp f g))
  }
  map u := {
    app j := ModuleCat.ofHom (u.app j).hom
    naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext (u.comm f))
  }

instance (s : Option (Finset Nat.Primes)) : (view R A z s).Additive :=
  ⟨by intros; rfl⟩

variable {z} {s : Option (Finset Nat.Primes)}

abbrev sing (x : Ch (Players A z R s)) : Voice (winds A) z R where
  x := (liftCh (view R A z s)).obj x
  tone i j := tone ((x.X i).obj j)
  map i {_ _} f := carries ((x.X i).map f)
  diff i i' j := carries (M := (x.X i).obj j) (q := .id _) ((x.d i i').app j)

def sounded (x : Ch (Players A z R s)) : Sound (sing A x) (Loc x) where
  cell i j := notationOf ((x.X i).obj j)
  map i {_ _} f := writes ((x.X i).map f)
  diff i i' j := writes (M := (x.X i).obj j) (q := .id _) ((x.d i i').app j)

lemma small (x : Ch (Players A z R (some S))) : (sing A x).Small :=
  fun i j => (small_iff _).mpr ((x.X i).good j)

variable (u : Voice (winds A) z R)

def permits (s : Option (Finset Nat.Primes)) : Prop :=
  ∀ S', s = some S' → ∀ i j, (u.tone i j).Small S'

def hearOne (h : permits A u s) (i : ℤ) : Players A z R s where
  obj j := rep (u.tone i j)
  map f := ⟨((u.x.X i).map f).hom, (u.map i f).equivariant, (u.map i f).continuous⟩
  map_id j := ConcreteCategory.congr_hom ((u.x.X i).map_id j)
  map_comp f g := ConcreteCategory.congr_hom ((u.x.X i).map_comp f g)
  good' S' e j := (small_iff _).mp (h S' e i j)

def hearBack (h : permits A u s) : Ch (Players A z R s) where
  X := hearOne A u h
  d i j := ⟨fun k => ⟨((u.x.d i j).app k).hom, (u.diff i j k).equivariant, (u.diff i j k).continuous⟩,
    fun _ _ f => ConcreteCategory.congr_hom ((u.x.d i j).naturality f)⟩
  shape i j e := Banner.ext fun k =>
    CRep.hom_ext <| ConcreteCategory.congr_hom <| NatTrans.congr_app (u.x.shape i j e) k
  d_comp_d' i j k _ _ := Banner.ext fun s =>
    CRep.hom_ext <| ConcreteCategory.congr_hom <| NatTrans.congr_app (u.x.d_comp_d i j k) s

lemma represented (h : permits A u s) : ∃ x : Ch (Players A z R s), u = sing A x :=
  ⟨hearBack A u h, rfl⟩

lemma represented_small (h : u.Small) :
    ∃ x : Ch (Players A z R (some S)), u = sing A x :=
  represented A u (by intro S' e; cases e; exact h)

lemma represented_all :
    ∃ x : Ch (Players A z R none), u = sing A x :=
  represented A u (fun _ e => nomatch e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
