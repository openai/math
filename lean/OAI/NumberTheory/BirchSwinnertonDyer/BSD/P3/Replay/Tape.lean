module
public import Mathlib.CategoryTheory.Preadditive.Comma
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Draft
import Mathlib.Data.Int.Interval
import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES

/-!
# A tape of sections; coefficient list

An explicit parser shows which data the model uses.
A tape has square diagrams of H⁰ results with horizontal
and vertical differentials (coefficient complex and periodic
replacement). Applying the double fiber to these diagrams,
then totalizing with the vertical direction, gives the model.
This separates construction of the recovery from even the
labels of the coefficients used, after receiving the tape.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E]


local instance (H : E ⥤ D) [H.Additive] : H.mapArrow.Additive :=
  ⟨fun {_ _ f g} ↦ Arrow.hom_ext _ _
    (H.map_add (f := f.left) (g := g.left))
    (H.map_add (f := f.right) (g := g.right))⟩

local instance [HasBinaryBiproducts D] : (mappingFiber.functor D).Additive :=
  ⟨fun {_ _ f g} ↦ mappingFiber.map_add _ _ f.left f.right (Arrow.w f) g.left g.right (Arrow.w g)⟩

def Layer.flag (L : Layer E) : E ⥤ Arrow E where
  obj M := Arrow.mk (L.π.app M)
  map f := Arrow.homMk (L.B.map f) (L.Q.map f) (L.π.naturality f)

instance (L : Layer E) : L.flag.Additive :=
  ⟨fun {_ _ f g} ↦ Arrow.hom_ext _ _
    (L.B.map_add (f := f) (g := g)) (L.Q.map_add (f := f) (g := g))⟩


abbrev Quad (D : Type*) [Category* D] := Arrow (Arrow D)

/-- A tape: the input grid of squares. -/
structure Tape (D : Type*) [Category* D] [Preadditive D] where
  input : Bichain (Quad D)
  lower (i : ℤ) : CochainLower (input.X i)

attribute [instance] Tape.lower

/-- Query H on final auxiliaries. -/
def query (H : E ⥤ D) (S T : Layer E) : E ⥤ Quad D :=
  S.flag ⋙ (T.flag ⋙ H.mapArrow).mapArrow

instance (H : E ⥤ D) [H.Additive] (S T : Layer E) : (query H S T).Additive := by
  unfold query; infer_instance

/-- Prepare the tape from H⁰. -/
def tape (H : E ⥤ D) [H.Additive] (P : Engine E E) (S T : Layer E)
    (M : CochainComplex E ℤ) : Tape D where
  input := (Bichain.mapBi (query H S T)).obj (P.bi.obj M)
  lower i := ⟨0, (isStrictlyGE_iff _ _).mpr (fun j h ↦
    (query H S T).map_isZero (P.geX (M.X i) j h))⟩

def Engine.fold [HasBinaryBiproducts D] (C : Engine E D) : Engine (Arrow E) D where
  F := C.F.mapArrow ⋙ mappingFiber.functor D
  add := inferInstance
  ge A := (isStrictlyGE_iff _ _).mpr <| fun j hj ↦
    Engine.isZero_biprod (C.geX A.left j hj) (C.geX A.right (j-1) (by omega))


section
variable [HasFiniteBiproducts D]
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section

variable (C : Engine E D)

lemma Engine.playMap_zero {M N : CochainComplex E ℤ} [CochainLower M] [CochainLower N] :
    C.playMap (0 : M ⟶ N) = 0 :=
  (add_left_cancel (by rw [← playMap_add, zero_add, add_zero]) :
    C.playMap (0 : M ⟶ N) = 0)

variable (K L : Bichain E) [∀ i, CochainLower (K.X i)] [∀ i, CochainLower (L.X i)]

def Engine.process : Bichain D where
  X i := C.play (K.X i)
  d i j := C.playMap (K.d i j)
  shape i j h := by rw [K.shape i j h, playMap_zero]
  d_comp_d' _ _ _ _ _ := by rw [← playMap_comp, d_comp_d, playMap_zero]

variable {K L}

def Engine.processMap (f : K ⟶ L) : C.process K ⟶ C.process L where
  f i := C.playMap (f.f i)
  comm' i j _ := by
    dsimp only [process]
    rw [← playMap_comp, ← playMap_comp, f.comm]


lemma Engine.process_pair (f : K ⟶ L) (g : L ⟶ K) (h : f ≫ g = 𝟙 _) :
    C.processMap f ≫ C.processMap g = 𝟙 _ := by
  refine hom_ext _ _ (fun i ↦ ?_)
  change C.playMap _ ≫ C.playMap _ = 𝟙 (C.play _)
  rw [← playMap_comp, ← comp_f, h, id_f, playMap_id]

def Engine.processIso (e : K ≅ L) : C.process K ≅ C.process L where
  hom := C.processMap e.hom
  inv := C.processMap e.inv
  hom_inv_id := C.process_pair _ _ e.hom_inv_id
  inv_hom_id := C.process_pair _ _ e.inv_hom_id

end

variable (D) in
def player : Engine (Quad D) D :=
  (center (𝟭 D)).fold.fold

/-- Parse a tape. -/
def Tape.run (t : Tape D) : Bichain D :=
  (player D).process t.input

def Tape.runIso {t u : Tape D} (e : t.input ≅ u.input) : t.run ≅ u.run :=
  (player D).processIso e

lemma tape_run (H : E ⥤ D) [H.Additive] (P : Engine E E) (S T : Layer E)
    (M : CochainComplex E ℤ) :
    (tape H P S T M).run = recipe H P S T M := by
  rfl


end


/-! Locality of a tape. -/

/-- Agreement on a collection of coefficients. -/
structure SameOn (p : E → Prop) (H H' : E ⥤ D) where
  e (M : E) (h : p M) : H.obj M ≅ H'.obj M
  nat {M N} (f : M ⟶ N) (m : p M) (n : p N) :
    (e M m).hom ≫ H'.map f = H.map f ≫ (e N n).hom

/-- Request both final coefficients. -/
def Layer.both (S : Layer E) (p : E → Prop) (M : E) : Prop :=
  p (S.B.obj M) ∧ p (S.Q.obj M)

namespace SameOn

variable {p : E → Prop} {H H' : E ⥤ D} (w : SameOn p H H')

def save (S : Layer E) :
    SameOn (S.both p) (S.flag ⋙ H.mapArrow) (S.flag ⋙ H'.mapArrow) where
  e M h := Arrow.isoMk (w.e _ h.1) (w.e _ h.2) (w.nat (S.π.app M) _ _)
  nat f m n := Arrow.hom_ext _ _
    (w.nat (S.B.map f) m.1 n.1) (w.nat (S.Q.map f) m.2 n.2)

variable [H.Additive] [H'.Additive]

def chain :
    SameOn (fun X : CochainComplex E ℤ ↦ ∀ i, p (X.X i))
      (H.mapHomologicalComplex _) (H'.mapHomologicalComplex _) where
  e M h := Hom.isoOfComponents (fun i ↦ w.e _ (h i))
    (fun i j _ ↦ w.nat (M.d i j) _ _)
  nat f m n := hom_ext _ _ (fun i ↦ w.nat (f.f i) (m i) (n i))


open Classical in
def extra (M : E) (h : p M ∨ IsZero M) : H.obj M ≅ H'.obj M :=
  if m : p M then w.e M m
  else (H.map_isZero (h.resolve_left m)).iso (H'.map_isZero (h.resolve_left m))

lemma extra_e (M : E) (m : p M) : w.extra M (.inl m) = w.e M m := by
  unfold extra; rw [_root_.dite_eq_left m]

def extend : SameOn (fun M ↦ p M ∨ IsZero M) H H' where
  e := w.extra
  nat {M N} f m n := by
    rcases m with m|m
    · rcases n with n|n
      · rw [extra_e _ _ m, extra_e _ _ n, w.nat]
      · exact (H'.map_isZero n).eq_of_tgt ..
    · exact (H.map_isZero m).eq_of_src ..

/-- Invariance of the tape. -/
def tapeIso (P : Engine E E) (S T : Layer E) (M : CochainComplex E ℤ)
    (h : ∀ i j, S.both (T.both p) ((P.F.obj (M.X i)).X j) ∨ IsZero ((P.F.obj (M.X i)).X j)) :
    (tape H P S T M).input ≅ (tape H' P S T M).input :=
  ((w.save T).save S).extend.chain.chain.e (P.bi.obj M) h

end SameOn
end BSD.P3.Replay

/-!
# Which coefficients are needed on the tape?

* Only admissible finite coefficients, up to compatible isos.
* For a finite diagram, all-degree recovery (at a single sufficiently
  deep pair of level choices) needs only finitely many coefficients.
  This applies at any finite choice, not necessarily one deep enough
  for recovery: the tape itself uses only these, up to iso.
  The finiteness here is about the finite-coefficient recovery of
  course; integral recovery uses all precisions.
-/

namespace BSD.P3.Replay
open CategoryTheory Limits HomologicalComplex CochainComplex BSD.SharedCat

open BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {R : Type} [CommRing R]
  {J : Type*} [Category* J]
  {D : Type*} [Category* D] [Abelian D]

open BSD.P3.Raw (FRep)

open Ports

variable (K S) in
/-- Coefficient label. -/
abbrev Ticket := Σ a : Arms K S, FRep (groupAt a)

variable {r : Ref K} {a b : Arms K S}
  {P P' : Ports S r D}
  {p : J ⥤ Arms K S}

def Admitted : Set (Ticket K S) :=
  { z | Admissible S z.2.obj }

/-- Agreement up to isomorphism on a collection of coefficient labels,
including compatibility with expansion whenever both labels are requested. -/
structure Agreement (Q : Set (Ticket K S)) (P P' : Ports S r D) where
  cmp (a : Arms K S) : SameOn (fun N ↦ ⟨a,N⟩ ∈ Q) (P.take a) (P'.take a)
  compat {a b : Arms K S} (f : a ⟶ b) (N) (h : ⟨a,N⟩ ∈ Q)
      (k : ⟨b,N.res (placeMap r f)⟩ ∈ Q) :
    ((cmp a).e N h).hom ≫ P'.shift f N =
      P.shift f N ≫ ((cmp b).e _ k).hom


/-- Requests for one banner. -/
def asks (M : Banners r R p) : Set (Ticket K S) :=
  ⋃ (i : J) (b : Arms K S) (f : p.obj i ⟶ b),
    {⟨b,(label M i).res (placeMap r f)⟩}

lemma asks_admitted (M : Banners r R p) : asks M ⊆ Admitted :=
  Set.iUnion_subset fun i ↦ Set.iUnion_subset fun _ ↦ Set.iUnion_subset fun _ ↦
    Set.singleton_subset_iff.mpr (M.adm i)

local instance (a b : Arms K S) : Subsingleton (a ⟶ b) :=
  ⟨fun f g ↦ by cases f <;> cases g <;> rfl⟩

lemma asks_finite [Finite J] (M : Banners r R p) : (asks M).Finite :=
  Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
    Set.finite_iUnion fun _ ↦ Set.finite_singleton _

lemma ask_shift (M : Banners r R p) (i : J) (f : p.obj i ⟶ b) :
    ⟨b,(label M i).res (placeMap r f)⟩ ∈ asks M :=
  Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨f,rfl⟩⟩⟩

lemma ask_label (M : Banners r R p) (i : J) : ⟨_,label M i⟩ ∈ asks M :=
  ask_shift M i (𝟙 _)


variable {Q : Set (Ticket K S)}

attribute [reassoc] Agreement.compat

def Agreement.draftIso (w : Agreement Q P P') (l : (P.draft R p).Lawful)
    (l' : (P'.draft R p).Lawful) :
    SameOn (fun M ↦ asks M ⊆ Q) ((P.draft R p).print l) ((P'.draft R p).print l') where
  e M h := NatIso.ofComponents
    (fun i ↦ (w.cmp _).e _ (h (ask_label M i)))
    (fun {i j} f ↦ by
      change (P.shift _ _ ≫ _) ≫ _ = _ ≫ P'.shift _ _ ≫ _
      rw [w.compat_assoc _ _ _ (h (ask_shift M i (p.map f))), Category.assoc]
      exact congrArg (P.shift (p.map f) _ ≫ ·)
        ((w.cmp _).nat (labelMap M f)
          (h (ask_shift M i (p.map f))) (h (ask_label M j))).symm)
  nat f m n := NatTrans.ext (funext fun i ↦
    (w.cmp _).nat (labelCoeff f i) (m (ask_label _ i)) (n (ask_label _ i)))


section
variable {E : Type*} [Category* E] [Preadditive E] {T : Type*}
  (L V : Layer E) (q : E → Set T)

def Layer.ask (M : E) : Set T := q (L.B.obj M) ∪ q (L.Q.obj M)

lemma ask_two (M : E) (U : Set T) :
    L.ask (V.ask q) M ⊆ U ↔ L.both (V.both (fun N ↦ q N ⊆ U)) M := by
  simp only [Layer.both, Layer.ask, Set.union_subset_iff]

lemma Layer.ask_subset {U : Set T} (h : ∀ M, q M ⊆ U) (M : E) :
    L.ask q M ⊆ U :=
  Set.union_subset (h _) (h _)

lemma Layer.ask_finite (h : ∀ M, (q M).Finite) (M : E) :
    (L.ask q M).Finite :=
  (h _).union (h _)

end

abbrev scene (r : Ref K) (p : J ⥤ Arms K S) := (world S r).reindex p

variable (k : Key (scene r p)) (s t : Tuner (scene r p))
    (M : CochainComplex (Banners r R p) ℤ)

/-- Coefficients to request (all admissible). -/
def request : Set (Ticket K S) :=
  ⋃ i ∈ {i | ¬ IsZero (M.X i)},
    (s.layer R S).ask ((t.layer R S).ask asks) (k.dial.b (M.X i))

lemma request_admitted : request k s t M ⊆ Admitted :=
  Set.iUnion₂_subset fun _ _ ↦ (s.layer R S).ask_subset _
    ((t.layer R S).ask_subset _ asks_admitted) _


lemma request_finite [Finite J] {lo hi : J → ℤ} (h : Band lo hi M) :
    (request k s t M).Finite := by
  have hsupp : Set.Finite {i | ¬ IsZero (M.X i)} := by
    apply (Set.finite_iUnion fun j ↦ Set.finite_Icc (lo j) (hi j)).subset
    intro i hm
    by_contra z
    simp only [Set.mem_iUnion, Set.mem_Icc, not_exists] at z
    refine hm ((IsZero.iff_id_eq_zero _).mpr <| Banner.ext fun j ↦ ?_)
    exact ((quiet_iff ..).mp (h j i (by have := z j; omega))).eq_of_src ..
  exact hsupp.biUnion fun i _ ↦ (s.layer R S).ask_finite _
    ((t.layer R S).ask_finite _ asks_finite) _

lemma request_enough (h : request k s t M ⊆ Q) (i j : ℤ) :
    (s.layer R S).both ((t.layer R S).both (fun N ↦ asks N ⊆ Q))
      (((k.period R S).F.obj (M.X i)).X j) ∨
    IsZero (((k.period R S).F.obj (M.X i)).X j) := by
  by_cases z : IsZero (M.X i)
  · exact .inr ((k.period R S).isZeroX _ z j)
  rcases k.period_cases R S (M.X i) j with z'|e
  · exact .inr z'
  left
  rw [e]
  exact (ask_two _ _ _ _ _).mp ((Set.subset_biUnion_of_mem (show i ∈ _ from z)).trans h)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The tape from H⁰ sections. -/
def sectionTape (law : (P.draft R p).Lawful) : Tape (J ⥤ D) :=
  tape ((P.draft R p).print law) (k.period R S) (s.layer R S) (t.layer R S) M

lemma sectionTape_run (law : (P.draft R p).Lawful) :
    (sectionTape k s t M law).run = model ((P.draft R p).print law) k s t M :=
  tape_run _ (k.period R S) (s.layer R S) (t.layer R S) M

/-- The tape is determined up to iso by the requested H⁰ data.
Via `Tape.runIso`, so is its output grid. -/
def Agreement.tapeIso (w : Agreement Q P P') (h : request k s t M ⊆ Q)
    (l : (P.draft R p).Lawful) (l' : (P'.draft R p).Lawful) :
    (sectionTape k s t M l).input ≅ (sectionTape k s t M l').input :=
  (w.draftIso l l').tapeIso (k.period R S) (s.layer R S) (t.layer R S) M
    (request_enough k s t M h)

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
