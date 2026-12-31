module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coh
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.CohomPush
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Killed

/-! # Higher direct images -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

open CategoryTheory NumberTheory.Langlands.AG.Space Function

variable {S : Site} {X Y X' Y' X'' Y'' U V W : Spc}
variable {A B C A' B' C' : Sh S X}

/-! ## A definitional optimization

`resolved` is defeq `derived`, with fields phrased directly in terms of `Sh` pull.
-/

@[instance_reducible]
def resolved (A : Sh S X) : Coeff X where
  val u := (A.pull u).R
  r u := (A.pull u).pullR
  laws.r_id u := (A.pull u).pullR_id
  laws.r_r u := (A.pull u).pullR_pullR

lemma resolved_eq : A.resolved = A.derived := rfl

lemma descent_resolved (A : Sh S X) : A.resolved.Descent S :=
  A.psh.one.descent_derived S

def Hom.resolved (a : A.Hom B) : A.resolved.Hom B.resolved where
  app u := (a.pull u).R
  natural u := (a.pull u).pullR

def Pair.resolved (p : A.Pair B C) : A.resolved.Pair B.resolved C.resolved where
  app u := (p.pull u).R
  natural u := (p.pull u).pullR

/-! ## Derived pushforward -/

variable (A) (f : X ⟶ Y)

/-- Resolves and then pushes; this coefficient on Y has descent. -/
@[instance_reducible]
def dp : Coeff Y := A.resolved.push f

lemma descent_dp : (A.dp f).Descent S :=
  A.descent_resolved.push f

variable {A}

def Hom.dp (a : A.Hom B) : (A.dp f).Hom (B.dp f) :=
  a.resolved.push f

def Pair.dp (p : A.Pair B C) : (A.dp f).Pair (B.dp f) (C.dp f) :=
  p.resolved.push f

lemma id_dp : A.id.dp f = (A.dp f).id :=
  Coeff.Hom.ext (funext fun _ => funext fun _ => Sh.id_R)

lemma Hom.comp_dp (b : B.Hom C) (a : A.Hom B) :
    (b.comp a).dp f = (b.dp f).comp (a.dp f) :=
  Coeff.Hom.ext (funext fun _ => funext fun u =>
    Hom.comp_R (b.pull (pb.fst f u)) (a.pull _))

lemma Hom.zero_dp : (0 : A.Hom B).dp f = 0 :=
  Coeff.Hom.ext (funext fun _ => funext fun _ => Hom.zero_R)

lemma Hom.add_dp (a b : A.Hom B) : (a+b).dp f = a.dp f + b.dp f :=
  Coeff.Hom.ext (funext fun _ => funext fun u =>
    Hom.add_R (a.pull (pb.fst f u)) (b.pull _))

lemma Pair.Comm.dp {p : A.Pair B C} {p' : A'.Pair B' C'}
    {a : A.Hom A'} {b : B.Hom B'} {c : C.Hom C'}
    (h : p.Comm p' a b c) :
    (p.dp f).Comm (p'.dp f) (a.dp f) (b.dp f) (c.dp f) := by
  intro V u
  let v := pb.fst f u
  have k : (p.pull v).Comm (p'.pull v) (a.pull v) (b.pull v) (c.pull v) :=
    fun q => h (q.map v)
  exact k.R

lemma SES.dp {a : A.Hom B} {b : B.Hom C} (s : SES a b) :
    Coeff.SES (a.dp f) (b.dp f) :=
  fun _ u => (s.pullSES (pb.fst f u)).R

section Square

variable (A)
variable (u : Y' ⟶ Y) (v : X' ⟶ X) (g : X' ⟶ Y') (e : v ≫ f = g ≫ u)

def dpBase (e : v ≫ f = g ≫ u) :
    ((A.dp f).pull u).Hom ((A.pull v).dp g) :=
  A.resolved.pushBase f u v g e

lemma dpBase_bijective (sq : IsPullback v g f u) (w : W ⟶ Y') (i) :
    Bijective (((A.dpBase f u v g sq.w).app w).f i) :=
  A.resolved.pushBase_bijective f u v g sq w i

lemma dpBase_id : A.dpBase f (𝟙 Y) (𝟙 X) f rfl = (A.dp f).id :=
  A.resolved.pushBase_id f

lemma dpBase_base (t : Y'' ⟶ Y') (w : X'' ⟶ X') (h : X'' ⟶ Y'')
    (d : w ≫ g = h ≫ t) :
    ((A.pull v).dpBase g t w h d).comp ((A.dpBase f u v g e).pull t) =
      A.dpBase f (t ≫ u) (w ≫ v) h
        (by rw [Category.assoc, e, ← Category.assoc, d, Category.assoc]) :=
  A.resolved.pushBase_base f u v g e t w h d

variable {A}

lemma Hom.dpBase (a : A.Hom B) :
    (B.dpBase f u v g e).comp ((a.dp f).pull u) =
      ((a.pull v).dp g).comp (A.dpBase f u v g e) :=
  a.resolved.pushBase f u v g e

lemma Pair.dpBase (p : A.Pair B C) :
    ((p.dp f).pull u).Comm ((p.pull v).dp g)
      (A.dpBase f u v g e) (B.dpBase f u v g e) (C.dpBase f u v g e) :=
  p.resolved.pushBase f u v g e

end Square

/-! ## Higher direct images -/

/-- Presheaf of cohomology groups of fibres. -/
abbrev preImage (A : Sh S X) (f : X ⟶ Y) (i : ℕ) : Psh Y :=
  (A.dp f).H i

/-- Higher direct image. -/
@[instance_reducible]
def image (A : Sh S X) (f : X ⟶ Y) (i : ℕ) : Sh S Y :=
  (A.dp f).coh S i

def Hom.image (a : A.Hom B) (i) : (A.image f i).Hom (B.image f i) :=
  (a.dp f).coh S i

lemma id_image (i) : A.id.image f i = (A.image f i).id := by
  rw [Hom.image, id_dp, Coeff.id_coh]
  rfl

lemma Hom.comp_image (b : B.Hom C) (a : A.Hom B) (i) :
    (b.comp a).image f i = (b.image f i).comp (a.image f i) := by
  rw [image, comp_dp, Coeff.Hom.comp_coh]
  rfl

lemma Hom.zero_image (i) : (0 : A.Hom B).image f i = 0 := by
  rw [image, zero_dp, Coeff.Hom.zero_coh]

lemma Hom.add_image (a b : A.Hom B) (i) :
    (a+b).image f i = a.image f i + b.image f i := by
  rw [image, add_dp, Coeff.Hom.add_coh]
  rfl

def Hom.imageMap (i) : A.Hom B →+ (A.image f i).Hom (B.image f i) :=
  .mk' (fun a => a.image f i) (fun _ _ => add_image ..)

lemma Killed.image {n} (h : A.Killed n) (i) : (A.image f i).Killed n := by
  rw [killed_iff, ← id_image]
  change _ • Hom.imageMap _ _ _ = _
  rw [← map_nsmul, h.id, map_zero]

lemma Hom.Bijective.image {a : A.Hom B} (ha : a.Bijective) (i) :
    (a.image f i).Bijective := by
  intro q
  let m := (a.dp f).H i
  have b {U} (u : U ⟶ Y) : Function.Bijective (m.app u) :=
    (ha.pull (pb.fst f u)).H i
  exact ⟨m.stalk_injective S q.x (fun M => (b M.u).1),
    m.stalk_surjective S q.x (fun M => (b M.u).2)⟩

variable {i j k : ℕ} (d : i+j=k)

def Pair.image (p : A.Pair B C) (d : i+j=k) :
    (A.image f i).Pair (B.image f j) (C.image f k) :=
  (p.dp f).coh S d

lemma Pair.Comm.image {p : A.Pair B C} {p' : A'.Pair B' C'}
    {a : A.Hom A'} {b : B.Hom B'} {c : C.Hom C'}
    (h : p.Comm p' a b c) :
    (p.image f d).Comm (p'.image f d) (a.image f i) (b.image f j) (c.image f k) :=
  (h.dp f).coh S d

namespace SES

variable {a : A.Hom B} {b : B.Hom C} (s : SES a b)
include s

def δimage (i) : (C.image f i).Hom (A.image f (i+1)) :=
  (s.dp f).δ S i

lemma image_injective : (a.image f 0).Injective :=
  (s.dp f).injective S

lemma image_exact_middle (i) : Exact (a.image f i) (b.image f i) :=
  (s.dp f).exact_middle S i

lemma image_exact_right (i) : Exact (b.image f i) (s.δimage f i) :=
  (s.dp f).exact_right S i

lemma image_exact_left (i) : Exact (s.δimage f i) (a.image f (i+1)) :=
  (s.dp f).exact_left S i

lemma image_naturality {a' : A'.Hom B'} {b' : B'.Hom C'} (s' : SES a' b')
    (l : A.Hom A') (m : B.Hom B') (n : C.Hom C')
    (ha : a'.comp l = m.comp a) (hb : b'.comp m = n.comp b) (i) :
    (s'.δimage f i).comp (n.image f i) =
      (l.image f (i+1)).comp (s.δimage f i) :=
  (s.dp f).naturality S (s'.dp f) (l.dp f) (m.dp f) (n.dp f)
    (by rw [← Hom.comp_dp, ← Hom.comp_dp, ha])
    (by rw [← Hom.comp_dp, ← Hom.comp_dp, hb]) i

end SES

/-! ## Fibre comparison -/

variable (A)

def fiber (q : S.Pt Y) (i) :
    (A.image f i).pt q →+ (A.pull (pb.fst f q.x)).H i :=
  (A.dp f).probe q i

/-- Base change to points in all degrees. -/
def BC := ∀ q i, Bijective (A.fiber f q i)

/-- Restriction on the presheaf along any square. -/
def preRes (u : U ⟶ Y) (p : V ⟶ X) (q : V ⟶ U) (e : p ≫ f = q ≫ u) (i) :
    ((A.preImage f i).val u) →+ (A.pull p).H i :=
  (A.pull _).pullH (pb.lift p q e) i

lemma preRes_bijective (u : U ⟶ Y) (p : V ⟶ X) (q : V ⟶ U)
    (sq : IsPullback p q f u) (i) :
    Bijective (A.preRes f u p q sq.w i) :=
  Cx.Hom.qi_of_bijective _ (A.resolved.pushRes_bijective f sq) i

lemma preRes_fst (u : U ⟶ Y) (i x) :
    A.preRes f u _ _ (pb.condition f u) i x = x :=
  (A.pull _).pullH_id _ _

def fiberTo (q : S.Pt Y) (p : V ⟶ X) (g : V ⟶ S.space q.probe) (e : p ≫ f = g ≫ q.x)
    (i) : (A.image f i).pt q →+ (A.pull p).H i :=
  (A.preRes f q.x p g e i).comp (A.fiber f q i)

variable {A}

lemma BC.to {f : X ⟶ Y} (h : A.BC f) (q : S.Pt Y)
    (p : V ⟶ X) (g : V ⟶ S.space q.probe) (sq : IsPullback p g f q.x) (i) :
    Bijective (A.fiberTo f q p g sq.w i) :=
  (A.preRes_bijective _ _ _ _ sq i).comp (h q i)

lemma Hom.fiber (a : A.Hom B) (q : S.Pt Y) (i x) :
    B.fiber f q i ((a.image f i).pt q x) =
      (a.pull (pb.fst f q.x)).H i (A.fiber f q i x) :=
  (a.dp f).probe q i x

lemma Pair.fiber (p : A.Pair B C) (q : S.Pt Y) (x y) :
    C.fiber f q k ((p.image f d).pt q x y) =
      (p.pull (pb.fst f q.x)).cup d (A.fiber f q i x) (B.fiber f q j y) :=
  (p.dp f).probe q d x y

lemma SES.fiber {a : A.Hom B} {b : B.Hom C} (s : SES a b) (q : S.Pt Y) (i x) :
    A.fiber f q (i+1) ((s.δimage f i).pt q x) =
      (s.pullSES (pb.fst f q.x)).δ i (C.fiber f q i x) :=
  (s.dp f).probe q i x

/-! ## Base change for squares -/

section

variable (A) (u : Y' ⟶ Y) (v : X' ⟶ X) (g : X' ⟶ Y') (e : v ≫ f = g ≫ u)

/-- The base change morphism. -/
def base (e : v ≫ f = g ≫ u) (i : ℕ) :
    ((A.image f i).pull u).Hom ((A.pull v).image g i) :=
  Coeff.overCoh S u (A.dpBase f u v g e) i

lemma base_id (i) :
    A.base f (𝟙 Y) (𝟙 X) f rfl i = (A.image f i).id := by
  erw [base, dpBase_id, Coeff.overCoh_id]
  exact (A.dp f).id_coh S i

lemma base_base (t : Y'' ⟶ Y') (w : X'' ⟶ X') (h : X'' ⟶ Y'')
    (d : w ≫ g = h ≫ t) (i) :
    ((A.pull v).base g t w h d i).comp ((A.base f u v g e i).pull t) =
      A.base f (t ≫ u) (w ≫ v) h
        (by rw [Category.assoc, e, ← Category.assoc, d, Category.assoc]) i := by
  unfold base
  rw [Coeff.overCoh_comp, dpBase_base]
  rfl

lemma fiber_base (q : S.Pt Y') (i x) :
    (A.pull v).fiber g q i ((A.base f u v g e i).pt q x) =
      A.fiberTo f (q.map u) (pb.fst g q.x ≫ v) (pb.snd g q.x)
        (Coeff.baseSquare f u v g e q.x) i x :=
  Coeff.probe_overCoh u (A.dpBase f u v g e) q i x

lemma base_bijective (sq : IsPullback v g f u) (q : S.Pt Y') (i)
    (h : Bijective (A.fiber f (q.map u) i)) (h' : Bijective ((A.pull v).fiber g q i)) :
    Bijective ((A.base f u v g sq.w i).pt q) := by
  apply (h'.of_comp_iff' _).mp
  have t : (A.pull v).fiber g q i ∘ (A.base f u v g sq.w i).pt q =
      A.fiberTo f (q.map u) (pb.fst g q.x ≫ v) (pb.snd g q.x)
        (Coeff.baseSquare f u v g sq.w q.x) i := funext (A.fiber_base f u v g sq.w q i)
  rw [t]
  exact (A.preRes_bijective _ _ _ _ ((pb.isPullback ..).paste_horiz sq) i).comp h

lemma base_of_bc (sq : IsPullback v g f u)
    (h : A.BC f) (h' : (A.pull v).BC g) (i) : (A.base f u v g sq.w i).Bijective :=
  fun q => A.base_bijective f u v g sq q i (h ..) (h' ..)

lemma base_of_chart (sq : IsPullback v g f u) (hu : S.Chart u) (i) :
    (A.base f u v g sq.w i).Bijective := by
  have hl : (A.dpBase f u v g sq.w).Local S := by
    intro q
    apply Coeff.Hom.stalk_qi
    intro M
    exact Cx.Hom.qi_of_bijective _ (A.dpBase_bijective f u v g sq M.u)
  intro q
  exact (hl.coh i q).comp ((A.dp f).bijective_cohBase S hu i q)

variable {A}

lemma Hom.base (a : A.Hom B) (i) :
    (B.base f u v g e i).comp ((a.image f i).pull u) =
      ((a.pull v).image g i).comp (A.base f u v g e i) :=
  Coeff.overCoh_naturality S u _ _ _ _ (a.dpBase f u v g e) i

lemma Pair.base (p : A.Pair B C) (d : i+j=k) :
    ((p.image f d).pull u).Comm ((p.pull v).image g d)
      (A.base f u v g e i) (B.base f u v g e j) (C.base f u v g e k) :=
  Coeff.Pair.overCoh S _ _ u _ _ _ (p.dpBase f u v g e) d

lemma SES.base {a : A.Hom B} {b : B.Hom C} (s : SES a b) (i) :
    ((s.pullSES v).δimage g i).comp (C.base f u v g e i) =
      (A.base f u v g e (i+1)).comp ((s.δimage f i).pull u) :=
  (s.dp f).overCoh S ((s.pullSES v).dp g) u _ _ _
    (a.dpBase f u v g e).symm (b.dpBase f u v g e).symm i

end

/-! ## Edge map -/

variable (A)

def toPre (i) : A.H i →+ (A.preImage f i).Ob :=
  (A.resolved.pushX f).H i

lemma toPre_apply (i x) :
    A.toPre f i x = A.pullH (pb.fst f (𝟙 Y)) i x := rfl

lemma toPre_bijective (i) : Bijective (A.toPre f i) :=
  Cx.Hom.qi_of_bijective _ (A.resolved.pushX_bijective f) i

lemma r_toPre (u : U ⟶ Y) (i x) :
    (A.preImage f i).ρ u (A.toPre f i x) =
      A.pullH (pb.fst f u) i x :=
  A.pullH_pullH _ (Coeff.pushMap f (𝟙 Y) u) i x

def edge (i) : A.H i →+ (A.image f i).gammaObj :=
  ((A.preImage f i).globalize S).comp (A.toPre f i)

lemma fiber_edge (q : S.Pt Y) (i x) :
    A.fiber f q i ((A.edge f i x).1 q) = A.pullH (pb.fst f q.x) i x :=
  ((A.preImage f i).probe_globalize S q _).trans (A.r_toPre f _ _ _)

lemma fiberTo_edge (q : S.Pt Y) (p : V ⟶ X) (g : V ⟶ S.space q.probe)
    (e : p ≫ f = g ≫ q.x) (i x) :
    A.fiberTo f q p g e i ((A.edge f i x).1 q) = A.pullH p i x := by
  rw [fiberTo, AddMonoidHom.comp_apply, fiber_edge]
  exact A.pullH_pullH _ (pb.lift p g e) i x

variable {A}

lemma Hom.edge (a : A.Hom B) (i x) :
    (a.image f i).gamma (A.edge f i x) = B.edge f i (a.H i x) :=
  (((a.dp f).H i).globalize S (A.toPre f i x)).trans
    (congrArg _ (a.pullH (pb.fst f (𝟙 Y)) i x).symm)

lemma Pair.edge (p : A.Pair B C) (x y) :
    (p.image f d).gamma (A.edge f i x) (B.edge f j y) = C.edge f k (p.cup d x y) :=
  (((p.dp f).H d).globalize S (A.toPre f i x) (B.toPre f j y)).trans
    (congrArg _ (p.pullH (pb.fst f (𝟙 Y)) d x y).symm)

lemma SES.edge {a : A.Hom B} {b : B.Hom C} (s : SES a b) (i x) :
    (s.δimage f i).gamma (C.edge f i x) = A.edge f (i+1) (s.δ i x) :=
  (((s.dp f).delta i).globalize S (C.toPre f i x)).trans
    (congrArg _ (s.pullH (pb.fst f (𝟙 Y)) i x).symm)

variable (A)

lemma base_edge (u : Y' ⟶ Y) (v : X' ⟶ X) (g : X' ⟶ Y') (e : v ≫ f = g ≫ u) (i x) :
    (A.base f u v g e i).gamma ((A.image f i).gammaPull u (A.edge f i x)) =
      (A.pull v).edge g i (A.pullH v i x) := by
  let m : ((A.preImage f i).pull u).Hom ((A.pull v).preImage g i) :=
    (A.dpBase f u v g e).H i
  have h : m.atX ((A.preImage f i).ρ u (A.toPre f i x)) =
      (A.pull v).toPre g i (A.pullH v i x) := by
    rw [r_toPre]
    exact (A.pullH_pullH _ (pb.lift _ _ (Coeff.baseSquare f u v g e (𝟙 Y'))) i x).trans
      (A.pullH_pullH v (pb.fst g (𝟙 Y')) i x).symm
  exact (congrArg (m.sh S).gamma
      ((A.preImage f i).shBase_globalize S u (A.toPre f i x))).trans <|
    (m.globalize S _).trans (congrArg _ h)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
