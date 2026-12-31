module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Descent

/-! # Sheafified cohomology of complexes -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {S : Site} {X Y Z U : Spc}

/-! ## Restriction and specialization upon sheafification -/

lemma Sh.Hom.comp_assoc {A B C D : Sh S X}
    (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

lemma Sh.Hom.pull_comp {A B C : Sh S X} (g : B.Hom C) (f : A.Hom B) (u : Y ⟶ X) :
    (g.comp f).pull u = (g.pull u).comp (f.pull u) := rfl

namespace Psh

variable (S) {A B C : Psh X}

lemma id_sh : A.id.sh S = (A.sh S).id := by
  refine Sh.Hom.ext (funext fun q => ?_)
  exact AddMonoidHom.ext ((S.stalk q.x).map_id A)

lemma Hom.comp_sh (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).sh S = (g.sh S).comp (f.sh S) := by
  refine Sh.Hom.ext (funext fun q => ?_)
  exact AddMonoidHom.ext ((S.stalk q.x).map_comp g f)

lemma Hom.zero_sh : (0 : A.Hom B).sh S = 0 := by
  refine Sh.Hom.ext (funext fun q => ?_)
  exact map_zero ((S.stalk q.x).map (A := A) (B := B))

lemma Hom.add_sh (f g : A.Hom B) : (f+g).sh S = f.sh S + g.sh S := by
  refine Sh.Hom.ext (funext fun q => ?_)
  exact map_add (S.stalk q.x).map f g

lemma Pair.Comm.sh {A' B' C' : Psh X} {p : A.Pair B C} {p' : A'.Pair B' C'}
    {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}
    (c : p.Comm p' f g h) :
    (p.sh S).Comm (p'.sh S) (f.sh S) (g.sh S) (h.sh S) := by
  intro q x y
  exact ((S.stalk q.x).post p h x y).symm.trans <|
    (congrArg (fun b => (S.stalk q.x).pair b x y) c).trans ((S.stalk q.x).pre ..)

lemma shBase_id : A.shBase S (𝟙 X) = (A.sh S).id := by
  ext q x
  exact A.base_id x

lemma shBase_base (u : Y ⟶ X) (v : Z ⟶ Y) :
    ((A.pull u).shBase S v).comp ((A.shBase S u).pull v) =
      A.shBase S (v ≫ u) := by
  ext q x
  exact A.base_base (z := q.x) u v rfl rfl x

lemma Hom.shBase (f : A.Hom B) (u : Y ⟶ X) :
    (B.shBase S u).comp ((f.sh S).pull u) =
      ((f.pull u).sh S).comp (A.shBase S u) := by
  ext q x
  exact ((S.stalkBase u (y := q.x) rfl).natural f x).symm

lemma Pair.shBase (p : A.Pair B C) (u : Y ⟶ X) :
    ((p.sh S).pull u).Comm ((p.pull u).sh S) (A.shBase S u) (B.shBase S u) (C.shBase S u) :=
  fun q => (S.stalkBase u (y := q.x) rfl).pair p

variable {S}

/-- Specialization from stalk to value at probe. -/
def probe (A : Psh X) (q : S.Pt X) : (A.sh S).pt q →+ A.val q.x :=
  A.specialize S q.x

lemma probe_eval {u : Y ⟶ X} (hu : S.Chart u) (q : S.Pt Y) (x) :
    A.probe (q.map u) (A.eval hu q x) = A.r u q.x x :=
  A.specialize_germ ..

lemma Hom.probe (f : A.Hom B) (q : S.Pt X) (x) :
    B.probe q ((f.sh S).pt q x) = f.app _ (A.probe q x) :=
  f.cart_ε S x

lemma Pair.probe (p : A.Pair B C) (q : S.Pt X) (x y) :
    C.probe q ((p.sh S).pt q x y) = p.app _ (A.probe q x) (B.probe q y) :=
  p.cart_ε S x y

lemma probe_shBase (u : Y ⟶ X) (q : S.Pt Y) (x) :
    (A.pull u).probe q ((A.shBase S u).pt q x) = A.probe (q.map u) x :=
  A.cartBase_ε S q.x x

variable (S)

def globalize (A : Psh X) (S : Site) : A.Ob →+ (A.sh S).gammaObj :=
  .mk' (fun x => ⟨fun q => A.eval (S.id X) q x, A.eval_mem (S.id X) x⟩)
    (fun x y => Subtype.ext (funext fun q => map_add (A.eval (S.id X) q) x y))

lemma probe_globalize (q : S.Pt X) (x) :
    A.probe q ((A.globalize S x).1 q) = A.ρ q.x x :=
  A.probe_eval (S.id X) q x

lemma Hom.globalize (f : A.Hom B) (x) :
    (f.sh S).gamma (A.globalize S x) = B.globalize S (f.atX x) :=
  Subtype.ext (funext fun q => f.sh_eval (S.id X) q x)

lemma Pair.globalize (p : A.Pair B C) (x y) :
    (p.sh S).gamma (A.globalize S x) (B.globalize S y) = C.globalize S (p.atX x y) :=
  Subtype.ext (funext fun q => p.sh_eval (S.id X) q x y)

lemma shBase_globalize (u : Y ⟶ X) (x) :
    (A.shBase S u).gamma ((A.sh S).gammaPull u (A.globalize S x)) =
      (A.pull u).globalize S (A.ρ u x) :=
  Subtype.ext (funext fun q => A.base_η u (y := q.x) rfl x)

end Psh

namespace Coeff

variable (S) {A B C : Coeff X}

/-- Cohomology sheaf. -/
@[instance_reducible]
def coh (S : Site) (A : Coeff X) (i : ℕ) : Sh S X :=
  (A.H i).sh S

def Hom.coh (f : A.Hom B) (i) : (A.coh S i).Hom (B.coh S i) :=
  (f.H i).sh S

lemma id_H (i) : A.id.H i = (A.H i).id :=
  Psh.Hom.ext (funext fun _ => funext fun _ => Cx.Hom.id_H)

lemma Hom.comp_H (g : B.Hom C) (f : A.Hom B) (i) :
    (g.comp f).H i = (g.H i).comp (f.H i) :=
  Psh.Hom.ext (funext fun _ => funext fun u => Cx.Hom.comp_H (f.app u) (g.app u))

lemma Hom.zero_H (i) : (0 : A.Hom B).H i = 0 :=
  Psh.Hom.ext (funext fun _ => funext fun _ => Cx.Hom.zero_H)

lemma Hom.add_H (f g : A.Hom B) (i) : (f+g).H i = f.H i + g.H i :=
  Psh.Hom.ext (funext fun _ => funext fun u => Cx.Hom.add_H (f.app u) (g.app u))

lemma id_coh (i) : A.id.coh S i = (A.coh S i).id := by
  rw [Hom.coh, id_H, Psh.id_sh]; rfl

lemma Hom.comp_coh (g : B.Hom C) (f : A.Hom B) (i) :
    (g.comp f).coh S i = (g.coh S i).comp (f.coh S i) := by
  rw [coh, comp_H, Psh.Hom.comp_sh]
  rfl

lemma Hom.zero_coh (i) : (0 : A.Hom B).coh S i = 0 := by
  rw [coh, zero_H, Psh.Hom.zero_sh]

lemma Hom.add_coh (f g : A.Hom B) (i) :
    (f+g).coh S i = f.coh S i + g.coh S i := by
  rw [coh, add_H, Psh.Hom.add_sh]
  rfl

lemma Hom.local_iff_coh (f : A.Hom B) :
    f.Local S ↔ ∀ i, (f.coh S i).Bijective := by
  rw [f.local_iff, forall_comm]
  rfl

lemma Hom.Local.coh {S} {f : A.Hom B} (h : f.Local S) (i) : (f.coh S i).Bijective :=
  (f.local_iff_coh S).mp h i

def cohBase (S : Site) (A : Coeff X) (u : Y ⟶ X) (i) :
    ((A.coh S i).pull u).Hom ((A.pull u).coh S i) :=
  (A.H i).shBase S u

lemma bijective_cohBase {u : Y ⟶ X} (hu : S.Chart u) (i) :
    (A.cohBase S u i).Bijective :=
  (A.H i).bijective_shBase hu

lemma cohBase_id (i) : A.cohBase S (𝟙 X) i = (A.coh S i).id :=
  (A.H i).shBase_id S

lemma cohBase_base (u : Y ⟶ X) (v : Z ⟶ Y) (i) :
    ((A.pull u).cohBase S v i).comp ((A.cohBase S u i).pull v) =
      A.cohBase S (v ≫ u) i :=
  (A.H i).shBase_base S u v

lemma Hom.cohBase (f : A.Hom B) (u : Y ⟶ X) (i) :
    (B.cohBase S u i).comp ((f.coh S i).pull u) =
      ((f.pull u).coh S i).comp (A.cohBase S u i) :=
  (f.H i).shBase S u

section

variable {D : Coeff Y} {E : Coeff Z}

/-- Map of cohomology sheaves induced by a coefficient map over u. -/
def overCoh (u : Y ⟶ X) (f : (A.pull u).Hom D) (i) :
    ((A.coh S i).pull u).Hom (D.coh S i) :=
  (f.coh S i).comp (A.cohBase S u i)

lemma overCoh_id (f : A.Hom B) (i) :
    overCoh S (𝟙 X) (A := A) f i = f.coh S i := by
  rw [Coeff.overCoh, cohBase_id]; rfl

lemma overCoh_comp (u : Y ⟶ X) (v : Z ⟶ Y)
    (f : (A.pull u).Hom D) (g : (D.pull v).Hom E) (i) :
    (overCoh S v g i).comp ((overCoh S u f i).pull v) =
      overCoh S (v ≫ u) (A := A) (g.comp (f.pull v)) i := by
  unfold overCoh
  rw [Sh.Hom.pull_comp, Hom.comp_coh, Sh.Hom.comp_assoc,
    ← Sh.Hom.comp_assoc (D.cohBase ..), f.cohBase,
    Sh.Hom.comp_assoc ((f.pull v).coh S i), cohBase_base, Sh.Hom.comp_assoc]
  rfl

end

lemma overCoh_naturality {D D' : Coeff Y} (u : Y ⟶ X)
    (a : A.Hom B) (b : D.Hom D') (f : (A.pull u).Hom D) (g : (B.pull u).Hom D')
    (e : g.comp (a.pull u) = b.comp f) (i) :
    (overCoh S u g i).comp ((a.coh S i).pull u) =
      (b.coh S i).comp (overCoh S u f i) := by
  unfold overCoh
  rw [Sh.Hom.comp_assoc, a.cohBase, ← Sh.Hom.comp_assoc,
    ← Hom.comp_coh, e, Hom.comp_coh, Sh.Hom.comp_assoc]

section

variable {S}

def probe (A : Coeff X) (q : S.Pt X) (i) :
    (A.coh S i).pt q →+ (A.val q.x).H i :=
  (A.H i).probe q

lemma Hom.probe (f : A.Hom B) (q : S.Pt X) (i x) :
    B.probe q i ((f.coh S i).pt q x) =
      (f.app q.x).H i (A.probe q i x) :=
  (f.H i).probe q x

lemma probe_cohBase (u : Y ⟶ X) (q : S.Pt Y) (i x) :
    (A.pull u).probe q i ((A.cohBase S u i).pt q x) = A.probe (q.map u) i x :=
  (A.H i).probe_shBase u q x

lemma probe_overCoh {D : Coeff Y} (u : Y ⟶ X) (f : (A.pull u).Hom D)
    (q : S.Pt Y) (i x) :
    D.probe q i ((overCoh S u f i).pt q x) =
      (f.app q.x).H i (A.probe (q.map u) i x) := by
  rw [Coeff.overCoh, Sh.Hom.comp_pt, AddMonoidHom.comp_apply, f.probe, probe_cohBase]

end

/-! ## Pairings -/

variable {i j k : ℕ}

def Pair.coh (p : A.Pair B C) (e : i+j=k) :
    (A.coh S i).Pair (B.coh S j) (C.coh S k) :=
  (p.H e).sh S

lemma Pair.cohBase (p : A.Pair B C) (u : Y ⟶ X) (e : i+j=k) :
    ((p.coh S e).pull u).Comm ((p.pull u).coh S e)
      (A.cohBase S u i) (B.cohBase S u j) (C.cohBase S u k) :=
  (p.H e).shBase S u

lemma Pair.probe {S} (p : A.Pair B C) (q : S.Pt X) (e : i+j=k) (x y) :
    C.probe q k ((p.coh S e).pt q x y) =
      (p.app q.x).H e (A.probe q i x) (B.probe q j y) :=
  (p.H e).probe q x y

lemma Pair.Comm.coh {A' B' C' : Coeff X} {p : A.Pair B C} {p' : A'.Pair B' C'}
    {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}
    (c : p.Comm p' f g h) (e : i+j=k) :
    (p.coh S e).Comm (p'.coh S e) (f.coh S i) (g.coh S j) (h.coh S k) := by
  have hp : (p.H e).Comm (p'.H e) (f.H i) (g.H j) (h.H k) := by
    unfold Psh.Pair.Comm
    ext _ u x y
    exact (c u).H e x y
  exact hp.sh S

lemma Pair.overCoh {A' B' C' : Coeff Y} (p : A.Pair B C) (p' : A'.Pair B' C')
    (u : Y ⟶ X)
    (f : (A.pull u).Hom A') (g : (B.pull u).Hom B') (h : (C.pull u).Hom C')
    (c : (p.pull u).Comm p' f g h) (e : i+j=k) :
    ((p.coh S e).pull u).Comm (p'.coh S e)
      (overCoh S u f i) (overCoh S u g j) (overCoh S u h k) := by
  intro q x y
  simp only [Coeff.overCoh, Sh.Hom.comp_pt, AddMonoidHom.comp_apply]
  rw [p.cohBase S u e q, c.coh S e q]

/-! ## Long exact sequence of sheaves -/

namespace SES

variable {f : A.Hom B} {g : B.Hom C} (s : SES f g)
include s

def delta (i) : (C.H i).Hom (A.H (i+1)) where
  app u := (s u).δ i
  natural u v x :=
    ((s u).naturality (s (v ≫ u)) (A.r u v) (B.r u v) (C.r u v)
      (fun j y => (f.natural u v j y).symm) (fun j y => (g.natural u v j y).symm) x).symm

def δ (i) : (C.coh S i).Hom (A.coh S (i+1)) :=
  (s.delta i).sh S

lemma injective : (f.coh S 0).Injective :=
  fun q => (f.H 0).stalk_injective S q.x fun M => (s M.u).injective

lemma exact_left (i) : Sh.Exact (s.δ S i) (f.coh S (i+1)) :=
  fun q => Psh.stalk_exact S (s.delta i) (f.H _) q.x fun M => (s M.u).exact_left i

lemma exact_middle (i) : Sh.Exact (f.coh S i) (g.coh S i) :=
  fun q => Psh.stalk_exact S (f.H _) (g.H _) q.x fun M => (s M.u).exact_middle i

lemma exact_right (i) : Sh.Exact (g.coh S i) (s.δ S i) :=
  fun q => Psh.stalk_exact S (g.H _) (s.delta i) q.x fun M => (s M.u).exact_right i

lemma cohBase (u : Y ⟶ X) (i) :
    (A.cohBase S u (i+1)).comp ((s.δ S i).pull u) =
      ((s.pull u).δ S i).comp (C.cohBase S u i) :=
  (s.delta i).shBase S u

lemma probe {S} (q : S.Pt X) (i x) :
    A.probe q (i+1) ((s.δ S i).pt q x) = (s q.x).δ i (C.probe q i x) :=
  (s.delta i).probe q x

lemma naturality {A' B' C' : Coeff X} {f' : A'.Hom B'} {g' : B'.Hom C'}
    (s' : SES f' g') (a : A.Hom A') (b : B.Hom B') (c : C.Hom C')
    (ha : f'.comp a = b.comp f) (hb : g'.comp b = c.comp g) (i) :
    (s'.δ S i).comp (c.coh S i) = (a.coh S _).comp (s.δ S i) := by
  have e : (s'.delta i).comp (c.H i) = (a.H (i+1)).comp (s.delta i) := by
    ext _ u x
    exact (s u).naturality (s' u) (a.app u) (b.app u) (c.app u)
      (fun j y => congrArg (fun k => (k.app u).f j y) ha)
      (fun j y => congrArg (fun k => (k.app u).f j y) hb) x
  unfold δ Hom.coh
  rw [← Psh.Hom.comp_sh, ← Psh.Hom.comp_sh, e]

lemma overCoh {A' B' C' : Coeff Y} {f' : A'.Hom B'} {g' : B'.Hom C'}
    (s' : SES f' g') (u : Y ⟶ X)
    (a : (A.pull u).Hom A') (b : (B.pull u).Hom B') (c : (C.pull u).Hom C')
    (ha : f'.comp a = b.comp (f.pull u)) (hb : g'.comp b = c.comp (g.pull u)) (i) :
    (s'.δ S i).comp (overCoh S u c i) =
      (overCoh S u a _).comp ((s.δ S i).pull u) := by
  unfold Coeff.overCoh
  rw [← Sh.Hom.comp_assoc, (s.pull u).naturality S s' a b c ha hb,
      Sh.Hom.comp_assoc, Sh.Hom.comp_assoc, s.cohBase]

end SES

end Coeff

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
