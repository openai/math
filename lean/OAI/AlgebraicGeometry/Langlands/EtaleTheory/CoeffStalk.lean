module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Stalk
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ColimExact

/-! # Stalks of coefficients -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function Site

variable {X Y P : Spc}

namespace Psh

variable {A B : Psh X}

lemma Hom.stalk_bijective (h : A.Hom B) (S : Site) (x : P ⟶ X)
    (hb : ∀ M : S.Nhd x, Bijective (h.app M.u)) : Bijective (h.stalk S x) :=
  ⟨(A.colim S x).injective (B.colim S x) _ (fun M => h.app M.u)
      (fun _ _ f => h.res f.map f.over) h.stalk_germ (fun M => (hb M).1),
   (B.colim S x).surjective _ (fun M => h.app M.u) h.stalk_germ (fun M => (hb M).2)⟩

end Psh

namespace Coeff

variable (A : Coeff X) (S : Site) (x : P ⟶ X)

@[instance_reducible]
def stalk := (S.stalk x).cx A

abbrev germTransitions : Cx.Transitions (fun M : S.Nhd x => A.val M.u) :=
  fun f => A.res f.map f.over

variable {S x}

def germ (M : S.Nhd x) : (A.val M.u).Hom (A.stalk S x) :=
  (Site.germ M).cx A

lemma germ_f (M : S.Nhd x) (i) : (A.germ M).f i = (A.term i).germ M := rfl

variable (S x)

abbrev η : A.Ob.Hom (A.stalk S x) := A.germ (Nhd.self S x)

lemma colim : CColim (A.germTransitions S x) A.germ :=
  fun i => (A.term i).colim S x

variable {x} {y : P ⟶ Y}

def base (f : Y ⟶ X) (e : y ≫ f = x) :
    (A.stalk S x).Hom ((A.pull f).stalk S y) :=
  (S.stalkBase f e).cx A

lemma base_bijective {f : Y ⟶ X} (hf : S.Chart f) (e : y ≫ f = x) (i) :
    Bijective ((A.base S f e).f i) :=
  (A.term i).base_bijective hf e

variable {A} {B C : Coeff X} (x)

def Hom.stalk (g : A.Hom B) : (A.stalk S x).Hom (B.stalk S x) :=
  (S.stalk x).cxMap g

def Pair.stalk (p : A.Pair B C) : (A.stalk S x).Pair (B.stalk S x) (C.stalk S x) :=
  (S.stalk x).cxPair p

variable {x S}

lemma Hom.stalk_germ (g : A.Hom B) (M : S.Nhd x) (i) (a) :
    (g.stalk S x).f i ((A.germ M).f i a) = (B.germ M).f i ((g.app M.u).f i a) :=
  (g.term i).stalk_germ M a

lemma Pair.stalk_germ (p : A.Pair B C) (M : S.Nhd x) :
    (p.app M.u).Comm (p.stalk S x) (A.germ M) (B.germ M) (C.germ M) :=
  (Site.germ M).cx_pair p

lemma Hom.base_stalk (g : A.Hom B) (f : Y ⟶ X) (e : y ≫ f = x) (i) (a) :
    (B.base S f e).f i ((g.stalk S x).f i a) =
      ((g.pull f).stalk S y).f i ((A.base S f e).f i a) :=
  ((S.stalkBase f e).cx_natural g i a).symm

lemma Pair.base_stalk (p : A.Pair B C) (f : Y ⟶ X) (e : y ≫ f = x) :
    (p.stalk S x).Comm ((p.pull f).stalk S y)
      (A.base S f e) (B.base S f e) (C.base S f e) :=
  (S.stalkBase f e).cx_pair p

variable (S x)

lemma Hom.stalk_bijective (g : A.Hom B) (i)
    (hb : ∀ M : S.Nhd x, Bijective ((g.app M.u).f i)) :
    Bijective ((g.stalk S x).f i) :=
  (g.term i).stalk_bijective S x hb

lemma Hom.stalk_qi (g : A.Hom B)
    (h : ∀ M : S.Nhd x, (g.app M.u).QI) :
    (g.stalk S x).QI :=
  (A.colim S x).qi (B.colim S x) _ (fun M => g.app M.u)
    (fun _ _ f => g.res f.map f.over) g.stalk_germ h

end Coeff

namespace Site

/-- Points of X used by the site. -/
structure Pt (S : Site) (X : Spc) where
  probe : S.Probe
  x : S.space probe ⟶ X

@[simps]
def Pt.map {S : Site} (q : S.Pt X) (f : X ⟶ Y) : S.Pt Y :=
  ⟨q.probe, q.x ≫ f⟩

end Site

namespace Coeff

variable (S : Site) {A B C : Coeff X}

/-- A quasi-isomorphism on stalks. -/
def Hom.Local (g : A.Hom B) : Prop :=
  ∀ q : S.Pt X, (g.stalk S q.x).QI

/-- A short exact sequence on stalks. -/
def LocalSES (f : A.Hom B) (g : B.Hom C) : Prop :=
  ∀ q : S.Pt X, Cx.SES (f.stalk S q.x) (g.stalk S q.x)

variable {S}

lemma Hom.Local.pull {g : A.Hom B} (h : g.Local S)
    {f : Y ⟶ X} (hf : S.Chart f) : (g.pull f).Local S := by
  intro q
  apply Cx.Hom.QI.of_comp' (Cx.Hom.qi_of_bijective _ (A.base_bijective S hf (y := q.x) rfl))
  have e : ((g.pull f).stalk S q.x).comp (A.base S f rfl) =
      (B.base S f (y := q.x) rfl).comp (g.stalk S _) := by
    ext
    exact (g.base_stalk f rfl _ _).symm
  rw [e]
  exact (Cx.Hom.qi_of_bijective _ (B.base_bijective S hf rfl)).comp (h (q.map f))

end Coeff

lemma ShortExact.transport {M N P M' N' P' : Ab}
    {f : M →+ N} {g : N →+ P} {f' : M' →+ N'} {g' : N' →+ P'}
    (h : ShortExact f g)
    {u : M →+ M'} {v : N →+ N'} {w : P →+ P'}
    (hu : Bijective u) (hv : Bijective v) (hw : Bijective w)
    (hf : ∀ x, v (f x) = f' (u x)) (hg : ∀ y, w (g y) = g' (v y)) :
    ShortExact f' g' where
  inj := by
    intro x y e
    obtain ⟨a, rfl⟩ := hu.2 x
    obtain ⟨b, rfl⟩ := hu.2 y
    rw [← hf, ← hf] at e
    rw [h.inj (hv.1 e)]
  exact := by
    intro y
    constructor
    · obtain ⟨a,rfl⟩ := hv.2 y
      intro e
      rw [← hg] at e
      obtain ⟨x,rfl⟩ := (h.exact a).mp (hw.1 (e.trans (map_zero w).symm))
      exact ⟨_, (hf x).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨a,rfl⟩ := hu.2 x
      rw [← hf, ← hg, h.exact.apply_apply_eq_zero, map_zero]
  surj := by
    intro z
    obtain ⟨b,rfl⟩ := hw.2 z
    obtain ⟨a,rfl⟩ := h.surj b
    exact ⟨_, (hg a).symm⟩

namespace Coeff

variable {S : Site} {A B C : Coeff X}

lemma LocalSES.pull {f : A.Hom B} {g : B.Hom C} (h : LocalSES S f g)
    {u : Y ⟶ X} (hu : S.Chart u) : LocalSES S (f.pull u) (g.pull u) :=
  fun q i => (h (q.map u) i).transport
    (A.base_bijective S hu (y := q.x) rfl i)
    (B.base_bijective S hu rfl i) (C.base_bijective S hu rfl i)
    (f.base_stalk u rfl i) (g.base_stalk u rfl i)

lemma Hom.local_of {g : A.Hom B}
    (h : ∀ ⦃U⦄ (u : U ⟶ X), S.Chart u → (g.app u).QI) :
    g.Local S :=
  fun _ => g.stalk_qi S _ (fun M => h M.u M.chart)

lemma localSES_of {f : A.Hom B} {g : B.Hom C}
    (h : ∀ ⦃U⦄ (u : U ⟶ X), S.Chart u → Cx.SES (f.app u) (g.app u)) :
    LocalSES S f g :=
  fun q i =>
    let a := A.colim S q.x i
    let b := B.colim S q.x i
    let c := C.colim S q.x i
    { inj := a.injective b _ _ (fun _ _ e => f.res e.map e.over i)
        (fun M => f.stalk_germ M i) (fun M => (h M.u M.chart i).inj)
      exact := a.exact b c _ _ _ _ (fun _ _ e => g.res e.map e.over i)
        (fun M => f.stalk_germ M i) (fun M => g.stalk_germ M i)
        (fun M => (h M.u M.chart i).exact)
      surj := c.surjective _ _ (fun M => g.stalk_germ M i) (fun M => (h M.u M.chart i).surj) }

end Coeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
