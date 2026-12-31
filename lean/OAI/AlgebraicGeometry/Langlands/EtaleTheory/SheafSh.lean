module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoeffStalk

/-! # Sheaves via geometric stalks -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site

variable {S : Site} {X U V : Spc}

/-- There is a chart satisfying a given predicate to which the point lifts. -/
def Site.Pt.Near (p : S.Pt U) (P : ∀ {V : Spc}, (V ⟶ U) → Prop) : Prop :=
  ∃ (V : Spc) (f : V ⟶ U), S.Chart f ∧ P f ∧ ∃ q : S.Pt V, Pt.map q f = p

-- Bundle axioms in one field to keep definitional equality checks cheap.
structure ShLaws {S : Site} {X : Spc} (pt : S.Pt X → Ab)
    (Mem : ∀ {U : Spc} (u : U ⟶ X), (∀ p : S.Pt U, pt (p.map u)) → Prop) : Prop where
  zero_mem {U : Spc} (u : U ⟶ X) : Mem u 0
  sub_mem {U : Spc} {u : U ⟶ X} {s t} : Mem u s → Mem u t → Mem u (s - t)
  mem_pull {U V : Spc} {u : U ⟶ X} {s} : Mem u s → ∀ f : V ⟶ U,
    Mem (f ≫ u) (fun p => s (p.map f))
  mem_local {U : Spc} {u : U ⟶ X} (s : ∀ p : S.Pt U, pt (p.map u)) :
    (∀ p : S.Pt U, p.Near (fun f => Mem (f ≫ u) (fun q => s (Pt.map q f)))) →
    Mem u s
  zero_local {U : Spc} {u : U ⟶ X} {s} : Mem u s → ∀ p : S.Pt U, s p = 0 →
    p.Near (fun f => ∀ q, s (Pt.map q f) = 0)
  /-- Every stalk element is represented by a section locally (eliminator form). -/
  repr_pull {U : Spc} (u : U ⟶ X) (P : ∀ p : S.Pt U, pt (p.map u) → Prop) :
    (∀ {V : Spc} (f : V ⟶ U), S.Chart f → ∀ s, Mem (f ≫ u) s → ∀ q, P (Pt.map q f) (s q)) →
    ∀ p x, P p x

/-- A (cartesian) sheaf with strict pullback, represented by chosen stalks
and a membership predicate for sections. -/
structure Sh (S : Site) (X : Spc) where
  /-- Stalks. -/
  pt : S.Pt X → Ab
  /-- Sections after pullback along u. -/
  Mem {U : Spc} (u : U ⟶ X) : (∀ p : S.Pt U, pt (p.map u)) → Prop
  laws : ShLaws pt (@Mem)

namespace Sh

variable (F G H : Sh S X)

lemma zero_mem {U : Spc} (u : U ⟶ X) : F.Mem u 0 :=
  F.laws.zero_mem ..

lemma sub_mem {U : Spc} {u : U ⟶ X} {s t} : F.Mem u s → F.Mem u t → F.Mem u (s - t) :=
  F.laws.sub_mem

lemma mem_pull {U V : Spc} {u : U ⟶ X} {s} : F.Mem u s → ∀ f : V ⟶ U,
    F.Mem (f ≫ u) (fun p => s (p.map f)) :=
  F.laws.mem_pull

lemma mem_local {U : Spc} {u : U ⟶ X} (s : ∀ p : S.Pt U, F.pt (p.map u)) :
    (∀ p : S.Pt U, p.Near (fun f => F.Mem (f ≫ u) (fun q => s (Pt.map q f)))) →
    F.Mem u s :=
  F.laws.mem_local s

lemma zero_local {U : Spc} {u : U ⟶ X} {s} : F.Mem u s → ∀ p : S.Pt U, s p = 0 →
    p.Near (fun f => ∀ q, s (Pt.map q f) = 0) :=
  F.laws.zero_local

lemma repr_pull {U : Spc} (u : U ⟶ X) (P : ∀ p : S.Pt U, F.pt (p.map u) → Prop) :
    (∀ {V : Spc} (f : V ⟶ U), S.Chart f → ∀ s, F.Mem (f ≫ u) s → ∀ q, P (Pt.map q f) (s q)) →
    ∀ p x, P p x :=
  F.laws.repr_pull u P

/-- Every stalk element is represented by a section locally. -/
lemma induction_pt (P : ∀ p, F.pt p → Prop)
    (h : ∀ {U : Spc} (u : U ⟶ X), S.Chart u → ∀ s, F.Mem u s → ∀ q, P (Pt.map q u) (s q)) :
    ∀ p x, P p x := F.repr_pull (𝟙 _) P h

@[instance_reducible]
def pull (u : U ⟶ X) : Sh S U where
  pt p := F.pt (p.map u)
  Mem f := F.Mem (f ≫ u)
  laws.zero_mem _ := F.zero_mem _
  laws.sub_mem := F.sub_mem
  laws.mem_pull := F.mem_pull
  laws.mem_local {_ f} := F.mem_local (u := f ≫ u)
  laws.zero_local := F.zero_local
  laws.repr_pull f := F.repr_pull (f ≫ u)

variable {u : U ⟶ X}
lemma neg_mem {s} (h : F.Mem u s) : F.Mem u (-s) := by
  simpa only [zero_sub] using F.sub_mem (F.zero_mem _) h

lemma add_mem {s t} (h : F.Mem u s) (k : F.Mem u t) : F.Mem u (s + t) := by
  simpa only [sub_neg_eq_add] using F.sub_mem h (F.neg_mem k)

/-- Predicate of being a global section. -/
abbrev Global (s : ∀ p, F.pt p) : Prop := F.Mem (𝟙 _) s

/-- Global sections. -/
def Γ : AddSubgroup (∀ p, F.pt p) where
  carrier := {s | F.Global s}
  zero_mem' := F.zero_mem _
  add_mem' := F.add_mem
  neg_mem' := F.neg_mem

abbrev sec (u : U ⟶ X) : AddSubgroup (∀ p : S.Pt U, F.pt (p.map u)) :=
  (F.pull u).Γ

@[instance_reducible]
def gammaObj := Ab.of F.Γ

@[instance_reducible]
def gammaPull (u : U ⟶ X) : F.gammaObj →+ (F.pull u).gammaObj where
  toFun s := ⟨_, F.mem_pull s.property u⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[instance_reducible]
def psh : Psh X where
  val u := (F.pull u).gammaObj
  r u := (F.pull u).gammaPull
  laws.r_id _ _ := rfl
  laws.r_r _ _ _ _ := rfl

@[ext]
structure Hom where
  pt (p) : F.pt p →+ G.pt p
  mem {U : Spc} {u : U ⟶ X} {s} : F.Mem u s →
    G.Mem u (fun p => pt _ (s p))

@[simps]
def id : F.Hom F where
  pt _ := AddMonoidHom.id _
  mem h := h

variable {F G H}

@[simps]
def Hom.comp (g : G.Hom H) (f : F.Hom G) : F.Hom H where
  pt p := (g.pt p).comp (f.pt p)
  mem h := g.mem (f.mem h)

@[simps]
def Hom.pull (f : F.Hom G) (u : U ⟶ X) : (F.pull u).Hom (G.pull u) where
  pt p := f.pt (p.map u)
  mem h := f.mem h

instance : Zero (F.Hom G) := ⟨⟨0, fun _ => G.zero_mem _⟩⟩
instance : Add (F.Hom G) :=
  ⟨fun f g => ⟨f.pt + g.pt, fun h => G.add_mem (f.mem h) (g.mem h)⟩⟩
instance : Neg (F.Hom G) := ⟨fun f => ⟨-f.pt, fun h => G.neg_mem (f.mem h)⟩⟩

instance : AddCommGroup (F.Hom G) where
  add_assoc a b c := Hom.ext (add_assoc a.pt b.pt c.pt)
  zero_add a := Hom.ext (zero_add a.pt)
  add_zero a := Hom.ext (add_zero a.pt)
  add_comm a b := Hom.ext (add_comm a.pt b.pt)
  neg_add_cancel a := Hom.ext (neg_add_cancel a.pt)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma Hom.zero_pt (p) : (0 : F.Hom G).pt p = 0 := rfl
@[simp] lemma Hom.add_pt (f g : F.Hom G) (p) : (f + g).pt p = f.pt p + g.pt p := rfl
@[simp] lemma Hom.neg_pt (f : F.Hom G) (p) : (-f).pt p = -f.pt p := rfl

@[instance_reducible]
def Hom.gamma (f : F.Hom G) : F.gammaObj →+ G.gammaObj where
  toFun s := ⟨_, f.mem s.property⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (f.pt _))
  map_add' s t := Subtype.ext (funext fun p => map_add (f.pt p) (s.1 p) (t.1 p))

def Hom.psh (f : F.Hom G) : F.psh.Hom G.psh where
  app u := (f.pull u).gamma
  natural _ _ _ := rfl

def Hom.Injective (f : F.Hom G) := ∀ p, Function.Injective (f.pt p)
def Hom.Surjective (f : F.Hom G) := ∀ p, Function.Surjective (f.pt p)
def Hom.Bijective (f : F.Hom G) := ∀ p, Function.Bijective (f.pt p)
def Exact (f : F.Hom G) (g : G.Hom H) := ∀ p, Function.Exact (f.pt p) (g.pt p)
def SES (f : F.Hom G) (g : G.Hom H) := ∀ p, ShortExact (f.pt p) (g.pt p)

@[ext]
structure Pair (F G H : Sh S X) where
  pt (p) : F.pt p →+ G.pt p →+ H.pt p
  mem {U : Spc} {u : U ⟶ X} {s t} :
    F.Mem u s → G.Mem u t → H.Mem u (fun p => pt _ (s p) (t p))

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
