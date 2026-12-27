module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Pack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Commission

/-!
# Paying by covers

If a batched arrow gives a split epimorphism from the total,
it is enough to pay on each piece (uniformly).

We also transport such tests through aisles respecting batches,
for use with a spectator on a disjoint axis.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

set_option backward.isDefEq.respectTransparency false

lemma collects_iff {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [Preadditive D] [Preadditive E]
    {p : D ⥤ E} {t : E ⥤ D} [p.Additive] [t.Additive] (a : BatchAdj p t)
    {X : Obj E} {Y : Obj D} (g : X ⟶ (Obj.change p).obj Y) :
    Collects a Y g ↔ IsSplitEpi (a.change.desc g) := by
  rw [a.change.desc_eq]
  rfl

variable {α : Type} {R : Realization} [R.World] {b : Budget α}
variable {δ : α → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
variable {I : Type} {B : α → AxBlock ℝ I} {cash : Bool}

local notation "fst" => Sigma.fst (β := δ)
local notation "B'" => B ∘ fst
local notation "L" => booth R b B cash
local notation "U" => booth R (b.comp fst) (B') cash

namespace Ward
variable {W V : Store} {x : Obj W.O} {a b' : Obj V.O}
    {w : Ward W x} {y : Ward V a} {z : Ward V b'}
    {S S' : W.S ⥤ V.S} {T T' : W.T ⥤ V.T}
    [S.Additive] [S'.Additive] [T.Additive] [T'.Additive]

lemma Routed.match_cast (h : w.Routed y S T) (h' : w.Routed z S' T')
    (s : S = S') (t : T = T') (e : a = b') (n : y.rep = z.rep) :
    y.Match z (eqToHom e) (eqToHom n) := by
  subst b'
  cases h.compare h' s t
  exact y.match_id

end Ward

lemma obj_change_eq {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [Preadditive D] [Preadditive E]
    {F G : D ⥤ E} [F.Additive] [G.Additive] (e : F = G) (X : Obj D) :
    (Obj.change F).obj X = (Obj.change G).obj X := by cases e; rfl

lemma triangle_obj_eq {D E D' E' : Type 1} [Category.{0} D] [Category.{0} E]
    [Category.{0} D'] [Category.{0} E']
    [Preadditive D] [Preadditive E] [Preadditive D'] [Preadditive E']
    {p : D ⥤ E} {p' : D' ⥤ E'} {F : D ⥤ D'} {G : E ⥤ E'}
    [p.Additive] [p'.Additive] [fAdd : F.Additive] [gAdd : G.Additive]
    (e : p ⋙ G = F ⋙ p') (X : Obj D) :
    (Obj.change G).obj ((Obj.change p).obj X) =
      (Obj.change p').obj ((Obj.change F).obj X) := obj_change_eq e X

private lemma eq_app {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [Preadditive D] [Preadditive E]
    {F G : D ⥤ E} [F.Additive] [G.Additive]
    (e : F = G) (X : Obj D) :
    ((Obj.changeIso (eqToIso e)).app X).hom = eqToHom (obj_change_eq e X) := by
  cases e
  exact congrArg (fun t => t.app X) (Obj.changeNat_id (F := F))

private lemma change_pull {D E D' E' : Type 1} [Category.{0} D] [Category.{0} E]
    [Category.{0} D'] [Category.{0} E']
    [Preadditive D] [Preadditive E] [Preadditive D'] [Preadditive E']
    {p : D ⥤ E} {t : E ⥤ D} [p.Additive] [t.Additive] {a : BatchAdj p t}
    {p' : D' ⥤ E'} {t' : E' ⥤ D'} [p'.Additive] [t'.Additive] {a' : BatchAdj p' t'}
    {F : D ⥤ D'} {G : E ⥤ E'} [F.Additive] [G.Additive]
    (M : a.Hom a' F G) (e : p ⋙ G = F ⋙ p')
    (k : M.pullIso = eqToIso e) (X : Obj D) :
    (M.change.pull X).hom = eqToHom (obj_change_eq e X) := by
  change ((Obj.changeIso M.pullIso).app X).hom = _
  rw [k]
  exact eq_app _ X

namespace Ward

variable {h : b.Batch δ}
  {X : Obj (House R (b.loose.comp (Sigma.fst (β := δ))) (fun j => B j.1))}
  {Y Z : Obj (House R b.loose B)}
  {x : Ward (booth R (b.comp (Sigma.fst (β := δ))) (fun j => B j.1) cash) X}
  {y : Ward (booth R b B cash) Y} {z : Ward (booth R b B cash) Z}
  {f : X ⟶ (Obj.change (VP.fan δ)).obj Y}

lemma Cover.pse (hf : x.Cover y h f) :
    (x.sack h).PSE y ((VP.adj (batch_loose b h)).change.desc f) := by
  obtain ⟨g, m, j⟩ := hf
  exact (((tidebag R b B cash h).match_desc_iff f g).mpr m).pse ((collects_iff _ _).mp j)

lemma Cover.test (hf : x.Cover y h f) {g : Y ⟶ Z}
    (hg : x.Paid (z.pull fst) (f ≫ (Obj.change (VP.fan δ)).map g)) :
    y.Paid z g := by
  apply hf.pse.paid_of_comp
  rw [BatchAdj.desc_comp]
  exact hg.desc h

variable {J : Type} {C : α → AxBlock ℝ J} {cash' : Bool}
variable {c : Budget α} {h' : c.Batch δ}

local notation "L'" => booth R c C cash'
local notation "U'" => booth R (c.comp fst) (C ∘ fst) cash'

section
variable {α' : Type} {b' : Budget α'} {C' : α' → AxBlock ℝ J}
    (w : Aisle (booth R b B cash) (booth R b' C' cash'))

theorem sail_o : (w.O : House R b.loose B ⥤ House R b'.loose C').Additive :=
  w.oAdd
theorem sail_s : (w.S : Shed R b B cash ⥤ Shed R b' C' cash').Additive :=
  w.sAdd
theorem sail_t :
    (w.T : Shed R b.loose B cash ⥤ Shed R b'.loose C' cash').Additive :=
  w.tAdd
end

attribute [local instance] sail_o sail_s sail_t

lemma Cover.hike (hf : x.Cover y h f)
    (p : Aisle L L') (q : Aisle U U') (S : (VP.adj h).change.Hom
      (VP.adj h').change (Obj.change p.S) (Obj.change q.S))
    {i} (hi : ((y.pull fst).hike q).Match ((y.hike p).pull fst) i (S.pull y.rep).hom) :
    (x.hike q).Cover (y.hike p) h' ((Obj.change q.O).map f ≫ i) := by
  obtain ⟨g, m, j⟩ := hf
  rw [collects_iff] at j
  refine ⟨_, (m.hike q).comp hi, ?_⟩
  rw [collects_iff, ← S.desc_inv]
  infer_instance

def along {D : Type*} [Category* D] {X Y Z : D} (f : X ⟶ Y) (e : Y = Z) :
    X ⟶ Z := by cases e; exact f

lemma along_eq {D : Type*} [Category* D] {X Y Z : D} (f : X ⟶ Y) (e : Y = Z) :
    along f e = f ≫ eqToHom e := by cases e; exact (Category.comp_id _).symm

/-- Transport a cover when the triangles for pull commute strictly.
The resulting arrow is definitionally the map of `f` if `eO` is reflexivity.
The last two hypotheses are automatic for aisles made by `Aisle.strict`. -/
lemma Cover.strict (hf : x.Cover y h f)
    (p : Aisle L L') (q : Aisle U U') (M : (VP.adj h).Hom (VP.adj h') p.S q.S)
    (eO : VP.fan δ ⋙ q.O = p.O ⋙ VP.fan δ)
    (eS : VP.fan δ ⋙ q.S = p.S ⋙ VP.fan δ)
    (eT : VP.fan δ ⋙ q.T = p.T ⋙ VP.fan δ)
    (k : M.pullIso = eqToIso eS)
    (hp : y.Routed (y.hike p) p.S p.T)
    (hq : (y.pull fst).Routed ((y.pull fst).hike q) q.S q.T) :
    (x.hike q).Cover (y.hike p) h'
      (along ((Obj.change q.O).map f) (triangle_obj_eq eO Y
        (gAdd := q.oAdd) (fAdd := p.oAdd))) := by
  rw [along_eq]
  apply hf.hike p q M.change
  rw [change_pull M eS k]
  exact ((y.pull_routed fst).trans hq).match_cast (hp.trans (pull_routed ..)) eS eT _ _

lemma Cover.opt {x : Ward (booth R (b.comp fst) (B')) X}
    {y : Ward (booth R b B) Y} (hf : x.Cover y h f) (cash' : Bool) :
    (x.opt cash').Cover (y.opt cash') h f :=
  hf.strict (rebate R b B cash') (rebate R (b.comp fst) (B') cash')
    ((refund R cash').vpAdj (fun _ _ h => h) h)
    rfl rfl rfl rfl (opt_routed y cash') (opt_routed (y.pull fst) cash')

end Ward

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
