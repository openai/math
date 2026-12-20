module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Line

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

open scoped Classical

section
variable (I : Type)

def address (n : ℕ) : font.Key := ⟨.unit,0,⟨⟨0,0,n,.inl 0⟩,.inl 0⟩⟩

/-- Assign distinct keys in finite case. -/
def slug : I → font.Key :=
  if h : Finite I then
    letI := h; letI := Fintype.ofFinite I
    fun i => address (Fintype.equivFin I i)
  else fun _ => address 0

lemma slug_inj [Finite I] : Function.Injective (slug I) := by
  let := Fintype.ofFinite I
  intro i j e
  simp [slug,show Finite I from inferInstance,address] at e
  exact (Fintype.equivFin I).injective (Fin.ext e)

/-- Standard construction of generic output using those keys. -/
def plate : font.Expr I :=
  if h : Finite I then
    letI := h; letI := Fintype.ofFinite I
    ⟨fun k i => if slug I i = k then 1 else 0,
     Trunc.mk ⟨Finset.univ.val.map (slug I),by
       intro k
       simp
       apply or_iff_not_imp_left.mpr; intro h
       funext i
       exact ite_eq_right (fun e => h ⟨i,e⟩)⟩⟩
  else 0

end

@[internal] def lettersAt (I : NSA.Obj.{0}) : I ⟶ᵢ keys letters := ★(slug I)

@[internal] def stamp (I : NSA.Obj.{0}) : Expr (tgt I) := ★(plate I)

variable {I : NSA.Obj.{0}}

lemma stamp_dot [hi : HFinite I] (k t j) (i : I) :
    dot ((stamp I).row k t j) i ∈ D.intRing := by
  have e : dot ((stamp I).row k t j) i = 0 ∨ dot ((stamp I).row k t j) i = 1 := by
    standardize with hi
    rw [plate,dite_eq_left (inferInstance : Finite I)]
    change (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
    split <;> simp
  rcases e with h|h <;> simp [h]

lemma stamp_entry [hi : HFinite I] (k : Key letters) (i : I) :
    dot ((stamp I).row k.tag k.time k.store) i =
      if lettersAt I i = k then 1 else 0 := by
  standardize with hi
  rw [plate,dite_eq_left hi]
  rfl

lemma stamp_support [HFinite I] (k : Key letters) (m : k ∈ (stamp I).support) :
    ∃ i, lettersAt I i = k := by
  by_contra! e
  apply Expr.mem_support.mp m
  exact coef_ext (fun i => by simp [stamp_entry,e])

lemma time_at (i : I) : Key.time (lettersAt I i) = 0 := by
  standardize; unfold slug; split <;> rfl

lemma letters_inj [hi : HFinite I] : Function.Injective (lettersAt I) := by
  intro x y e; standardize with hi e; exact slug_inj I e

@[internal] def trays (I : NSA.Obj.{0}) : I ⟶ᵢ HFinset (keys letters) :=
  ★(fun i => {slug I i})

lemma trays_eq (i : I) : trays I i = {lettersAt I i} := by standardize; rfl

lemma stamp_light [D.Small I] : D.Light (stamp I).support := by
  have := D.small_hFinite I
  refine light_mono (light_gather (f := trays I) (fun _ => by rw [trays_eq]; infer_instance)) ?_
  intro k m
  obtain ⟨i,rfl⟩ := stamp_support k m
  exact (mem_gather inferInstance).mpr ⟨i,by simp [trays_eq]⟩

/-- Budgeted expression with identity scan on `selfLine`. -/
def generic (p : Plate h X) (A : Wire D) : Sigil p A :=
  ⟨stamp A.ix,by
    have := D.small_hFinite A.ix
    refine ⟨⟨stamp_light,?_⟩,fun k t j => small_dot.mpr (stamp_dot k t j)⟩
    intro k m
    obtain ⟨i,rfl⟩ := stamp_support k m
    exact ⟨trivial,by rw [time_at]; trop⟩⟩

@[legal] lemma legal_generic : Legal (generic p) := by unfold generic; legal

abbrev selfLine (A : Wire D) : Line A := lettersAt A.ix

lemma scan_generic :
    scan (selfLine A) (generic p A) = Hom.id _ := by
  have := D.small_hFinite A.ix
  suffices form (selfLine A) (generic p A) = Little.id A by rw [scan,this,run_id]
  refine MatZ.eq_of_entries fun i j => Subtype.ext ?_
  simp [form_apply,selfLine,generic,stamp_entry,letters_inj.eq_iff,Little.id,
    MatZ.id_entry,apply_ite]

end OAI.NumberTheory.EllipticRank.PlateBuild
