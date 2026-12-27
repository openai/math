module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Anti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Bundle
public import Mathlib.Algebra.Ring.Subring.MulOpposite

/-!
# Opposite log ring: tame projectives

Strict compatibility with reindexing. Double dual strictly
identity (concrete op then unop, or unop then op).

To license the dual, pull the license back along inverse
transposition of presentations. This choice is important
for strict double dual.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log

open CategoryTheory

variable {R S A : Type*} [Ring R] [Ring S] {I : Type}


private lemma reverse_ofFn {α : Type*} {n : ℕ} (x : Fin n → α) :
    (List.ofFn x).reverse = List.ofFn fun i => x i.rev := by
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  simp [List.getElem_reverse, Fin.rev, Nat.sub_sub, Nat.add_comm]

@[instance_reducible] def Support.op (M : Support A R) : Support A Rᵐᵒᵖ where
  atSet s := (M s).op
  mono _ _ h _ hx := M.mono h hx
  commute h x hx y hy := congrArg MulOpposite.op (M.commute h x.unop hx y.unop hy).symm.eq

@[instance_reducible] def Plot.op (L : Plot R) : Plot Rᵐᵒᵖ where
  Tame b x := L.Tame b fun i => (x i).unop
  bit hx := L.bit fun i => by rcases hx i with h|h <;> simp [h]
  sub hx hy := L.sub hx hy
  mul hx hy := L.mul hy hx
  reindex r h hx := L.reindex r h hx
  sum x h hx := (L.sum (fun i j => (x i j).unop) h hx).congr fun i =>
    (map_sum (Anti.op R).symm.e (x i) Finset.univ).symm
  prod := by
    intro I b n x h hx
    refine (L.prod (fun i j => (x i j.rev).unop) h
      (hx.comp (fun p : Σ i, Fin (n i) => ⟨p.1,p.2.rev⟩))).congr fun i => ?_
    rw [MulOpposite.unop_list_prod, List.map_ofFn, reverse_ofFn]
    rfl


/-- Duality data for a Plot and support system. Use `LogPair.op`
and its `symm` as the two directions. -/
structure LogPair (L : Plot R) (M : Support A R) (K : Plot S) (N : Support A S) where
  anti : Anti R S
  tame_iff : ∀ {I : Type} (b : Budget I) (x : I → R),
    K.Tame b (fun i => anti.e (x i)) ↔ L.Tame b x
  maps : ∀ s, anti.Maps (M s) (N s)

namespace LogPair

@[instance_reducible] def op (L : Plot R) (M : Support A R) :
    LogPair L M L.op M.op where
  anti := .op R
  tame_iff _ _ := Iff.rfl
  maps _ _ := Iff.rfl

variable {L : Plot R} {M : Support A R} {K : Plot S} {N : Support A S}
variable (d : LogPair L M K N)

@[instance_reducible] def symm : LogPair K N L M where
  anti := d.anti.symm
  tame_iff b x := by rw [← d.tame_iff]; simp only [d.anti.cancel']
  maps s := (d.maps s).symm

abbrev raw := d.anti.raw

abbrev rawOver (s) := d.anti.rawOver (d.maps s)

variable {b : Budget I}

lemma good {m n} {x : CMat R m n} (h : L.Good b x) :
    K.Good (m := n) (n := m) b (fun i => d.anti.tr (x i)) :=
  .test h.col h.row fun r u v =>
    (d.tame_iff _ _).mpr (h.entry_reindex r .rfl v u)


lemma good_iff {m n} (x : CMat R m n) :
    K.Good (m := n) (n := m) b (fun i => d.anti.tr (x i)) ↔ L.Good b x :=
  ⟨fun h => (d.symm.good h).congr (fun i => d.anti.tr_tr (x i)), d.good⟩

lemma good_pres {X Y : I → Raw R} (p : ∀ i, Presentation (d.anti.rawObj (X i)))
    (q : ∀ i, Presentation (d.anti.rawObj (Y i))) (f : ∀ i, X i ⟶ Y i) :
    K.Good b (present q p (fun i => d.anti.rawMap (f i))) ↔
      L.Good b (present (fun i => d.anti.unpres (p i)) (fun i => d.anti.unpres (q i)) f) := by
  rw [← d.good_iff]
  exact ⟨fun h => h.congr (fun i => d.anti.encode_unpres (p i) (q i) _),
    fun h => h.congr (fun i => (d.anti.encode_unpres (p i) (q i) _).symm)⟩

lemma has {X : I → Raw R} (Lic : (∀ i, Presentation (X i)) → Prop) (h : ∃ p, Lic p) :
    ∃ p : ∀ i, Presentation (d.anti.rawObj (X i)), Lic (fun i => d.anti.unpres (p i)) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨(fun i => d.anti.pres (p i)), by simpa only [Anti.unpres_pres]⟩

lemma supported {X : Raw R} {p : Presentation (d.anti.rawObj X)}
    {s} (h : (d.anti.unpres p).over (M s)) : p.over (N s) := by
  rw [← d.anti.pres_unpres p]
  exact d.anti.pres_over (d.maps _) h


variable {Ω : I → Set A}

@[instance_reducible] def vpObj (X : VP L b (fun i => M (Ω i))) :
    VP K b (fun i => N (Ω i)) where
  raw i := d.anti.rawObj (X.raw i)
  over i := (d.anti.over_iff (d.maps _) _).mpr (X.over i)
  license r c h p := X.license r c h (fun i => d.anti.unpres (p i))
  has := d.has _ X.has
  supported hp j := d.supported (X.supported hp j)
  compare := by
    intro J r c h p q hp hq
    exact (d.good_pres q p (fun _ => 𝟙 _)).mpr (X.compare hq hp)
  license_pull hp s _ h := X.license_pull hp s h

variable {X Y : VP L b (fun i => M (Ω i))}

lemma licensed {p} (h : X.Licensed p) :
    (d.vpObj X).Licensed (fun i => d.anti.pres (p i)) :=
  show X.Licensed (fun i => d.anti.unpres (d.anti.pres (p i))) by
    simpa only [Anti.unpres_pres]


lemma concrete (h : X.IsConcrete) : (d.vpObj X).IsConcrete :=
  d.licensed h

lemma good_vp (f : ∀ i, X.raw i ⟶ Y.raw i) :
    VP.Good (d.vpObj Y) (d.vpObj X) (fun i => d.anti.rawMap (f i)) ↔ VP.Good X Y f := by
  constructor
  · intro h p q hp hq
    have he := (d.good_pres _ _ f).mp (h (d.licensed hq) (d.licensed hp))
    exact (congrArg₂ (fun a g => L.Good b (present a g f))
      (funext (fun i => d.anti.unpres_pres (p i)))
      (funext (fun i => d.anti.unpres_pres (q i)))).mp he
  · intro h q p hq hp
    exact (d.good_pres p q f).mpr (h hp hq)

def vpMap (f : X ⟶ Y) : d.vpObj Y ⟶ d.vpObj X where
  raw i := d.anti.rawMap (f.raw i)
  over i := (d.anti.map_over_iff (d.maps _) _).mpr (f.over i)
  good := (d.good_vp _).mpr f.good

lemma raw_vpMap (f : X ⟶ Y) (i : I) : (d.vpMap f).raw i = d.anti.rawMap (f.raw i) := rfl

@[instance_reducible] def vp (b : Budget I) (Ω : I → Set A) :
    (VP L b (fun i => M (Ω i)))ᵒᵖ ⥤ VP K b (fun i => N (Ω i)) where
  obj X := d.vpObj X.unop
  map f := d.vpMap f.unop
  map_id _ := rfl
  map_comp f g := by
    apply VP.Hom.ext
    intro i
    simp only [raw_vpMap, unop_comp, VP.Hom.raw_comp]
    exact d.raw.map_comp (f.unop.raw i).op (g.unop.raw i).op


lemma raw_vp_obj (X : (VP L b (fun i => M (Ω i)))ᵒᵖ) (i) :
    ((d.vp b Ω).obj X).raw i = d.raw.obj (Opposite.op (X.unop.raw i)) := rfl

lemma raw_vp_map {X Y : (VP L b (fun i => M (Ω i)))ᵒᵖ} (f : X ⟶ Y) (i) :
    ((d.vp b Ω).map f).raw i = d.raw.map (f.unop.raw i).op := rfl

instance : (d.vp b Ω).Additive where
  map_add := by
    intro X Y f g
    apply VP.Hom.ext
    intro i
    rw [VP.Hom.raw_add, raw_vp_map, raw_vp_map, raw_vp_map]
    exact d.raw.map_add

instance : (d.vp b Ω).Faithful where
  map_injective := by
    intro X Y f g h
    suffices f.unop = g.unop from congrArg Quiver.Hom.op this
    apply VP.Hom.ext
    intro i
    have he := congrArg (fun f => f.raw i) h
    rw [raw_vp_map, raw_vp_map] at he
    exact congrArg Quiver.Hom.unop (d.raw.map_injective he)

lemma exists_vpMap_eq (g : d.vpObj Y ⟶ d.vpObj X) : ∃ f : X ⟶ Y, d.vpMap f = g := by
  let f : ∀ i, X.raw i ⟶ Y.raw i := fun i => d.anti.preimage (g.raw i)
  have hf (i) : d.anti.rawMap (f i) = g.raw i := d.anti.rawMap_preimage _
  refine ⟨⟨f, fun i => (d.anti.map_over_iff (d.maps _) _).mp ((hf i).symm ▸ g.over i),
    (d.good_vp f).mp ?_⟩, VP.Hom.ext hf⟩
  rw [funext hf]
  exact g.good


instance : (d.vp b Ω).Full where
  map_surjective g := by obtain ⟨f,h⟩ := d.exists_vpMap_eq g; exact ⟨f.op,h⟩

lemma pull {J : Type} (r : J → I) {c : Budget J} (le : (b.comp r).Le c)
    {Ω' : J → Set A} (h : ∀ j, Ω (r j) ≤ Ω' j) :
    d.vp b Ω ⋙ VP.pull r le (fun j => N.mono (h j)) =
      (VP.pull r le (fun j => M.mono (h j))).op ⋙ d.vp c Ω' := rfl

@[instance_reducible] def bundle {Z : Type*} {G : Scope Z} {live : Z → Set A}
    (B : VPBundle G live L M) : VPBundle G live K N where
  raw h := d.anti.rawObj (B.raw h)
  over h := (d.anti.over_iff (d.maps _) _).mpr (B.over h)
  Rep h p := B.Rep h (fun i => d.anti.unpres (p i))
  has h := d.has _ (B.has h)
  supported hp i := d.supported (B.supported hp i)
  compare := by
    intro I b x h p q hp hq
    exact (d.good_pres q p (fun _ => 𝟙 _)).mpr (B.compare hq hp)
  rep_pull hp f _ h := B.rep_pull hp f h

lemma bundle_obj {Z : Type*} {G : Scope Z} {live : Z → Set A}
    (B : VPBundle G live L M) {x} (h : G.Fits live b Ω x) :
    (d.bundle B).obj h = d.vpObj (B.obj h) := rfl

/-! ## Strict double dual -/

variable (L M b Ω)

lemma op_unop_vp :
    ((op L M).vp b Ω).rightOp ⋙ (op L M).symm.vp b Ω = 𝟭 _ := rfl


lemma unop_op_vp :
    ((op L M).symm.vp b Ω).rightOp ⋙ (op L M).vp b Ω = 𝟭 _ := rfl

lemma op_unop_bundle {Z : Type*} {G : Scope Z} {live : Z → Set A}
    (B : VPBundle G live L M) : (op L M).symm.bundle ((op L M).bundle B) = B := rfl

lemma unop_op_bundle {Z : Type*} {G : Scope Z} {live : Z → Set A}
    (B : VPBundle G live L.op M.op) :
    (op L M).bundle ((op L M).symm.bundle B) = B := rfl

lemma op_unop_raw : (op L M).raw.rightOp ⋙ (op L M).symm.raw = 𝟭 _ := rfl

lemma unop_op_raw : (op L M).symm.raw.rightOp ⋙ (op L M).raw = 𝟭 _ := rfl

lemma op_unop_rawOver (s) :
    ((op L M).rawOver s).rightOp ⋙ (op L M).symm.rawOver s = 𝟭 _ := rfl

lemma unop_op_rawOver (s) :
    ((op L M).symm.rawOver s).rightOp ⋙ (op L M).rawOver s = 𝟭 _ := rfl

end BSD.Log.LogPair

namespace BSD.Log

open CategoryTheory

/-! ## Objects differing in licenses

If two objects coincide on the raw level, it suffices for a
tautological iso to have one common licensed presentation.
-/

variable {R S A : Type*} [Ring R] [Ring S] {I : Type}

lemma Presentation.heq {X Y : Raw R} (e : X = Y)
    (p : Presentation X) (q : Presentation Y)
    (hn : p.n = q.n)
    (hi : HEq p.i.matrix q.i.matrix) (hp : HEq p.p.matrix q.p.matrix) :
    HEq p q := by
  subst Y
  rcases p with ⟨n,i,g,_⟩
  rcases q with ⟨n',i',g',_⟩
  change n = n' at hn
  subst n'
  have h : i = i' := Proj.Hom.ext_matrix (eq_of_heq hi)
  have k : g = g' := Proj.Hom.ext_matrix (eq_of_heq hp)
  subst i' g'
  exact HEq.rfl

lemma Raw.over_eqToHom {X Y : Raw R} (e : X = Y) {T} (h : X.over T) :
    (eqToHom e).over T := by subst Y; exact h

namespace VP

variable {L : Plot R} {b : Budget I} {T : I → Subring R}
variable {X Y : VP L b T}

structure Twins (X Y : VP L b T) : Prop where
  raw : ∀ i, X.raw i = Y.raw i
  chart : ∃ p q, X.Licensed p ∧ Y.Licensed q ∧ ∀ i, HEq (p i) (q i)

namespace Twins

lemma symm (h : X.Twins Y) : Y.Twins X where
  raw i := (h.raw i).symm
  chart := by
    obtain ⟨p,q,a,b,c⟩ := h.chart
    exact ⟨q,p,b,a,fun i => (c i).symm⟩


private lemma good_aux {X Y : I → Raw R} (e : ∀ i, X i = Y i)
    (p : ∀ i, Presentation (X i)) (q : ∀ i, Presentation (Y i))
    (c : ∀ i, HEq (p i) (q i)) (h : L.Good b (present p p (fun _ => 𝟙 _))) :
    L.Good b (present p q (fun i => eqToHom (e i))) := by
  obtain rfl := funext e
  obtain rfl := funext (fun i => eq_of_heq (c i))
  exact h

def hom (h : X.Twins Y) : X ⟶ Y where
  raw i := eqToHom (h.raw i)
  over i := Raw.over_eqToHom _ (X.over i)
  good := by
    obtain ⟨p,q,hp,hq,c⟩ := h.chart
    exact .test hp hq (good_aux _ p q c (X.compare hp hp))

lemma raw_hom (h : X.Twins Y) (i) : h.hom.raw i = eqToHom (h.raw i) := rfl

def iso (h : X.Twins Y) : X ≅ Y where
  hom := h.hom
  inv := h.symm.hom
  hom_inv_id := by apply Hom.ext; intro i; simp [raw_hom]
  inv_hom_id := by apply Hom.ext; intro i; simp [raw_hom]

end VP.Twins

namespace LogPair

variable {L : Plot R} {M : Support A R} {K : Plot S} {N : Support A S}
variable (d : LogPair L M K N) {b : Budget I} {Ω : I → Set A}

lemma twins (X : VP L b (fun i => M (Ω i))) : (d.symm.vpObj (d.vpObj X)).Twins X where
  raw i := d.anti.inverse_obj _
  chart := by
    obtain ⟨p,h⟩ := X.has
    refine ⟨_, p, d.symm.licensed (d.licensed h), h, fun i => ?_⟩
    exact Presentation.heq (d.anti.inverse_obj _) _ _ rfl
      (heq_of_eq (d.anti.tr_tr (p i).i.matrix)) (heq_of_eq (d.anti.tr_tr (p i).p.matrix))

instance : (d.vp b Ω).EssSurj where
  mem_essImage X := ⟨Opposite.op (d.symm.vpObj X), ⟨(d.symm.twins X).iso⟩⟩

instance : (d.vp b Ω).IsEquivalence where

end BSD.Log.LogPair

namespace BSD.Log
open CategoryTheory

variable {R S A : Type*} [Ring R] [Ring S] {I : Type}

lemma Anti.raw_standard (a : Anti R S) (m : Shape) :
    a.raw.obj (Opposite.op (standard R m)) = standard S m :=
  Raw.mk_proj (standard S m) a.tr_one ((a.raw.obj (Opposite.op (standard R m))).proj_idem)

lemma VP.Twins.of_concrete {L : Plot R} {b : Budget I} {T : I → Subring R} {X Y : VP L b T}
    (h : ∀ i, X.raw i = Y.raw i) (hx : X.IsConcrete) (hy : Y.IsConcrete) : X.Twins Y where
  raw := h
  chart := ⟨_,_,hx,hy,fun i => by rw [h]⟩

namespace LogPair

variable {L : Plot R} {M : Support A R} {K : Plot S} {N : Support A S}
variable (d : LogPair L M K N) {b : Budget I} (Ω : I → Set A)

def freeIso (m : I → Shape) (h : b.Fits m) :
    VP.free K (fun i => N (Ω i)) m h ≅
      (d.vp b Ω).obj (Opposite.op (VP.free L _ m h)) :=
  (VP.Twins.of_concrete (fun i => (d.anti.raw_standard (m i)).symm)
    (VP.free_isConcrete m h) (d.concrete (VP.free_isConcrete m h))).iso

end BSD.Log.LogPair

end OAI.NumberTheory.BirchSwinnertonDyer
