module

public import OAI.NumberTheory.Langlands.AG.Canvas
public import OAI.NumberTheory.Langlands.AG.BivTuple

/-!
Coupled coordinates
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space


variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {U X X' Y Y' V V' : Space k}

def Coupled (x : AbsOp X) (y : AbsOp Y) (f : U ⟶ X) (g : U ⟶ Y) : Prop :=
  ∃ Z, ∃ z : AbsOp Z, ∃ p q, ∃ r : U ⟶ Z,
    Canvas x z p ∧ Canvas y z q ∧ r ≫ p = f ∧ r ≫ q = g

variable [FlatBasic k]
variable {x : AbsOp X} {y : AbsOp Y} {f : U ⟶ X} {g : U ⟶ Y}

lemma Canvas.continue {q : Y ⟶ X} (s : Canvas x y q)
    {v : AbsOp U} (t : Canvas x v (g ≫ q)) : Canvas y v g := by
  have := s.openImm.mono
  have h := OpenImm.of_comp t.openImm
  exact ⟨h, ((s.comp (show Canvas _ _ g from ⟨h,rfl,s.rep'⟩)).chain).symm.trans t.chain, s.rep'⟩

lemma Coupled.use {v : AbsOp U} (s : Coupled x y f g) (t : Canvas y v g) : Canvas x v f := by
  obtain ⟨_,_,_,_,_,a,b,rfl,rfl⟩ := s
  exact a.comp (b.continue t)

lemma Coupled.box {x' : AbsOp X'} {y' : AbsOp Y'}
    {a : V ⟶ X} {a' : V ⟶ X'} {b : V' ⟶ Y} {b' : V' ⟶ Y'}
    {v : U ⟶ V} {w : U ⟶ V'}
    (r : Rect a a') (q : Rect b b')
    (s : Coupled x y (v ≫ a) (w ≫ b))
    (t : Coupled x' y' (v ≫ a') (w ≫ b')) :
    Coupled (boxOp r x x') (boxOp q y y') v w := by
  obtain ⟨Z,_,p,l,m,e,h,ma,mb⟩ := s
  obtain ⟨Z',_,p',l',m',e',h',ma',mb'⟩ := t
  obtain ⟨_,g,g'⟩ := r.exists_lift (prod.fst ≫ p) (prod.snd ≫ p') rfl
  obtain ⟨_,k,k'⟩ := q.exists_lift (prod.fst ≫ l) (prod.snd ≫ l') rfl
  let d := prod.isPullback Z Z'
  refine ⟨_,_,_,_,prod.lift m m',e.box e' r d g.symm g'.symm,h.box h' q d k.symm k'.symm,
    r.hom_ext (by rw [Category.assoc,g]; exact ma) (by rw [Category.assoc,g']; exact ma'),
    q.hom_ext (by rw [Category.assoc,k]; exact mb) (by rw [Category.assoc,k']; exact mb')⟩

section
variable {ι : Type} [Finite ι] {T : ι → Space k} (x : ∀ i, AbsOp (T i))
section
omit [FlatBasic k]
omit [ChowBM k] [Biv (Space k)] [Orientation k] [Finite ι] in
lemma peel (i : ι) :
    Rect (pi.π T i) (pi.separate T i ≫ prod.snd) :=
  have t : IsPullback (pi.separate T i) (pi.separate T i ≫ prod.snd) prod.snd (𝟙 _) :=
    .of_horiz_isIso ⟨rfl⟩
  t.paste_horiz (prod.isPullback ..)

omit [Orientation k] in
lemma tuple_peel [h : Nonempty ι] (i : ι) (e : i = Classical.choice h)
    (b : ∀ j, BRep (toPt (T j))) :
    Op.tuple x = boxOp (peel i) (x i) (Op.tuple (fun j : wide.Tail i => x j)) := by
  let f := toPt (T i)
  let g := pi.map fun j : wide.Tail i => toPt (T j)
  let u := (piCenter (ι:=ι) (k:=k)) ≫ pi.separate _ i
  let w := prod.lift (𝟙 (T i)) (f ≫ (piCenter (ι:=wide.Tail i)))
  have r : IsPullback w f (prod.map f (𝟙 _)) u := .of_right
    (IsPullback.of_horiz_isIso (fst:=𝟙 _) (snd:=f) (f:=f) (g:=𝟙 _) ⟨rfl⟩) rfl (prod.map_fst_pb f _)
  have t : IsPullback (𝟙 _ ≫ pi.separate T i) (pi.π T i) (prod.map (𝟙 _) g) w :=
    .of_right ((peel i).flip.paste_horiz (center_pb _)) rfl (prod.map_snd_pb _ _)
  unfold Op.tuple
  rw [Op.family_step x i e,Op.base_base]

  unfold Op.outer
  erw [Op.thenAs_base _ _ ((b i).base (prod.map_fst_pb f _))
    ((BRep.pi_map (fun _ => b _)).base (prod.map_snd_pb _ g)) r t
    (show _ = toPt _ from rfl), Op.base_base, Op.base_base]

  unfold boxOp
  rw [Op.base_base]
  unfold Op.chain
  exact congrArg (fun y => Op.thenAs y _ _) (Op.base_id (x i))

end
lemma tuple_empty [IsEmpty ι] :
    Canvas (show AbsOp (pt k) from Op.unit _) (Op.tuple x) (toPt _) := by
  have : IsIso (toPt (Space.pi T)) := ⟨pi.lift isEmptyElim, pi.hom_ext isEmptyElim,rfl⟩
  refine ⟨.of_isIso _,?_, (BSmooth.iso (𝟙 (pt k))).rep⟩
  have := pi.map_iso (fun i => toPt (T i)) isEmptyElim
  rw [Op.tuple, Op.family_empty, ← flatOp_iso, flatOp_base (BSmooth.iso _).flat]
  unfold Op.chain
  exact Op.unit_thenAs _ (BSmooth.iso _).rep

end

lemma Canvas.ident (b : BRep (toPt X)) : Canvas x x (𝟙 _) :=
  ⟨.of_isIso _, by rw [flatOp_id]; exact Op.thenAs_unit x b, b⟩

lemma Canvas.coupled {t : Y ⟶ X} (s : Canvas x y t) (e : g ≫ t = f) : Coupled x y f g :=
  ⟨_,_,_,_,_,s, .ident s.rep',e,rfl⟩

end OAI.NumberTheory.Langlands.AG
