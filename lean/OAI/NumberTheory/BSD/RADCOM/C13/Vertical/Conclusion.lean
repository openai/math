module
public import OAI.NumberTheory.BSD.RADCOM.C13.Vertical.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Strong
import OAI.NumberTheory.BSD.RADCOM.C13.Vertical.Joint
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Map
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.Pencil.HomBox

/-!
# Natural transformations for the vertical renewal pencil

On the grid the split action admits a model: the marker action carried
to D and tensored by the neutral action. This model agrees on generic
fibers, and is a morphism in the *comparison* RFs of Match. Consequently
restrictions, radix arrows are natural on the generic joint pencil: on the
split grid this follows by matching the comparison RFs.

Further the reduction of this model corresponds to reduction of the
split action by conjugation through the matching isos. Indeed both
arrows are integral and generically the same, so we specialize.
Thus the crossing transforms are natural on the reduced joint pencil.

Here we finish Vertical.Service.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Vertical

open Sheet Arr Renew

section Step

variable {D : Coh} [D.Here] {P : GoodSet}

/-- Step of slot arrows between renewed RFs at two shifts.
Conclusion of the matching argument. -/
structure Step (P : GoodSet) (Y Y' : D.C.RF) (t t' : ℝ)
    (f : Box → ℝ → D.C.Arr) : Prop where
  res (B C w) : D.η.arr (f C w) ⊚ D.η.arr (Y.res B C (w+t)) =
    D.η.arr (Y'.res B C (w+t')) ⊚ D.η.arr (f B w)
  rad (B p z w) : D.η.arr (f B w) ⊚ D.η.arr ((Y.slot B).rad p (z+t) (w+t)) =
    D.η.arr ((Y'.slot B).rad p (z+t') (w+t')) ⊚ D.η.arr (f B z)
  cross {B C : Box} {p : Nat.Primes} {d} :
    p ∈ P → 0 ≤ d → Box.Cross p d B C → ∀ w,
    (D.place p).redArr d (f C w) ⊚ Y.cross p d B C (w+t) =
    Y'.cross p d B C (w+t') ⊚ (D.place p).redArr d (f B w)

variable {X X' Y Y' : D.C.RF} {t t' : ℝ}

/-- Naturality for the comparison isos on reduction when generic square
is a literal identity comparison. -/
lemma square (m : Match P t X Y) (m' : Match P t' X' Y')
    {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d) {B : Box} {w : ℝ}
    {f g : D.C.Arr}
    (hf : f :ₒ Y.S B (w+t) ⟶ Y'.S B (w+t'))
    (hg : g :ₒ X.S B w ⟶ X'.S B w)
    (e : D.η.arr f = D.η.arr g) :
    (D.place p).redArr d f ⊚ matchArrow t X Y B w p d =
      matchArrow t' X' Y' B w p d ⊚ (D.place p).redArr d g := by
  have a := (m.spec B w).specializes ⟨p, hp⟩ hd
  have b := (m'.spec B w).specializes ⟨p, hp⟩ hd
  have u := ((D.place p).specializes_arr hd a.right b.right hf).comp a (D.extended _)
  have v := b.comp ((D.place p).specializes_arr hd a.left b.left hg) (D.extended _)
  rwₒ [e, comp_id] at u
  rwₒ [id_comp] at v
  exact u.unique v

lemma step_of_match
    (x : X.WeakRF P) (x' : X'.WeakRF P) (m : Match P t X Y) (m' : Match P t' X' Y')
    {f : Box → ℝ → D.C.Arr} (hf : ∀ B w, f B w :ₒ Y.S B (w+t) ⟶ Y'.S B (w+t'))
    {g : SlotV → D.C.Arr} (hg : X.IsHom X' g)
    (e : ∀ B w, D.η.arr (f B w) = D.η.arr (g (.slot B w))) :
    Step P Y Y' t t' f := by
  have gen := hg.map D.η x.valid x'.valid
  refine ⟨?_, ?_, ?_⟩
  · intro B C w
    rw [e, e, m.res, m'.res]
    exact gen.res B C w
  · intro B p z w
    rw [e, e, m.rad, m'.rad]
    exact (gen.slot B).rad p z w
  · intro B C p d hp hd h w
    have hb := hf B w
    have iso : (matchArrow t X Y B w p d).Iso :=
      (m.spec B w).shadow_iso ⟨p,hp⟩ hd
    have ht : (matchArrow t X Y B w p d).tgt = (D.place p).red d (Y.S B (w+t)) := by
      unfold matchArrow; wt
    refine iso.epi.cancel (by wt) (by wt) ?_
    have sq (A : Box) := square m m' hp hd (hf A w) (hg.on _) (e A w)
    rw [comp_assoc, comp_assoc, m.cross hp hd h, sq B,
      ← comp_assoc, sq C, comp_assoc, x.cross_nat hp hd h x' hg w,
      ← comp_assoc, ← m'.cross hp hd h, comp_assoc]

end Step

namespace Input


variable {T : Tower} {W D : Coh} [W.Coords] [D.Coords]
  {P : GoodSet} [W.RRegular P] [D.RRegular P] {G : QGroup}
variable (I : Input T W D P G)
variable {A A' u u' : HMat ℕ} {s r : T.A}

lemma old_isRF (ha : A ∈ I.left) : (I.phase A).fam.IsRF P := by
  have h := W.isRF (I.v.V.obj A)
  rw [I.actions.obj ha] at h
  exact h

variable [RFTransport] [T.Laws] [Pen.Laws]
variable [PhaseRF.KernelTheory] [PhaseRF.PrSlotTheory]

lemma step (ha : A ∈ I.left) (ha' : A' ∈ I.left)
    (hu : u ∈ I.right) (hu' : u' ∈ I.right)
    (hs : s ∈ T.H (A'-A)) (hr : r ∈ T.H (u'-u)) :
    Step P (I.newF A u) (I.newF A' u') (I.t u) (I.t u')
      (fun B w => (I.pen B w).map (A+u) (A'+u') (s*r)) := by
  have h := I.old_isRF ha
  have h' := I.old_isRF ha'
  have i := RFTransport.map I.i h
  have i' := RFTransport.map I.i h'
  have hom := ((I.oldHom ha ha' hs).fam.map I.i.c h.valid h'.valid).right
    i.valid i'.valid (I.J.map_on u u' r)
  refine step_of_match ?_ ?_ (I.protect ha hu).matchesSlots
    (I.protect ha' hu').matchesSlots ?_ hom ?_
  · exact (Coh.RRegular.right i (I.valid.event hu).neutral).toWeakRF
  · exact (Coh.RRegular.right i' (I.valid.event hu').neutral).toWeakRF
  · intro B w
    rw [← I.obj ha hu, ← I.obj ha' hu']
    exact Pen.map_on ..
  · intro B w
    rwₒ [I.generic_map ha ha' hu hu' hs hr, D.η.arr_mul, I.i.eta_arr]
    rfl

/- Extend a transformation given on the split grid; conclude the
prescription on pure marker widths (shift zero). -/
omit [RFTransport] [PhaseRF.KernelTheory] [PhaseRF.PrSlotTheory] in
lemma extend {C : Sheet} {F H : Pen T C}
    (a : HMat ℕ → HMat ℕ → ℝ → C.Arr)
    (hf : F.Lex) (hh : H.Lex)
    (lf : I.grid ⊆ F.dom) (lh : I.grid ⊆ H.dom)
    (s : H.supp = I.y ∪ {I.x})
    {b : HMat ℕ → C.Arr} (z₀ : ∀ A, a A 0 0 = b A)
    (ha : F.HomBox H (fun A u => a A u (I.t u)) I.left I.right) :
    ∃ f, F.Hom H f ∧ ∀ ⦃A⦄, A ∈ I.left → f A = b A := by
  obtain ⟨h,e⟩ := ha.extend I.widths_left I.widths_right I.disj hf.toAct hh
    (Set.subset_inter lf lh) (s.symm ▸ I.grid_cofinal)
  have z : I.t 0 = 0 := by simp [t]
  exact ⟨_,h, fun _ hA => by simpa only [add_zero,z,z₀] using e hA HMat.Width.zero⟩

lemma rad (B : Box) (p : Nat.Primes) (z w : ℝ) :
    ∃ f, (I.pen B z).gen.Hom (I.pen B w).gen f ∧
      ∀ ⦃A⦄, A ∈ I.left → f A = D.η.arr (((I.newF A 0).slot B).rad p z w) := by
  refine I.extend (fun A u d =>
    D.η.arr (((I.newF A u).slot B).rad p (z+d) (w+d)))
    (I.genericLex ..) (I.genericLex ..) (I.grid_sub ..) (I.grid_sub ..)
    rfl (by intro; simp only [add_zero]) (.of_mul ?_ ?_)
  · intro A u ha hu
    rw [Pen.gen_obj, Pen.gen_obj, I.obj ha hu, I.obj ha hu]
    exact D.η.arr_on (((I.new_isRF ha hu).valid.slot B).rad ..)
  · intro _ _ _ _ _ _ ha ha' hu hu' hs hr
    exact (I.step ha ha' hu hu' hs hr).rad B p z w

lemma res (B C : Box) (w : ℝ) :
    ∃ f, (I.pen B w).gen.Hom (I.pen C w).gen f ∧
      ∀ ⦃A⦄, A ∈ I.left → f A = D.η.arr ((I.newF A 0).res B C w) := by
  refine I.extend (fun A u d => D.η.arr ((I.newF A u).res B C (w+d)))
    (I.genericLex ..) (I.genericLex ..) (I.grid_sub ..) (I.grid_sub ..)
    rfl (by intro; simp only [add_zero]) (.of_mul ?_ ?_)
  · intro A u ha hu
    rw [Pen.gen_obj, Pen.gen_obj, I.obj ha hu, I.obj ha hu]
    exact D.η.arr_on ((I.new_isRF ha hu).valid.res ..)
  · intro _ _ _ _ _ _ ha ha' hu hu' hs hr
    exact (I.step ha ha' hu hu' hs hr).res B C w

lemma cross (p : Nat.Primes) (d : ℝ) (B C : Box) (w : ℝ) :
    ∃ f, (p ∈ P ∧ 0 ≤ d ∧ Box.Cross p d B C) →
      ((I.pen B w).red (D.place p) d).Hom ((I.pen C w).red (D.place p) d) f ∧
      ∀ ⦃A⦄, A ∈ I.left → f A = (I.newF A 0).cross p d B C w := by
  by_cases h : p ∈ P ∧ 0 ≤ d ∧ Box.Cross p d B C
  swap
  · exact ⟨fun _ => (0 : D.C.Ob).id, fun e => (h e).elim⟩
  simp only [h, true_and, true_implies]
  have lex (B : Box) : ((I.pen B w).red (D.place p) d).Lex :=
    ((I.mixed B w).ex.red _ _ (I.bun B w)).toLex
  refine I.extend (fun A u t => (I.newF A u).cross p d B C (w+t))
    (lex B) (lex C) (I.grid_sub ..) (I.grid_sub ..)
    rfl (by intro; simp only [add_zero]) (.of_mul ?_ ?_)
  · intro A u ha hu
    rw [Pen.red_obj, Pen.red_obj, I.obj ha hu, I.obj ha hu]
    exact Table.cross_on ..
  · intro _ _ _ _ _ _ ha ha' hu hu' hs hr
    exact (I.step ha ha' hu hu' hs hr).cross h.1 h.2.1 h.2.2 w

lemma result :
    ∃ V : Vertical T D, V.Valid I.i.toMap I.v I.o I.y I.x := by
  choose rad hr using I.rad
  choose res hs using I.res
  choose cross hc using I.cross
  exact ⟨⟨I.pen, I.cmp, res, rad, cross⟩,
    { mixed := I.mixed
      bun := I.bun
      grid := fun B w _ _ ha hu => I.obj ha hu B w
      cmp_iso := fun B w => (I.cmp_spec B w).1
      cmp_id := fun B w _ _ ha hu => (I.cmp_spec B w).2 ha hu
      profile := fun ha _ _ hf hb => I.profile ha hf hb
      rad_hom := fun B p z w => (hr B p z w).1
      rad_eq := fun B p z w _ ha => (hr B p z w).2 ha
      res_hom := fun B C w => (hs B C w).1
      res_eq := fun B C w _ ha => (hs B C w).2 ha
      cross_hom := fun hp hd h w => (hc _ _ _ _ w ⟨hp,hd,h⟩).1
      cross_eq := fun hp hd h w _ ha => (hc _ _ _ _ w ⟨hp,hd,h⟩).2 ha }⟩

end Input

public theorem serviceProof
    [RFTransport] [Pen.Laws] [PhaseRF.KernelTheory] [PhaseRF.PrSlotTheory] :
    Service where
  exists_vertical := by
    intro T _ W D _ _ _ _ _ _ P _ _ i _ G old new v o y x hx ha hm hv hr h
    let I : Input T W D P G :=
      { i := i
        old := old
        new := new
        v := v
        o := o
        y := y
        x := x
        disj := by simpa using hx
        actions := ha
        masks := hm
        ok := hv
        isRF := hr
        valid := h }
    exact I.result

end OAI.NumberTheory.BSD.RADCOM.C13.Vertical
