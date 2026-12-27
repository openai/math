module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Assembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Variation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.StableDef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Stabilization and assembly

* On a direct sum with split tilt, the call is additive, regardless
  of whether all cuts are split. Hence the desired stabilization
  inequality reduces to the case of homogeneous arrays.
* On a homogeneous array, primal intersection tilts translate to
  pricing by generic pairing targets (plus affine-rank terms).
  So `Stable` gives stabilizing competitors.
* Now all the pieces are in place for `Assembly`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.H.Bundles.Joint

open H2 SharedCat Opposite
open scoped NNReal

section CallSum
variable {G : Type} [SmallCategory G] [Abelian G] [Length G]
  {X Y : G} {s : BinSum X Y}

open Subobject

/-- The call on a direct sum, knowing degrees on split cuts. For the upper
bound, compare a competing cut to the first summand. Both meet and join
are split, and degree is supermodular. -/
lemma call_sum {d : Degree (Subobject X)} {e : Degree (Subobject Y)}
    {e' : Degree (Subobject s.pt)}
    (add : ∀ a b, e' (s.subobj a b) = d a + e b) (r : ℝ) :
    e'.call r = d.call r + e.call r := by
  have rat {a b} : e'.Rat (s.subobj a b) ↔ d.Rat a ∧ e.Rat b := by
    rw [Degree.Rat, add, WithBot.add_ne_bot]
    rfl
  have val {a b} (h : e'.Rat (s.subobj a b)) :
      e'.val (s.subobj a b) = d.val a + e.val b := by
    rw [← WithBot.coe_eq_coe,h.coe,add,WithBot.coe_add,
      (rat.mp h).1.coe,(rat.mp h).2.coe]
  have sz (a b) : size (s.subobj a b) = size a + size b :=
    (len_iso ((s.subSum a b).iso (BinSum.std ..))).trans (len_biprod ..)
  apply le_antisymm
  · refine Degree.call_le (fun c hc => ?_)
    have meet : s.subobj ⊤ ⊥ ⊓ c = s.subobj (c.pull s.inl) ⊥ := by
      simp [BinSum.subobj, push_top, push_pull]
    have join : s.subobj ⊤ ⊥ ⊔ c = s.subobj ⊤ (c.push s.snd) := by
      simp [s.subobj_eq_pull, pull_bot, pull_push]
    have ha := rat.mpr ⟨d.rat_top,e.rat_bot⟩
    have hi := ha.inf hc
    have hu := ha.sup hc
    rw [meet] at hi
    rw [join] at hu

    have gm := Degree.val_super ha hc
    rw [val ha,meet,join,val hi,val hu] at gm
    have ms := size_inf_add_size_sup (s.subobj ⊤ ⊥) c
    rw [meet,join,sz,sz,sz] at ms
    rw [show size c = _ from (eq_sub_of_add_eq' ms.symm)]
    linarith only [gm, Degree.le_call (rat.mp hi).1 r, Degree.le_call (rat.mp hu).2 r]
  · rw [← le_sub_iff_add_le]
    refine Degree.call_le (fun a ha => ?_)
    rw [le_sub_comm]
    refine Degree.call_le (fun b hb => ?_)
    have h := rat.mpr ⟨ha,hb⟩
    have l := Degree.le_call h r
    rw [val h,sz] at l
    linarith only [l]

end CallSum

namespace Display

variable {P : Places} {R : Rig} {S : HSystem P R} {p : Seed S}
  (g : Display p) {X Y Z : p.C} {A B : Rᵒᵖ}

lemma call_split {s : SumFrame X Y Z} {x y z} (m : p.m.Split s x y z)
    {I : Type} {a : I → Subobject (g.F.obj X)} {b : I → Subobject (g.F.obj Y)}
    {c : I → Subobject (g.F.obj Z)}
    (h : ∀ i, g.Pcut.Split s (a i) (b i) (c i)) (u : Tilt I) (r : ℝ) :
    ((g.deg z).tilt (u.via c)).call r =
      ((g.deg x).tilt (u.via a)).call r + ((g.deg y).tilt (u.via b)).call r := by
  apply call_sum (s := (s.image g.F).bin)
  intro v w
  let t := (s.image g.F).bin.subobj v w
  have sp : g.Pcut.Split s v w t := g.taut.split_iff.mpr rfl
  have score : (u.via c).score t = (u.via a).score v + (u.via b).score w := by
    induction u with
    | nil => simp
    | cons i u ih =>
      rw [Tilt.via_cons,Tilt.via_cons,Tilt.via_cons,Tilt.score_cons,Tilt.score_cons,
        Tilt.score_cons,(sp.inf (h i.1)).size_eq,ih,mul_add,add_add_add_comm]
  rw [Degree.tilt_apply,Degree.tilt_apply,Degree.tilt_apply,g.deg_split m sp,score,
    WithBot.coe_add,add_add_add_comm]

/-- Stabilization inequality for an array pair. -/
def Steady (X Y : p.C) : Prop :=
  ∀ (x : p.Mark X) (u : Tilt (Subobject (g.F.obj X))) (r : ℝ),
    ((g.deg (p.mt.mul x (p.zero Y))).tilt (u.via (g.left Y))).call r ≤
      ((g.deg x).tilt u).call r * len (g.F.obj Y)

variable {g} {W : p.C}

lemma Steady.left (s : SumFrame X Y Z) (m : p.m.Clear s) (k : g.Pcut.Clear s)
    (h₁ : g.Steady X W) (h₂ : g.Steady Y W) : g.Steady Z W := by
  intro z u r
  obtain ⟨x,y,h⟩ := m z
  choose a b sp using k
  have h' (i) := g.splitLeft W (sp i)
  rw [g.call_split (p.mt.right h _) h' u r]
  conv_rhs => rw [← u.via_id,g.call_split h (c := id) sp u r,add_mul]
  exact add_le_add (by simpa [Tilt.via_via,Function.comp_def] using h₁ x (u.via a) r)
    (by simpa [Tilt.via_via,Function.comp_def] using h₂ y (u.via b) r)

lemma Steady.right (s : SumFrame X Y Z)
    (h₁ : g.Steady W X) (h₂ : g.Steady W Y) : g.Steady W Z := by
  intro x u r
  have l : len (g.F.obj Z) = len (g.F.obj X) + len (g.F.obj Y) := by
    simpa using (Pred.split_top g.F (s := s)).size_eq
  rw [g.call_split (p.mt.left x (p.split_zero s)) (g.splitRight s) u r, l, mul_add]
  exact add_le_add (h₁ ..) (h₂ ..)

end Display

/-! ## Homogeneous competitors -/

section Compete

variable {P : Places} {R : Rig} {S : HSystem P R} {A : Rᵒᵖ}
  {ι : Type} [Fintype ι] {u : Tilt (K S A)} {r c t : ℝ} {f : ι → S.gen.pt A.unop}

private def Targets (r : ℝ) (u : Tilt (K S A)) (c t : ℝ) (f : ι → S.gen.pt A.unop) : Prop :=
  ∀ x, r * size x - u.score x =
    c + t * vol (core x).val - ∑ i, CAT.pair (core x).val (f i)

private lemma nilTargets (r : ℝ) :
    Targets (S := S) (A := A) r [] r (-r) (fun i : Empty => nomatch i) := by
  intro x
  simp [size_K]
  ring

lemma overlap (x y : K S A) :
    size (x ⊓ y) = size y - vol (core x).val + CAT.pair (core x).val (core y).val := by
  rw [size_K,core_inf,size_K y,(core x).isInd.pair_unit (core y).isInd.nonneg (core y).isInd.le,
    ← Inds.val_inf, ← Inds.size_eq_vol, ← Inds.size_eq_vol]
  linarith only [size_inf_add_size_sup (core x) (core y)]

private lemma Targets.add (h : Targets r u c t f) (y : K S A) (w : ℝ≥0) :
    Targets r ((y,w)::u) (c - w * size y) (t+w)
      (fun i : Option ι => i.elim (CAT.scale w (core y).val) f) := by
  intro x
  rw [Fintype.sum_option,Tilt.score_cons]
  simp only [Option.elim_none,Option.elim_some,CAT.pair_scale_right w.coe_nonneg,overlap]
  linarith only [h x]

private lemma targets (r : ℝ) (B : Rᵒᵖ) (u : Tilt (K S A)) :
    ∃ (ι : Type) (_ : Fintype ι) (c t : ℝ) (f : ι → S.gen.pt A.unop),
      Targets r u c t f ∧ Targets r (u.via (L B)) c t (fun i => f i ⊗ₛ 0) := by
  induction u with
  | nil =>
    refine ⟨_,_,_,_,_,nilTargets _, ?_⟩
    rw [Tilt.via_nil]
    convert nilTargets r
  | cons i u ih =>
    obtain ⟨ι,_,c,t,f,h,k⟩ := ih
    obtain ⟨y,w⟩ := i
    refine ⟨_,_,_,_,_,h.add y w, ?_⟩
    rw [Tilt.via_cons, ← size_L (Y := B) y]
    convert k.add (L B y) w
    rename_i i
    cases i with
    | some i => rfl
    | none =>
      rw [Option.elim_none,Option.elim_none, core_L,Raw.val_indTenZero, ← Raw.ten_scale]
      simp

/-- Net expense for a primal tilted-call competitor,
in normalized units on a homogeneous array. -/
def tab (z : M S A) (u : Tilt (K S A)) (r : ℝ) (x : K S A) : WithTop ℝ :=
  bill z (core x).val + ↑(r * size x - u.score x + Refs.volume z)

private lemma Targets.tab_eq (h : Targets r u c t f) (z : M S A) {T}
    (b : bill z = aug P.weight (S.solar _) S.h T (Refs.val z)) (x : K S A) :
    tab z u r x =
      expenses P.weight (S.solar _) S.h T (Refs.val z) f (core x).val +
        ↑(t * vol (core x).val) + ↑(c + Refs.volume z) := by
  rw [tab,b,h x,expenses,add_assoc,add_assoc,← WithTop.coe_add,← WithTop.coe_add]
  congr 2
  ring

lemma compete (h : Stable S) (z : M S A) (u : Tilt (K S A)) (B : Rᵒᵖ) (r : ℝ) :
    ∃ y, ∀ x : K S (A ⊗ B), tab z u r y ≤
      tab ((Mtensor S).mul z 0) (u.via (L B)) r x := by
  classical
  let w : Refs S (A ⊗ B).unop := (Mtensor S).mul z 0
  have vol : w.volume = Refs.volume z := (Refs.volume_ten z 0).trans (by simp)
  obtain ⟨ι,_,c,t,f,d,e⟩ := targets r B u
  obtain ⟨T,b,b'⟩ := ((bill_aug z).and (bill_aug w)).exists
  obtain ⟨y,i,k⟩ := h.indicator B.unop T (Refs.val z) f t
  refine ⟨⟨y,i⟩,fun x => ?_⟩
  rw [d.tab_eq z b,e.tab_eq w b',vol]
  exact add_le_add (k _ (core x).isInd) le_rfl

end Compete

namespace Display

variable {P : Places} {R : Rig} {S : HSystem P R} {p : Seed S}
  (g : Display p) {X Y Z : p.C} {A B : Rᵒᵖ}

private lemma call_bound {x : p.Mark X} {u r v} :
    ((g.deg x).tilt u).call r ≤ v ↔
      ∀ a, g.deg x a + ↑(u.score a - r * size a) ≤ ↑v := by
  have e (a) : g.deg x a + ↑(u.score a - r * size a) =
      (g.deg x).tilt u a + ↑(-(r * size a)) := by
    rw [Degree.tilt_apply, sub_eq_add_neg, WithBot.coe_add, add_assoc]
  simp only [e]
  constructor
  · intro h a
    by_cases q : ((g.deg x).tilt u).Rat a
    · rw [← q.coe, ← WithBot.coe_add, WithBot.coe_le_coe]
      exact (Degree.le_call q r).trans h
    · rw [not_ne_iff.mp q, WithBot.bot_add]
      exact bot_le
  · intro h
    refine Degree.call_le (fun a q => ?_)
    specialize h a
    rw [← q.coe, ← WithBot.coe_add, WithBot.coe_le_coe] at h
    exact h

lemma score_cut (x : K S A) (u : Tilt (K S A)) :
    (u.via g.cut).score (g.cut x) = wt A.unop * u.score x := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [Tilt.via_cons,Tilt.score_cons,Tilt.score_cons, ← g.cut.map_inf, size_cut, mass, ih]
    ring

lemma bound_cut (z : M S A) (u : Tilt (K S A)) (r v : ℝ) :
    ((g.deg (p.mark.app z)).tilt (u.via g.cut)).call r ≤ wt A.unop * v ↔
      ∀ x, ↑(-v) ≤ tab z u r x := by
  rw [call_bound,g.cut.surjective.forall]
  refine forall_congr' (fun x => ?_)
  have e : tab z u r x = bill z (core x).val + ↑(Refs.volume z) +
      ↑(r * size x - u.score x) := by rw [tab,add_comm (_-_), WithTop.coe_add,add_assoc]
  rw [deg_cut, pay,score_cut,size_cut,mass,e,← Cost.smul_le_iff (c_ne A.unop),
    ← flip_le,smul_add _ (_+_),c_smul,c_smul,flip_add,flip_coe,flip_coe,mul_neg,neg_neg]
  ring_nf

/-- A call bound transports along an isomorphism, given transported
mark and tilt (via maps from a common list). -/
lemma bound_trans {x : p.Mark X} {y : p.Mark Y} {e}
    (m : p.m.Trans x e y) {I : Type}
    {a : I → Subobject (g.F.obj X)} {b : I → Subobject (g.F.obj Y)}
    (k : ∀ i, g.Pcut.Trans (a i) e (b i))
    (u : Tilt I) (r v : ℝ) :
    ((g.deg y).tilt (u.via b)).call r ≤ v →
      ((g.deg x).tilt (u.via a)).call r ≤ v := by
  rw [call_bound,call_bound]
  intro h s
  obtain ⟨t,push⟩ : ∃ t, g.Pcut.Trans s e t := ⟨_,g.taut.trans_iff.mpr rfl⟩
  have score : (u.via b).score t = (u.via a).score s := by
    clear h
    induction u with
    | nil => simp
    | cons i u ih =>
      rw [Tilt.via_cons,Tilt.via_cons,Tilt.score_cons,Tilt.score_cons,ih,
        (push.inf (k i.1)).size_eq]
  specialize h t
  rwa [score,g.deg_trans m push,push.size_eq] at h

lemma steady_single (h : Stable S) (A B : Rᵒᵖ) : g.Steady (p.J.obj A) (p.J.obj B) := by
  intro x u r
  obtain ⟨z,rfl⟩ := p.mark.app.surjective x
  obtain ⟨u,rfl⟩ : ∃ a : Tilt (K S A), u = a.via g.cut :=
    ⟨u.via g.cut.symm, by rw [Tilt.via_via,show _ ∘ _ = id from funext g.cut.apply_symm_apply,u.via_id]⟩
  obtain ⟨v,hv⟩ : ∃ v, ((g.deg (p.mark.app z)).tilt (u.via g.cut)).call r = wt A.unop * v :=
    ⟨_,(mul_div_cancel₀ _ (wt_pos A.unop).ne').symm⟩
  have w : wt A.unop * v * wt B.unop = wt (A ⊗ B).unop * v := by erw [wt_tensor]; ring
  obtain ⟨y,k⟩ := compete h z u B r
  rw [hv,len_single,w,Tilt.via_via, ← p.zero_spec]
  refine g.bound_trans (p.mt_spec.mul z 0)
    (b := g.cut ∘ L B) (fun i => g.cut_left B i) _ _ _ ?_
  rw [← Tilt.via_via,bound_cut]
  exact fun x => ((g.bound_cut ..).mp hv.le y).trans (k x)

theorem steady (h : Stable S) (X Y : p.C) : g.Steady X Y := by
  revert X
  refine g.induct _ ?_ (fun s => Steady.left s)
  intro A
  revert Y
  exact g.induct _ (g.steady_single h A) (fun s _ _ => Steady.right s)

/-! ## Assembly -/

lemma generates' : SplitGenerates (p.J ⋙ g.F) := by
  intro r start split sub Y
  obtain ⟨X,Z,i,q,m,e⟩ := g.generates Y
  apply sub i q m e
  clear i m
  induction X using g.induct with
  | a A => exact start A.unop
  | b s _ k ih ih' =>
    refine split (s.image g.F) ?_ ih ih'
    intro c
    obtain ⟨_,_,h⟩ := k c
    exact Subobject.MapsTo.comp h.fst h.inl

end Display

theorem assemble {P : Places} {R : Rig} (S : HSystem P R) (h : Stable S) :
    Nonempty (Assembly S) := by
  obtain ⟨p⟩ := seed S
  obtain ⟨g,⟨t⟩⟩ := Display.exists_tensor p
  let := t.mon
  let := t.sym
  let := t.tex
  let := t.mult
  let := t.braid
  let ready : Ready g.scheme := {
    mul_left a _ _ _ k := ⟨p.mt.carry_left a k.hom,p.mt.carry_left a k.inv⟩
    distrib_left := p.distrib_left
    base := p.zero
    base_top := g.base_top
    base_nonpos := g.base_nonpos
    rat_iff := g.rat_iff
    graph := g.graph
    rect _ _ _ _ ha hb := by
      rw [t.leftCut_eq,t.rightCut_eq]
      exact ((g.pair ..).cell ha hb).rect
    join _ _ _ _ ha hb := by
      rw [t.leftCut_eq,t.rightCut_eq]
      exact ((g.pair ..).cell ha hb).join
    stable x Y u r := by
      rw [funext (t.leftCut_eq Y)]
      exact g.steady h _ Y x u r
    variation := g.variation }
  refine ⟨{
    C := p.C
    ι := p.J
    G := g.G
    F := g.F
    generates := g.generates'
    D := p.decor
    s := g.scheme
    ready := ready
    mark z := p.mark.app z
    mark_zero A := p.zero_spec (op A)
    shear _ _ _ k := p.lower ((p.mark.carry ..).mpr k)
    tensor {A B} z w := p.mt_spec.mul (A := op A) (B := op B) z w
    unit := p.mt_spec.unit
    cut {A} := (g.cut (A := op A)).toEquiv
    carry_iff x f y := (g.cut_carry (x := y) (f := f.op) (y := x)).symm
    size_cut {A} x := (g.size_cut (A := op A) x).trans (by rw [mass,size_K]; rfl)
    cut_left := ?_
    cut_right := ?_
    rat_cut {A} z x := g.rat_cut (A := op A) z x
    degree_cut {A} z x _ h := (g.deg_cut (A := op A) z x).trans (pay_real z h) }⟩
  · intro A x B y e
    rw [t.leftCut_eq]
    have l : L (op B) (X := op A) x = y :=
      core_injective (by rw [core_L]; exact Inds.val_injective e.symm)
    exact (congrArg g.cut l.symm).trans (g.cut_left (op B) x).push_eq.symm
  · intro A B x y e
    rw [t.rightCut_eq]
    have l : Rgt (op A) (Y := op B) x = y :=
      core_injective (by rw [core_R]; exact Inds.val_injective e.symm)
    exact (congrArg g.cut l.symm).trans (g.cut_right (op A) x).push_eq.symm

end BSD.H.Bundles.Joint

end OAI.NumberTheory.BirchSwinnertonDyer
