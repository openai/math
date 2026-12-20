module

public import OAI.NumberTheory.BSD.C05.Grid.Diag.Shape

/-!
# Diagram API

See Diag.Shape. Here we record

* identities for the `cell`/`op`/`res` API and naturality;
* `compile` for `cell`/`op`/`res` input (`Parts`);
* formulas and regularity for `shift` and `restrictFaces`.

The latter are special cases (up to label equalities) of general
`Reframe`, which needs lifting labels and so is treated separately.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05.Rep

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {ok : DFace ι → Prop} {C : Stage}
variable (d : Diagram M ι ok C) {f g j : {f // ok f}}

/-! ## Operator identities -/

@[simp] theorem res_refl (f) (W) :
    d.res (f := f) le_rfl W = (d.cell f W).id :=
  d.map_one _

theorem res_trans (h : f ≤ g) (k : g ≤ j) (W) :
    d.res (h.trans k) W = d.res k W ∘ₒ d.res h W := by
  unfold res
  rw [← d.map_mul]
  exact d.map_eq (one_mul _).symm

theorem res_res (h : f ≤ g) (k : g ≤ j) (W) (x) :
    d.res k W (d.res h W x) = d.res (h.trans k) W x :=
  DFunLike.congr_fun (d.res_trans h k W).symm x

@[simp] theorem op_one (f) : d.op f 1 = 1 := by
  refine GOp.ext_on (by simp) ?_
  intro i j e
  simp only [deg_op, FLbl.deg_one, add_zero] at e
  subst j
  rw [GOp.run_one, op_run _ _ _ (by simp)]
  exact d.map_one _

theorem op_mul' (f) (a b) : d.op f (a * b) = d.op f b * d.op f a := by
  refine GOp.ext_on (by simp) ?_
  intro U W h
  rw [GOp.run_mul_right _ _ (show U + (d.op f a).deg = U + a.deg from rfl),
    d.op_run _ _ h, d.op_run _ a rfl,
    d.op_run _ b (by rw [add_assoc]; simpa using h), ← d.map_mul]

theorem op_mul (f) (a b) : d.op f (a * b) = d.op f a * d.op f b := by
  rw [mul_comm a b, d.op_mul']

theorem op_commute (f) (a b) : Commute (d.op f a) (d.op f b) :=
  (d.op_mul f a b).symm.trans (d.op_mul' f a b)

/-- Label action, packaged as monoid hom. -/
def ops (f) : FLbl M ι →* GOp (d.cell f) (d.cell f) where
  toFun := d.op f
  map_one' := d.op_one f
  map_mul' := d.op_mul f

@[simp] theorem ops_apply (f) (a) : d.ops f a = d.op f a := rfl

theorem map_eq_res_op {x y} (a : FLbl M ι) (h : (FShape M ι ok).Has x a y) :
    d.map a h = d.res h.1 y.width ∘ₒ (d.op x.face a).run x.width y.width := by
  rw [d.op_run _ _ h.2, res, ← d.map_mul]
  exact d.map_eq (mul_one _).symm

theorem map_eq_op_res {x y} (a : FLbl M ι) (h : (FShape M ι ok).Has x a y) :
    d.map a h = (d.op y.face a).run x.width y.width ∘ₒ d.res h.1 x.width := by
  rw [d.op_run _ _ h.2, res, ← d.map_mul]
  exact d.map_eq (one_mul _).symm

theorem res_op (h : f ≤ g) (a) (U V) :
    d.res h V ∘ₒ (d.op f a).run U V = (d.op g a).run U V ∘ₒ d.res h U := by
  by_cases e : U + a.deg = V
  · have h' : (FShape M ι ok).Has ⟨f,U⟩ a ⟨g,V⟩ := ⟨h,e⟩
    exact (d.map_eq_res_op _ h').symm.trans (d.map_eq_op_res _ h')
  · rw [(d.op f a).off e, (d.op g a).off e]
    ext
    simp

theorem res_op_apply (h : f ≤ g) (a) (U V) (x) :
    d.res h V ((d.op f a).run U V x) = (d.op g a).run U V (d.res h U x) :=
  DFunLike.congr_fun (d.res_op h a U V) x

/-! ## Naturality -/

section
variable {d} {d' : Diagram M ι ok C}

namespace Hom

variable (p : d ⟶ᵣ d')

theorem naturality_res (h : f ≤ g) (U) :
    p.app ⟨g,U⟩ ∘ₒ d.res h U = d'.res h U ∘ₒ p.app ⟨f,U⟩ :=
  p.naturality _ _

theorem naturality_res_apply (h : f ≤ g) (U) (x) :
    p.app ⟨g,U⟩ (d.res h U x) = d'.res h U (p.app ⟨f,U⟩ x) :=
  DFunLike.congr_fun (p.naturality_res h U) x

theorem naturality_op (f) (a) (U V) :
    p.app ⟨f,V⟩ ∘ₒ (d.op f a).run U V = (d'.op f a).run U V ∘ₒ p.app ⟨f,U⟩ := by
  by_cases h : U + a.deg = V
  · rw [d.op_run _ _ h, d'.op_run _ _ h]
    exact p.naturality _ _
  · rw [(d.op f a).off h, (d'.op f a).off h]
    ext
    simp

theorem naturality_op_apply (f) (a) (U V) (x) :
    p.app ⟨f,V⟩ ((d.op f a).run U V x) = (d'.op f a).run U V (p.app ⟨f,U⟩ x) :=
  DFunLike.congr_fun (p.naturality_op f a U V) x

/-- Constructor from data at allowed faces and widths. -/
def ofCell
    (φ : ∀ (f) (U), d.cell f U ⟶ₒ d'.cell f U)
    (hres : ∀ {f g} (h : f ≤ g) (U), φ g U ∘ₒ d.res h U = d'.res h U ∘ₒ φ f U)
    (hop : ∀ (f) (a) (U V), φ f V ∘ₒ (d.op f a).run U V =
      (d'.op f a).run U V ∘ₒ φ f U) :
    d ⟶ᵣ d' where
  app i := φ i.face i.width
  naturality a h := by
    rw [d.map_eq_res_op a h, d'.map_eq_res_op a h,
      ← Obj.Hom.assoc, hres, Obj.Hom.assoc, hop, Obj.Hom.assoc]

end Hom

/-! For isomorphisms, apply to .hom. -/

namespace Cut

variable (p : d.Cut)

theorem closed_res (h : f ≤ g) (U) :
    (d.res h U).map (p.app ⟨f,U⟩) ≤ p.app ⟨g,U⟩ :=
  p.closed _ _

theorem closed_op (f) (a) (U V) :
    ((d.op f a).run U V).map (p.app ⟨f,U⟩) ≤ p.app ⟨f,V⟩ := by
  by_cases h : U + a.deg = V
  · rw [d.op_run _ _ h]
    exact p.closed _ _
  · rw [(d.op f a).off h]
    exact Obj.Hom.map_le.mpr fun _ _ => (p.app _).zero_mem

theorem res_mem (h : f ≤ g) {U x} (hx : x ∈ p.app ⟨f,U⟩) :
    d.res h U x ∈ p.app ⟨g,U⟩ :=
  p.closed_res h U ((d.res h U).map_mem hx)

theorem op_mem (f) (a) (U V) {x} (hx : x ∈ p.app ⟨f,U⟩) :
    (d.op f a).run U V x ∈ p.app ⟨f,V⟩ :=
  p.closed_op f a U V (((d.op f a).run U V).map_mem hx)

@[implicit_reducible] def ofCell
    (S : ∀ (f) (U), (d.cell f U).Cut)
    (hres : ∀ {f g} (h : f ≤ g) (U), (d.res h U).map (S f U) ≤ S g U)
    (hop : ∀ (f) (a) (U V), ((d.op f a).run U V).map (S f U) ≤ S f V) :
    d.Cut where
  app i := S i.face i.width
  closed a h := by
    rw [d.map_eq_res_op a h]
    exact Obj.Hom.map_le.mpr fun _ hx =>
      Obj.Hom.map_le.mp (hres _ _) (Obj.Hom.map_le.mp (hop _ _ _ _) hx)

end Cut

end

/-! ## Constructor -/

/-- Data of cells, actions and restrictions, to build a diagram. -/
structure Parts (M : MarkAlg) (ι : Bool → Type) [∀ b, Finite (ι b)]
    (ok : DFace ι → Prop) (C : Stage) where
  cell (f : {f // ok f}) (U : DWidth ι) : C.Obj
  res {f g : {f // ok f}} (h : f ≤ g) (U) : cell f U ⟶ₒ cell g U
  ops (f : {f // ok f}) : FLbl M ι →* GOp (cell f) (cell f)
  deg_ops (f : {f // ok f}) (a) : (ops f a).deg = a.deg
  res_refl (f : {f // ok f}) (U) : res (f := f) le_rfl U = (cell f U).id
  res_trans {f g j : {f // ok f}} (h : f ≤ g) (k : g ≤ j) (U) :
    res (h.trans k) U = res k U ∘ₒ res h U
  res_ops {f g : {f // ok f}} (h : f ≤ g) (a) (U V) :
    res h V ∘ₒ (ops f a).run U V = (ops g a).run U V ∘ₒ res h U

variable (P : Parts M ι ok C)

/-- Build the diagram. -/
@[implicit_reducible] def compile : Diagram M ι ok C where
  obj i := P.cell i.face i.width
  map {i j} a h := P.res h.1 j.width ∘ₒ (P.ops i.face a).run i.width j.width
  map_one i := by
    rw [P.res_refl, (P.ops _).map_one, GOp.run_one]
    rfl
  map_mul {i j k a b} h g := by
    have hmul : P.ops i.face (a * b) = P.ops i.face b * P.ops i.face a := by
      rw [mul_comm a b, (P.ops _).map_mul]
    rw [hmul, P.res_trans h.1 g.1, GOp.run_mul_right _ _
      (show i.width + (P.ops i.face a).deg = j.width by rw [P.deg_ops]; exact h.2)]
    rw [Obj.Hom.assoc, ← Obj.Hom.assoc (P.res h.1 _), P.res_ops,
      Obj.Hom.assoc, Obj.Hom.assoc]

theorem res_compile (h : f ≤ g) (U) :
    (compile P).res h U = P.res h U := by
  change P.res h U ∘ₒ (P.ops f 1).run U U = P.res h U
  rw [(P.ops f).map_one, GOp.run_one]
  rfl

theorem op_compile (f) (a) :
    (compile P).op f a = P.ops f a := by
  refine GOp.ext_on (P.deg_ops f a).symm ?_
  intro U V h
  rw [op_run _ _ _ h]
  change P.res le_rfl V ∘ₒ (P.ops f a).run U V = (P.ops f a).run U V
  rw [P.res_refl]
  rfl


/-! ## Alternate isomorphisms -/

omit [∀ b, Finite (ι b)] in
private theorem iso_aux {X : DWidth ι → C.Obj} {a b : GOp X X}
    (h : a.Lex b) (ha : ∀ i j, a.run i j = 0) : b.Iso := by
  constructor
  · refine GOp.mono_iff.mpr fun i => ?_
    rw [← h.joint i]
    have hz : a.ker i = ⊤ := by
      rw [GOp.ker, ha]
      exact top_le_iff.mp fun _ _ => rfl
    rw [hz, top_inf_eq]
  · intro i k hk y
    obtain ⟨z, _, hz⟩ := h.lift (i := i) rfl hk rfl
      (x := 0) (y := y) (by rw [ha, map_zero]; rfl)
    exact ⟨z, hz⟩

/-- Alternate of a listed wall acts by isomorphisms. -/
theorem Reg.iso_alt {d : Diagram M ι ok C} {k : C.Scalars Kalg} (hd : d.Reg k)
    (f : {f // ok f}) {w w' : DWall ι} (h : 0 < f.val.thick w)
    (ha : w.Alt w') {t : ℝ} (ht : 0 < t) : (d.op f (.wall w' t)).Iso :=
  iso_aux (hd.pencil f (.wall ha h ht)) (hd.rels.zero f w h le_rfl)

/-! ## Restricting faces -/

section Restrict

variable {sub : DFace ι → Prop} (h : ∀ f, sub f → ok f)

-- All definally; do not simplify to avoid changing object syntax.
theorem op_restrictFaces (f) (a) :
    (d.restrictFaces h).op f a = d.op ⟨f.val, h _ f.2⟩ a := rfl

theorem res_restrictFaces {f g} (k : f ≤ g) (W) :
    (d.restrictFaces h).res k W =
      d.res (f := ⟨f.val, h _ f.2⟩) (g := ⟨g.val, h _ g.2⟩) k W := rfl

variable {d} {k : C.Scalars Kalg} {m : ℝ}

theorem Rels.restrictFaces (hd : d.Rels k) : (d.restrictFaces h).Rels k where
  add f := hd.add ⟨_,h _ f.2⟩
  scalar f := hd.scalar ⟨_,h _ f.2⟩
  zero f := hd.zero ⟨_,h _ f.2⟩

theorem Pencils.restrictFaces (hd : d.Pencils) :
    (d.restrictFaces h).Pencils :=
  fun f => hd ⟨_,h _ f.2⟩

theorem Cutting.restrictFaces (hd : d.Cutting) :
    (d.restrictFaces h).Cutting :=
  fun f g => hd ⟨_,h _ f.2⟩ ⟨_,h _ g.2⟩

theorem Reg.restrictFaces (hd : d.Reg k) : (d.restrictFaces h).Reg k where
  rels := hd.rels.restrictFaces _
  pencil := hd.pencil.restrictFaces _
  cut := hd.cut.restrictFaces _

theorem Grid.restrictFaces (hd : d.Grid k m) : (d.restrictFaces h).Grid k m where
  toReg := hd.toReg.restrictFaces _
  nonneg := hd.nonneg
  vol f := hd.vol ⟨_,h _ f.2⟩

theorem Reg.tiny {d : FDiag M ι C} (hd : d.Reg k) :
    d.tiny.Reg k :=
  hd.restrictFaces _

theorem Reg.bare {d : FDiag M ι C} (hd : d.Reg k) :
    d.bare.Reg k :=
  hd.restrictFaces _

end Restrict

/-! ## Pulling pencils to a different grading -/

end OAI.NumberTheory.BSD.C05.Rep

namespace OAI.NumberTheory.BSD.GOp

variable {C : Stage} {I J : Type*} [AddCommGroup I] [AddCommGroup J]
variable {X : J → C.Obj} {q : I → J}

/-- `a` pulls `a'` back along a change of grading. -/
structure Pullback (q : I → J) (a : GOp (X ∘ q) (X ∘ q)) (a' : GOp X X) : Prop where
  step {i j} : i + a.deg = j → q i + a'.deg = q j
  run (i j) : a.run i j = a'.run (q i) (q j)

variable {a b : GOp (X ∘ q) (X ∘ q)} {a' b' : GOp X X}

theorem Pullback.ker (ha : Pullback q a a') (i) :
    a.ker i = a'.ker (q i) := by
  rw [a'.ker_eq (ha.step (i := i) rfl), GOp.ker, ha.run]

theorem Pullback.range (ha : Pullback q a a') (j) :
    a.range j = a'.range (q j) := by
  rw [a'.range_eq (ha.step (sub_add_cancel j _)), GOp.range, ha.run]

/-- Pencil exactness transfers to commuting operators on pullback. -/
theorem Lex.of_pullbacks (h : a'.Lex b')
    (ha : Pullback q a a') (hb : Pullback q b b') (c : Commute a b) :
    a.Lex b where
  commute := c
  joint i := by
    rw [ha.ker, hb.ker]
    exact h.joint _
  lift hi hj hk _ _ e := by
    rw [hb.run, ha.run] at e
    rw [ha.run, hb.run]
    exact h.lift (ha.step hi) (hb.step hj) (hb.step hk) e

end OAI.NumberTheory.BSD.GOp

/-! ## Shifts -/

namespace OAI.NumberTheory.BSD.C05.Rep

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {ok : DFace ι → Prop} {C : Stage}
variable (d : Diagram M ι ok C)

theorem op_run_shift (T) (f) (a) (U V) :
    ((d.shift T).op f a).run U V = (d.op f a).run (U + T) (V + T) := by
  by_cases h : U + a.deg = V
  · rw [op_run _ _ _ h, op_run _ _ _ (by rw [add_right_comm, h])]
    rfl
  · rw [GOp.off _ h, (d.op f a).off]
    rw [add_right_comm]
    exact fun e => h (add_right_cancel e)

theorem op_pullback_shift (T) (f) (a) :
    GOp.Pullback (X := d.cell f) (· + T) ((d.shift T).op f a) (d.op f a) where
  step h := (add_right_comm ..).trans (congrArg (· + T) h)
  run := d.op_run_shift T f a

theorem res_shift (T) {f g} (h : f ≤ g) (U) :
    (d.shift T).res h U = d.res h (U + T) := rfl

theorem shiftMap_app (a : FLbl M ι) {T U} (h : T + a.deg = U) (i) :
    (d.shiftMap a h).app i = (d.op i.face a).run (i.width + T) (i.width + U) :=
  (d.op_run _ _ (by rw [add_assoc, h])).symm

theorem selfShiftMap_app (a) (i) :
    (d.selfShiftMap a).app i = (d.op i.face a).run i.width (i.width + a.deg) :=
  (d.op_run _ _ rfl).symm

variable {d} {k : C.Scalars Kalg}

theorem Rels.shift (hd : d.Rels k) (T) : (d.shift T).Rels k where
  add f _ _ _ h U V := by
    rw [op_run_shift, op_run_shift, op_run_shift]
    exact hd.add f h _ _
  scalar f r U := by
    rw [op_run_shift]
    exact hd.scalar f r _
  zero f w _ ht h U V := by
    rw [op_run_shift]
    exact hd.zero f w ht h _ _

theorem Pencils.shift (hd : d.Pencils) (T) : (d.shift T).Pencils := by
  intro f a b h
  exact (hd f h).of_pullbacks (d.op_pullback_shift ..) (d.op_pullback_shift ..)
    ((d.shift T).op_commute ..)

theorem Cutting.shift (hd : d.Cutting) (T) : (d.shift T).Cutting := by
  intro f g w t h U V e
  rw [op_run_shift, res_shift]
  exact hd f g h (by rw [add_right_comm, e])

theorem Reg.shift (hd : d.Reg k) (T) : (d.shift T).Reg k where
  rels := hd.rels.shift _
  pencil := hd.pencil.shift _
  cut := hd.cut.shift _

end OAI.NumberTheory.BSD.C05.Rep
