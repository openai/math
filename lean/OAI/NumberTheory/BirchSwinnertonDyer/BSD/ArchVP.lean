module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OddArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.OddBreeze

/-!
# Recovering unary wires and panes within family scalar models

* `R.smallWireVP b B P`, `R.wireVP b B P`: at wire pole P, small support or
  full support (`House`). Both concrete VP.
* `R.smallArchVP b B s t`, `R.archVP b B s t`: archimedean pane.
* `Scan.HasArch`: comparison to a PMat system X realizing the unit word.
  The wire comparison is required at wide twists and the arch
  comparison at all twists with matching endpoint. Both comparisons
  are characterized by sensing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 P3 P4 Log SharedCat

variable {α : Type}

namespace P2.Realization

variable (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ Unit)

abbrev SmallHouse :=
  VP R.plot b (fun i => R.palette {realAxis ((B i).k ())})

abbrev enlargeHouse : R.SmallHouse b B ⥤ House R b B :=
  VP.enlarge fun i => R.live_of_mem ((B i).mem ())

omit [R.World] in
lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ctrl.widthOK {b : Budget α} (P : Ctrl b.u Pole) :
    WidthOK b (fun i => P i) :=
  .of_sm (b.scaledModerate_of_expLin (mass P).expLin)

/-- Wire house at minimal support. -/
@[instance_reducible]
def smallWireVP (P : Ctrl b.u Pole) : R.SmallHouse b B :=
  VP.concrete _ (fun i => ((R.sWire _).obj (P i)).raw_over)
    ((R.tidy_sWire b _).id P.widthOK)

/-- Wire in the house. -/
abbrev wireVP (P : Ctrl b.u Pole) : House R b B :=
  (R.enlargeHouse b B).obj (R.smallWireVP b B P)

/-- Critical wire pole for arch pane. -/
def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ctrl.τArch {u : α → ℝ} (s t : Ctrl u ℝ) : Ctrl u Pole :=
  let v : Place ℚ := .infinite ()
  ⟨fun i => (Pane.band v (s i) (t i)).τ, by
    simp only [Pane.band_τ]
    exact ((-s) • Ctrl.const u (Pole.atBase v) +
      (s ⊔ t) • Ctrl.const u (Pole.atBase (Pane.aux v))).controlled⟩

abbrev smallArchVP (s t : Ctrl b.u ℝ) : R.SmallHouse b B :=
  R.smallWireVP b B (s.τArch t)

abbrev archVP (s t : Ctrl b.u ℝ) : House R b B :=
  (R.enlargeHouse b B).obj (R.smallArchVP b B s t)

lemma wireVP_raw (P : Ctrl b.u Pole) (i) :
    (R.wireVP b B P).raw i = ((R.sWire (realAxis ((B i).k ()))).obj (P i)).raw :=
  rfl

lemma archVP_raw (s t : Ctrl b.u ℝ) (i) :
    (R.archVP b B s t).raw i = (R.arch ((B i).k ()) (s i) (t i)).raw :=
  rfl

lemma concrete_smallWireVP (P : Ctrl b.u Pole) :
    (R.smallWireVP b B P).IsConcrete := rfl

lemma concrete_wireVP (P : Ctrl b.u Pole) :
    (R.wireVP b B P).IsConcrete := rfl

lemma concrete_archVP (s t : Ctrl b.u ℝ) :
    (R.archVP b B s t).IsConcrete := rfl

end P2.Realization
namespace P4

variable {b : Budget α}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]

namespace Dial

variable (D : Dial b Unit T)

/-- Filing pole and cut for arch band into the plot model.
No width assumption. -/
structure FilesArch (s t : Ctrl b.u ℝ) (P : Ctrl b.u Pole) (z : Cut T) : Prop where
  aligned (i : α) (x : PlaceOver (.infinite ())) : (P i) x.lab = -s i
  eq : z.val = D.plain (Twist.unary () ((t-s)⁺ • Ctrl.const _ Pole.H))

end Dial

variable {R : Realization} {B : α → AxBlock ℝ Unit} {D : Dial b Unit T}
variable {s t : Ctrl b.u ℝ} {P : Ctrl b.u Pole} {z : Cut T}

omit [IsOrderedAddMonoid T] in
lemma Sonde.tw_unary (k : Sonde R b B) (D : Dial b Unit T) (P : Ctrl b.u Pole) :
    k.tw D (D.plain (Twist.unary () P)) = STw.path k.p (P k.i) := by
  rw [tw_apply, D.eval_plain, Twist.eval_unary]; rfl

lemma Dial.FilesArch.filed (h : D.FilesArch s t P z) (k : Sonde R b B) :
    (Pane.band (.infinite ()) (s k.i) (t k.i)).Filed
      (TMap.ofHom (STw.path k.p)) (P k.i) ((k.tw D).cut z) := by
  constructor
  · intro x _; simp [h.aligned]
  · apply Subtype.ext
    change STw.ofTT _ (D.eval _ z.val) = STw.path _ (Pane.depth _)
    rw [h.eq, D.eval_plain, Twist.eval_unary, Pane.band_depth]
    rfl

omit [IsOrderedAddMonoid T] in
lemma Dial.FilesArch.top (h : D.FilesArch s t P z) : D.FilesArch s t (s.τArch t) z :=
  ⟨fun i x => (Pane.τ_lab _ x).trans (by simp), h.eq⟩

omit [IsOrderedAddMonoid T] in
lemma Dial.FilesArch.sup {P' : Ctrl b.u Pole}
    (h : D.FilesArch s t P z) (h' : D.FilesArch s t P' z) :
    D.FilesArch s t (P ⊔ P') z :=
  ⟨by intros; simp [h.aligned,h'.aligned], h.eq⟩


variable [R.World]

/-- Sample a small-house vector. Keeping the type at sensor's physical axis
is useful to avoid pattern matching problems in type class instance synthesis. -/
abbrev Sonde.sampleWire (k : Sonde R b B) (v : Vec (R.smallWireVP b B P)) :
    Vec ((R.sWire k.sense.dir).obj (P k.i)) :=
  Vec.push (VP.evalOver k.i) v

abbrev Sonde.sampleArch (k : Sonde R b B) (v : Vec (R.smallArchVP b B s t)) :
    Vec ((R.sWire k.sense.dir).obj (Pane.band (.infinite ()) (s k.i) (t k.i)).τ) :=
  Vec.push (VP.evalOver k.i) v

namespace Scan

/-- Point from a small-house vector, through a representation arrow. -/
def fromSmall {Y : Sh Unit T (Obj (House R b B))} {d : T} {A : R.SmallHouse b B}
    (f : (reps _).obj ((R.enlargeHouse b B).obj A) ⟶ (Γ Y).obj d)
    (v : Vec A) : Pt Y :=
  ⟨_, (Vec.push (reps _) (Vec.push (R.enlargeHouse b B) v)).ap f⟩

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
@[simp] lemma deg_fromSmall {Y : Sh Unit T (Obj (House R b B))} {d : T} {A : R.SmallHouse b B}
    (f : (reps _).obj ((R.enlargeHouse b B).obj A) ⟶ (Γ Y).obj d) (v : Vec A) :
    (fromSmall f v).deg = d := rfl

variable {X : Room R B D}
variable (S : Scan D X (fun k => k.sense.X 1))

abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dial.axis (D : Dial b Unit T) : Ctrl b.u Pole →+o T :=
  D.plain.comp (Twist.unaryHom ())

/-- Recovery of unary wires and archimedean slots. -/
structure HasArch : Prop where
  wire (P : Ctrl b.u Pole) (hw : 0 ≤ mass P) :
    ∃ e : (reps _).obj (R.wireVP b B P) ≅ (Γ X).obj (D.axis P),
      ∀ (k : Sonde R b B) (v : Vec (R.smallWireVP b B P)),
      (S.test k).pt (fromSmall e.hom v) = k.sense.breeze.pt (P k.i) (k.sampleWire v)
  desc ⦃s t : Ctrl b.u ℝ⦄ ⦃P : Ctrl b.u Pole⦄ ⦃z : Cut T⦄
    (h : D.FilesArch s t P z) (k : Sonde R b B) :
    (S.test k).Descends [z] [(k.tw D).cut z]
  critical ⦃s t : Ctrl b.u ℝ⦄ ⦃z : Cut T⦄ (h : D.FilesArch s t (s.τArch t) z) :
    IsIso ((Γmap (QSlot.π X [z])).app (D.axis (s.τArch t)))
  inert ⦃s t : Ctrl b.u ℝ⦄ ⦃P P' : Ctrl b.u Pole⦄ ⦃z : Cut T⦄
    (h : D.FilesArch s t P z) (h' : D.FilesArch s t P' z) (l : P ≤ P') :
    IsIso ((Γ (QSlot X [z])).go (D.axis.monotone' l))

variable {S}

variable {Y : Sh Unit T (Obj (House R b B))} {A : R.SmallHouse b B}

section
omit [AddCommGroup T] [IsOrderedAddMonoid T]

lemma fromSmall_mono {d d' : T}
    (f : (reps _).obj ((R.enlargeHouse b B).obj A) ⟶ (Γ Y).obj d)
    (v : Vec A) (l : d ≤ d') :
    fromSmall f v ≤ fromSmall (f ≫ (Γ Y).go l) v :=
  ⟨l, (Vec.ap_comp ..).symm⟩

lemma fromSmall_ap {Y' : Sh Unit T (Obj (House R b B))} {d : T}
    (f : (reps _).obj ((R.enlargeHouse b B).obj A) ⟶ (Γ Y).obj d)
    (v : Vec A) (g : Y ⟶ Y') :
    fromSmall (f ≫ (Γmap g).app d) v = (fromSmall f v).ap g := by simp [fromSmall,Pt.ap]

lemma fromSmall_span [(reps (House R b B)).Full] [(reps (House R b B)).Faithful] {d : T}
    (e : (reps _).obj ((R.enlargeHouse b B).obj A) ≅ (Γ Y).obj d) :
    Vec.Span (X := (Γ Y).obj d) (Set.range fun v => (fromSmall e.hom v).val) := by
  apply ((((Vec.span_univ A).push (R.enlargeHouse b B)).push (reps _)).iso e).mono
  rintro _ ⟨_,⟨_,⟨v,_,rfl⟩,rfl⟩,rfl⟩
  exact ⟨v,rfl⟩

end

/-- Lowering to a twist from a common upper point across a monic transition. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pt.eq_of_upper_mono
    {I U C : Type*} [Finite I] [Preorder U]
    [Category* C] [Abelian C] [HasVectors C] {Y : Sh I U C}
    {d d' : U} {x y z : Pt Y} (e : x.deg = d) (e' : y.deg = d) (eq : z.deg = d')
    (hx : x ≤ z) (hy : y ≤ z) {l : d ≤ d'} (m : Mono ((Γ Y).go l)) : x = y := by
  rcases x with ⟨dx,x⟩
  rcases y with ⟨dy,y⟩
  rcases z with ⟨dz,z⟩
  dsimp at e e' eq
  subst dx dy dz
  exact Pt.mk_eq_mk.mpr (Vec.ap_injective ((Γ Y).go l)
    ((Pt.val_ap_of_le hx).trans (Pt.val_ap_of_le hy).symm))

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ctrl.mass_τArch {u : α → ℝ} (s t : Ctrl u ℝ) :
    mass (s.τArch t) = (t-s)⁺ := by
  ext i
  change (Pane.band _ _ _).τ.width = _
  rw [Pane.width_τ, Pane.width_band_depth]
  rfl

/-- Arch flash exists at the given pole. -/
def HasArch.Flashed (H : S.HasArch) (h : D.FilesArch s t P z) : Prop :=
  ∃ e : (reps _).obj (R.archVP b B s t) ≅
      (Γ (QSlot X [z])).obj (D.axis P),
    ∀ (k : Sonde R b B) (v : Vec (R.smallArchVP b B s t)),
    ((S.test k).qslot (H.desc h k)).pt (fromSmall e.hom v) =
      k.sense.breeze.fp (.band (.infinite ()) (s k.i) (t k.i)) (P k.i) ((k.tw D).cut z)
        (k.sampleArch v)

variable (H : S.HasArch)
variable {P' : Ctrl b.u Pole}

lemma HasArch.top (h : D.FilesArch s t (s.τArch t) z) : H.Flashed h := by
  have := H.critical h
  obtain ⟨e,he⟩ := H.wire (s.τArch t) (by rw [Ctrl.mass_τArch]; exact posPart_nonneg _)
  refine ⟨e ≪≫ asIso ((Γmap (QSlot.π X [z])).app (D.axis (s.τArch t))), fun k v => ?_⟩
  rw [Iso.trans_hom,asIso_hom,fromSmall_ap,Txn.qslot_pt,he k v]
  exact (k.sense.breeze.fp_top (h.filed k) _).symm

lemma HasArch.up (h : D.FilesArch s t P z) (h' : D.FilesArch s t P' z) (l : P ≤ P') :
    H.Flashed h → H.Flashed h' := by
  have := H.inert h h' l
  rintro ⟨e,he⟩
  refine ⟨e ≪≫ asIso ((Γ (QSlot X [z])).go (D.axis.monotone' l)), fun k v => ?_⟩
  rw [Iso.trans_hom, asIso_hom]
  refine Pt.eq_of_common (((S.test k).qslot (H.desc h k)).pt_mono
    (fromSmall_mono _ _ (D.axis.monotone' l))) ((he k v).le.trans ?_) ?_
  · exact k.sense.breeze.fp_mono (h.filed k) (h'.filed k) (l k.i) _
  · exact k.tw_unary ..

lemma HasArch.down (h : D.FilesArch s t P z) (h' : D.FilesArch s t P' z) (l : P ≤ P') :
    H.Flashed h' → H.Flashed h := by
  have lD : D.axis P ≤ D.axis P' := D.axis.monotone' l
  have := H.inert h h' l
  rintro ⟨e,he⟩
  let f := e ≪≫ (asIso ((Γ (QSlot X [z])).go lD)).symm
  refine ⟨f, fun k v => ?_⟩
  have := k.sense.breeze.iso_go (h.filed k) (h'.filed k) (l k.i)
  refine Pt.eq_of_upper_mono (k.tw_unary ..) rfl rfl ?_
    (k.sense.breeze.fp_mono (h.filed k) (h'.filed k) (l k.i) _)
    (@IsIso.mono_of_iso _ _ _ _ _ this)
  rw [← he k v]
  refine Txn.pt_mono _ ((fromSmall_mono f.hom v lD).trans ?_)
  simp [f]

theorem HasArch.arch (h : D.FilesArch s t P z) : H.Flashed h :=
  H.down h (h.sup h.top) le_sup_left
    (H.up h.top (h.sup h.top) le_sup_right (H.top h.top))


/-! ## Transfer from the ordinary dial -/

/-- Pure arch slot. -/
def archCut (s t : Ctrl b.u ℝ) : Cut (OTb b Unit) :=
  ⟨Twist.unary () ((t-s)⁺ • Ctrl.const _ Pole.H),
    map_nonneg (Twist.unaryHom ()) (fun _ => smul_nonneg (posPart_nonneg _) Pole.H_nonneg)⟩

omit [IsOrderedAddMonoid T] in
lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dial.FilesArch.ordinary (h : D.FilesArch s t P z) :
    (Dial.ord b Unit).FilesArch s t P (archCut s t) := ⟨h.aligned, rfl⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dial.FilesArch.cut (h : D.FilesArch s t P z) :
    D.cut (archCut s t) = z := Subtype.ext h.eq.symm

attribute [local instance] Vec.pushId

variable {X₀ : Room R B (Dial.ord b Unit)}
variable {S₀ : Scan (Dial.ord b Unit) X₀ (fun k => k.sense.X 1)}

private lemma of_square {C : Type*} [Category* C] {X Y Z W : C}
    {a : X ⟶ Y} {b : Z ⟶ W} {i : X ≅ Z} {j : Y ≅ W}
    (h : (𝟭 _).map a ≫ j.hom = i.hom ≫ b) (ha : IsIso a) : IsIso b := by
  change a ≫ _ = _ at h
  exact IsIso.of_isIso_fac_left h.symm

theorem HasArch.transfer (H₀ : S₀.HasArch)
    (F : Txn (𝟭 _) (TMap.ofHom D.plain) X₀ X)
    (comm : ∀ k v, (S.test k).pt (F.pt v) = (S₀.test k).pt v)
    (desc : ∀ s t, F.Descends [archCut s t] [D.cut (archCut s t)])
    (desc' : ∀ s t k, (S.test k).Descends [D.cut (archCut s t)] [(k.tw D).cut (D.cut (archCut s t))]) :
    S.HasArch where
  wire P hw := by
    obtain ⟨e,he⟩ := H₀.wire P hw
    refine ⟨e ≪≫ F.app _, fun k v => ?_⟩
    rw [← he, ← comm]
    congr 1
  desc {s t _ _} h k := by rw [← h.cut]; exact desc' s t k
  critical {s t _} h := by
    rw [← h.cut]
    have := H₀.critical h.ordinary
    exact of_square (F.qslot_π (desc s t)
      ((Dial.ord b Unit).axis (s.τArch t))) this
  inert {s t _ _ _} h h' l := by
    rw [← h.cut]
    have := H₀.inert h.ordinary h'.ordinary l
    exact of_square ((F.qslot (desc s t)).naturality
      ((Dial.ord b Unit).axis.monotone' l)) this

end Scan
end P4
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
