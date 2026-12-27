module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Presystem.Sheaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Kit.RealDim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.UpPre

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

/-!
# Tests to spectral packets

Scene presheaf, transfer to a saturated probe and passage to sheaves.
-/

open CategoryTheory Probe Ops

variable {d : Type} {P : Shifts d}

namespace Scene

variable {T : TestAlg.{0} P} {U V : Scene T} {f g : U.Pt → T.A}

theorem PolyFn.add (hf : PolyFn f) (hg : PolyFn g) : PolyFn (f+g) :=
  let ⟨_,h⟩ := hf; let ⟨_,k⟩ := hg
  ⟨_ + _,fun _ => (map_add ..).trans (congrArg₂ (·+·) (h _) (k _))⟩

theorem PolyFn.mul (hf : PolyFn f) (hg : PolyFn g) : PolyFn (f*g) :=
  let ⟨_,h⟩ := hf; let ⟨_,k⟩ := hg
  ⟨_ * _,fun _ => (map_mul ..).trans (congrArg₂ (·*·) (h _) (k _))⟩

theorem PolyFn.coeff (p : P.Poly) : PolyFn (fun _ : U.Pt => T.coeff p) := by
  refine ⟨MvPolynomial.rename Sum.inl p, fun x => ?_⟩
  rw [← AlgHom.comp_apply]
  congr 1
  ext
  simp

def functions (U : Scene T) : AddSubgroup (U.Pt → T.A) where
  carrier := {f | f 0 = 0 ∧ PolyFn f}
  zero_mem' := ⟨rfl,0,fun _ => map_zero _⟩
  add_mem' h k := ⟨by simp [h.1,k.1],h.2.add k.2⟩
  neg_mem' := by
    rintro f ⟨e,p,h⟩
    exact ⟨by simp [e], -p, fun _ => (map_neg ..).trans (congrArg Neg.neg (h _))⟩

variable (D : (kit T).RealDim)

def presheaf : D.probe.PreAb where
  val := fun U => functions U
  res h x := ⟨x.val ∘ h.map, by simpa [h.zero] using x.property.1, x.property.2.comp h⟩
  res_id _ := rfl
  res_comp _ _ _ := rfl
  res_add _ _ _ := rfl

@[reducible] def mulFn (U : Scene T) : Mul (presheaf D U) :=
  ⟨fun x y => ⟨x.val * y.val, by simp [x.property.1], x.property.2.mul y.property.2⟩⟩

def act (p : P.Poly) : PreAb.Hom (presheaf D) (presheaf D) where
  app x := ⟨(fun _ => T.coeff p) * x.val, by simp [x.property.1],
    (PolyFn.coeff p).mul x.property.2⟩
  natural _ _ := rfl
  app_add _ _ := Subtype.ext (funext fun _ => mul_add ..)

theorem reduced : (presheaf D).Reduced := by
  intro U h
  have h0 (x : U.Pt) : x = 0 := h x
  exact ⟨fun a b => Subtype.ext (funext fun x => by rw [h0 x,a.property.1,b.property.1])⟩

variable [Fintype d] (hd : ∀ b, D.δ (single T b) = b.mass)
include hd

theorem kill {b : Band d} (f : presheaf D U) (hf : ∀ x, f.val x ∈ T.W b) :
    ∃ (V : D.probe.C) (g : V ⟶ U), (presheaf D).res g f = 0 ∧
      D.probe.loss g ≤ ENNReal.ofReal b.mass := by
  let h : U ⟶ single T b :=
    ⟨fun x => ⟨(fun _ => f.val x),fun _ => hf x⟩,
      Subtype.ext (funext fun _ => f.property.1),fun _ => f.property.2⟩
  refine ⟨_,(kit T).ι h, Subtype.ext (funext fun x => ?_), ?_⟩
  · exact congrArg (fun z : (single T b).Pt => z.val (0 : Fin 1))
      ((kit T).silent_fiber h x)
  rw [D.probe_loss,D.loss_ι,← hd]
  exact ENNReal.ofReal_le_ofReal (by linarith [D.fiber h])

theorem witness (b : Band d) :
    ∃ (U : D.probe.C) (f : presheaf D U), (∀ x, f.val x ∈ T.W b) ∧
      ∀ ⦃V⦄ (g : V ⟶ U), (presheaf D).res g f = 0 →
        ENNReal.ofReal b.mass ≤ D.probe.loss g := by
  refine ⟨single T b,⟨(fun x => x.val (0 : Fin 1)),rfl,poly_coord ..⟩,
    fun x => x.property (0 : Fin 1),?_⟩
  intro V g h
  rw [D.probe_loss,D.loss_silent g, hd]
  intro x
  apply Subtype.ext
  funext i
  change Fin 1 at i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim ..
  exact congrArg (fun f => f.val x) h

theorem system (hu : Universal T) : Nonempty (Presystem P D.probe) := by
  refine ⟨{
    X := presheaf D
    reduced := reduced D
    mul := mulFn D
    comm := fun _ _ => Subtype.ext (funext fun _ => mul_comm ..)
    assoc := fun _ _ _ => Subtype.ext (funext fun _ => mul_assoc ..)
    distrib := fun _ _ _ => Subtype.ext (funext fun _ => add_mul ..)
    square := fun h => Subtype.ext (funext fun x => T.square (congrArg (fun f => f.val x) h))
    res_mul := fun _ _ _ => rfl
    act := act D
    act_add := fun _ _ _ _ => Subtype.ext (funext fun _ => ?_)
    act_one := fun _ => Subtype.ext (funext fun _ => ?_)
    act_mul := fun _ _ _ _ => Subtype.ext (funext fun _ => ?_)
    rel := fun _ _ _ => Subtype.ext (funext fun _ => ?_)
    multiplier := fun _ _ _ _ => Subtype.ext (funext fun _ => (mul_assoc ..).symm)
    W := fun b _ f => ∀ x, f.val x ∈ T.W b
    mono := fun h hx x => T.mono h (hx x)
    zero := fun _ _ _ => Submodule.zero_mem _
    res := fun _ _ h _ => h _
    add := fun hx hy x => Submodule.add_mem _ (hx x) (hy x)
    neg := fun h x => Submodule.neg_mem _ (h x)
    rat := fun q f h x => ?_
    prod := fun h k x => T.mul (h x) (k x)
    shift := fun l f h x => ?_
    meet := fun hx hy x => T.meet (hx x) (hy x)
    kill := kill D hd
    witness := witness D hd
  }⟩
  · exact (congrArg (· * _) (map_add T.coeff _ _)).trans (add_mul ..)
  · exact (congrArg (· * _) (map_one T.coeff)).trans (one_mul _)
  · exact (congrArg (· * _) (map_mul T.coeff _ _)).trans (mul_assoc ..)
  · exact (congrArg (· * _) (hu.rel _)).trans (zero_mul _)
  · change T.coeff (algebraMap ℚ _ q) * f.val x ∈ _
    rw [AlgHom.commutes,← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (h x)
  · change T.coeff (MvPolynomial.X l) * f.val x ∈ _
    rw [T.coeff_X]
    exact T.shift l (h x)

end Scene

open Filter
variable [Fintype d] {Q : Probe.{0}}

namespace Presystem
attribute [local instance] mul

open Up PreAb

variable (s : Presystem P Q) {U : Q.up.C}

abbrev fam (_ : ℕ) := s.X

abbrev upstairs := ultra (hyperfilter ℕ) (fun _ => 1) s.fam

def times (x y : s.upstairs U) : s.upstairs U :=
  pack s.fam U (fun n => unpack x n * unpack y n)

theorem times_pack (x y) : s.times (pack s.fam U x) (pack s.fam U y) =
    pack s.fam U (fun n => x n * y n) := by
  rw [times,pack_eq]
  filter_upwards [unpack_pack s.fam U x,unpack_pack s.fam U y] with _ hx hy
  rw [hx,hy]

@[elab_as_elim]
theorem pack_cases {s : Presystem P Q} {motive : s.upstairs U → Prop}
    (of_pack : ∀ x, motive (pack s.fam U x)) (x : s.upstairs U) : motive x :=
  let ⟨_,hx⟩ := pack_surj x; hx ▸ of_pack _

def upW (b : Band d) (x : s.upstairs U) : Prop :=
  ∀ᶠ n in hyperfilter ℕ, s.W b (unpack x n)

theorem upW_pack (b : Band d) (x) :
    s.upW b (pack s.fam U x) ↔ ∀ᶠ n in hyperfilter ℕ, s.W b (x n) := by
  apply eventually_congr
  filter_upwards [unpack_pack s.fam U x] with _ he
  rw [he]

theorem up_kill (b : Band d) (x : s.upstairs U) (h : s.upW b x) :
    ∃ (V : Q.up.C) (f : V ⟶ U),
      s.upstairs.res f x = 0 ∧ Q.up.loss f ≤ ENNReal.ofReal b.mass := by
  cases x using pack_cases
  rename_i x
  rw [s.upW_pack] at h
  have k n : ∃ (V : Q.C) (f : V ⟶ U n), s.W b (x n) →
      s.X.res f (x n) = 0 ∧ Q.loss f ≤ ENNReal.ofReal b.mass := by
    by_cases hn : s.W b (x n)
    · obtain ⟨_,_,hh⟩ := s.kill _ hn
      exact ⟨_,_,fun _ => hh⟩
    · exact ⟨_,𝟙 _,fun he => (hn he).elim⟩
  choose V f hh using k
  refine ⟨mkObj V,arrow f, ?_,?_⟩
  · rw [res_pack_arrow, ← pack_zero, pack_eq]
    exact h.mono (fun n hn => (hh n hn).1)
  rw [loss_arrow]
  exact (scale_mono (h.mono (fun n hn => (hh n hn).2))).trans
    (by rw [scale_one,tendsto_const_nhds.limUnder_eq])

theorem up_witness (b : Band d) :
    ∃ (U : Q.up.C) (x : s.upstairs U), s.upW b x ∧
      ∀ ⦃V⦄ (f : V ⟶ U), s.upstairs.res f x = 0 →
        ENNReal.ofReal b.mass ≤ Q.up.loss f := by
  obtain ⟨U,x,h,k⟩ := s.witness b
  refine ⟨mkObj (fun _ => U), pack s.fam _ (fun _ => x),
    (upW_pack ..).mpr (Eventually.of_forall fun _ => h), ?_⟩
  intro V f hf
  rw [res_pack, ← pack_zero, pack_eq] at hf
  rw [loss_eq]
  refine le_trans ?_ (scale_mono (hf.mono (fun _ e => k _ e)))
  rw [scale_one,tendsto_const_nhds.limUnder_eq]


local instance upMul : Mul (s.upstairs U) := ⟨s.times⟩

theorem mul_pack (x y) : pack s.fam U x * pack s.fam U y =
    pack s.fam U (fun n => x n * y n) := times_pack ..
include s in
theorem up_presystem : Nonempty (Presystem P Q.up) := by
  refine ⟨{
    X := s.upstairs
    reduced := ultra_reduced (Eventually.of_forall fun _ => s.reduced)
    mul := fun _ => s.upMul
    comm := ?comm
    assoc := ?assoc
    distrib := ?distrib
    square := ?square
    res_mul := ?res_mul
    act := fun p => ultraMap _ _ (X := s.fam) (Y := s.fam) (fun _ => s.act p)
    act_add := ?act_add
    act_one := ?act_one
    act_mul := ?act_mul
    rel := ?rel
    multiplier := ?multiplier
    W := fun b => s.upW b
    mono := fun h hx => hx.mono (fun _ => s.mono h)
    zero := ?zero
    res := ?res
    add := ?add
    neg := ?neg
    rat := ?rat
    prod := ?prod
    shift := ?shift
    meet := ?meet
    kill := fun x => s.up_kill _ x
    witness := s.up_witness
  }⟩
  all_goals
    intros
  case' comm x y => cases x using pack_cases; cases y using pack_cases
  case' assoc x y z => cases x using pack_cases; cases y using pack_cases; cases z using pack_cases
  case' distrib x y z => cases x using pack_cases; cases y using pack_cases; cases z using pack_cases
  case' square x h => cases x using pack_cases
  case' res_mul x y => cases x using pack_cases; cases y using pack_cases
  case' act_add x => cases x using pack_cases
  case' act_one x => cases x using pack_cases
  case' act_mul x => cases x using pack_cases
  case' rel x => cases x using pack_cases
  case' multiplier x y => cases x using pack_cases; cases y using pack_cases
  case' res x h => cases x using pack_cases
  case' add x y h k => cases x using pack_cases; cases y using pack_cases
  case' neg x h => cases x using pack_cases
  case' rat x h => cases x using pack_cases
  case' prod x y h k => cases x using pack_cases; cases y using pack_cases
  case' shift x h => cases x using pack_cases
  case' meet x j k => cases x using pack_cases
  all_goals
    try simp only [ultraMap_pack, res_pack, add_pack, ← pack_neg, mul_pack,
      ← pack_zero, upW_pack, pack_eq] at *
  case comm => exact Eventually.of_forall fun _ => s.comm ..
  case assoc => exact Eventually.of_forall fun _ => s.assoc ..
  case distrib => exact Eventually.of_forall fun _ => s.distrib ..
  case square => exact h.mono (fun _ => s.square)
  case res_mul => exact Eventually.of_forall fun _ => s.res_mul ..
  case act_add => exact Eventually.of_forall fun _ => s.act_add ..
  case act_one => exact Eventually.of_forall fun _ => s.act_one ..
  case act_mul => exact Eventually.of_forall fun _ => s.act_mul ..
  case rel => exact Eventually.of_forall fun _ => s.rel ..
  case multiplier => exact Eventually.of_forall fun _ => s.multiplier ..
  case zero => exact Eventually.of_forall fun _ => s.zero ..
  case res => exact h.mono (fun _ t => s.res _ t)
  case add => exact (h.and k).mono (fun _ t => s.add t.1 t.2)
  case neg => exact h.mono (fun _ => s.neg)
  case rat => exact h.mono (fun _ t => s.rat _ t)
  case prod => exact (h.and k).mono (fun _ t => s.prod t.1 t.2)
  case shift => exact h.mono (fun _ t => s.shift _ t)
  case meet => exact (j.and k).mono (fun _ t => s.meet t.1 t.2)

end Presystem

theorem Solvable.output [Nonempty d] (h : Solvable P) :
    ∃ Q : Probe.{0}, Q.Saturated ∧ Nonempty (ShapeOutput P Q) := by
  obtain ⟨T,hu⟩ := h.universal
  obtain ⟨D,hd⟩ := Scene.dimension hu
  obtain ⟨s⟩ := Scene.system D hd hu
  obtain ⟨t⟩ := s.up_presystem
  exact ⟨D.probe.up,inferInstance,t.output⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
