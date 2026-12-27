module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Kiln.Coupler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.ScalarOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mirror
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Producing twin resolutions

A pivot resolution comes from bleaching both sides at a beacon,
compatibly since bleaching involves only axes on the active side.
A scalar resolution uses the uniform rows and columns through
the unit on the empty panel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Kiln
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short BSD.Bound Urn

set_option maxHeartbeats 30000

variable {R : Realization} [R.World]
variable {α I J K : Type}
  [Finite I] [LinearOrder I]
  [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
  {a c : Budget α}
  {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {C : α → AxBlock ℝ K}
  {w w' : α → Wrd I} {v v' : α → Wrd J}
  {V : Set I} {W : Set K}
  {P : Panel a I} {Q : Panel a J}

variable {fee : Letter → ℝ}
  {u : Urn R a A w} {x : I} {l : α → ℝ} {e : I ↪ K}

section bleach

abbrev out (w : α → Wrd I) (x : I) (l : α → ℝ) : BrushAll {x} w (faded w x l) :=
  fun i => (Wash.bleach (w i) x (l i)).hom

abbrev back (w : α → Wrd I) (x : I) (l : α → ℝ) : BrushAll {x} (faded w x l) w :=
  fun i => (Wash.bleach (w i) x (l i)).inv

structure Fades (l : α → ℝ) (d : BrushAll {x} w w') (r : BrushAll {x} w' w) : Prop where
  word : faded w x l = w'
  out (i p g) : (out w x l i).op.mat p g ≍ (d i).op.mat p g
  back (i p g) : (back w x l i).op.mat p g ≍ (r i).op.mat p g

lemma Fades.paints {d : BrushAll {x} w w'} {r : BrushAll {x} w' w}
    (h : Fades l d r) (hu : u.Pure fee) (hl : Lin a.u l)
    {s : Cut (Ctrl a.u ℝ)} (hs : Slate l s.val) :
    ∃ u', Urn.Pure u' fee ∧ u.Paints u' (Panel.safe_beacon x s) d ∧
      u'.Paints u (Panel.safe_beacon x s) r := by
  obtain rfl := h.word
  obtain ⟨_,hu',t⟩ := hu.bleach x hl hs
  exact ⟨_,hu', t.hom.congr (fun _ _ _ => eq_of_heq (h.out ..)),
    t.inv.congr (fun _ _ _ => eq_of_heq (h.back ..))⟩

namespace Yoke

def Dries (Y : Yoke α e) : Prop :=
  ∀ w x l (m : Set.MapsTo e {x} {e x}),
    Fades l (Y.map m (out w x l)) (Y.map m (back w x l))

variable {Y : Yoke α e}

lemma Dries.exists_twin (H : Y.Dries)
    {z : Urn R c C (Y.obj w)}
    (le : a.LinLe c) (hu : u.Pure fee) (hz : z.Pure fee) (x : I) (hl : Lin a.u l)
    {s : Cut (Ctrl a.u ℝ)} (hs : Slate l s.val) :
    ∃ (u' : Urn R a A (faded w x l)), ∃ z', u'.Pure fee ∧ Urn.Pure z' fee ∧
      Y.Twin (.beacon le x s) u z u' z' :=
  let M := Coupler.beacon (R := R) (A := A) (C := C) (e := e) le x s
  let ⟨_,hu',t⟩ := hu.bleach x hl hs
  let ⟨_,hz',f,g⟩ := (H _ _ _ M.maps).paints hz (le.lin.trans hl)
    (s := s.onIndex id le.lin) hs
  ⟨_,_,hu',hz', Unit, inferInstance, fun _ => out w x l, fun _ => back w x l,
    fun i p g => by rw [Fintype.sum_unique]; exact (Wash.bleach ..).hom_inv p g,
    fun _ => ⟨t.hom,f⟩, fun _ => ⟨t.inv,g⟩⟩

omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K] in
lemma dries_grow : (grow α e).Dries := by
  intro w x l m
  refine ⟨funext fun _ => WW.bleach_reaxis _ _ _ e.injective, ?_, ?_⟩
  all_goals
    intro i p g
    apply heq_of_eq
    simp only [grow, Brush.reaxis_op, WOp.mat_reaxis]
    exact WW.bleachMat_reaxis _ _ _ _ _ e.injective

omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K] in section

variable {f : J ↪ K} (h : ∀ i, (A i).Sub e (C i)) (k : ∀ i, (B i).Sub f (C i))
    (hd : ∀ i, Disjoint (A i).s (B i).s)

include h k hd in
lemma off (i : α) (x : I) : e x ∉ Set.range f := by
  rintro ⟨y,E⟩
  apply Set.disjoint_left.mp (hd i) ((A i).mem x)
  rw [← (h i).eq, ← E, (k i).eq]
  exact (B i).mem y

lemma off_mat (t : Wrd J) {y} (hy : y ∉ Set.range f) (l p g) :
    (t.reaxis f).bleachMat y l p g = 1 := by
  apply WW.bleachMat_no
  rw [WW.not_hit_iff, WW.all_reaxis]
  exact fun _ _ _ h => hy ⟨_,h.1⟩

include h k hd

lemma dries_left : (left e f v).Dries := by
  intro w x l m
  refine ⟨funext fun i => congrArg₂ (· * ·) (WW.bleach_reaxis _ _ _ e.injective)
    (WW.bleach_reaxis_off _ _ _ (off h k hd i x)), ?_, ?_⟩
  all_goals
    intro i p g
    apply heq_of_eq
    simp only [left, Brush.right_op, WOp.mat_right, Brush.reaxis_op, WOp.mat_reaxis]
    exact congrArg₂ Matrix.kronecker (WW.bleachMat_reaxis _ _ _ _ _ e.injective)
      (off_mat _ (off h k hd i x) _ _ _)

lemma dries_right : (right e f w).Dries := by
  intro v x l m
  have n := fun i => off k h (fun j => (hd j).symm) i x
  refine ⟨funext fun i => congrArg₂ (· * ·)
    (WW.bleach_reaxis_off _ _ _ (n i)) (WW.bleach_reaxis _ _ _ f.injective), ?_, ?_⟩
  all_goals
    intro i p g
    apply heq_of_eq
    simp only [right, Brush.left_op, WOp.mat_left, Brush.reaxis_op, WOp.mat_reaxis]
    exact congrArg₂ Matrix.kronecker (off_mat _ (n i) _ _ _)
      (WW.bleachMat_reaxis _ _ _ _ _ f.injective)

end
end Yoke
end bleach

section gray
open scoped _root_.Matrix Kronecker

def Gray (b : BrushAll V w w') : Prop :=
  ∃ p : Board w w', (∀ i, WW.Uniform (w i) (w' i) (p i)) ∧ BoxMat p ∧
    ∀ i q g, (b i).op.mat q g = (p i).castInt _

variable {b : BrushAll V w w'}

omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K] in section

lemma Gray.reaxis (h : Gray b) (e : I ↪ K) (m : Set.MapsTo e V W) :
    Gray (fun i => (b i).reaxis e m) :=
  let ⟨_,p,h,eq⟩ := h
  ⟨_, fun i => (p i).reaxis _, h, fun i q g =>
    (WOp.mat_reaxis ..).trans (eq i q (g ∘ e))⟩

lemma Gray.left (h : Gray b) (v : α → Wrd I) :
    Gray (fun i => (b i).left (v i)) :=
  let ⟨_,p,h,eq⟩ := h
  ⟨_, fun i => (WW.Uniform.one _).prod (p i), BoxMat.one.kron h,
    fun i q g => by
      rw [Brush.left_op, WOp.mat_left, Matrix.castInt_kronecker, Matrix.castInt_one, eq]⟩

lemma Gray.right (h : Gray b) (v : α → Wrd I) :
    Gray (fun i => (b i).right (v i)) :=
  let ⟨_,p,h,eq⟩ := h
  ⟨_, fun i => (p i).prod (WW.Uniform.one _), h.kron BoxMat.one,
    fun i q g => by
      rw [Brush.right_op, WOp.mat_right, Matrix.castInt_kronecker, Matrix.castInt_one, eq]⟩

end

lemma Gray.paints (h : Gray b) (hp : P.Safe) (o : OpenOn R A P V)
    {u' : Urn R a A w'} (hu : u.Uniform u') :
    u.Paints u' hp b :=
  let ⟨_,p,h,eq⟩ := h
  Paints.of_shade o ((hu.slip hp p h).congr (fun i q g => (eq i q g).symm))

namespace Yoke

def Cool (Y : Yoke α e) : Prop :=
  ∀ {w w' V W} {b : BrushAll V w w'} (m : Set.MapsTo e V W), Gray b → Gray (Y.map m b)

omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K] in section
variable {f : J ↪ K}

lemma cool_grow : (grow α e).Cool :=
  fun m h => h.reaxis _ m

lemma cool_left : (left e f v).Cool :=
  fun m h => (h.reaxis _ m).right _

lemma cool_right : (right e f w).Cool :=
  fun m h => (h.reaxis _ m).left _

end

variable {Y : Yoke α e} {z : Urn R c C (Y.obj w)}
    {U : Panel c K} {M : Coupler R A C P V U W e}

lemma Cool.link (h : Y.Cool) (g : Gray b)
    {u' : Urn R a A w'} {z' : Urn R c C (Y.obj w')}
    (hu : u.Pure fee) (hz : z.Pure fee) (hu' : u'.Pure fee) (hz' : z'.Pure fee) :
    Y.Link M u z u' z' b :=
  ⟨g.paints M.safe M.active (hu.uniformImpl hu'),
   (h M.maps g).paints M.endSafe M.endActive (hz.uniformImpl hz')⟩

private lemma castSum {ι m n : Type*} [Fintype ι] (D : Type*) [Ring D]
    (p : ι → Matrix m n ℤ) :
    ∑ j, (p j).castInt D = (∑ j, p j).castInt D :=
  (map_sum (⟨⟨Matrix.castInt D, Matrix.castInt_zero D⟩,
    Matrix.castInt_add D⟩ : Matrix m n ℤ →+ Matrix m n D) p _).symm

lemma Cool.twin (h : Y.Cool) (hw : Cold w)
    {z' : Urn R c C (Y.obj (fun _ => 1))}
    (hu : u.Pure fee) (hz : z.Pure fee) (hz' : z'.Pure fee) :
    Y.Twin M u z (Plain.urn R a A) z' := by
  obtain ⟨n,p,hp,eq⟩ := kilnColumns hu.ctrl
  have r j i := WW.Uniform.scalar (x := 1) rfl (hw i) (p j i)
  have plain := Plain.pure R a A fee
  refine ⟨Fin n, inferInstance,
    fun j i => .uniform _ _ (r j i).transpose, fun j i => .uniform _ _ (r j i), ?_,
    fun j => h.link ⟨_, fun i => (r j i).transpose, (hp j).transpose, fun _ _ _ => rfl⟩
      hu hz plain hz',
    fun j => h.link ⟨_, r j, hp j, fun _ _ _ => rfl⟩ plain hz' hu hz⟩
  intro i q g
  change ∑ j, (p j i).castInt _ * (p j i)ᵀ.castInt _ = _
  simp_rw [← Matrix.castInt_mul]
  rw [castSum, eq, Matrix.castInt_one]

end Yoke
end gray

/-!
## Stack of two units

The plain stack comparison uses one copy of the unit in the
target. Compare to stacking two unit words via the right unitor.
-/
variable {f : J ↪ K}

abbrev ribbon (I : Type) : Wash (∅ : Set I) (1 * 1) 1 :=
  Wash.weave ∅ (WW.Weave.rUnit _)

section
variable {p : Nat.Primes} (S : Sense R p I)
    {D : AxBlock (P3.Refinement.Axis 0) J} {E : AxBlock (P3.Refinement.Axis 0) K}

-- Same argument as `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SlotWeave` at the signal level.
private lemma mirror_weave {x y} (w : WW.Weave x y) (v : Pt (S.X x)) :
    S.Mirror v (v.ap (signal S (Wash.weave ∅ w).hom [])) w.e := by
  let b := (Wash.weave ∅ w).hom
  let e := b.op.eval S []
  have eq : v.ap (signal S b []) = e.pt v := by
    erw [signal, Sat.ap_nat]
    symm
    exact Pt.eq_of_le (Sat.pt_relax ..) (by simp [b.cost])
  erw [eq]
  exact WOp.mirror_coeff _ (b.avail.ready S) w.e w.mat_apply v

lemma squareCompat (h : S.B.Sub e E) (k : D.Sub f E) (hd : Disjoint S.B.s D.s) :
    Compat (S.stack e f h k hd 1 1) (S.square e f h k hd)
      (𝟙 _) (𝟙 _) (signal (S.withB E) (ribbon K).hom []) := by
  have x := (S.isPMat 1).spannedHigh
  have y := ((S.withB D).isPMat 1).spannedHigh
  apply compat
  refine Stack.natRel_pt ?_ ?_ ((S.withB E).isPMat 1).toIsWeak x y x y ?_
  · exact LegTwist.joinMap_left_rays _ _ _ _
  · exact LegTwist.joinMap_right_rays _ _ _ _
  intro v w
  rw [Pt.ap_id, Pt.ap_id]
  exact (mirror_weave (S.withB E) (WW.Weave.rUnit 1) _).unique (S.stack_square h k hd v w)

end

variable (R) (a : Budget α) (h : ∀ i, (A i).Sub e (C i)) (k : ∀ i, (B i).Sub f (C i))
    (hd : ∀ i, Disjoint (A i).s (B i).s)

def plainPort :
    Scan.StackPort (.ord a I) (.ord a J) (.ord a K)
      (fun i => ⟨(h i).subset, (k i).subset, hd i⟩) (joinTw R a e f)
      (probes R a A 1) (probes R a B 1) (probes R a C 1) :=
  { stackPort R a e f h k hd 1 1 with
    test u := (u.withBlock A).sense.square e f ((h u.i).map phy) ((k u.i).map phy)
      (AxBlock.disjoint_map phy (hd u.i)) }

abbrev buckle (j) :=
  (openOn_empty R C (Panel.nil (b := a))).iso (fun _ => ribbon K) j

lemma plain_land {x y z} (p : joinTw R a e f x y = z) :
    ((plainPort R a h k hd).land x y z p).hom =
      ((stackPort R a e f h k hd 1 1).land x y z p).hom ≫ (buckle R a (C := C) z).hom := by
  let M := stackPort R a e f h k hd 1 1
  have sq := land_square M (plainPort R a h k hd) p (.id _ x) (.id _ y)
    (.signal (openOn_empty R C Panel.nil) (fun _ => (ribbon K).hom) z)
    (fun u => without_expected_type squareCompat (u.withBlock A).sense
      ((h u.i).map phy) ((k u.i).map phy) (AxBlock.disjoint_map phy (hd u.i)))
  rw [BiAdd.map_id, Category.id_comp] at sq
  exact sq

private lemma plainFits :
    (plainPort R a h k hd).Fits (Plain.urn R a A).scan (Plain.urn R a B).scan
      (Plain.urn R a C).scan (Plain.stack R a e f h k hd) :=
  Plain.stacks_stack R e f h k hd

variable {R a}
variable {z : Urn R a C (fun _ => 1 * 1)}

private lemma buckleLIso (hz : z.Pure fee) (j) :
    (z.scan.rig j).LIso ((Plain.urn R a C).scan.rig j) (buckle R a (C := C) j) :=
  (hz.weaveImpl (Plain.pure R a C fee) (fun _ => WW.Weave.rUnit 1)).run j

private lemma lIso_comp_right {P C : Type*} [Category* P] [Category* C] {F : P ⥤ C}
    {a b c : C} {u : Rig F a} {v : Rig F b} {w : Rig F c}
    {e : a ≅ b} {f : b ≅ c} {g : a ≅ c}
    (hg : u.LIso w g) (hf : v.LIso w f) (eq : g.hom = e.hom ≫ f.hom) :
    u.LIso v e :=
  (hg.trans hf.symm).congr (by simp [eq])

lemma plain_blends (hz : z.Pure fee) :
    (Plain.urn R a A).Blends (Plain.urn R a B) e f h k hd z := by
  apply Blends.of_wires (Plain.pure _ _ _ fee) (Plain.pure _ _ _ fee) hz
  intro x y
  exact lIso_comp_right ((plainFits R a h k hd).lIso_land rfl) (buckleLIso hz _)
    (plain_land R a h k hd rfl)

end BSD.P4.Kiln

/-! ## Empty-panel comparisons -/

namespace BSD.P4.Kiln
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Urn

set_option maxHeartbeats 30000

variable {R : Realization} [R.World]
variable {α I J K : Type}
  [Finite I] [LinearOrder I]
  [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
  {a c : Budget α}
  {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {C : α → AxBlock ℝ K}
  {w w' : α → Wrd I} {v v' : α → Wrd J}
  {V : Set I} {W : Set K}
  {P : Panel a I} {Q : Panel a J}
variable {e : I ↪ K} {fee : Letter → ℝ}

section
variable {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}

private lemma txn_land_nil {F : C ⥤ E} {τ : TMap T V} (S : Txn F τ X Z)
    (d : S.Descends [] []) {x z} (p : τ x = z) :
    ((S.qslot d).land x z p).hom = (S.land x z p).hom := by
  let T : Txn F τ X Z := S.qslot d
  have n : S.NatRel T (𝟙 X) (𝟙 Z) := S.natRel_π d
  simpa [Γmap_id] using! n.land p

private lemma stack_land_nil {μ : BiAdd C D E} {τ : TMap₂ T U V}
    (S : Stack μ τ X Y Z) (d : S.Descends [] [] []) {x y z} (p : τ x y = z) :
    ((S.qslot d).land x y z p).hom = (S.land x y z p).hom := by
  let T : Stack μ τ X Y Z := S.qslot d
  have n : S.NatRel T (𝟙 X) (𝟙 Y) (𝟙 Z) := S.natRel_π d
  simpa [Γmap_id] using! n.land p

end

section grow
variable {U : Panel c K} {M : Coupler R A C P V U W e}
    {le : a.LinLe c} {h : ∀ i, (A i).Sub e (C i)}
    {u : Urn R a A w} {z : Urn R c C (fun i => (w i).reaxis e)}
    {u' : Urn R a A w'} {z' : Urn R c C (fun i => (w' i).reaxis e)}

omit [R.World] [Finite I] [LinearOrder I] [Finite K] [LinearOrder K] in
lemma arranges_nil : (growTw R id le e).Arranges [] [] := by intro; simp

lemma grows_nil (hu : u.Pure fee) (hz : z.Pure fee)
    (p : u.GrowsAt id le e h z Panel.safe_nil Panel.safe_nil) :
    u.Grows id le e h z := by
  let G := growPort R id le e h w
  have d := G.descends_panel .nil .nil (u.reg Panel.safe_nil) (z.reg Panel.safe_nil) arranges_nil
  apply Grows.of_wires hu hz
  intro x
  refine (p d x _ rfl).congr ?_
  exact funext fun t => without_expected_type txn_land_nil (G.test t) (d t) (G.degree t x)

end grow
section blend

variable {U : Panel a K} {f : J ↪ K}
    {h : ∀ i, (A i).Sub e (C i)} {k : ∀ i, (B i).Sub f (C i)}
    {hd : ∀ i, Disjoint (A i).s (B i).s}
    {u : Urn R a A w} {t : Urn R a B v}
    {z : Urn R a C (fun i => (w i).reaxis e * (v i).reaxis f)}

omit [R.World] [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K] in
lemma arranges_empty : (joinTw R a e f).Arranges [] [] [] := by intro; simp

lemma blends_nil (hu : u.Pure fee) (ht : t.Pure fee) (hz : z.Pure fee)
    (p : u.BlendsAt t e f h k hd z Panel.safe_nil Panel.safe_nil Panel.safe_nil) :
    u.Blends t e f h k hd z := by
  let S := stackPort R a e f h k hd w v
  have d := S.descends_panel .nil .nil .nil (u.reg Panel.safe_nil) (t.reg Panel.safe_nil)
    (z.reg Panel.safe_nil) arranges_empty
  apply Blends.of_wires hu ht hz
  intro x y
  refine (p d x y _ rfl).congr ?_
  exact funext fun t => without_expected_type stack_land_nil (S.test t) (d t) (S.degree t x y)

end blend
end BSD.P4.Kiln

end OAI.NumberTheory.BirchSwinnertonDyer
