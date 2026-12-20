module

public import OAI.NumberTheory.BSD.C05.DSys.Gap
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C04.Herm.Split
import OAI.NumberTheory.BSD.C04.Stab.Triangle
import OAI.NumberTheory.BSD.C05.DSys.Duo
import OAI.NumberTheory.BSD.C05.DSys.TriangleSys
import OAI.NumberTheory.BSD.C05.Grid.Pad.Join
import OAI.NumberTheory.BSD.C05.Grid.Pad.Scale
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.Interchange
import OAI.NumberTheory.BSD.Cat.InterchangeMore
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Coherence for stabilized splitting

Three-block associativity follows from associativity for the original
tensor wall system. First pass through entries when the total entry is
epi. Then jump sufficiently high.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj Function
open OAI.NumberTheory.BSD.C05

namespace OAI.NumberTheory.BSD.TensorWall

variable {C : Stage} [C.Tensor]

section

variable {X Y Z U V T : C.Obj}

/-- Associativity diagram. -/
def Coheres (a : U ⟶ₒ X ⊗ₒ Y) (b : V ⟶ₒ Y ⊗ₒ Z)
    (l : T ⟶ₒ U ⊗ₒ Z) (r : T ⟶ₒ X ⊗ₒ V) : Prop :=
  X.id ⊗ₕ b ∘ₒ r = (Obj.assoc _ _ _).hom ∘ₒ a ⊗ₕ Z.id ∘ₒ l

variable {a : U ⟶ₒ X ⊗ₒ Y} {b : V ⟶ₒ Y ⊗ₒ Z}
    {l : T ⟶ₒ U ⊗ₒ Z} {r : T ⟶ₒ X ⊗ₒ V}
    {X' Y' Z' U' V' T' : C.Obj}
    {a' : U' ⟶ₒ X' ⊗ₒ Y'} {b' : V' ⟶ₒ Y' ⊗ₒ Z'}
    {l' : T' ⟶ₒ U' ⊗ₒ Z'} {r' : T' ⟶ₒ X' ⊗ₒ V'}

private theorem cohereMap
    {x : X ⟶ₒ X'} {y : Y ⟶ₒ Y'} {z : Z ⟶ₒ Z'}
    {u : U ⟶ₒ U'} {v : V ⟶ₒ V'} {t : T ⟶ₒ T'}
    (ha : Sq u (x ⊗ₕ y) a a')
    (hb : Sq v (y ⊗ₕ z) b b')
    (hl : Sq t (u ⊗ₕ z) l l')
    (hr : Sq t (x ⊗ₕ v) r r') :
    (Surjective t → Coheres a b l r → Coheres a' b' l' r') ∧
    (Injective (x ⊗ₕ y ⊗ₕ z) → Coheres a' b' l' r' → Coheres a b l r) := by
  have L := ((hl.horiz (ha.tens (.hid z))).horiz (assoc_sq x y z).flip).w
  have R := (hr.horiz ((Sq.hid x).tens hb)).w
  unfold Coheres
  exact ⟨fun e h => (Hom.cancel_right e).mp (by rw [← L, ← R, h]),
    fun m h => (Hom.cancel_left m).mp (by rw [L, R, h])⟩

end

variable {α β γ δ ε τ : Type}
    {a : α ⊕ β ≃ δ} {b : β ⊕ γ ≃ ε}
    {l : δ ⊕ γ ≃ τ} {r : α ⊕ ε ≃ τ}

def AssocAx (a : α ⊕ β ≃ δ) (b : β ⊕ γ ≃ ε) (l : δ ⊕ γ ≃ τ) (r : α ⊕ ε ≃ τ) : Prop :=
  (Equiv.sumAssoc α β γ).trans (((Equiv.refl _).sumCongr b).trans r) =
      (a.sumCongr (.refl _)).trans l

theorem AssocAx.mix (h : AssocAx a b l r)
    (p : WallPos α ℝ) (q : WallPos β ℝ) (s : WallPos γ ℝ) :
    TensorWall.mix r p (TensorWall.mix b q s) = TensorWall.mix l (TensorWall.mix a p q) s := by
  unfold AssocAx at h
  have x : lo r = (lo a).trans (lo l) :=
    Embedding.ext fun i => DFunLike.congr_fun h (.inl (.inl i))
  have y : (lo b).trans (hi r) = (hi a).trans (lo l) :=
    Embedding.ext fun i => DFunLike.congr_fun h (.inl (.inr i))
  have z : (hi b).trans (hi r) = hi l :=
    Embedding.ext fun i => DFunLike.congr_fun h (.inr i)
  simp only [TensorWall.mix, map_add, WallPos.pad_pad, x,y,z,add_assoc]

variable [Finite α] [Finite β] [Finite γ] [Finite δ] [Finite ε] [Finite τ]
  [C.Strict] [C.TensorVol] (W : TensorWall ℝ C)

section

variable {e : α ⊕ β ≃ γ} {x : PVtx α} {y : PVtx β} {z : PVtx γ}

private theorem cubeEnt (s : Fits e x y z) :
    Sq (W.ent z) (W.ent x ⊗ₕ W.ent y) (W.splitEquiv e s.width).hom (W.cut s).hom :=
  ⟨(W.cut_ent s).symm⟩

private theorem cubeUp (s : Fits e x y z) {p q r} (hr : mix e p q = r) :
    Sq (W.shiftMap z r) (W.shiftMap x p ⊗ₕ W.shiftMap y q)
      (W.cut s).hom (W.cut (s.move hr)).hom :=
  ⟨(W.cut_shift s hr).symm⟩

end

variable {x : PVtx α} {y : PVtx β} {z : PVtx γ}
    {u : PVtx δ} {v : PVtx ε} {t : PVtx τ}

private theorem cut_assoc_ready (e : AssocAx a b l r)
    (ha : Fits a x y u) (hb : Fits b y z v) (hl : Fits l u z t) (hr : Fits r x v t)
    (ht : ready t) :
    Coheres (W.cut ha).hom (W.cut hb).hom (W.cut hl).hom (W.cut hr).hom :=
  (cohereMap (W.cubeEnt ha) (W.cubeEnt hb) (W.cubeEnt hl) (W.cubeEnt hr)).1
    (W.high _ ht).1 (W.splitEquiv_assoc a b l r e ha.width hb.width hl.width hr.width)

theorem cut_assoc (e : AssocAx a b l r)
    (ha : Fits a x y u) (hb : Fits b y z v) (hl : Fits l u z t) (hr : Fits r x v t) :
    Coheres (W.cut ha).hom (W.cut hb).hom (W.cut hl).hom (W.cut hr).hom := by
  obtain ⟨n,h⟩ := (oftenReady t).exists
  let p := jumper x n
  let q := jumper y n
  let s := jumper z n
  apply (cohereMap (W.cubeUp ha (p := p) (q := q) rfl) (W.cubeUp hb (q := s) rfl)
      (W.cubeUp hl rfl) (W.cubeUp hr (e.mix p q s))).2
  · exact (tens_bij (W.bij_shift _ (jumper_jump ..)) (tens_bij
      (W.bij_shift _ (jumper_jump ..)) (W.bij_shift _ (jumper_jump ..)))).1
  · exact W.cut_assoc_ready e _ _ _ _ (h _ (hl.costs (ha.costs
      (jumper_costs ..) (jumper_costs ..)) (jumper_costs ..)))

end OAI.NumberTheory.BSD.TensorWall

end

/-!
# Splitting and triangle estimate for two colors
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj Function

namespace OAI.NumberTheory.BSD.C05.Duo

open TensorWall

variable {M : MarkAlg} {C : Stage} [C.Tensor] [C.Strict] (P : Duo M C)

section

variable {ι κ σ : Bool → Type}
  [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
  (e : DEquiv (DSum ι κ) σ) {x x' : Vertex ι} {y y' : Vertex κ} {z z' : Vertex σ}

theorem fits (s : e.VSplit x y z) (d : Bool) : Fits (e d) (side x d) (side y d) (side z d) where
  face := congrFun s.1 d
  width := by
    dsimp only [side]
    rw [s.2, DIso.joinWidth_apply, DEquiv.toIso_apply, QIso.join_eq, Herm.lift_reindex]

theorem blocks (a : FLbl M ι) (b : FLbl M κ) :
    e.toIso.joinLbl a b =
      a.pad e.toInc.left * b.pad e.toInc.right := by
  have l : e.toIso.left = e.toInc.left.toEmb := funext fun d => left_eq (e d)
  have r : e.toIso.right = e.toInc.right.toEmb := funext fun d => right_eq (e d)
  rw [DIso.joinLbl, l, r]
  rfl

variable [C.TensorVol]

def split (s : e.VSplit x y z) : P.obj z ≅ₒ P.obj x ⊗ₒ P.obj y :=
  ((P.Y.cut (fits e s true)).tens (P.X.cut (fits e s false))).trans
    (interchange _ _ _ _)

theorem split_nat (s : e.VSplit x y z) (s' : e.VSplit x' y' z')
    {a b c} (hj : c = e.toIso.joinLbl a b) (ha hb hc) :
    (P.split e s').hom ∘ₒ P.arrow z z' hc c =
      P.arrow x x' ha a ⊗ₕ P.arrow y y' hb b ∘ₒ (P.split e s).hom := by
  rw [blocks] at hj
  have wall (d : Bool) :
      mix (e d) (a.walls d) (b.walls d) = c.walls d := by
    rw [hj, FLbl.walls_mul, FLbl.walls_pad, FLbl.walls_pad]
    rfl
  have mark : markMix (e true) a.mark b.mark = c.mark := by
    rw [hj, FLbl.mark_mul, FLbl.mark_pad, FLbl.mark_pad]
    rfl
  have T : Aligned (e true) (P.rowT ha a) (P.rowT hb b) (P.rowT hc c) :=
    P.mark.full_aligned _ _ _ _ (wall true) mark
  have F : Aligned (e false) (P.rowF ha a) (P.rowF hb b) (P.rowF hc c) :=
    P.X.plain_aligned _ _ _ _ (wall false)
  simp only [arrow, split, Iso.trans_hom, Iso.tens_hom]
  rw [Hom.assoc, Hom.tens_comp_tens,
    P.Y.cut_nat (fits e s true) (fits e s' true) T, P.X.cut_nat (fits e s false) (fits e s' false) F,
    Hom.tens_comp, ← Hom.assoc, interchange_nat, Hom.assoc]

end

theorem face_empty {α : Type} [IsEmpty α] (f : Face α ℝ) : f = ⊥ :=
  Face.eq_bottom (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (f.card_le.trans (by simp))))

def slotUnit {α : Type} [IsEmpty α] (W : TensorWall ℝ C) (x : PVtx α) :
    W.slot x ≅ₒ C.unit :=
  Iso.trans
    (show W.slot x ≅ₒ W.obj x.width from
      show (W.desk x.face).obj x.width ≅ₒ _ from
      face_empty x.face ▸ (W.rootEnt x.width).symm)
    ((W.reindex (Equiv.equivOfIsEmpty α Empty) (Subsingleton.elim _ 0)).trans W.unit)

@[implicit_reducible] def sys [C.TensorVol] [C.TensorFlat] : DSys M C P.k.toScalars where
  d := P.d
  reg _ := P.reg
  vol _ := P.vol
  split e _ _ _ s := P.split e s
  split_nat e _ _ _ s _ _ _ s' _ _ _ hj ha hb hc := P.split_nat e s s' hj ha.1 hb.1 hc.1
  unit x := ((slotUnit P.Y (side x true)).tens (slotUnit P.X (side x false))).trans C.unit.unitLeft


theorem triangle [C.TensorVol] [C.TensorFlat] (hx : P.X.Triangle) (hy : P.Y.Triangle) :
    P.sys.TriangleEstimate := by
  intro ι _ d y z h _ _ W hw
  have s (a) : (W d).SplitFour a := by
    rw [hw]
    exact Herm.split_diag (fun _ => (4:ℝ)) _
  have hp : (W d).PD := by
    rw [hw]
    exact Herm.pd_diag_iff.mpr fun _ => by norm_num
  let f : Faces ι := ⟨⊥,trivial⟩
  cases d
  · have ht := P.X.triangle_sys hx _ (W false) h (s _) (s _)
    let X := (P.T f).obj (W true)
    refine WallSys.Desk.estimate h (s _) (s _) hp ht (P.F f)
      ((P.d ι).cell f W)
      (fun w t => ((P.d ι).op f (.wall ⟨false,w⟩ t)).range W)
      (fun u => (⊤ : X.Cut) ⊗ₛ u) X.vol
      (Cut.top_tens_top ..) (fun _ _ => Cut.tens_inf ..) (fun _ _ => Cut.tens_sup ..)
      (fun _ => Cut.len_top_tens ..) ?_
    intro w t
    rw [P.op_F _ _ t.prop, GOp.range_both, GOp.range_one_all]
  · have ht := P.Y.triangle_sys hy _ (W true) h (s _) (s _)
    let Y := (P.F f).obj (W false)
    refine WallSys.Desk.estimate h (s _) (s _) hp ht (P.T f)
      ((P.d ι).cell f W)
      (fun w t => ((P.d ι).op f (.wall ⟨true,w⟩ t)).range W)
      (fun u => u ⊗ₛ (⊤ : Y.Cut)) Y.vol
      (Cut.top_tens_top ..) (fun _ _ => Cut.inf_tens ..) (fun _ _ => Cut.sup_tens ..)
      (fun _ => (Cut.len_tens_top ..).trans (mul_comm ..)) ?_
    intro w t
    rw [P.op_T _ _ t.prop, GOp.range_both, GOp.range_one_all]

end OAI.NumberTheory.BSD.C05.Duo

end

/-!
# Coherent padding for old axes

True slot is unchanged, false slot is split. This gives the OldPad
structure by coherence for false-slot splitting and scale coherence.

At the end we assemble and fill the gap.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj Function

namespace OAI.NumberTheory.BSD.C05.Duo

open TensorWall

variable {M : MarkAlg} {C : Stage} [C.Tensor] [C.Strict] (P : Duo M C)

/-! ### Carry along a true slot -/

section

variable {δ : Type} [Finite δ]
  {X X' Y Y' Z Z' : C.Obj}
  {u v u' v' : PVtx δ}

def carry (h : v = u) (s : Z ≅ₒ X ⊗ₒ Y) :
    P.Y.slot v ⊗ₒ Z ≅ₒ (P.Y.slot u ⊗ₒ X) ⊗ₒ Y := by
  subst v
  exact Pads.scaleSplit _ s

abbrev arrowMark (u u' : PVtx δ) (h : u.face ≤ u'.face)
    (p : WallPos δ ℝ) (a : M.Lbl δ) :=
  (P.mark.full h p a).atSlots u u'

theorem carry_nat
    (h : v = u) (h' : v' = u')
    (hu : u.face ≤ u'.face) (hv : v.face ≤ v'.face)
    {p q : WallPos δ ℝ} {a b : M.Lbl δ} (hp : q = p) (ha : b = a)
    (s : Z ≅ₒ X ⊗ₒ Y) (s' : Z' ≅ₒ X' ⊗ₒ Y')
    (x : X ⟶ₒ X') (y : Y ⟶ₒ Y') (z : Z ⟶ₒ Z')
    (sq : s'.hom ∘ₒ z = x ⊗ₕ y ∘ₒ s.hom) :
    (P.carry h' s').hom ∘ₒ P.arrowMark v v' hv q b ⊗ₕ z =
      (P.arrowMark u u' hu p a ⊗ₕ x) ⊗ₕ y ∘ₒ (P.carry h s).hom := by
  subst v v' q b
  exact Pads.scaleSplit_nat _ s s' x y z sq

theorem carry_assoc {w : PVtx δ} (h : v = u) (j : w = v) (k : w = u)
    {A B T : C.Obj}
    (a : A ≅ₒ X ⊗ₒ Y) (b : B ≅ₒ Y ⊗ₒ Z) (l : T ≅ₒ A ⊗ₒ Z) (r : T ≅ₒ X ⊗ₒ B)
    (sq : Coheres a.hom b.hom l.hom r.hom) :
    (Obj.assoc _ _ _).hom ∘ₒ (P.carry h a).hom ⊗ₕ Z.id ∘ₒ (P.carry j l).hom =
      (P.Y.slot u ⊗ₒ X).id ⊗ₕ b.hom ∘ₒ (P.carry k r).hom := by
  cases h
  cases j
  exact Pads.scaleSplit_coherence _ a l r b (Eq.symm sq)

end

variable {b : Type} [Finite b]
    {old : Bool → Type} [∀ d, Finite (old d)] {α β : Type} [Finite α] [Finite β]

section Edge

variable (e : Edge) {x x' : Vertex (DSum old (e.src.axes b α β))} {y y' : PVtx (e.layer.axes b)}
    {z z' : Vertex (DSum old (e.dst.axes b α β))}

theorem oldT (s : (e.oldPad b old α β).VSplit x y z) : side z true = side x true := by
  apply PVtx.ext
  · dsimp only [side]
    rw [s.1, PadEdge.joinFace_true, e.oldPad_left_true, Face.pad_refl]
  · dsimp only [side]
    rw [s.2, PadEdge.joinWidth_true, e.oldPad_left_true, Herm.pad_refl]

theorem oldF (s : (e.oldPad b old α β).VSplit x y z) :
    Fits ((e.oldPad b old α β).equiv false) (side x false) y (side z false) where
  face := congrFun s.1 false
  width := by dsimp only [side]; rw [s.2, PadEdge.joinWidth_false]

variable [C.TensorVol]

def oldSplit (s : (e.oldPad b old α β).VSplit x y z) :
    P.obj z ≅ₒ P.obj x ⊗ₒ P.X.slot y :=
  P.carry (oldT e s) (P.X.cut (oldF e s))

theorem oldNat
    (s : (e.oldPad b old α β).VSplit x y z) (s' : (e.oldPad b old α β).VSplit x' y' z')
    {a d c} (k : (e.oldPad b old α β).LSplit (M := M) a d c)
    (hx : x.face ≤ x'.face) (hy : y.face ≤ y'.face) (hz : z.face ≤ z'.face) :
    (P.oldSplit e s').hom ∘ₒ P.arrow z z' hz c =
      P.arrow x x' hx a ⊗ₕ (P.X.plain hy d.toAdd).atSlots y y' ∘ₒ (P.oldSplit e s).hom := by
  have wall : c.walls true = a.walls true := by
    rw [k, PadEdge.walls_joinLbl_true, e.oldPad_left_true, WallPos.pad_refl]
  have mark : c.mark = a.mark := by
    rw [k, PadEdge.mark_joinLbl, e.oldPad_left_true, MarkAlg.Lbl.pad_refl]
  have mixF : mix ((e.oldPad b old α β).equiv false) (a.walls false) d.toAdd = c.walls false := by
    rw [k, PadEdge.walls_joinLbl_false]
    rfl
  exact P.carry_nat (oldT e s) (oldT e s') (hx true) (hz true) wall mark _ _ _ _ _
    (P.X.cut_nat (oldF e s) (oldF e s')
      (P.X.plain_aligned _ (hx false) hy (hz false) mixF))

end Edge

open Edge

omit [Finite b] [∀ d, Finite (old d)] [Finite α] [Finite β] in
theorem oldAssoc :
    AssocAx ((loMid.oldPad b old α β).equiv false) (.refl (b ⊕ b))
      ((midHi.oldPad b old α β).equiv false) ((loHi.oldPad b old α β).equiv false) := by
  unfold AssocAx
  rw [oldPad_assoc]
  ext ((_|_)|_) <;> rfl

variable [C.TensorVol]

variable (b old α β) in
def oldPads : OldPads P.d (P.X.pad b) old α β where
  split e _ _ _ s := P.oldSplit e s
  naturality e _ _ _ _ _ _ _ _ _ s s' k ha hd hc := P.oldNat e s s' k ha.1 hd.1 hc.1
  assoc s₁ s₂ s₃ s₄ :=
    P.carry_assoc (oldT loMid s₁) (oldT midHi s₂) (oldT loHi s₃) _ _ _ _
      (P.X.cut_assoc (δ := old false ⊕ α ⊕ b) (τ := old false ⊕ α ⊕ b ⊕ b)
        (oldAssoc (old := old) (b := b) (α := α) (β := β))
        (oldF loMid s₁) (fits_pad s₄) (oldF midHi s₂) (oldF loHi s₃))

theorem hasOldPad : HasOldPad P.d (P.X.pad b) :=
  fun old _ α β _ _ => ⟨P.oldPads b old α β⟩

end OAI.NumberTheory.BSD.C05.Duo

namespace OAI.NumberTheory.BSD.C05

public theorem dSysFill : DSysGap where
  exists_sys {M C} _ _ _ _ k X Y hX hY μ :=
    let P : Duo M C := ⟨X,Y,k,μ⟩
    ⟨P.sys, P.triangle hX hY, fun b _ =>
      ⟨X.pad b, X.padOK b, ⟨X.padFrom b⟩, P.hasOldPad⟩⟩

end OAI.NumberTheory.BSD.C05

end
