module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Recall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Kron
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.OpRight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Spool.SpoolPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SquarePt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SquareHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Hard precision weave comparison

Render product comparisons through hard-only slot restriction by cancelling
high. Then, via a one-pin weave and another high cancellation, match hard
one-pin operations whenever their matrices match. In gauges this gives
corresponding compatibility of real matrices.

For single transactions compare `SunStep`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits Filter SharedCat P2

namespace P2.Stack

universe h
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {P Q R P' Q' R' : Type*}
  [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Category.{h} P'] [Category.{h} Q'] [Category.{h} R']
  [Preadditive P] [Preadditive Q] [Preadditive R]
  [Preadditive P'] [Preadditive Q'] [Preadditive R']
variable {A B C : Type}
  [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
  [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
  [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C] [IsDirectedOrder C]
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K C V}

variable {X X' X'' : Sh I T (Obj P)} {Y Y' Y'' : Sh J U (Obj Q)} {Z Z' Z'' : Sh K V (Obj R)}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'} [i.Additive] [j.Additive] [k.Additive]
variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'} {φ : TMap₂ T U V}
variable {p : Stack μ.day φ X Y Z} {q : Stack μ.day φ X' Y' Z'} {w : Stack μ.day φ X'' Y'' Z''}
variable {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
variable {f' : X' ⟶ X''} {g' : Y' ⟶ Y''} {h' : Z' ⟶ Z''}
variable (rl : ∀ x, (φ.left x).Rays s t) (rr : ∀ y, (φ.right y).Rays r t)

lemma NatRel.render (sq : μ.Compare ν i j k)
    (x : IsPMat r X) (y : IsPMat s Y) (z : IsPMat t Z)
    (x' : IsPMat r X') (y' : IsPMat s Y') (z' : IsPMat t Z')
    (a : p.NatRel q f g h) :
    (p.render x y z rl rr sq).NatRel (q.render x' y' z' rl rr sq)
      ((Sh.push (Obj.change i)).map f) ((Sh.push (Obj.change j)).map g)
      ((Sh.push (Obj.change k)).map h) :=
  (square_rebase ..).natRel (square_rebase ..) a
    (Txn.natRel_push _ _) (Txn.natRel_push _ _) (Txn.natRel_push _ _)

lemma NatRel.compose (a : p.NatRel q f g h) (b : q.NatRel w f' g' h') :
    p.NatRel w (f ≫ f') (g ≫ g') (h ≫ h') := by
  intro d e
  simp only [Γmap_comp, NatTrans.comp_app]
  rw [← μ.day.comp_map_assoc, b.comm, a.comm_assoc]

include rl rr in
omit [IsOrderedAddMonoid A] [IsOrderedAddMonoid B] [IsOrderedAddMonoid C] [IsDirectedOrder C] in
lemma NatRel.unwind (x : IsPMat r X') (y : IsPMat s Y') (z : IsPMat t Z'')
    (hf : r.Surges f) (hg : s.Surges g)
    (a : p.NatRel q f g h) (b : p.NatRel w (f ≫ f') (g ≫ g') (h ≫ h')) :
    q.NatRel w f' g' h' := by
  apply natRel_high rl rr z.toIsWeak
  filter_upwards [x.repr_high,hf] with d hd fd
  filter_upwards [y.repr_high,hg] with e he ge
  have := Obj.splitEpi hd ((Γmap f).app d)
  have := Obj.splitEpi he ((Γmap g).app e)
  have := μ.day.map_isSplitEpi ((Γmap f).app d) ((Γmap g).app e)
  rw [← cancel_epi (μ.day.map ((Γmap f).app d) ((Γmap g).app e)),
    μ.day.comp_map_assoc, a.comm_assoc]
  simpa only [Γmap_comp,NatTrans.comp_app] using b.comm d e

end P2.Stack

namespace P4.WX.Limb

variable {C : Context} {W : WX C} {L M : W.Limb}

/-- A rational weft on trays. -/
abbrev Sheen (L M : W.Limb) (ps qs rs) (x y z) :=
  L.QWeft M (.rat _) (L.wx.shelf ps x) (M.wx.shelf qs y) (W.shelf rs z)

namespace QWeft

section
variable {X : L.wx.Tray} {Y : M.wx.Tray} {Z : W.Tray} {g : Glass C.R}
variable (w : L.QWeft M g X Y Z)

private lemma more_square (k : g.Over) :
    w.stack.Square (w.more k).stack (X.moreSlot g k) (Y.moreSlot g k)
      (Z.moreSlot g k) (Spool.kcmp w.apart k).day :=
  Stack.square_pt (L.raysLeft M) (L.raysRight M) (w.more k).final_blank.pm.toIsWeak
    w.left_blank.pm.spannedHigh w.right_blank.pm.spannedHigh
    (Spool.kcmp_pointed w.apart k).day (w.pt_more k)

end

variable (N : W.α → ℝ)
variable {ps ps' : List (Cut L.wx.T)} {qs qs' : List (Cut M.wx.T)} {rs rs' : List (Cut W.T)}
variable {x x' : W.α → Wrd L.I} {y y' : W.α → Wrd M.I} {z z' : W.α → Wrd W.I}
variable (w : L.Sheen M ps qs rs x y z)

/-- External product weft realized at precision. -/
abbrev sheen :
    Stack (w.apart.tensorPrec N).day (L.joinMap M)
      (L.wx.stone N ps x) (M.wx.stone N qs y) (W.stone N rs z) :=
  w.apart.stackPrec N w.stack w.left_blank.pm w.right_blank.pm w.final_blank.pm

private lemma render_rat (h : L.Apart M)
    {X X' : L.wx.RatSh} {Y Y' : M.wx.RatSh} {Z Z' : W.RatSh}
    {p : Stack (h.tensorG (.rat _)).day (L.joinMap M) X Y Z}
    {q : Stack (h.tensorG (.rat _)).day (L.joinMap M) X' Y' Z'}
    {a : IsPMat L.wx.rays X} {b : IsPMat M.wx.rays Y} {c : IsPMat W.rays Z}
    {a' : IsPMat L.wx.rays X'} {b' : IsPMat M.wx.rays Y'} {c' : IsPMat W.rays Z'}
    {i j k} (r : p.NatRel q i j k) :
    (h.stackPrec N p a b c).NatRel (h.stackPrec N q a' b' c')
      ((L.wx.shPrec N).map i) ((M.wx.shPrec N).map j) ((W.shPrec N).map k) :=
  (r.render (L.raysLeft M) (L.raysRight M) h.toArchCompare a b c a' b' c').render
    (L.raysLeft M) (L.raysRight M) (h.mistCompare N)
    (L.wx.pm_shArch a) (M.wx.pm_shArch b) (W.pm_shArch c)
    (L.wx.pm_shArch a') (M.wx.pm_shArch b') (W.pm_shArch c')

lemma sheen_nat (v : L.Sheen M ps' qs' rs' x' y' z')
    {i j k} (r : w.stack.NatRel v.stack i j k) :
    (w.sheen N).NatRel (v.sheen N)
      ((L.wx.shPrec N).map i) ((M.wx.shPrec N).map j) ((W.shPrec N).map k) :=
  render_rat N w.apart r

lemma sheen_π (u : L.Weft M x y z) (h : w.toWeft = u) :
    (w.apart.stackPrec N (u.stack (.rat _))
      w.left_blank.ambient w.right_blank.ambient w.final_blank.ambient).NatRel (w.sheen N)
      (L.wx.stoneπ N ps x) (M.wx.stoneπ N qs y) (W.stoneπ N rs z) := by
  subst u
  exact render_rat N w.apart w.natRel_π

lemma sheen_edge (v : L.Sheen M ps' qs' rs' x y z) (h : w.toWeft = v.toWeft)
    (a : L.wx.Chisel N ps ps') (b : M.wx.Chisel N qs qs') (c : W.Chisel N rs rs') :
    (w.sheen N).NatRel (v.sheen N)
      (a.edge w.left) (b.edge w.right) (c.edge w.final) := by
  refine (w.sheen_π N _ h).unwind (L.raysLeft M) (L.raysRight M)
    (w.left_blank.pmPrec N) (w.right_blank.pmPrec N) (v.final_blank.pmPrec N)
    (stoneπ_surges w.left_blank) (stoneπ_surges w.right_blank) ?_
  rw [Chisel.stoneπ_edge, Chisel.stoneπ_edge, Chisel.stoneπ_edge]
  exact v.sheen_π N _ rfl

section
variable {N}
variable {s t : List (Cut W.T)}

local notation "AQ" => Glass.rat C.R

private def hangs (a : W.Chisel N s t) (hz : W.Valid z) (hz' : W.Valid z')
    (i : (W.shelf s z).slot ⟶ (W.shelf s z').slot)
    (j : W.stone N t z ⟶ W.stone N t z') : Prop :=
  ∃ k, ((W.shelf s z).pushSlot AQ).NatRel ((W.shelf s z').pushSlot AQ) i k ∧
    a.edge hz ≫ j = (W.shPrec N).map k ≫ a.edge hz'

private lemma hangs_id (a : W.Chisel N s t) (hz : W.Valid z) :
    hangs a hz hz (𝟙 _) (𝟙 _) := by
  refine ⟨𝟙 _, fun _ => ?_, by simp⟩
  simp

private lemma hangs_ink {r} {f : W.SunInk r z z'} (h : f.Good) (g : W.Gnomon N t r)
    (hz : W.Valid z) (hz' : W.Valid z') :
    hangs g.chisel hz hz'
      (W.station.eval0 (g.gate.cuts W.dial) (f.op g.t)) (f.arrow N t) :=
  ⟨_, W.rel_evalG0 AQ _ _, h.edge_from g⟩

end

private lemma via_hangs (v : L.Sheen M ps qs rs x' y' z')
    (u : L.QWeft M (.clear _) (L.wx.shelf ps' x) (M.wx.shelf qs' y) (W.shelf rs' z))
    (t : L.QWeft M (.clear _) (L.wx.shelf ps' x') (M.wx.shelf qs' y') (W.shelf rs' z'))
    (hu : u.toWeft = w.toWeft) (ht : t.toWeft = v.toWeft)
    {a : L.wx.Chisel N ps' ps} {b : M.wx.Chisel N qs' qs} {c : W.Chisel N rs' rs}
    {i j k} (r : u.stack.NatRel t.stack i j k)
    {i' j' k'}
    (hi : hangs a u.left t.left i i') (hj : hangs b u.right t.right j j')
    (hk : hangs c u.final t.final k k') :
    (w.sheen N).NatRel (v.sheen N) i' j' k' := by
  obtain ⟨_,r₁,e₁⟩ := hi
  obtain ⟨_,r₂,e₂⟩ := hj
  obtain ⟨_,r₃,e₃⟩ := hk
  let g := Glass.rat C.R
  refine ((u.more g).sheen_edge N w hu a b c).unwind (L.raysLeft M) (L.raysRight M)
    (w.left_blank.pmPrec N) (w.right_blank.pmPrec N) (v.final_blank.pmPrec N)
    (a.surge w.left_blank) (b.surge w.right_blank) ?_
  rw [e₁, e₂, e₃]
  exact ((u.more g).sheen_nat N (t.more g)
    ((u.more_square g).natRel (t.more_square g) r r₁ r₂ r₃)).compose
    ((t.more g).sheen_edge N v ht a b c)

open scoped Kronecker
variable {r : L.I}

private abbrev leftPin (t : L.wx.SunSpan) (r : L.I) :
    L.QWeft M (.clear _)
      (L.wx.shelf ((Gate.arch r t).cuts L.wx.dial) x)
      (M.wx.shelf [] y)
      (W.shelf ((Gate.arch (L.e r) (L.step.sunMove t)).cuts W.dial) z) where
  toWeft := w.toWeft
  left_blank := (gate_slot (Gate.wf_arch ..) w.left).wxBlank
  right_blank := .nil w.right _
  final_blank := (gate_slot (Gate.wf_arch ..) w.final).wxBlank
  cuts s := by
    change s ∈ [W.sunCut (L.step.e r) (L.step.sunMove t)] ↔
      s ∈ [L.step.tm.cut (L.wx.sunCut r t)] ∨ s ∈ []
    rw [L.step.sunMatch]
    simp

lemma sheen_ink (v : L.Sheen M ps qs rs x' y z')
    (long : L.step.Horizon N N ps rs r)
    {f : L.wx.SunInk r x x'} {g : W.SunInk (L.e r) z z'}
    (hf : f.Good) (hg : g.Good)
    (m : ∀ i p ℓ,
      (g.mat i p ℓ).submatrix (v.pair i) (w.pair i) = f.mat i p (ℓ ∘ L.e) ⊗ₖ 1) :
    (w.sheen N).NatRel (v.sheen N) (f.arrow N ps) (𝟙 _) (g.arrow N rs) ∧
    (w.swap.sheen N).NatRel (v.swap.sheen N) (𝟙 _) (f.arrow N ps) (g.arrow N rs) := by
  obtain ⟨t,a,c⟩ := long
  have m' := (w.leftPin t r).natRel (v.leftPin t r)
    (.of_works _ _ (hf.works t) (hg.works (L.step.sunMove t)) (fun _ => rfl) (by
      rw [← hf.matrix t, ← hg.matrix (L.step.sunMove t)] at m
      exact fun i p ℓ _ => m i p ℓ))
    (hf.works t).has (hg.works (L.step.sunMove t)).has (M.wx.station.slotNil w.right)
  have i := hangs_ink hf ⟨_,a⟩ w.left v.left
  have j := hangs_id (Chisel.nil M.wx N qs) w.right
  have k := hangs_ink hg ⟨_,c⟩ w.final v.final
  exact ⟨w.via_hangs N v _ _ rfl rfl m' i j k,
    w.swap.via_hangs N v.swap _ _ rfl rfl ((natRel_swap _ _).mpr m') j i k⟩

/-! ## Through gauges -/

variable {d : L.wx.T} {e : M.wx.T}
variable {A A' : L.wx.vpG (.rat _)} {B B' : M.wx.vpG (.rat _)}

abbrev inlay (a : L.wx.Gem ps x d A) (b : M.wx.Gem qs y e B) :
    W.Gem rs z (L.joinMap M d e) ((w.apart.tensorG (.rat _)).obj A B) :=
  a.viaStack w.stack b

lemma sheen_inlay (a : L.wx.Gem ps x d A) (b : M.wx.Gem qs y e B) :
    (w.sheen N).repIso (polish (W := L.wx) N a) (polish (W := M.wx) N b) (polish N (w.inlay a b)) =
      (w.apart.toPrecCompare N).app A B := by
  refine (w.apart.repIso_stackPrec N w.stack _ _ _ a b (w.inlay a b)).trans ?_
  simp [inlay]

lemma shine (v : L.Sheen M ps' qs' rs' x' y' z')
    {a : L.wx.Gem ps x d A} {b : M.wx.Gem qs y e B}
    {a' : L.wx.Gem ps' x' d A'} {b' : M.wx.Gem qs' y' e B'}
    {i j k} (h : (w.sheen N).NatRel (v.sheen N) i j k)
    {f g} (hi : Shine (W := L.wx) N a a' i f) (hj : Shine (W := M.wx) N b b' j g) :
    Shine N (w.inlay a b) (v.inlay a' b') k (w.apart.tensorReal f g) := by
  apply Gleam.of_send
  have m := (w.sheen N).repIso_sq
    (polish (W := L.wx) N a) (polish (W := M.wx) N b) (polish N (w.inlay a b))
    (v.sheen N) (polish (W := L.wx) N a') (polish (W := M.wx) N b')
    (polish N (v.inlay a' b')) (h.comm d e)
  rw [sheen_inlay, sheen_inlay, hi.send, hj.send] at m
  exact (cancel_epi ((w.apart.toPrecCompare N).app A B).hom).mp
    (m.symm.trans (w.apart.portray_tensor N f g))

end QWeft

section
variable {A A' A'' : L.wx.vpG (.rat _)} {B B' B'' : M.wx.vpG (.rat _)}
variable (h : L.Apart M)

lemma Apart.tensorReal_id :
    h.tensorReal (𝟙 (L.wx.toReal.obj A)) (𝟙 (M.wx.toReal.obj B)) = 𝟙 _ := by
  simp [tensorReal]

lemma Apart.tensorReal_comp (f : L.wx.RayHom A A') (f' : L.wx.RayHom A' A'')
    (g : M.wx.RayHom B B') (g' : M.wx.RayHom B' B'') :
    h.tensorReal f g ≫ h.tensorReal f' g' = h.tensorReal (f ≫ f') (g ≫ g') := by
  simp only [tensorReal, Category.assoc, Iso.hom_inv_id_assoc, BiAdd.comp_map_assoc]

end
end Limb

namespace Glint

variable {C : Context} {W : WX C}
variable {ps qs rs : List (Cut W.zoom.T)} {x y z : W.zoom.α → Wrd W.zoom.I} {d : W.zoom.T}
variable {A B D : W.vpG (.rat _)}
variable {a : W.Treble d ps x A} {b : W.Treble d qs y B} {c : W.Treble d rs z D}

lemma sub {i j : W.Chord ps qs x y} {f g : W.RayHom A B}
    (hi : Glint a b i f) (hj : Glint a b j g) :
    Glint a b (i - j) (f - g) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hi.add hj.neg

/-- To get a real reading of `j`, it suffices to have one after
precomposition by a hard arrow whose own reading is split epic. -/
lemma strip {i : W.Chord ps qs x y} {j : W.Chord qs rs y z}
    {f : W.RayHom A B} {s : W.RayHom B A} {g : W.RayHom A D}
    (hi : Glint a b i f) (e : s ≫ f = 𝟙 _) (h : Glint a c (i ≫ j) g) :
    Glint b c j (s ≫ g) := by
  apply Gleam.of_send
  have m := h.gleam.send
  rw [Γmap_comp, NatTrans.comp_app, RepBy.send_comp _ (polish W.resonance b),
    hi.gleam.send] at m
  rw [Step.pullReal_comp, portray_comp, ← m, ← Category.assoc, ← portray_comp,
    ← Step.pullReal_comp, e]
  erw [portray_id, Category.id_comp]

end Glint

lemma Shine.id {C : Context} {W : WX C} {N : W.α → ℝ}
    {ps x d A} {a : W.Gem ps x d A} :
    Shine N a a (𝟙 _) (𝟙 _) := by
  rw [Shine, Γmap_id, NatTrans.id_app]
  exact Gleam.id

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
