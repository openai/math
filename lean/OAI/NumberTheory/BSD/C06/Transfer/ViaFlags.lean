module
public import OAI.NumberTheory.BSD.C06.Transfer.Spec
public import OAI.NumberTheory.BSD.C04.Stab.MeetGap
public import OAI.NumberTheory.BSD.Cat.Cyl.API
import OAI.NumberTheory.BSD.C06.Transfer.Bellman.Move
import OAI.NumberTheory.BSD.C06.Transfer.TensorWindow
import OAI.NumberTheory.BSD.C06.Transfer.Structure
import OAI.NumberTheory.BSD.C06.Transfer.TileWall
import OAI.NumberTheory.BSD.C06.Transfer.State.Rectangle
import OAI.NumberTheory.BSD.C04.Wall.Ray
import OAI.NumberTheory.BSD.C04.Herm.Topology
import OAI.NumberTheory.BSD.C04.Wall.Exists
import OAI.NumberTheory.BSD.C05.Sep.Transfer

noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.BSD.Transfer
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj ShaFiniteness.AddSeed C05 C06.Diagonal

variable {C : Stage} [C.Tensor]
  {N : Stage} [N.Tensor] {P : Shape N} {M : P.S.Model C} [M.Monoidal]


local instance coeffMon : (coeffIn P M).Monoidal :=
  inferInstanceAs ((M.pre P.coeffFunctor).toStage.Monoidal)

local instance repMon : (P.rep M).toSMC.Monoidal :=
  inferInstanceAs ((M.toSMC.comp P.genFunctor).Monoidal)

variable (g : Good P M 1)

@[implicit_reducible] def Good.wall : TensorWall ℚ C :=
  g.valid.tensorWall

theorem Good.wall_split (a b : Tile ℚ) :
    g.wall.tileSplit a b =
      (M.mapIso (P.genSplit a b)).trans (M.tensIso (P.gen a) (P.gen b)) := by
  ext; rfl

theorem Good.wall_triangle : g.wall.Triangle :=
  g.triangle (Fin 2) _ (by decide) (Herm.split_diag (fun _ => 4) _) (Herm.split_diag (fun _ => 4) _)

def newK (P : Shape N) (M : P.S.Model C) [M.Monoidal] (k : N.KLin Kalg) : C.KLin Kalg :=
  (coeffIn P M).pushKLin k

theorem newK_scalar (k : N.KLin Kalg) (a : Tile ℚ) (c : Kalg) :
    M.map (P.scalarMap k.toScalars a c) = (newK P M k).map (M.obj (P.gen a)) c := by
  let d := P.gen a
  let b := P.coeffFunctor.obj N.unit
  let u := k.map N.unit c
  have hd :
      (P.factor a N.unit).hom ∘ₚ P.scalarMap k.toScalars a c =
        P.coeffFunctor.map u ⊗ₘₚ P.S.id d ∘ₚ (P.factor a N.unit).hom := by
    have h := P.factor_nat a.id u
    rw [P.gen_id] at h
    exact h
  let i := (M.mapIso (P.factor a N.unit)).trans (M.tensIso b d)
  have he : i.hom ∘ₒ M.map (P.scalarMap k.toScalars a c) =
      M.map (P.coeffFunctor.map u) ⊗ₕ (M.obj d).id ∘ₒ i.hom := by
    unfold i
    rw [Obj.Iso.trans_hom, Model.mapIso_hom, Hom.assoc, ← M.map_comp, hd,
      M.map_comp, ← Hom.assoc, M.tensIso_nat, M.map_id, Hom.assoc]
  have hu : M.map (P.coeffFunctor.map u) = (newK P M k).map (M.obj b) c :=
    (coeffIn P M).linear_pushKLin k N.unit c
  rw [hu, ← (newK P M k).map_tens, ← (newK P M k).comm] at he
  exact Obj.Hom.ext (fun z => i.injective (DFunLike.congr_fun he z))


open TensorWindow

variable {m : MarkAlg} {α : Type} [Finite α] (T : C.Obj)

theorem Good.rhs_wall (p : WallPos α ℚ) (U V) :
    ((P.rep (left M T)).wall α p).run U V =
      T.id ⊗ₕ (g.wall.D p).run U V := by
  change _ = T.id ⊗ₕ ((P.rep M).wall α p).run U V
  by_cases h : U + WallPos.weight p = V
  · rw [TileRep.wall_run _ p h, TileRep.wall_run _ p h]; rfl
  · rw [GOp.off _ (by rw [WallAct.deg]; exact h),
      GOp.off _ (by rw [WallAct.deg]; exact h)]
    simp

theorem left_eta (k : N.KLin Kalg) (U : Herm α ℚ) (c : Kalg) :
    eta P (left M T) k.toScalars U c =
      (newK P M k).map (T ⊗ₒ M.obj (P.gen U.tile)) c := by
  rw [(newK P M k).map_tens', ← newK_scalar]
  rfl

theorem Good.rhs_split (U V : Herm α ℚ) :
    splitIso T g.wall U V = split M T (P.genSplit U.tile V.tile) := by
  unfold splitIso split
  rw [← g.wall_split]
  rfl

private theorem choose_extend {X Y : Type*} (f : X → Y) (hf : Function.Injective f)
    {B : Y → Type*} (V : ∀ y, B y → Prop) (W : ∀ x, B (f x) → Prop)
    (h₁ : ∀ y, ∃ b, V y b) (h₂ : ∀ x, ∃ b, V (f x) b ∧ W x b) :
    ∃ g : ∀ y, B y, (∀ y, V y (g y)) ∧ ∀ x, W x (g (f x)) := by
  have h (y : Y) : ∃ b, V y b ∧ ∀ x (e : y = f x), W x (e ▸ b) := by
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := hy
      obtain ⟨b,hv,hw⟩ := h₂ x
      refine ⟨b,hv,?_⟩
      intro z e
      obtain rfl := hf e
      exact hw
    · obtain ⟨b,hv⟩ := h₁ y
      exact ⟨b,hv,fun x e => False.elim (hy ⟨x,e.symm⟩)⟩
  choose g hg using h
  exact ⟨g,fun y => (hg y).1, fun x => (hg _).2 x rfl⟩

omit [Finite α] in
private theorem block_inj {U V X Y : Herm α ℚ}
    (h : U.block V = X.block Y) : U = X ∧ V = Y :=
  ⟨Herm.ext (fun i j => congrArg (fun A => A.mat (.inl i) (.inl j)) h),
    Herm.ext (fun i j => congrArg (fun A => A.mat (.inr i) (.inr j)) h)⟩

variable [C.TensorFlat]

theorem Good.realize (full : M.SynFull)
    {d : P.S.Obj} (q : (M.obj d).Subquot T)
    (r : RawActs m (InLeft α) (pieces _ T g.wall))
    (hr : SplitGraphs r) :
    ∃ (A : Cell d) (w : A.Window M (left M T)) (b : Move P m α d),
      A.mass M = T.vol ∧ b.graphs w = r := by
  obtain ⟨A,w,hA,hw⟩ := exists_expressive q full
  let f (x : Herm α ℚ × Herm α ℚ × Herm α ℚ) :=
    (x.1.block x.2.2, x.2.1.block x.2.2)
  have hf : Function.Injective f := by
    intro _ _ e
    obtain ⟨e₁,e₃⟩ := block_inj (congrArg Prod.fst e)
    obtain ⟨e₂,_⟩ := block_inj (congrArg Prod.snd e)
    exact Prod.ext e₁ (Prod.ext e₂ e₃)

  let B (y : Herm (α ⊕ α) ℚ × Herm (α ⊕ α) ℚ) :=
    ∀ a : m.Lbl α, y.1 + a.wt.pad (InLeft α) = y.2 →
      Signal d (P.gen y.1.tile) (P.gen y.2.tile)
  refine (fun witness => ?_) (choose_extend f hf (B := B)
    (fun _ s => ∀ a h, w.read (s a h) = r a h)
    (fun x s => ∀ a h, Signal.Split (s a h)
      (P.genSplit x.1.tile x.2.2.tile) (P.genSplit x.2.1.tile x.2.2.tile)) ?_ ?_)
  · obtain ⟨b,hb,hs⟩ := witness
    refine ⟨A,w,⟨fun a {U V} h => b (U,V) a h, fun X Y Z => hs (X,Y,Z)⟩,hA,?_⟩
    funext a U V h
    exact hb (U,V) a h
  · intro y
    exact ⟨fun a h => (w.read_surjective full (r a h)).choose,
      fun a h => (w.read_surjective full (r a h)).choose_spec⟩
  · rintro ⟨U,Y,V⟩
    have pick (a : m.Lbl α) (h : U.block V + a.wt.pad (InLeft α) = Y.block V) :
        ∃ S, Signal.Split S (P.genSplit U.tile V.tile) (P.genSplit Y.tile V.tile) ∧
          w.read S = r a h := by
      obtain ⟨t,ht⟩ := hr U Y V a h
      rw [g.rhs_split, g.rhs_split] at ht
      obtain ⟨S,hs,he⟩ := hw (P.genSplit U.tile V.tile) (P.genSplit Y.tile V.tile) t
      exact ⟨S,hs,congrArg Corr.cut (he.trans ht.symm)⟩
    choose s hs using pick
    exact ⟨s,fun a h => (hs a h).2,fun a h => (hs a h).1⟩

theorem tensor_cheap [N.Rational] [C.TensorVol] [C.Strict] [C.Bounded] [Pass]
    (hm : m.Rich) (hr : Ripe m) (k : N.KLin Kalg) (hs : Sep.Admissible N)
    {D : Calibration P} (h : Regular D M) (ho : M.mass = 1) (full : M.SynFull)
    (spect : ∀ Y : C.Obj, ∃ d, D.Spectator d ∧ Nonempty ((M.obj d).Subquot Y))
    {n : ℕ} (hn : 2 ≤ n) (ts : Finset (Move.Tests m (Fin n))) {ε : ℝ} (he : 0 < ε) :
    ∃ (d : P.S.Obj) (A : Cell d) (r : Move P m (Fin n) d),
      D.Spectator d ∧ 0 < A.mass M ∧
        ∀ t ∈ ts, r.fee k.toScalars M A t < ε * A.mass M := by
  have g : Good P M 1 := ho ▸ h.good
  let E := Env.of C (newK P M k)
  have hs' : Sep.Admissible E.C := by
    have := h.exact
    exact hs.map (D := E.C) (coeffIn P M)
      (fun X => (h.scales.vol_obj X).trans (by rw [ho,one_mul]))
  obtain ⟨Y,W,r,hy,hw,hsp,herr⟩ :=
    Pass.witnesses hm hr E hs' g.wall g.wall_triangle hn ts he
  obtain ⟨d,hd,⟨q⟩⟩ := spect Y
  obtain ⟨A,w,b,ha,hb⟩ := g.realize Y full q r hsp

  have hW : (P.rep (left M Y)).wall (Fin n ⊕ Fin n) = W := by
    refine WallAct.ext (funext (fun p => GOp.ext (by simp) ?_))
    funext U V
    exact (g.rhs_wall Y p U V).trans (hw p U V).symm
  have hη : eta P (left M Y) k.toScalars =
      fun (_ : Herm (Fin n ⊕ Fin n) ℚ) c => E.scalars.map _ c :=
    funext (fun _ => funext (left_eta Y k _))
  refine ⟨d,A,b,hd,ha.symm ▸ hy,?_⟩
  intro t ht
  rw [ha,b.fee_window _ w,hb,defect,hW,hη]
  exact herr t ht

end OAI.NumberTheory.BSD.Transfer

/-! ## Spectator cofinality -/

namespace OAI.NumberTheory.BSD.Transfer.State

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj ShaFiniteness.AddSeed

variable {N : Stage} [N.Tensor] {P : Shape N} {D : Calibration P}


private def Positive (a : Tile ℚ) : Prop :=
  ∃ r, (∀ j, 0 < r j) ∧ a.A = Herm.diag r


variable (x : State D)

private theorem embed_gen (a : Tile ℚ) :
    ∃ (b : Tile ℚ) (f : P.gen a ⟶ₚ P.gen b),
      Positive b ∧ Function.Injective (x.M.map f) := by
  obtain ⟨t,ht,h⟩ := Herm.pd_one.exists_le_smul a.A
  let B : Herm a.ι ℚ := t • 1
  obtain ⟨p,hp⟩ := WallPos.exists_weight (sub_nonneg.mpr h)
  have hwgt : a.A + WallPos.weight p = B := by rw [hp, add_sub_cancel]
  let W := x.reg.valid.sys a.ι
  refine ⟨B.tile, P.genMap (Tile.wall p hwgt), ⟨t • 1, fun j => ?_, ?_⟩, ?_⟩
  · simpa [smul_eq_mul] using ht
  · rw [Herm.diag_smul, Herm.diag_one]; rfl
  · change Function.Injective ((P.rep x.M).map (Tile.wall p hwgt))
    rw [← TileRep.wall_run]
    exact W.mono p (by rw [WallAct.deg]; exact hwgt)

private theorem embed_atom (a : Tile ℚ) (X : N.Obj) :
    ∃ (b : Tile ℚ) (f : P.atom a X ⟶ₚ P.atom b X),
      Positive b ∧ Function.Injective (x.M.map f) := by
  obtain ⟨b,g,hb,hg⟩ := x.embed_gen a
  refine ⟨b, (P.factor b X).symm.hom ∘ₚ P.S.id _ ⊗ₘₚ g ∘ₚ (P.factor a X).hom, hb, ?_⟩
  rw [Model.map_comp, Model.map_comp]
  exact (x.M.mapIso _).injective.comp (((x.reg.left _).injective hg).comp (x.M.mapIso _).injective)


theorem embed (hp : P.Free) (d : P.S.Obj) :
    ∃ (e : P.S.Obj) (f : d ⟶ₚ e),
      D.Spectator e ∧ Function.Injective (x.M.map f) := by
  rcases (vol_nonneg (x.M.obj d)).eq_or_lt with h|h
  · exact ⟨_, 0, .unit, Hom.rk_eq_src.mp (by simp [← h])⟩
  obtain ⟨s⟩ := hp.sheet d
  choose b g hb hg using fun i => x.embed_atom (s.a i) (s.X i)
  obtain ⟨e,⟨q⟩⟩ := hp.hasSum b s.X
  have hf := s.bip.injective_mapHom q x.M g hg
  refine ⟨_, _, ⟨⟨⟨_,_,_,q⟩,hb⟩, ?_⟩, hf⟩
  rw [← Hom.rk_of_injective hf] at h
  have k : 0 < (x.M.obj e).vol := lt_of_lt_of_le h (Hom.rk_le_tgt _)
  rw [x.reg.vol] at k
  exact pos_of_mul_pos_right k x.pos.le


variable {x}

theorem Balanced.flatState (h : x.Balanced) (hp : P.Free) (ho : x.M.mass = 1) :
    x.M.FlatState where
  mass_one := ho
  scale {d A L} w := by
    obtain ⟨e,f,he,hf⟩ := x.embed hp d
    let v := w.map f (fun z => (x.reg.right z).injective hf)
    obtain ⟨t,_⟩ := ((A.map f).window x.M).exists_iso v
    rw [← w.vol_unit, v.vol_unit]
    exact (h he (A.map f)).iso t

theorem Rich.spectator (h : x.Rich) (hp : P.Free) (Y : x.C.Obj) :
    ∃ e, D.Spectator e ∧ Nonempty ((x.M.obj e).Subquot Y) := by
  obtain ⟨d,U,V,_,⟨i⟩⟩ := h.generates Y
  obtain ⟨e,f,he,hf⟩ := x.embed hp d
  exact ⟨e, he, ⟨(Subquot.mono _ hf).trans ((Subquot.interval U V).trans (.iso i))⟩⟩

end OAI.NumberTheory.BSD.Transfer.State

namespace OAI.NumberTheory.BSD.Transfer

public theorem viaFlags [WallMeetGap] [Cylinders] [C06.Diagonal.Pass] : ViaFlags := by
  apply of_cheap
  intro m hm hr B hs P hp n hn ts D x rich bal ε he
  obtain ⟨cyl⟩ := (bal.flatState hp rich.one).exists_cyl rich.full
  obtain ⟨t,g,hf,hv,_⟩ := cyl.reconstruct rich.generates
  exact tensor_cheap hm hr B.k hs x.reg rich.one rich.full (rich.spectator hp) hn ts he

end OAI.NumberTheory.BSD.Transfer
