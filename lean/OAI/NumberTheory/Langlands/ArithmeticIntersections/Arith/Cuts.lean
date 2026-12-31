module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator.SpectatorAPI
public import OAI.NumberTheory.Langlands.WireSys.RankHom
public import OAI.NumberTheory.Langlands.WireSys.Spectate
public import OAI.NumberTheory.Langlands.WireSys.Sub
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormStructure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror.Retrieve
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.WireSys.Image
import OAI.NumberTheory.Langlands.WireSys.MetricClosure

/-!
# Paper 1 exact cut descent via replica retention
-/

@[expose] public section
noncomputable section

/-!
## Separating two placements of a spectator

For exact descent. For a wire system W and rank-one spectator H,
write S for W with spectator prepended. S embeds in the doubly
spectating system in two ways: outer copy acts or inner copy acts.
Their equalizer is the subsystem of replica cuts.

On the product wire XY, evaluate these cuts against the
reordering H(H(XY)) → (HX)(HY). On cylinders from X, this is
just cylindering on the left; on cylinders from Y likewise
on the right. Indeed, in the former case use the outer
placement, in the latter use inner. This is the algebraic
reason we can "give each factor its own spectator", so that
convolution on actual bundles applies.

The squares are valid generally (no pricing or independence).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

open scoped Ac

variable {C : Ac} [Tensor C]

section PP
variable {P : PP C} (T : TensorPP P.toRawPP) {X Y H : C}

private theorem reassoc (A B : C) (p : P.pred X) :
    P.map (tAssoc A B X).inv (T.lcyl A (T.lcyl B p)) = T.lcyl (A ⊗ₒ B) p := by
  rw [show T.lcyl B p = P.map _ _ from rfl, T.lcyl_map, T.lcyl_cyl_eq, TensorPP.cyl12,
    TensorPP.lcyl, T.cyl_map]
  rw [← P.map_seq (tAssoc ..).hom, ← P.map_seq (_ ▷ₐ _), ← tHexagon,
    P.map_seq, T.cyl_assoc, P.map_seq, P.map_inv_hom]
  rfl

def rotate (H X Y : C) : IsoA (H ⊗ₒ X ⊗ₒ Y) (X ⊗ₒ H ⊗ₒ Y) :=
  ((IsoA.refl H).tensor (tBraid Y X).symm).trans
    ((tAssoc H Y X).symm.trans (tBraid (H ⊗ₒ Y) X))

private theorem rot_cyl (H Y : C) (p : P.pred X) :
    P.map (rotate H X Y).hom (T.lcyl H (T.cyl Y p)) = T.cyl (H ⊗ₒ Y) p := by
  have h : P.map (tBraid Y X).inv (T.cyl Y p) = T.lcyl Y p := by
    rw [← T.braid_lcyl Y p, P.map_inv_hom]
  unfold rotate
  change P.map ((H ◁ₐ (tBraid Y X).inv) ≫ₐ
      (tAssoc H Y X).inv ≫ₐ _) _ = _
  rw [P.map_seq, ← T.lcyl_map, h, P.map_seq, reassoc T]
  exact T.braid_lcyl _ _

theorem rot_spec (X : C) (q : P.pred (H ⊗ₒ Y)) :
    P.map (rotate H X Y).hom ((T.spectate H).lcyl X q) = T.lcyl X q := by
  let e := (IsoA.refl H).tensor (tBraid Y X)
  change P.map (e.inv ≫ₐ (tAssoc H Y X).inv ≫ₐ (tBraid _ _).hom)
    (P.map e.hom (P.map (tAssoc H Y X).hom (T.cyl X q))) = _
  rw [P.map_seq, P.map_inv_hom, P.map_seq, P.map_inv_hom]
  rfl

def separate (H X Y : C) : IsoA (H ⊗ₒ H ⊗ₒ X ⊗ₒ Y) ((H ⊗ₒ X) ⊗ₒ H ⊗ₒ Y) :=
  ((IsoA.refl H).tensor (rotate H X Y)).trans (tAssoc H X _).symm

theorem separate_left (Y : C) (p : P.pred (H ⊗ₒ X)) :
    P.map (separate H X Y).hom ((T.spectate H).lcyl H ((T.spectate H).cyl Y p)) =
    T.cyl (H ⊗ₒ Y) p := by
  let P' : PP C := P.pull (tLeft H)
  change P.map ((H ◁ₐ _) ≫ₐ (tAssoc H X _).inv) _ = _
  rw [P.map_seq]
  change P.map _ (P'.map _ _) = _
  rw [rot_cyl]
  exact P.map_inv_hom _ _

theorem separate_right (X : C) (q : P.pred (H ⊗ₒ Y)) :
    P.map (separate H X Y).hom (T.lcyl H ((T.spectate H).lcyl X q)) =
    T.lcyl (H ⊗ₒ X) q := by
  change P.map ((H ◁ₐ (rotate H X Y).hom) ≫ₐ (tAssoc H X _).inv) _ = _
  rw [P.map_seq, ← T.lcyl_map, rot_spec, reassoc]

end PP

variable {W V : WireSys C}

def equalizer (f g : W.Emb V) : W.Sub where
  mem p := f p = g p
  top := f.app_top.trans g.app_top.symm
  bot := f.app_bot.trans g.app_bot.symm
  sup := by
    intro X p q hp hq
    rw [f.app_sup, g.app_sup, hp, hq]
  inf := by
    intro X p q hp hq
    rw [f.app_inf, g.app_inf, hp, hq]
  map := by
    intro X Y a p hp
    rw [f.app_map, g.app_map, hp]
  pre := by
    intro X Y a p hp
    rw [f.app_pre, g.app_pre, hp]
  cyl := by
    intro Y X p hp
    rw [f.app_cyl, g.app_cyl, hp]

def under (f : W.Emb V) (H : C) (h : W.mass H = 1) :
    (W.spectate H h).Emb (V.spectate H ((f.mass_eq H).symm.trans h)) where
  toHom := f.toHom.pull (tLeft H)
  app_cyl Y X p := by
    change W.pred (H ⊗ₒ X) at p
    change f (W.ten.cyl12 Y p) = V.ten.cyl12 Y (f p)
    rw [TensorPP.cyl12, TensorPP.cyl12, f.app_map, f.app_cyl]
  rk_app p := f.rk_app p

theorem complete [W.Complete] (f g : W.Emb V) : (equalizer f g).sys.Complete :=
  WireSys.Sub.MetricClosed.complete (fun _ => isClosed_eq f.isometry.continuous g.isometry.continuous)

variable (W) (H : C) (h : W.mass H = 1)

abbrev double :=
  (W.spectate H h).spectate H ((W.mass_spectate ..).trans h)

/-- Placement on outer (leftmost) copy of H. -/
def outer : (W.spectate H h).Emb (double W H h) :=
  (W.spectate H h).spectateEmb H _

/-- Placement on inner (second) copy of H. -/
def inner : (W.spectate H h).Emb (double W H h) :=
  under (W.spectateEmb H h) H h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

/-!
## Retaining the replica-equal cuts

These form a subsystem satisfying full pricing with retained profits,
by modeling on the original wire with one and two spectators.
Using `ModelAPI` this gives cut descent in an arithmetic extension.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator

open Mirror Elim
open scoped Ac

variable {R : Arith} (H : Spectator R)
local notation "O" => R.wireSys
local notation "I" => TFun.id R.B
local notation "G" => TFun.seq I R.genT

/-- Replica condition (left spectator). The two ways to place
on H(HX) give the same cut. -/
def Same {X : R.G} (p : Sb (H.obj.gen ⊗ₒ X)) : Prop :=
  outer O _ H.mass (X := X) p = inner O _ H.mass (X := X) p

/-- Subsystem of equalizers, here pulled back to bundle wires. -/
def retained : (H.wire I).Sub :=
  equalizer ((outer O _ H.mass).pull G) ((inner O _ H.mass).pull G)

theorem mem {A : R.B} (p : (H.wire I).pred A) : H.retained.mem p ↔ H.Same p := Iff.rfl

instance [Coherent R] : H.retained.sys.Complete :=
  complete _ _

theorem c₁ (A B : R.B) (p : (H.wire I).pred A) :
    (H.wire I).ten.cyl B p = (R.wireSys.spectate _ H.mass).ten.cyl (R.gen B) p := by
  rw [wire_cyl]
  change R.wireSys.toPP.map (_ ◁ₐ R.gen.map (aid _)) _ = _
  rw [AF.map_aid, tMap_aid, R.wireSys.toPP.map_aid]
  rfl

theorem c₂ (A B : R.B) (q : (H.wire I).pred B) :
    (H.wire I).ten.lcyl A q = (R.wireSys.spectate _ H.mass).ten.lcyl (R.gen A) q := by
  rw [wire_lcyl]
  change R.wireSys.toPP.map (_ ◁ₐ R.gen.map (aid _)) _ = _
  rw [AF.map_aid, tMap_aid, R.wireSys.toPP.map_aid]
  rfl

private theorem rot (A B C : R.B) :
    R.gen.iso (rotate A B C) = rotate (R.gen A) (R.gen B) (R.gen C) := by
  apply IsoA.ext
  change R.gen.map (aid A ⊗ₐ (tBraid C B).inv ≫ₐ
    (tAssoc _ _ _).inv ≫ₐ (tBraid _ _).hom) = _
  rw [AF.map_seq, R.gen_map_tMap, AF.map_aid, R.gen_map_tBraid_inv,
    AF.map_seq, R.gen_map_tAssoc_inv, R.gen_map_tBraid_hom]
  rfl

private theorem sep (A B C : R.B) :
    R.gen.iso (separate A B C) = separate (R.gen A) (R.gen B) (R.gen C) := by
  apply IsoA.ext
  have h : R.gen.map (rotate A B C).hom = _ := congrArg IsoA.hom (rot A B C)
  change R.gen.map (aid A ⊗ₐ (rotate A B C).hom ≫ₐ (tAssoc _ _ _).inv) = _
  rw [AF.map_seq, R.gen_map_tMap, AF.map_aid, h, R.gen_map_tAssoc_inv]
  rfl

local notation "hit" => Bundle.tensor H.obj
local notation "b" => H.obj.inB

variable [Full R] [Input R]

private def path {A B : R.B} (e : IsoA A B) :
    Panel (R.asBundle A).degree (R.asBundle B).degree :=
  via (R.gen.iso e) (R.reframe_gen_iso e)

omit [Input R] in
private theorem pathSharp {A B : R.B} (e : IsoA A B) : (path e).Sharp :=
  sharp_via _ _

private def twice (A : R.B) :
    Panel (hit A).degree (hit (hit A)).degree :=
  (pad (hit A) H.neutral H.rank).trans (path (tBraid (b ⊗ₒ A) b))

private theorem twiceSharp (A : R.B) : (twice H A).Sharp :=
  (sharp_pad _ _ _).trans (pathSharp _)

private def twice' (A : R.B) :
    Panel (hit A).degree (hit (hit A)).degree :=
  (twice H A).trans (path (rotate b b A).symm)

private theorem twiceSharp' (A : R.B) : (twice' H A).Sharp :=
  (twiceSharp H A).trans (pathSharp _)

private theorem inner_emb (A : R.B) (p : (hit A).Cut) :
    (twice H A).emb p = inner O _ H.mass (X := R.gen A) p := by
  change (R.gen.iso (tBraid (b ⊗ₒ A) b)).hom.push _ = _
  rw [R.gen_iso_tBraid]
  rfl

private theorem outer_emb (A : R.B) (p : (hit A).Cut) :
    (twice' H A).emb p = outer O _ H.mass (X := R.gen A) p := by
  change R.wireSys.toPP.map (R.gen.iso (rotate b b A)).inv ((twice H A).emb p) = _
  erw [rot, inner_emb]
  let y := outer O _ H.mass (X := R.gen A) p
  let e := rotate (R.gen b) (R.gen b) (R.gen A)
  have h : R.wireSys.toPP.map e.hom y = inner O _ H.mass (X := R.gen A) p :=
    rot_spec R.wireSys.ten (H := R.gen b) (Y := R.gen A) (R.gen b) p
  rw [← h]
  exact R.wireSys.toPP.map_inv_hom _ _

section

variable [PriceAPI]

private abbrev P := (H.price I).restrict H.retained.incl

private def single {A : R.B} (x : (Symbols.trivial R.B).sym A) :
    Panel ((P H).degree x) (hit A).degree where
  emb := H.retained.incl.rankHom A
  scale := rfl
  cost _ := rfl

private theorem singleSharp {A : R.B} (x : (Symbols.trivial R.B).sym A) :
    (single H x).Sharp := by
  apply Panel.sharp_of_eq _ (twiceSharp' H A) (twiceSharp H A)
  intro p
  rw [inner_emb, outer_emb]
  change _ ↔ H.retained.mem (X := A) p
  exact ⟨by rintro ⟨q,rfl⟩; exact H.retained.incl_mem q, fun h => ⟨⟨_,h⟩,rfl⟩⟩

/-- Full pricing in the retained system. -/
theorem fullPricing : ((H.price I).restrict H.retained.incl).Full := by
  apply Mirror.full (R := R)
  intro A B x y
  refine ⟨{
    A := hit A
    B := hit B
    left := single H x
    right := single H y
    prod := ((single H _).trans (twice H (A ⊗ₒ B))).trans (path (separate b A B))
    sharpL := singleSharp H _
    sharpR := singleSharp H _
    sqL := ?_
    sqR := ?_
  }⟩
  · intro p
    let y := H.retained.sys.ten.cyl B p
    change R.wireSys.toPP.map (R.gen.iso (separate b A B)).hom
      ((twice H _).emb (H.retained.incl y)) = _
    erw [sep, inner_emb]
    have h := (H.mem _).mp (H.retained.incl_mem y)
    erw [← h]
    erw [show y = H.retained.sys.ten.cyl B p from rfl, H.retained.incl.app_cyl, H.c₁]
    exact separate_left R.wireSys.ten (H := R.gen b) (X := R.gen A)
      (R.gen B) (H.retained.incl p)
  · intro q
    change R.wireSys.toPP.map (R.gen.iso (separate b A B)).hom ((twice H _).emb
      (H.retained.incl (H.retained.sys.ten.lcyl A q))) =
        (tLeft (R.gen b ⊗ₒ R.gen A)).sub (H.retained.incl q)
    erw [sep, inner_emb, H.retained.incl.app_lcyl, H.c₂, ← TensorPP.ofCategory_lcyl]
    exact separate_right R.wireSys.ten (H := R.gen b) (Y := R.gen B)
      (R.gen A) (H.retained.incl q)

end

omit [Full R] [Input R] in
private theorem left_formula {S : Arith} (m : Map R S)
    (X Y : R.B) (p : (S.wireOver m.bundleT).pred Y) :
    (S.wireOver m.bundleT).ten.lcyl X p =
      (m.tg.mul (R.gen X) (R.gen Y)).hom.push ((tLeft (m.g (R.gen X))).sub p) := by
  have h : ((m.bundleT.seq S.genT).mul X Y).hom =
      (m.tg.mul (R.gen X) (R.gen Y)).hom := (Mor.aid_seq _).trans (m.mul_hom X Y)
  erw [S.wireSys.pull_lcyl (m.bundleT.seq S.genT) X p, h]
  exact congrArg _ (TensorPP.ofCategory_lcyl S.G (m.g (R.gen X)) (Y := m.g (R.gen Y)) p)

/-- Exact descent through H, after passing to an arithmetic extension.
Here we specialize to a single cut to return. -/
theorem exists_solution [PriceAPI] [ModelAPI] [Trimmed R]
    (v : ℕ → R.Place) (hv : Pairwise fun i j => (v i).Coprime (v j))
    (A : R.Bundle) (p : (hit A).Cut) (hp : H.Same p) :
    ∃ (S : Arith) (_ : Full S) (_ : Trimmed S) (m : Map R S), m.Strong ∧
      ∃ q, (m.tg.mul H.obj.gen A.gen).hom.push ((tLeft (m.g H.obj.gen)).sub q) = m.g.sub p := by
  obtain ⟨S,fullS,trimS,m,M,hold⟩ := ModelAPI.model_id v hv H H.retained H.fullPricing
  obtain ⟨q,hq⟩ := (M.range (A := A) p).mpr ((H.mem _).mpr hp)
  refine ⟨S,fullS,trimS,m,M.strong,q,(left_formula m b A q).symm.trans ?_⟩
  apply M.e.injective (X := b ⊗ₒ A.inB)
  erw [M.e.app_lcyl, hq, hold, H.c₂]
  exact hp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator

/-!
## Exact cut descent

Applying replica retention, pricing and EC return.

As usual, descend first on bundle wires; extend to arbitrary
generic wires using a subquotient presentation. The retention
proof works with spectators on the *left* (for `Spectator`
APIs); we relate this to spectators on the right used in
`DescendsCuts`. Pad to reduce the latter to rank one. To
avoid coherence calculations when padding, view a cut on
X ⊗ H as a cut on H with X an extra leftmost spectator.
The replica condition is a cylinder equation comparing two
cuts (here the same cut twice) in this system.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

open CategoryTheory.Langlands

open scoped Ac

section

variable {C : Ac} [Tensor C] {P : PP C} (T : TensorPP P.toRawPP) {X Y H K : C}

def agree (p : P.pred H) (q : P.pred K) : Prop :=
  T.cyl K p = T.lcyl H q

private theorem flip {p : P.pred H} {q : P.pred K} (h : agree T p q) : agree T q p := by
  unfold agree
  rw [← T.braid_lcyl, ← h]
  rfl

private theorem more {p : P.pred H} {q : P.pred K} (h : agree T p q) (J : C) :
    agree T p (T.cyl J q) := by
  unfold agree
  rw [T.lcyl_cyl_eq, TensorPP.cyl12, ← h, T.cyl_assoc]

private theorem keep {p : P.pred H} (h : agree T p p) (K : C) :
    agree T (T.cyl K p) (T.cyl K p) :=
  more T (flip T (more T h K)) K

private def Copy (p : P.pred (X ⊗ₒ H)) : Prop :=
  P.map (spectatorSwap X H H).hom (T.cyl H p) = T.cyl H p

private theorem criterion (p : P.pred (X ⊗ₒ H)) :
    Copy T p ↔ agree (P := P.pull (tLeft X)) (T.spectate X) p p := by
  let a := tAssoc X H H
  let b := X ◁ₐ (tBraid H H).hom
  let q := T.cyl H p
  change P.map (a.hom ≫ₐ b ≫ₐ a.inv) q = q ↔
    P.map a.hom q = P.map b (P.map a.hom q)
  rw [P.map_seq, P.map_seq]
  constructor
  · intro h
    exact (congrArg (P.map a.hom) h.symm).trans (P.map_hom_inv _ _)
  · intro h
    rw [← h, P.map_inv_hom]

private theorem more_copy (p : P.pred (X ⊗ₒ H)) (h : Copy T p) (K : C) :
    Copy T (T.cyl12 K p) := by
  rw [criterion] at *
  exact keep _ h K

omit [Tensor C] in
private theorem inject (e : IsoA X Y) : Function.Injective (P.map e.hom) :=
  (Function.LeftInverse.injective (P.map_inv_hom e))

private theorem left_copy (p : P.pred (X ⊗ₒ H)) (h : Copy T p) :
    (T.spectate H).lcyl H (P.map (tBraid X H).hom p) =
    T.lcyl H (P.map (tBraid X H).hom p) := by
  change P.map _ (P.map _ _) = _
  rw [T.lcyl_map]
  congr 1
  apply inject (tBraid H (X ⊗ₒ H))
  rw [T.braid_lcyl]
  apply inject (tAssoc X H H)
  rw [← P.map_seq, ← P.map_seq, tHexagon, P.map_seq, P.map_seq,
    ← T.cyl_map, ← P.map_seq (tBraid X H).hom,
    tSymmetry, P.map_aid]
  exact ((criterion T p).mp h).symm

end

open Spectator

variable {R : Arith}

private def Desc (H : Spectator R) (X : R.G) : Prop :=
  ∀ p : Sb (H.obj.gen ⊗ₒ X), H.Same p → ∃ q, (tLeft H.obj.gen).sub q = p

private theorem from_bundles [Trimmed R] (H : Spectator R)
    (h : ∀ A : R.Bundle, Desc H A.gen) (X : R.G) : Desc H X := by
  let W := R.wireSys
  let T := W.spectate _ H.mass
  let U := equalizer (outer W _ H.mass) (inner W _ H.mass)
  let V := (W.spectateEmb _ H.mass).range
  have mem (Y) (p : T.pred Y) :
      V.mem p ↔ ∃ q, (tLeft H.obj.gen).sub q = p := by
    change (∃ q, R.wireSys.ten.lcyl _ q = p) ↔ _
    exact exists_congr fun q => (TensorPP.ofCategory_lcyl R.G H.obj.gen q).symm ▸ Iff.rfl
  obtain ⟨A,a,f,e⟩ := Trimmed.generated X
  intro p hp
  have h₀ : U.mem (X := X) p := hp
  have h₁ := U.map a.incl (U.pre f h₀)
  have h₂ := (mem _ _).mpr (h A _ h₁)
  have h₃ := V.map f (V.pre a.incl h₂)

  let F := tLeft H.obj.gen
  change V.mem (X := X) ((F.map f).push ((F.map a.incl).pull
    ((F.map a.incl).push ((F.map f).pull p)))) at h₃
  have ex : F.Exact := tLeft_exact _
  rw [(ex.map_monic a.incl_monic).pull_push, (ex.map_epic e).push_pull] at h₃
  exact (mem X p).mp h₃

private theorem rev (H : Spectator R) (X : R.G) (d : Desc H X)
    (p : Sb (X ⊗ₒ H.obj.gen)) (hp : ReplicaCut p) :
    ∃ q, (tRight H.obj.gen).sub q = p := by
  obtain ⟨q,hq⟩ := d _ (left_copy R.wireSys.ten (X := X) (H := H.obj.gen) p hp)
  exact ⟨q, inject (P := R.wireSys.toPP) (tBraid X H.obj.gen)
    ((TensorPP.ofCategory_lcyl R.G H.obj.gen q).trans hq)⟩

private theorem normalize [Coherent R] [NeutralTensor R]
    (hr : ∀ r : ℝ, 0 < r → ∃ A : R.Bundle, A.Neutral ∧ A.rank = r)
    (d : ∀ H : Spectator R, ∀ X : R.G, Desc H X) : DescendsCuts R := by
  intro X A ha hpos p hp
  obtain ⟨B,hb,hb'⟩ := hr _ (inv_pos.mpr hpos)
  have hre : (A.tensor B).rank = A.rank * B.rank := R.rank_tensor ..
  let H : Spectator R :=
    ⟨A.tensor B, by rw [hre, hb', mul_inv_cancel₀ hpos.ne'], ha.tensor hb⟩
  let T := R.wireSys.ten
  obtain ⟨q,hq⟩ := rev H X (d H X) _ (more_copy T (X := X) (H := A.gen) p hp B.gen)
  have e : T.cyl (A.gen ⊗ₒ B.gen) q = T.cyl12 B.gen p := hq
  rw [← T.cyl_assoc, TensorPP.cyl12] at e
  have e' := inject (P := R.wireSys.toPP) _ e
  let g := (Sb.pair (X ⊗ₒ A.gen) B.gen).leftHom
  have hs : 0 < g.scale := by
    rw [IndepPair.leftHom_scale, Sb.rk_top]
    change 0 < B.rank
    rw [hb']
    exact inv_pos.mpr hpos
  exact ⟨q,g.injective hs e'⟩

theorem cuts [ECRetAPI] [PriceAPI] [ModelAPI] [Full R] [Input R]
    (ec : ∃ Λ, R.EC Λ)
    (places : ∃ v : ℕ → R.Place, Pairwise (fun i j => (v i).Coprime (v j)))
    (ranks : ∀ r : ℝ, 0 < r → ∃ A : R.Bundle, A.Neutral ∧ A.rank = r) :
    DescendsCuts R := by
  obtain ⟨_,hc⟩ := ec
  obtain ⟨v,hv⟩ := places
  let := hc.trimmed
  refine normalize ranks (fun H => from_bundles H ?_)
  intro A p hp
  obtain ⟨S,f,t,m,hm,q,hq⟩ := H.exists_solution v hv A p hp
  exact retrieve_cut (ECRetAPI.ret hc m hm) _ _ p q hq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
