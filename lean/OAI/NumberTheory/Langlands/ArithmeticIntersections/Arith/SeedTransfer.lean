module

public import OAI.NumberTheory.Langlands.Amplify
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Seeds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.TokenExt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenPP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireAttain
import OAI.NumberTheory.Langlands.WireSys.IsStencil.Stencil
import OAI.NumberTheory.Langlands.FreshFlat
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Eliminating the spectator on fresh splittings

On the clear subsystem with a spectator, suppose given a fresh unary
label splitting a cocycle after broadcast. Use all its cells and the cells
of its external pair as seeds. They are semiflat, by binary polarization,
against cuts on arbitrary bundles (not just neutrals). Transfer by
Elimination, getting a splitting in an extension. Bring this back.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
open Elim WireSys

variable {R : Arith} [Coherent R] [R.NeutralTensor]

omit [Coherent R] in
private theorem mul (X Y : R.N) :
    (R.nGenT.mul X Y).hom = aid (R.nGen (X ⊗ₒ Y)) := rfl


omit [Coherent R] in
private theorem assoc (X Y Z : R.N) :
    R.nGenT.map (tAssoc X Y Z).hom = (tAssoc (R.nGen X) (R.nGen Y) (R.nGen Z)).hom := by
  have h := R.nGenT.assoc X Y Z
  erw [mul, mul, mul, mul, tMap_aid, tMap_aid, Mor.aid_seq, Mor.aid_seq,
    Mor.aid_seq, Mor.seq_aid] at h
  exact h

omit [Coherent R] in
private theorem braid (X Y Z : R.N) :
    R.nGenT.map (X ◁ₐ (tBraid Y Z).hom) =
      R.nGen X ◁ₐ (tBraid (R.nGen Y) (R.nGen Z)).hom := by
  have h := R.nGenT.braid Y Z
  erw [mul, mul, Mor.aid_seq, Mor.seq_aid] at h
  have k := R.nGenT.mul_nat_left X (tBraid Y Z).hom
  erw [mul, mul, h, Mor.seq_aid, Mor.aid_seq] at k
  exact k.symm

variable (t : R.Pricing) {H X Y : R.N} (h : t.clear.sys.mass H = 1)

local notation "M" => Map.id R
private def spec (h : t.clear.sys.mass H = 1) : Spectator R :=
  ⟨R.ofN H, (neutral_mass H).symm.trans h, R.neutral_ofN H⟩

local notation "Q" => t.clear.sys.spectate H h
local notation "sH" => spec t h
local notation "W" => Spectator.wire (spec t h) (TMap.bundleT (Map.toTMap M))

private def cut (x : (Q).pred X) : (W).pred (R.nIncl X) := x.val

private theorem at12 (x : (Q).pred X) (Y : R.N) :
    cut t h ((Q).ten.cyl Y x) =
    R.wireSys.ten.cyl12 (R.nGen Y) (x.val : Sb (R.nGen H ⊗ₒ R.nGen X)) := by
  change (R.nGenT.map (tAssoc H X Y).hom).push (R.wires.ten.cyl Y x.val) = _
  rw [assoc, R.wires_cyl]
  rfl

private theorem at13 (X : R.N) (x : (Q).pred Y) :
    cut t h ((Q).ten.lcyl X x) =
    R.wireSys.ten.cyl13 (R.nGen X) (x.val : Sb (R.nGen H ⊗ₒ R.nGen Y)) := by
  change (R.nGenT.map (H ◁ₐ (tBraid Y X).hom)).push (cut t h ((Q).ten.cyl X x)) = _
  rw [braid, at12]
  rfl

omit [Coherent R] [R.NeutralTensor] in
private theorem id_mul (A B : R.B) :
    R.gen.map ((M).bundleT.mul A B).hom = aid (R.gen (A ⊗ₒ B)) :=
  (M).gen_bundleT_mul ..

private theorem cyl (x : (Q).pred X) (Y : R.N) :
    cut t h ((Q).ten.cyl Y x) = (W).ten.cyl (R.nIncl Y) (cut t h x) := by
  erw [at12, Spectator.wire_cyl, id_mul, tMap_aid, PP.map_aid]
  rfl

private theorem lcyl (X : R.N) (x : (Q).pred Y) :
    cut t h ((Q).ten.lcyl X x) = (W).ten.lcyl (R.nIncl X) (cut t h x) := by
  erw [at13, Spectator.wire_lcyl, id_mul, tMap_aid, PP.map_aid]
  rfl

private theorem disc (x : (Q).pred X) (y : (Q).pred Y) :
    (W).discrepancy (cut t h x) (cut t h y) = (Q).discrepancy x y := by
  unfold discrepancy TensorPP.rect
  rw [← cyl, ← lcyl]
  rfl

private theorem broadcast (x : t.clear.sys.pred X) :
    (sH).broadcast (M).bundleT (X := R.nIncl X) ((M).g.sub x.val) =
      cut t h ((t.clear.sys.spectateEmb H h) x) := by
  rw [Spectator.broadcast_app]
  change (TensorPP.ofCategory R.G).lcyl _ ((AF.id R.G).sub x.val) =
    R.wires.ten.lcyl H x.val
  rw [AF.id_sub, TensorPP.ofCategory_lcyl, R.wires_lcyl]
  rfl

omit [Coherent R] [R.NeutralTensor] in
private theorem d_tensor (A : R.Bundle) {Z : R.C} {V : R.G} {i j : IsoA (R.η Z) V}
    (e : i = j) (b : IsBundle Z) (p : Sb (A.gen ⊗ₒ V)) :
    (A.tensor ⟨Z, V, i, b⟩).d p = (A.tensor ⟨Z, V, j, b⟩).d p := by rw [e]

private theorem clear (x : (Q).pred X) :
    ((sH).obj.tensor ((M).bundle (R.ofN X))).Clear (cut t h x) :=
  (d_tensor (R.ofN H) (Map.id_bundle_iso (R.ofN X)) (R.ofN X).isBundle _).trans
    (t.mem_clear.mp x.property)

private inductive OnBundle (P : ∀ X, (Q).pred X → Prop) :
    ∀ A, (W).pred A → Prop
  | mk {X : R.N} {x : (Q).pred X} : P X x → OnBundle P (R.nIncl X) (cut t h x)

variable {G : Type} [MeasurableSpace G]

private theorem mass (X : R.N) :
    (W).mass (R.nIncl X) = (Q).mass X := rfl

section Fresh

variable [R.wires.Attained] [StandardBorelSpace G]

private theorem flat {u : (Q).Label X G} (hu : u.Fresh) (hs : u.Sep u) (hx : (Q).mass X = 1)
    {D} (hd : MeasurableSet D) : (W).Semiflat (cut t h (u.cell D)) := by
  obtain ⟨P, hp, hi⟩ := hu.polar hs (by rw [hx]; norm_num) hd
  refine (W).semiflat_of_polar (OnBundle t h P) ?_ ((mass t h X).trans hx) (.mk hi)
  rintro _ _ ⟨hy⟩
  obtain ⟨he, h1, h2⟩ := hp _ _ hy
  rw [disc, ← cyl, ← lcyl]
  exact ⟨he, OnBundle.mk h1, OnBundle.mk h2⟩

private theorem independent {K : Type} [MeasurableSpace K] [StandardBorelSpace K]
    {u : (Q).Label X G} {v : (Q).Label Y K} (hu : u.Fresh) (hs : u.Sep v)
    (hy : 0 < (Q).mass Y) {D E} (hd : MeasurableSet D) (he : MeasurableSet E) :
    (W).discrepancy (cut t h (u.cell D)) (cut t h (v.cell E)) = 0 := by
  rw [disc]
  exact (Q).discrepancy_eq_zero_iff.mpr (hu.rk_rect hs hy hd he)

end Fresh

private inductive Name (X : R.N) (G : Type) [MeasurableSpace G] : R.B → Type
  | cell (D : Set G) (hD : MeasurableSet D) : Name X G (R.nIncl X)
  | pair (D : Set (G × G)) (hD : MeasurableSet D) : Name X G (R.nIncl (X ⊗ₒ X))

private def seed (u : (Q).Label X G) : Seeds (Name X G) (W)
  | _, .cell D _ => cut t h (u.cell D)
  | _, .pair D _ => cut t h ((u.pair u).cell D)

private theorem good [R.wires.Attained] [StandardBorelSpace G]
    {u : (Q).Label X G} (hu : u.Fresh) (hs : u.Sep u) (hx : (Q).mass X = 1) :
    GoodSeeds M sH (seed t h u) := by
  have hx' : 0 < (Q).mass X := by rw [hx]; norm_num
  have hp : (Q).mass (X ⊗ₒ X) = 1 := by rw [mass_tensor, hx, one_mul]
  have hp' : 0 < (Q).mass (X ⊗ₒ X) := by rw [hp]; norm_num
  have fu : (u.pair u).Fresh := hu.pair hu hs hx' hx'
  have h1 := hs.pair_left hs hs
  have h2 := hs.pair_self hs hs
  constructor
  · intro A i
    cases i
    · exact R.neutral_ofN X
    · exact R.neutral_ofN (X ⊗ₒ X)
  · intro A i
    cases i <;> rw [seed]
    · exact clear (X := X) t h _
    · exact clear (X := X ⊗ₒ X) t h _
  · intro A i
    cases i <;> rw [seed]
    · exact flat t h hu hs hx ‹_›
    · exact flat t h fu h2 hp ‹_›
  · intro A B i j
    cases i <;> cases j <;> simp only [seed]
    · exact independent t h hu hs hx' ‹_› ‹_›
    · exact independent t h hu h1.symm hp' ‹_› ‹_›
    · exact independent t h fu h1 hx' ‹_› ‹_›
    · exact independent t h fu h2 hp' ‹_› ‹_›

section Away
variable {S : Arith} (n : Map R S)

omit [Coherent R] [R.NeutralTensor] in
private theorem away_mul (X Y : R.N) :
    ((n.bundleT.seq S.genT).mul (R.nIncl X) (R.nIncl Y)).hom =
      (n.gT.mul (R.nGen X) (R.nGen Y)).hom :=
  (Mor.aid_seq _).trans (n.gen_bundleT_mul (R.nIncl X) (R.nIncl Y))

omit [Coherent R] in
private theorem away_cyl (x : n.away.pred X) (Y : R.N) :
    (S.wireOver n.bundleT).ten.cyl (X := R.nIncl X) (R.nIncl Y) x =
      n.away.ten.cyl Y x := by
  rw [n.away_cyl]
  exact (TFun.wireSys_cyl _ _ _).trans (by rw [away_mul]; rfl)

omit [Coherent R] in
private theorem away_lcyl (X : R.N) (y : n.away.pred Y) :
    (S.wireOver n.bundleT).ten.lcyl (R.nIncl X) (Y := R.nIncl Y) y =
      n.away.ten.lcyl X y := by
  rw [n.away_lcyl]
  exact (TFun.wireSys_lcyl _ _ _).trans (by rw [away_mul]; rfl)


private def relation (u : (Q).Label X G)
    (k : Seeds (Name X G) (S.wireOver n.bundleT))
    (x : (Q).pred Y) (y : n.away.pred Y) : Prop :=
  ∃ i : Name X G (R.nIncl Y), seed t h u i = cut t h x ∧ k i = y

private theorem stencil (u : (Q).Label X G)
    (k : Seeds (Name X G) (S.wireOver n.bundleT))
    (hs : Solves M sH (seed t h u) n k) :
    IsStencil (relation t h n u k) where
  mass Y := by
    rw [mass_spectate, Sub.mass_sys]
    exact n.leave.mass_eq _
  rank := by
    rintro Y x _ ⟨i, e, rfl⟩
    exact ((hs.rank i).trans (congrArg rk e)).symm
  diamond := by
    rintro Y x y _ _ _ _ ⟨i, ei, rfl⟩ ⟨j, ej, rfl⟩ ⟨a, ea, rfl⟩ ⟨b, eb, rfl⟩
    obtain ⟨hi, hj⟩ := hs.diamond i j a b (by rw [ei, ej, ea]; rfl) (by rw [ei, ej, eb]; rfl)
    exact ⟨hi.symm, hj.symm⟩
  cyl := by
    rintro Y Z x _ _ ⟨i, ei, rfl⟩ ⟨j, ej, rfl⟩
    rw [cyl] at ej
    rw [← away_cyl]
    exact (hs.cyl (R.nIncl Z) i j (by rw [ei]; exact ej.symm)).symm
  lcyl := by
    rintro Y Z x _ _ ⟨i, ei, rfl⟩ ⟨j, ej, rfl⟩
    rw [lcyl] at ej
    rw [← away_lcyl]
    exact (hs.lcyl (R.nIncl Z) i j (by rw [ei]; exact ej.symm)).symm

private theorem transfer [R.wires.Attained] [Group G] [MeasurableMul₂ G] [MeasurableInv G]
    [StandardBorelSpace G] (p : t.clear.sys.Label (X ⊗ₒ X) G) (u : (Q).Label X G) (hu : u.Sep u)
    (hp : (t.clear.sys.spectateEmb H h).label p = u.edge)
    (k : Seeds (Name X G) (S.wireOver n.bundleT))
    (hs : Solves M sH (seed t h u) n k) :
    n.SplitAway (t.clear.incl.label p) := by
  obtain ⟨v, hv, hd⟩ :=
    (stencil t h n u k hs).split u (n.leave.label (t.clear.incl.label p))
      hu.joint (fun D hD => ⟨_, .cell D hD, by rw [seed], rfl⟩)
      (fun D hD => ⟨_, .pair D hD, by rw [seed], rfl⟩) (by
        rintro D _ y ⟨i, hi, rfl⟩
        rw [← hp] at hi
        change n.leave ((p.cell D).val) = k i
        rw [n.leave_app]
        exact hs.old i _ ((broadcast t h (p.cell D)).trans hi.symm))
  refine ⟨v, hv, fun D => ?_⟩
  obtain ⟨i, _, hi⟩ := hd D
  rw [← hi]
  exact hs.clear i

end Away

public theorem pricing_freshDescent [HullAPI] [SeedAPI]
    [R.wires.Attained] [Group G] [MeasurableMul₂ G] [MeasurableInv G]
    [StandardBorelSpace G]
    (s : R.DescentScope) : t.clear.sys.FreshDescent G := by
  obtain ⟨Λ, ec⟩ := s.1
  have := ec.full
  have := ec.trimmed
  intro H X h hx p u hu hs hp
  rw [← clearSplits_iff]
  obtain ⟨S, _, _, n, k, hk⟩ :=
    SeedAPI.eliminate ⟨s.2.1, s.2.2⟩ (Map.id R) (Map.id_strong _)
      (spec t h) _ (good t h hu hs ((mass_spectate _ _ _ _).trans hx))
  refine ec.clearSplits_of_splitAway ?_ n hk.strong (transfer t h n p u hs hp k hk)
  exact fun n k _ h => Map.token_ext fun z => (n.token_seq k z).trans (h z)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
