module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.SetUp
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C06.XP.BoxOK
public import OAI.NumberTheory.BSD.C12.Test.API
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Box
public import OAI.NumberTheory.BSD.C12.Test.Gen
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C06.XP.SplitAction
import OAI.NumberTheory.BSD.C07.Melt.Rank.Stitch

/-!
# Generic reading via external product

* Jointly focus on two trial legs, using a pivoting split of
  a given base module and a pair of probes.
* Single trial focus criterion (also reduced).
* Generic Euler readings via external product cylinders.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Rank
open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen
open Trial

variable [RFClosed] {S : ArithSys} {E : Geo} {κ : Type} [Finite κ]

namespace Scene
open LexMod

variable {I J K : Scope}
variable {F : LexMod (widthChart E I) S.A.G}
variable {R : LexMod (widthChart E J) S.A.G}
variable {G : LexMod (widthChart E K) S.A.G}
variable {W V U H : Width}

variable (s : Scene S E κ) (L L' : Leg κ)

abbrev baseObj := (s.board L).obj

abbrev highObj := s.Y' L ⊗ᵦ steam S L.d

abbrev baseMap (t : Slip) : s.baseObj L ⟶ᵦ s.highObj L :=
  s.yMap L t.y ⊗ₕᵦ zMap S E L.r L.d t.z

/-- A base split working along one leg, with spectator water. -/
def Pivot (D : s.GenericCut L) (X : F.Cut)
    (a : F.eval W ≅ₒ (s.baseObj L).fiber ⊗ₒ (L'.d.water S).fiber) : Prop :=
  ofDual D ⊗ₛ ⊤ ≤ a.hom.map (X.eval W) ∧
  ∃ W' : Width, GoodWidthIn I W' ∧ W' - W = L.r.inkY L.d + L.r.inkZ L.d ∧
  ∃ a' : F.eval W' ≅ₒ (s.highObj L).fiber ⊗ₒ (L'.d.water S).fiber,
    ∀ t, L.SlipOK E t →
      Sq a.hom a'.hom (F.act W W' (t.y * t.z))
        ((s.baseMap L t).fiber ⊗ₕ (L'.d.water S).fiber.id)

/-- A pair of pivots at a common base, for the two legs. -/
def Pinned (D : s.GenericCut L) (D' : s.GenericCut L') (X : F.Cut) : Prop :=
  ∃ W : Width, GoodWidthIn I W ∧
    L.start + L'.start = W + (L.r.shaft + L'.r.shaft) ∧
    ∃ a : F.eval W ≅ₒ (s.baseObj L).fiber ⊗ₒ (L'.d.water S).fiber,
    ∃ a' : F.eval W ≅ₒ (s.baseObj L').fiber ⊗ₒ (L.d.water S).fiber,
      a.trans (rightComm ..) = a' ∧
      s.Pivot L L' D X a ∧ s.Pivot L' L D' X a'

abbrev monocle (k : Sig) : LexMod (widthChart E L.r.probe) S.A.G :=
  s.probes.gen.one (L.r.test k.1)

abbrev low (k : Sig) := (s.monocle L k).eval L.r.shaft

private def Viewer (k k' : Sig)
    (b : R.eval V ≅ₒ s.low L k ⊗ₒ s.low L' k') : Prop :=
  ∃ V' : Width, GoodWidthIn J V' ∧ V' - V = L.r.inkP ∧
  ∃ b' : R.eval V' ≅ₒ (s.monocle L k).eval L.r.highP ⊗ₒ s.low L' k',
    ∀ t ∈ marks E L.r.inkP,
      Sq b.hom b'.hom (R.act V V' t)
        ((s.monocle L k).act _ _ t ⊗ₕ (s.low L' k').id)

variable {s L L'} {k k' : Sig} {D : s.GenericCut L} {D' : s.GenericCut L'}
variable {X : F.Cut}

variable [AG.stage.GradeAPI] [AG.EncodeAPI] [MarkAPI]

private lemma viewers (p : FParts₂ L.r.probe L'.r.probe J)
    (t : IsBox₂ (s.monocle L k) (s.monocle L' k') R) :
    ∃ b : R.eval (L.r.shaft + L'.r.shaft) ≅ₒ s.low L k ⊗ₒ s.low L' k',
      s.Viewer L L' k k' b ∧ s.Viewer L' L k' k (b.trans (braid ..)) := by
  have h := L.r.valid_shaft
  have h' := L'.r.valid_shaft
  have one (W : Width) : (1 : MarkVal) ∈ marks E (W - W) := by
    rw [sub_self]; exact one_mem_sections ..
  refine ⟨t.split p _ _ h h', ?_, ?_⟩
  · have g := L.r.valid_highP
    refine ⟨_, p.addGoodWidthIn g h', add_sub_add_right_eq_sub .., t.split p _ _ g h', ?_⟩
    intro a ha
    have e := t.split_naturality p _ _ h h' _ _ g h' a 1 ha (one _)
    rw [mul_one, act_one] at e
    exact ⟨e⟩
  · have g' := L'.r.valid_highP
    refine ⟨_, p.addGoodWidthIn h g', add_sub_add_left_eq_sub ..,
      (t.split p _ _ h g').trans (braid ..), ?_⟩
    intro a ha
    have e := t.split_naturality p _ _ h h' _ _ h g' 1 a (one _) ha
    rw [one_mul, act_one] at e
    exact (Sq.mk e).vert (braid_sq ..)

variable [LexCutXP] [XPStageAPI]

private lemma Pivot.side {a : F.eval W ≅ₒ (s.baseObj L).fiber ⊗ₒ (L'.d.water S).fiber}
    {b : R.eval V ≅ₒ s.low L k ⊗ₒ s.low L' k'}
    (ha : s.Pivot L L' D X a) (hb : s.Viewer L L' k k' b)
    (x : IsBox₂ F R G) (p : FParts₂ I J K)
    (hw : GoodWidthIn I W) (hv : GoodWidthIn J V)
    (hu : U = W + V) (hh : H - U = L.high - L.start) :
    s.Side L k D (x.cyl X)
      (stitch (x.splitTo p _ _ _ hw hv hu) a b) H := by
  obtain ⟨card,W',hw',dy,a',piv⟩ := ha
  obtain ⟨V',hv',dp,b',view⟩ := hb
  have eq_high : H = W' + V' := by
    apply (sub_left_inj (a := U)).mp
    rw [hh, hu, add_sub_add_comm, dy, dp, Rig.ink_all]
  refine ⟨?_, stitch (x.splitTo p _ _ _ hw' hv' eq_high) a' b', ?_⟩
  · rw [reference, cup_gen]
    exact stitch_cut (x.cyl_splitTo p hw hv hu X) card
  · intro t ht
    have xy : t.y * t.z ∈ marks E (W' - W) := dy ▸ mul_mem_sections ht.1 ht.2.1
    have test : t.p ∈ marks E (V' - V) := dp ▸ ht.2.2
    exact stitch_sq ⟨x.splitTo_naturality p _ _ _ hw hv hu _ _ _ hw' hv' eq_high
      _ _ xy test⟩ (piv t ht) (view _ ht.2.2)

theorem Pinned.pairFocus (h : s.Pinned L L' D D' X)
    (p : FParts₂ L.r.probe L'.r.probe J)
    (t : IsBox₂ (s.monocle L k) (s.monocle L' k') R)
    (q : FParts₂ I J K) (x : IsBox₂ F R G) :
    s.PairFocus L k L' k' D D' (x.cyl X) := by
  obtain ⟨W,hw,hu,a,a',swap,ha,ha'⟩ := h
  obtain ⟨b,hb,hb'⟩ := viewers p t
  have hv := p.addGoodWidthIn L.r.valid_shaft L'.r.valid_shaft
  refine ⟨_, _, ?_,
    ha.side hb x q hw hv hu (add_sub_add_right_eq_sub ..),
    ha'.side hb' x q hw hv hu (add_sub_add_left_eq_sub ..)⟩
  exact stitch_pair swap rfl

end Scene

open LexMod

/-! ### One leg -/

namespace Scene
variable (s : Scene S E κ) (L : Leg κ)
variable {P : S.A.Point}
variable {I : Scope} {F : LexMod (widthChart E I) P.D}

/-- A pair of isos on the base identifying threshold and actions. -/
def BaseSplit (D : s.BoardCut L P) (X : F.Cut) (W W' : Width) : Prop :=
  ∃ a : F.eval W ≅ₒ P.obj (s.baseObj L),
  ∃ a' : F.eval W' ≅ₒ P.obj (s.highObj L),
    a.hom.map (X.eval W) = ofDual D ∧
    ∀ t, L.SlipOK E t →
      Sq a.hom a'.hom (F.act W W' (t.y * t.z)) (P.map (s.baseMap L t))

abbrev Anchored (D : s.BoardCut L P) (X : F.Cut) : Prop :=
  s.BaseSplit L D X L.diag (L.r.highB L.d)

variable {s L} {k : Sig} {D : s.BoardCut L P} {X : F.Cut}
variable {K : Scope} {G : LexMod (widthChart E K) P.D} {Y : G.Cut}

theorem Anchored.focus [MarkAPI] (h : s.Anchored L D X)
    (x : G.eval L.start ≅ₒ F.eval L.diag ⊗ₒ P.obj ((s.R L).v k))
    (x' : G.eval L.high ≅ₒ F.eval (L.r.highB L.d) ⊗ₒ P.obj (aroma S E s.probes L.r k.1))
    (card : x.hom.map (Y.eval L.start) = X.eval L.diag ⊗ₛ ⊤)
    (sq : ∀ t ∈ marks E (L.r.highB L.d - L.diag), ∀ u ∈ marks E (L.r.highP - L.r.shaft),
      Sq x.hom x'.hom (G.act L.start L.high (t * u))
        (F.act L.diag (L.r.highB L.d) t ⊗ₕ P.map (pMap S E s.probes L.r k.1 u))) :
    s.Focus L k D Y := by
  obtain ⟨a,a',ha,hact⟩ := h
  refine ⟨stitchOne P x a, stitchOne P x' a', stitchOne_cut P card ha, ?_⟩
  intro t ht
  have hxy : t.y * t.z ∈ marks E (L.r.highB L.d - L.diag) := by
    unfold Leg.diag
    rw [← Rig.inkB]
    exact mul_mem_sections ht.1 ht.2.1
  exact stitchOne_sq P (sq _ hxy _ ht.2.2) (hact t ht)

end Scene

/-! ### Generic Euler reading -/


/-- Internal interface: generic-stage inputs for XP readings,
to supply from Lex flow, XP comparison and XP split goodness. -/
structure Reach (E : Geo) (C : Stage) [C.Tensor] : Prop where
  flow : ∀ J, FreeFlow E J C
  compare {I J K} {F : LexMod (widthChart E I) C} {R : LexMod (widthChart E J) C}
    {G H : LexMod (widthChart E K) C} (p : FParts₂ I J K)
    (x : IsBox₂ F R G) (y : IsBox₂ F R H) : Nonempty (G.Iso H)
  good {I J K} {F : LexMod (widthChart E I) C} {R : LexMod (widthChart E J) C}
    {G : LexMod (widthChart E K) C} (p : FParts₂ I J K) (x : IsBox₂ F R G)
    {U V} : F.Good U → R.Good V → G.Good (U + V)

omit [RFClosed] in
theorem dual_euler [EP.EulerAPI] {C : Stage} {K : Scope} {G : LexMod (widthChart E K) C}
    {Y : G.Cut} {U : Width} (hg : G.Good U) (hy : Y.Good U) :
    len (toDual (Y.eval U)) = (G.volEuler - Y.sub.volEuler) U := by
  rw [DCut.len_def, EP.Poly.sub_apply, G.volEuler_eval hg, Y.sub.volEuler_eval hy,
    Cut.sub_eval_vol, ofDual_toDual]

namespace Reach
omit [RFClosed]

variable {I J K : Scope} {F : LexMod (widthChart E I) S.A.G}
  {R : LexMod (widthChart E J) S.A.G} {X : F.Cut} {U V : Width}
variable (r : Reach E S.A.G) (p : FParts₂ I J K)
include r p

private lemma euler_box [EP.EulerAPI]
    {G : LexMod (widthChart E K) S.A.G} (x : IsBox₂ F R G) (hg : G.Good U) :
    G.volEuler U = (F.box K R).volEuler U := by
  have h : CanBox₂ K F R := ⟨G, ⟨x⟩⟩
  obtain ⟨e⟩ := r.compare p x h.isBox
  rw [G.volEuler_eval hg, (F.box K R).volEuler_eval (e.good hg)]
  exact (e.eval _).vol_eq

variable [LexCutXP] [XPStageAPI] (x : IsBox₂ F R (F.box K R))

private lemma good_cyl (hx : X.Good U) (hr : R.Good V) :
    (x.cyl X).Good (U + V) :=
  r.good p ((x.cutOK_of_box p).cylXP X) hx hr

private lemma cyl_len [EP.EulerAPI] (hg : (F.box K R).Good U) (hy : (x.cyl X).Good U) :
    len (toDual ((x.cyl X).eval U)) =
      ((F.box K R).volEuler - (X.sub.box K R).volEuler) U := by
  rw [dual_euler hg hy, EP.Poly.sub_apply, EP.Poly.sub_apply,
    r.euler_box p ((x.cutOK_of_box p).cylXP X) hy]

end Reach

namespace Scene

variable {s : Scene S E κ} {L L' : Leg κ}
variable {D : s.GenericCut L} {D' : s.GenericCut L'}

private lemma monocle_good (hp : s.probes.gen.Good S.k.G) (k : Sig) :
    (s.monocle L k).Good L.r.halfP :=
  hp.good_diag (L.r.test k.1) (show 0 < (1/2:ℚ) + 1/2 by norm_num)

private lemma monocle_linear (hp : s.probes.gen.Good S.k.G) (k : Sig) :
    (s.monocle L k).IsLinear S.k.G.toScalars :=
  hp.linear (L.r.test k.1)

variable [AG.stage.GradeAPI] [AG.EncodeAPI] [MarkAPI] [LexCutXP] [XPStageAPI]

section Single

variable {F : LexMod (widthChart E L.r.base) S.A.G} {X : F.Cut}

private lemma Anchored.focus_gen (h : s.Anchored L D X) {k : Sig}
    {G : LexMod (widthChart E L.r.scope) S.A.G}
    (x : IsBox₂ F (s.monocle L k) G) :
    s.Focus L k D (x.cyl X) := by
  have hd : GoodWidthIn _ L.diag := L.r.valid_diag L.d.aq L.d.cq
  have hs := L.r.valid_shaft
  have hb := L.r.valid_highB L.d
  have hp := L.r.valid_highP
  exact h.focus (x.split L.parts _ _ hd hs) (x.split L.parts _ _ hb hp)
    (x.cyl_split _ _ _ _)
    (fun t ht u hu => ⟨x.split_naturality _ _ _ _ _ _ _ _ _ t u ht hu⟩)

theorem Anchored.read [XPAPI] [EP.EulerAPI] (r : Reach E S.A.G)
    (hp : s.probes.gen.Good S.k.G) (h : s.Anchored L D X)
    (lin : F.IsLinear S.k.G.toScalars)
    (hf : F.Good (L.r.halfB L.d)) (hx : X.Good (L.r.halfB L.d))
    (k : Sig) :
    len (s.observe L S.A.genPoint D k) =
      (s.probes.gen.read F (L.r.test k.1) -
       s.probes.gen.read X.sub (L.r.test k.1)) (L.read k.2) := by
  let x : IsBox₂ F (s.monocle L k) (F.box L.r.scope (s.monocle L k)) :=
    (L.parts.canBox S.k.G lin (monocle_linear hp k) (fun _ => flat _) (fun _ => flat _)).isBox
  have hm : (s.monocle L k).Good L.r.halfP := monocle_good hp k
  obtain ⟨hg,hy,e⟩ := measure_one (r.flow _) rfl (h.focus_gen x)
    (r.good L.parts x hf hm) (r.good_cyl L.parts x hx hm)
  exact e.trans (r.cyl_len L.parts x hg hy)

end Single

section Pair
variable [XPAPI] [EP.EulerAPI]

variable {I : Scope} {F : LexMod (widthChart E I) S.A.G} {X : F.Cut}

private lemma Pinned.two (r : Reach E S.A.G)
    (hp : s.probes.gen.Good S.k.G) (h : s.Pinned L L' D D' X)
    (lin : F.IsLinear S.k.G.toScalars)
    (hf : F.Good (L.r.halfB L.d + L'.r.halfB L'.d))
    (hx : X.Good (L.r.halfB L.d + L'.r.halfB L'.d))
    {k k' : Sig} {J K : Scope} {R : LexMod (widthChart E J) S.A.G}
    (p : FParts₂ L.r.probe L'.r.probe J)
    (q : FParts₂ I J K) (hK : K = L.r.scope ∪ L'.r.scope)
    (t : IsBox₂ (s.monocle L k) (s.monocle L' k') R) :
    ((F.box K R).volEuler - (X.sub.box K R).volEuler)
      (L.read k.2 + L'.read k'.2) ≤ len (double D k D' k') := by
  have lr := t.isLinear_left (k := S.k.G) (p.boxOK E) (monocle_linear hp k)
  let x := (q.canBox S.k.G lin lr (fun _ => flat _) (fun _ => flat _)).isBox
  have eqhalf : L.half + L'.half =
      (L.r.halfB L.d + L'.r.halfB L'.d) + (L.r.halfP + L'.r.halfP) :=
    add_add_add_comm ..
  have hm : R.Good (L.r.halfP + L'.r.halfP) :=
    r.good p t (monocle_good hp k) (monocle_good hp k')
  obtain ⟨hg,hy,le⟩ := measure_pair (r.flow _) hK (h.pairFocus p t q x)
    (eqhalf ▸ r.good q x hf hm) (eqhalf ▸ r.good_cyl q x hx hm)
  exact le_of_eq_of_le (r.cyl_len q x hg hy).symm le

theorem Pinned.read [Probes.API] (r : Reach E S.A.G)
    (hp : s.probes.gen.Good S.k.G) (h : s.Pinned L L' D D' X)
    (tw : Twin L.r L'.r) (hI : I = L.r.base ∪ L'.r.base)
    (lin : F.IsLinear S.k.G.toScalars)
    (hf : F.Good (L.r.halfB L.d + L'.r.halfB L'.d))
    (hx : X.Good (L.r.halfB L.d + L'.r.halfB L'.d))
    (k k' : Sig) :
    (s.probes.gen.xp S.k.G F - s.probes.gen.xp S.k.G X.sub) {L.r.test k.1, L'.r.test k'.1}
      (L.diag + L'.diag + L.r.step L.d k.2 + L'.r.step L'.d k'.2) ≤ len (double D k D' k') := by
  let T := ({L.r.test k.1, L'.r.test k'.1} : Finset EP.Test)
  have e : EP.axes T = L.r.probe ∪ L'.r.probe := by simp [T]
  have p : FParts₂ L.r.probe L'.r.probe (EP.axes T) := e ▸ tw.probe
  have q : FParts₂ I (EP.axes T) (I ∪ EP.axes T) :=
    .of_disjoint (by rw [e, hI]; exact tw.split.disj)
  have hk : I ∪ EP.axes T = L.r.scope ∪ L'.r.scope := by rw [e, hI]; exact tw.split.union
  have nt : Nonempty (IsBox₂ (s.monocle L k) (s.monocle L' k') (s.probes.gen.many S.k.G T)) :=
    hp.api.many_two (t := L.r.test k.1) (u := L'.r.test k'.1) p.disj
  obtain ⟨t⟩ := nt
  rw [add_assoc, add_add_add_comm]
  exact h.two r hp lin hf hx p q hk t

end Pair
end Scene

end OAI.NumberTheory.BSD.C07.Rank
