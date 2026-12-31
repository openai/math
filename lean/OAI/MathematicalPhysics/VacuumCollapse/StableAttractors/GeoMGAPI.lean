module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoMGDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData.GeoData
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBG
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Build
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTInduced

-- end internal

/-!
# Existence, uniqueness and properties of MG

[V] A6.3–5.

First, internally, relate the gluing theorem `CBG.exists_final` to MG:
the hypotheses are implied by valid data (on a nonempty second
countable manifold) or even by existence of a development (and
nonemptiness); and then being Final is equivalent to being an MG.

This yields the API (public section at the end): existence, uniqueness,
regularity and properties of MG as defined in `Geo.MG.Def`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology

set_option autoImplicit false

-- begin internal

namespace CBG

variable {P : Prob} {U V : Full P} {A : Side P}

/-! ## Dictionary between bundled and unbundled developments -/

namespace Prob

variable (P) {D : Dev P.M}

def wrapCore (h : D.Realizes P.d) (hr : D.Regular 40) (hv : D.Vacuum P.Λ) : Core P where
  toDev := D
  reg := hr
  vac := hv
  src := P.M.pts
  srcOpen := relOpen_self
  emb := h.emb.relEmbedding
  real _ hx := ⟨hx, h.emb.mapAt hx, h.space _ hx, Prod.ext (h.h hx) (h.k hx)⟩

def wrap (h : D.Develops P.Λ P.d) : Full P where
  toCore := P.wrapCore h.toRealizes h.reg h.vac
  op := h.open_manifold
  sc := h.sc
  cauchy := h.cauchy

def wrapSide (h : D.Forward P.Λ P.d) : Side P where
  toCore := P.wrapCore h.toRealizes h.reg h.vac
  sc := h.sc
  baseOk := h.base
  based := h.based

end Prob

theorem Core.realizes (L : Core P) (h : L.src = P.M.pts) :
    L.Realizes P.d := by
  have emb := L.emb
  have r := fun (x) (hx : x ∈ P.M.pts) => L.real (h.symm ▸ hx)
  rw [h] at emb
  have hm := (Atlas.map_iff P.good).mpr fun x hx => (r x hx).map
  exact ⟨hm.embedding_of_relEmbedding emb (fun x hx => (r x hx).space.immersion),
    fun x hx => (r x hx).space, fun x hx => congrArg Prod.fst (r x hx).eq,
    fun x hx => congrArg Prod.snd (r x hx).eq⟩

theorem Core.base_eq (L : Core P) (h : L.src = P.M.pts) : L.base = L.seam := by
  rw [Core.seam, h]
  rfl

theorem Side.forward (h : A.src = P.M.pts) : A.Forward P.Λ P.d :=
  ⟨A.realizes h, A.reg, A.sc, A.vac, by rw [A.base_eq h]; exact A.baseOk, A.based⟩

namespace Full

theorem develops (h : U.src = P.M.pts) : U.Develops P.Λ P.d :=
  ⟨U.realizes h, U.reg, U.op, U.sc, U.vac, by rw [U.base_eq h]; exact U.cauchy⟩

theorem ready (h : U.src = P.M.pts) (ne : P.M.pts.Nonempty) : Ready P :=
  ⟨ne, h ▸ Build.sc_source U.emb U.sc, fun _ hx => ⟨U, h.symm ▸ hx⟩⟩

theorem arrow (U V : Full P) (h : U.src = P.M.pts) (h' : V.src = P.M.pts) {e : U → V} :
    U.Arrow V.toDev e ↔ Hom U.toCore V.toCore e := by
  constructor
  · intro he
    exact ⟨⟨he.toIsoEmb, (he.reg_open U.reg V.reg U.op).toMap⟩, by rw [h, h'],
      by rw [h]; exact he.marks⟩
  intro he
  exact ⟨he.piece.toIsoEmb, by rw [← h]; exact he.marks⟩

end Full

/-! ## Final is equivalent to MG (entire nonempty source) -/

namespace Final

theorem full (h : Final V) (U : Full P) : ∃ e, Hom U.toCore V.toCore e := by
  -- Assemble from the two universal properties.
  obtain ⟨_, hp⟩ := h.plus U.cut
  obtain ⟨_, hm⟩ := h.minus U.flip.cut
  exact Hom.paste hp hm

theorem mg (h : Final U) : U.MG P.Λ P.d := by
  refine ⟨Full.develops h.src, fun E hE => ?_⟩
  obtain ⟨_, he⟩ := h.full (P.wrap hE)
  exact ⟨_, ((P.wrap hE).arrow U rfl h.src).mpr he⟩

end Final

theorem Full.mg_final (U : Full P) (hne : P.M.pts.Nonempty)
    (hu : U.src = P.M.pts) (h : U.MG P.Λ P.d) :
    Final U := by
  -- MG receives a marked embedding of a Final development.
  obtain ⟨W, hw⟩ := exists_final (Full.ready hu hne)
  obtain ⟨_, he⟩ := h.universal _ (Full.develops hw.src)
  have he' := (W.arrow U hw.src hu).mp he
  refine ⟨hu, fun A => ?_, fun A => ?_⟩
  · obtain ⟨_, hf⟩ := hw.plus A
    exact ⟨_, he'.comp hf⟩
  · obtain ⟨_, hf⟩ := hw.minus A
    exact ⟨_, he'.flip.comp hf⟩

/-! ## Forward development on another initial manifold

Identify its marking with the image of the initial embedding j
to get a Side; then use Final. -/

variable {L : Atlas 3} {d : CData L} {D : Dev L} {j : L → P.M}

theorem real_restrict (hL : L.Good ⊤) (hLo : L.Open)
    (hj : L.Embedding P.M ⊤ j) (hD : D.Forward P.Λ d)
    {i : P.M → L} (hi : LeftInvOn i j L.pts) {x : L} (hx : x ∈ L.pts)
    (hd : d.eval x = (L.pullData P.M j P.d).eval x) :
    RealAt P D.toST (D.mark ∘ i) (j x) := by
  let Q : Prob := ⟨L, hL, hLo, P.Λ, d⟩
  have home := (hj.relEmbedding.homeoOn hi).symm
  have op := hj.relOpen hL P.good le_top hLo
  have hmx := mem_image_of_mem j hx
  have hu : P.M.MapAt L ⊤ i (j x) := by
    refine (hj.mapAt hx).inverse hL P.good hx le_top (hj.det hx) ?_ ?_
    · have t := home.relEmbedding.tendsto hmx
      rwa [op.nhdsWithin_eq hmx, hi hx] at t
    · exact mem_of_superset (op.2 _ hmx) home.left
  let m := D.mark ∘ i
  have hm : P.M.MapAt D.toAtlas 40 m (j x) :=
    (hD.emb.mapAt (home.maps hmx)).comp (hu.of_le le_top) P.g40 Q.g40 hD.reg.lo (hj.maps hx)
  have r : RealAt Q D.toST (m ∘ j) x :=
    ((Q.wrapSide hD).real hx).congr
      (eventually_mem_nhdsWithin.mono fun _ hy => congrArg D.mark (hi hy))
  obtain ⟨hs, det⟩ := (ST.spacelikeAt_precomp_iff (hm.of_le k1)
    ((hj.mapAt hx).of_le le_top) hL P.good hD.reg hx).mp r.space
  have he := hs.induced_precomp (hm.of_le k2) ((hj.mapAt hx).of_le le_top)
    (hL.of_le le_top) P.g2 (hD.reg.of_le k1) hx det
  exact ⟨hj.maps hx, hm, hs, (Atlas.pullData_inj det).mp (he.symm.trans (r.eq.trans hd))⟩

theorem Final.restriction (h : Final U) (hne : P.M.pts.Nonempty)
    (hL : L.Good ⊤) (hLo : L.Open)
    (hj : L.Embedding P.M ⊤ j) (hD : D.Forward P.Λ d)
    (hd : EqOn d.eval (L.pullData P.M j P.d).eval L.pts) :
    ∃ f : D → U, D.PrefixOf U.toST D.base U.seam f ∧
      EqOn (f ∘ D.mark) (U.mark ∘ j) L.pts := by
  by_cases he : D.pts.Nonempty
  case neg =>
    -- If the side has no points, the prefix statement is vacuous.
    obtain ⟨x, -⟩ := hne
    let f : D → U := fun _ => U.mark x
    have hp : D.OpenPiece U.toST 40 f :=
      .of_local hD.reg U.reg k1 (fun p hp => (he ⟨p, hp⟩).elim) (fun p hp => (he ⟨p, hp⟩).elim)
    refine ⟨f, ⟨hp.toPiece, fun p hp => (he ⟨p, hp⟩).elim, ?_, ?_⟩,
      fun _ hy => (he ⟨_, hD.emb.maps hy⟩).elim⟩
    · rw [not_nonempty_iff_eq_empty.mp he, image_empty]
      exact relOpen_empty
    · rintro _ _ _ ⟨p, hp, -⟩
      exact (he ⟨p, hp⟩).elim
  -- Otherwise L has points, so we can take an inverse i to j on its image.
  have : Nonempty L := by
    let Q : Prob := ⟨L, hL, hLo, P.Λ, d⟩
    obtain ⟨_, hp⟩ := he
    obtain ⟨_, ⟨x, -, -⟩, -⟩ := (Q.wrapSide hD).foot hp
    exact ⟨x⟩
  let i := Function.invFunOn j L.pts
  have hi : LeftInvOn i j L.pts := hj.inj.leftInvOn_invFunOn
  have es : (D.mark ∘ i) '' (j '' L.pts) = D.base := by
    rw [← image_comp]
    exact EqOn.image_eq (fun _ hx => congrArg D.mark (hi hx))
  let W : Side P := {
    toST := D.toST
    mark := D.mark ∘ i
    reg := hD.reg
    vac := hD.vac
    src := j '' L.pts
    srcOpen := hj.relOpen hL P.good le_top hLo
    emb := hD.emb.relEmbedding.comp (hj.relEmbedding.homeoOn hi).symm.relEmbedding
    real := by
      rintro _ ⟨x, hx, rfl⟩
      exact real_restrict hL hLo hj hD hi hx (hd hx)
    sc := hD.sc
    baseOk := es.symm ▸ hD.base
    based := hD.based }
  obtain ⟨f, hf⟩ := h.plus W
  rw [← es]
  refine ⟨f, hf.prefixOf, fun x hx => ?_⟩
  have e : f (D.mark (i (j x))) = U.mark (j x) := hf.marks (mem_image_of_mem j hx)
  rwa [hi hx] at e

end CBG

-- end internal

public section

namespace Dev

variable {M L : Atlas 3} {D E : Dev M} {Λ : ℝ} {d : CData M} {J : ℕ∞}

/-- Existence of the maximal globally hyperbolic development. -/
theorem exists_MG (hM : M.Good ⊤) (ho : M.Open)
    (hne : M.pts.Nonempty)
    (hsc : SecondCountableTopology M.pts) (hJ : 100 ≤ J) (hd : d.Valid M Λ J) :
    ∃ D : Dev M, D.MG Λ d := /-impl-/ by
  let P : CBG.Prob := ⟨M, hM, ho, Λ, d⟩
  have ready : CBG.Ready P := by
    refine ⟨hne, hsc, fun x hx => ?_⟩
    obtain ⟨c, hc, hxc⟩ := hM.cover x hx
    exact (P.seed hJ hd hc hxc).1
  obtain ⟨U, h⟩ := CBG.exists_final ready
  exact ⟨_, h.mg⟩

/-- Isometries fixing the marking are unique. -/
theorem Develops.agree (hD : D.Develops Λ d) (hE : E.Develops Λ d)
    (hM : M.Good ⊤) (ho : M.Open)
    {f g : D → E} (hf : D.Arrow E f) (hg : D.Arrow E g) :
    EqOn f g D.pts := /-impl-/ by
  let P : CBG.Prob := ⟨M, hM, ho, Λ, d⟩
  have af := ((P.wrap hD).arrow (P.wrap hE) rfl rfl).mp hf
  have ag := ((P.wrap hD).arrow (P.wrap hE) rfl rfl).mp hg
  exact af.agree ag

/-- Uniqueness of MG up to marked isometry. -/
theorem MG.unique (hD : D.MG Λ d) (hE : E.MG Λ d)
    (hM : M.Good ⊤) (ho : M.Open) :
    ∃ f g, D.Arrow E f ∧ E.Arrow D g ∧
      LeftInvOn g f D.pts ∧ LeftInvOn f g E.pts := /-impl-/ by
  let P : CBG.Prob := ⟨M, hM, ho, Λ, d⟩
  obtain ⟨f, hf⟩ := hE.universal D hD.toDevelops
  obtain ⟨g, hg⟩ := hD.universal E hE.toDevelops
  let U := P.wrap hD.toDevelops
  let V := P.wrap hE.toDevelops
  have af := (U.arrow V rfl rfl).mp hf
  have ag := (V.arrow U rfl rfl).mp hg
  exact ⟨f, g, hf, hg, (ag.comp af).agree .refl, (af.comp ag).agree .refl⟩

/-- Recovery of the regularity level. In particular this applies to MG. -/
theorem Develops.atLevel (hD : D.Develops Λ d) (hM : M.Good ⊤) (ho : M.Open)
    (hJ : 100 ≤ J) (hd : d.Valid M Λ J) :
    D.AtLevel J := /-impl-/ by
  let P : CBG.Prob := ⟨M, hM, ho, Λ, d⟩
  let U := P.wrap hD
  exact ⟨U.level hJ hd, fun _ hc _ hx => (P.seed hJ hd hc hx).2 U ((hM.valid hc).mem hx)⟩

/-- The marking is locally a temporal slice. -/
theorem Develops.slice (hD : D.Develops Λ d) (hM : M.Good ⊤) (ho : M.Open) :
    D.Slice D.base := /-impl-/ by
  let P : CBG.Prob := ⟨M, hM, ho, Λ, d⟩
  exact (P.wrap hD).slice

/-- The future half is a forward development. -/
theorem Develops.cut (hD : D.Develops Λ d) (hM : M.Good ⊤) (ho : M.Open) :
    D.cut.Forward Λ d := /-impl-/ by
  let P : CBG.Prob := ⟨M, hM, ho, Λ, d⟩
  exact CBG.Side.forward (A := (P.wrap hD).cut) rfl

/-- Connected data give a connected development. -/
theorem Develops.connected (hD : D.Develops Λ d) (hM : M.Good ⊤) (ho : M.Open)
    (hc : IsConnected M.pts) : IsConnected D.pts := /-impl-/ by
  let P : CBG.Prob := ⟨M, hM, ho, Λ, d⟩
  exact (P.wrap hD).connected hc

/-- Forward developments on part of the initial surface occur in MG. -/
theorem MG.of_forward_on (hD : D.MG Λ d) (hM : M.Good ⊤) (ho : M.Open)
    (hne : M.pts.Nonempty)
    (hL : L.Good ⊤) (hLo : L.Open)
    {j : L → M} (hj : L.Embedding M ⊤ j)
    {A : Dev L} {a : CData L} (hA : A.Forward Λ a)
    (hh : EqOn a.1 (L.pullData M j d).1 L.pts)
    (hk : EqOn a.2 (L.pullData M j d).2 L.pts) :
    ∃ f : A → D, A.PrefixOf D.toST A.base D.base f ∧
      EqOn (f ∘ A.mark) (D.mark ∘ j) L.pts := /-impl-/ by
  let P : CBG.Prob := ⟨M, hM, ho, Λ, d⟩
  have h := (P.wrap hD.toDevelops).mg_final hne rfl hD
  exact h.restriction hne hL hLo hj hA (fun _ hx => Prod.ext (hh hx) (hk hx))

/-- Forward developments occur in MG. -/
theorem MG.of_forward (hD : D.MG Λ d) (hM : M.Good ⊤) (ho : M.Open)
    (hne : M.pts.Nonempty)
    (hE : E.Forward Λ d) :
    ∃ f : E → D, E.PrefixOf D.toST E.base D.base f ∧ EqOn (f ∘ E.mark) D.mark M.pts := /-impl-/ by
  let P : CBG.Prob := ⟨M, hM, ho, Λ, d⟩
  have h := (P.wrap hD.toDevelops).mg_final hne rfl hD
  obtain ⟨f, hf⟩ := h.plus (P.wrapSide hE)
  exact ⟨f, hf.prefixOf, hf.marks⟩

end Dev

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
