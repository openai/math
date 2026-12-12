import OAI.Geometry.Skein.Collar.Embeddings
import OAI.Geometry.Skein.SeamGrammar.Substitution

/-!
A compatible assignment of profiles to seam edges determines a placement of the entire chamber.
-/

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

open EnhancedSewing OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Collar PhasedTangle
  FramedFamily

universe u v
variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c d : C} {x : TermContext C}

section horizon
variable {A : Type*} {l : Filter A} {f : A → Band} {b : Bool}

theorem horizon_endpoint (b : Bool) : Tendsto (·.val) (endFilter b) (𝓝 (endpoint b)) := by
  have lt : (-1 : ℝ) < 1 := by norm_num
  cases b
  · exact (map_coe_Ioo_atBot lt).le.trans nhdsWithin_le_nhds
  · exact (map_coe_Ioo_atTop lt).le.trans nhdsWithin_le_nhds

theorem tendsto_horizon_iff :
    Tendsto f l (endFilter b) ↔ Tendsto (fun x => (f x).val) l (𝓝 (endpoint b)) := by
  refine ⟨(horizon_endpoint b).comp, fun hf => ?_⟩
  cases b
  · exact tendsto_atBot.mpr fun u =>
      hf.eventually (ge_mem_nhds u.prop.1)
  · exact tendsto_atTop.mpr fun u =>
      hf.eventually (le_mem_nhds u.prop.2)

theorem near_core (W : CollaredRegion) (x : W.core) (P : W.surface.X → Band → Prop)
    (end_ : ∀ b, ∀ᶠ u in endFilter b, ∀ y, W.anchor y b → P y u) :
    ∀ᶠ z in 𝓝 x.1, ∀ y u, W.slot (y, u) = z → P y u := by
  obtain ⟨l, hl⟩ := eventually_atBot.mp (end_ false)
  obtain ⟨r, hr⟩ := eventually_atTop.mp (end_ true)
  let d : Half := ⟨max 0 (max (-l.val) r.val), le_max_left ..,
    max_lt (by norm_num) (max_lt (by linarith [l.prop.1]) r.prop.2)⟩
  have h := (W.proper d).isOpen_compl.mem_nhds
    (show x.1 ∈ _ᶜ from fun ⟨_, _, e⟩ => x.2 ⟨_, e⟩)
  filter_upwards [h] with z hz y u eq
  by_contra hn
  apply hz
  refine ⟨(y, u), fun b anchor => ?_, eq⟩
  cases b
  · have hlt : l < u := lt_of_not_ge fun ge => hn (hl u ge y anchor)
    exact ((neg_le_neg (show l.val ≤ u.val from hlt.le)).trans
      (le_max_left ..)).trans (le_max_right ..)
  · have hlt : u < r := lt_of_not_ge fun ge => hn (hr u ge y anchor)
    exact ((show u.val ≤ r.val from hlt.le).trans
      (le_max_right ..)).trans (le_max_right ..)

end horizon

namespace CollarProfile

def slide (p : CollarProfile) : BandEmbedding where
  mapBand := p.bandMap
  localDiffeo t := p.bandMap_pos.regular t
  rev := false
  strict := p.bandMap_strict

theorem FixesEnd.tendsto_bandMap {p : CollarProfile} {b : Bool} {a : ℝ} (h : p.FixesEnd b a) :
    Tendsto p.bandMap (endFilter b) (endFilter b) :=
  tendsto_horizon_iff.mpr (h.tendsto.comp (horizon_endpoint b))

theorem FixesEnd.bandMap_germ {p q : CollarProfile} {b : Bool} {a : ℝ}
    (h : p.FixesEnd b a) (k : q.FixesEnd b a) :
    p.bandMap =ᶠ[endFilter b] q.bandMap := by
  filter_upwards [(horizon_endpoint b).eventually h, (horizon_endpoint b).eventually k]
    with u hu hu'
  exact Subtype.ext (sub_left_inj.mp (hu.trans hu'.symm))

end CollarProfile

theorem Port.slot_here {Y : OpenManifold 2} {W : CollaredRegion} (p : Port Y W)
    (z : Y.X × Band) : LocalDiffeoAt (Y.prod openBand) (Inner W.chamber) p.slot z :=
  (W.localDiffeo _).comp ((p.localDiffeo z.1).prod localDiffeoAt_id)

variable {g : SeamGrammar.Background (C := C)} {h : PhaseMode}

namespace ColorModel
variable (s : ColorModel r g h c)

theorem port_eq {e e' : Edge c} {y y' : g.Y.X}
    (h : (s.port e).f y = (s.port e').f y') : e = e' ∧ y = y' := by
  by_cases he : e = e'
  · cases he; exact ⟨rfl, (s.port _).inj h⟩
  exact (disjoint_left.mp (s.disj he) (mem_range_self y) ⟨y', h.symm⟩).elim

theorem port_ne {e : Edge c} {l : r.Left c} {y : g.Y.X} {z : g.B.X} :
    (s.port e).f y ≠ (s.aux l).f z :=
  fun e => disjoint_left.mp (s.disjAux _ _) (mem_range_self y) ⟨z, e.symm⟩

variable {α : Type*}

private theorem exists_paste (u : Edge c → g.Y.X → α)
    (w : r.Left c → g.B.X → α) (x : s.region.surface.X) :
    ∃ a, (∀ e y, (s.port e).f y = x → a = u e y) ∧
      (∀ l z, (s.aux l).f z = x → a = w l z) := by
  rcases s.cover x with ⟨e,y,rfl⟩ | ⟨l,z,rfl⟩
  · refine ⟨u e y, ?_, fun _ _ eq => (s.port_ne eq.symm).elim⟩
    intro _ _ eq
    obtain ⟨rfl, rfl⟩ := s.port_eq eq
    rfl
  · exact ⟨w l z, fun _ _ eq => (s.port_ne eq).elim,
      fun _ _ eq => congrArg _ ((s.aux l).inj eq.symm)⟩

variable (u : Edge c → g.Y.X → α) (w : r.Left c → g.B.X → α)

def paste (x : s.region.surface.X) : α :=
  (exists_paste s u w x).choose

theorem paste_port (e y) : s.paste u w ((s.port e).f y) = u e y :=
  (exists_paste s u w _).choose_spec.1 e y rfl

theorem paste_aux (l z) : s.paste u w ((s.aux l).f z) = w l z :=
  (exists_paste s u w _).choose_spec.2 l z rfl

end ColorModel

namespace AffineProfiles

variable (s : ColorModel r g h c) (t : ColorModel r g h d) (p : EdgeLayout r c d)

def line : s.region.surface.X → t.region.surface.X :=
  s.paste (fun e => (t.port (p.dest e)).f)
    (fun l => (t.aux (p.can.left l)).f)

def slide : s.region.surface.X → BandEmbedding :=
  s.paste (fun e _ => (p.profiles e).slide) (fun _ _ => .refl)

theorem line_port (e y) :
    AffineProfiles.line s t p ((s.port e).f y) = (t.port (p.dest e)).f y := by
  unfold AffineProfiles.line; rw [ColorModel.paste_port]

theorem slide_port (e y) :
    slide s p ((s.port e).f y) = (p.profiles e).slide := by
  unfold slide; rw [ColorModel.paste_port]

theorem line_aux (l z) :
    AffineProfiles.line s t p ((s.aux l).f z) = (t.aux (p.can.left l)).f z := by
  unfold AffineProfiles.line; rw [ColorModel.paste_aux]

theorem slide_aux (l z) :
    slide s p ((s.aux l).f z) = .refl := by
  unfold slide; rw [ColorModel.paste_aux]

theorem localDiffeo (x) :
    LocalDiffeoAt s.region.surface t.region.surface (AffineProfiles.line s t p) x := by
  rcases s.cover x with ⟨e,y,rfl⟩ | ⟨l,z,rfl⟩
  · apply SmoothStructure.LocalDiffeoAt.cancel_right ((s.port e).localDiffeo y)
    rw [show AffineProfiles.line s t p ∘ _ = _ from funext (line_port s t p e)]
    exact (t.port _).localDiffeo y
  · apply SmoothStructure.LocalDiffeoAt.cancel_right ((s.aux l).localDiffeo z)
    rw [show AffineProfiles.line s t p ∘ _ = _ from funext (line_aux s t p l)]
    exact (t.aux _).localDiffeo z

theorem fin : (range (slide s p)).Finite := by
  apply ((finite_range fun e => (p.profiles e).slide).insert BandEmbedding.refl).subset
  rintro _ ⟨x, rfl⟩
  rcases s.cover x with ⟨e,y,rfl⟩ | ⟨l,z,rfl⟩
  · exact Or.inr ⟨e, (slide_port s p e y).symm⟩
  · exact Or.inl (slide_aux s p l z)

theorem rev (x) : (slide s p x).rev = false := by
  rcases s.cover x with ⟨e,y,rfl⟩ | ⟨l,z,rfl⟩
  · rw [slide_port]; rfl
  · rw [slide_aux]; rfl

theorem anchor (x b) (k : s.region.anchor x b) :
    t.region.anchor (AffineProfiles.line s t p x) b ∧
    Tendsto (slide s p x).mapBand (endFilter b) (endFilter b) := by
  rcases s.cover x with ⟨e,y,rfl⟩ | ⟨l,z,rfl⟩
  · rw [line_port, slide_port, t.anchor]
    rw [s.anchor] at k
    exact ⟨(p.keeps e).anchor k, (p.fixesEnd e b k).tendsto_bandMap⟩
  · rw [line_aux, slide_aux, t.anchorAux]
    exact ⟨(s.anchorAux ..).mp k, tendsto_id⟩

def affineProfiles (x : s.region.surface.X × Band) : t.region.surface.X × Band :=
  (AffineProfiles.line s t p x.1, (slide s p x.1).mapBand x.2)

theorem inj : Injective (affineProfiles s t p) := by
  rintro ⟨x, a⟩ ⟨x', b⟩ eq
  obtain ⟨h, k⟩ := Prod.mk.inj eq
  dsimp at h k
  suffices x = x' by
    cases this
    cases (slide s p x).inj k
    rfl
  rcases s.cover x with ⟨e,y,rfl⟩ | ⟨l,z,rfl⟩ <;>
    rcases s.cover x' with ⟨e',y',rfl⟩ | ⟨l',z',rfl⟩ <;>
    simp only [line_port, line_aux] at h
  · obtain ⟨d, rfl⟩ := t.port_eq h
    by_cases ne : e = e'
    · rw [ne]
    rw [slide_port, slide_port] at k
    rcases p.separated ne d with lt | lt
    · exact ((lt.lt a b).ne k).elim
    · exact ((lt.lt b a).ne k.symm).elim
  · exact (t.port_ne h).elim
  · exact (t.port_ne h.symm).elim
  · cases (t.aux _).inj h
    rfl

end AffineProfiles

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

open EnhancedSewing OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Collar PhasedTangle
  FramedFamily

universe u v
variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c d : C} {x : TermContext C}

/-! Realization of a `EdgeLayout` on the whole chamber. -/

variable {g : SeamGrammar.Background (C := C)} {h : PhaseMode}
variable (s : ColorModel r g h c) (t : ColorModel r g h d) (p : EdgeLayout r c d)

theorem window_cases (W : CollaredRegion) (x : W.chamber.inside.X) :
    x ∈ W.core ∨ ∃ y, W.slot y = x := or_iff_not_imp_left.mpr not_not.mp

structure RealizedLayout where
  f : s.region.chamber.inside.X → t.region.chamber.inside.X
  core : MapsTo f s.region.core t.region.core
  coreAddress (x : s.region.core) : s.coreAddress x = t.coreAddress ⟨f x.1, core x.2⟩
  slot (y) : f (s.region.slot y) = t.region.slot (AffineProfiles.affineProfiles s t p y)

namespace RealizedLayout

theorem exists_realizedLayout (k : Nonempty (↥s.region.core) → Nonempty (Bridge s t)) :
    Nonempty (RealizedLayout s t p) := by
  have ex (x : s.region.chamber.inside.X) :
      ∃ y, (∀ hx : x ∈ s.region.core, ∃ hy, s.coreAddress ⟨x, hx⟩ = t.coreAddress ⟨y, hy⟩) ∧
        (∀ z, s.region.slot z = x → y = t.region.slot (AffineProfiles.affineProfiles s t p z)) := by
    rcases window_cases s.region x with hx | ⟨z,rfl⟩
    · obtain ⟨u⟩ := k ⟨⟨x, hx⟩⟩
      obtain ⟨y, e, -⟩ := u.core ⟨x, hx⟩
      exact ⟨y.1, fun _ => ⟨y.2, e⟩, fun _ he => (hx ⟨_, he⟩).elim⟩
    · refine ⟨t.region.slot (AffineProfiles.affineProfiles s t p z), fun hx => (hx ⟨z, rfl⟩).elim,
          ?_⟩
      intro _ e
      rw [s.region.inj e]
  choose f core slot using ex
  exact ⟨⟨f, fun _ hx => (core _ hx).choose,
    fun x => (core _ x.2).choose_spec, fun _ => slot _ _ rfl⟩⟩

variable {s t p}
variable (a : RealizedLayout s t p)

theorem inj : Injective a.f := by
  intro x y e
  rcases window_cases s.region x with hx | ⟨x,rfl⟩ <;>
    rcases window_cases s.region y with hy | ⟨y,rfl⟩
  · suffices (⟨x, hx⟩ : s.region.core) = ⟨y, hy⟩ from congrArg Subtype.val this
    apply s.inj
    rw [a.coreAddress, a.coreAddress]
    exact congrArg _ (Subtype.ext e)
  · rw [a.slot] at e
    exact (a.core hx ⟨_, e.symm⟩).elim
  · rw [a.slot] at e
    exact (a.core hy ⟨_, e⟩).elim
  · rw [a.slot, a.slot] at e
    rw [AffineProfiles.inj _ _ _ (t.region.inj e)]

theorem port (e y u) :
    a.f ((s.port e).slot (y, u)) =
    (t.port (p.dest e)).slot (y, (p.profiles e).bandMap u) := by
  simp only [Port.slot, comp_apply, Prod.map_apply, id_eq, a.slot, AffineProfiles.affineProfiles,
      AffineProfiles.line_port,
    AffineProfiles.slide_port]
  rfl

theorem aux (l z) :
    a.f ((s.aux l).slot z) = (t.aux (p.can.left l)).slot z := by
  cases z
  simp only [Port.slot, comp_apply, Prod.map_apply, id_eq, a.slot, AffineProfiles.affineProfiles,
      AffineProfiles.line_aux,
    AffineProfiles.slide_aux]
  rfl

variable (i : Bridge s t)

theorem germ (x : s.region.core) : i.place.f =ᶠ[𝓝 x.1] a.f := by
  have key (b) :
      ∀ᶠ u in endFilter b, ∀ y, s.region.anchor y b →
        i.place.f (s.region.slot (y, u)) = a.f (s.region.slot (y, u)) := by
    have every : ∀ᶠ u in endFilter b, ∀ e, r.Anchor e b → ∀ y,
        i.place.f ((s.port e).slot (y, u)) = a.f ((s.port e).slot (y, u)) := by
      rw [eventually_all]
      intro e
      by_cases k : r.Anchor e b
      · filter_upwards [i.germ e _ b (p.keeps e) k,
          (horizon_endpoint b).eventually (p.fixesEnd _ _ k)] with u hui hup _ y
        rw [a.port]
        exact hui _ hup _
      · exact Eventually.of_forall fun _ g => (k g).elim
    filter_upwards [every] with u hu y k
    rcases s.cover y with ⟨e,y,rfl⟩ | ⟨l,z,rfl⟩
    · exact hu e ((s.anchor ..).mp k) y
    · exact (i.aux l _ (z, u)).trans (a.aux l (z, u)).symm
  filter_upwards [near_core s.region x _ key] with z hz
  rcases window_cases s.region z with k | ⟨⟨y,u⟩,rfl⟩
  · obtain ⟨y, e, h⟩ := i.core ⟨z, k⟩
    exact h.trans (congrArg Subtype.val (t.inj (e.symm.trans (a.coreAddress _))))
  exact hz y u rfl

def RequiresBridge (s : ColorModel r g h c) := Nonempty (↥s.region.core) ∨ r.Left c

theorem pos (k : RequiresBridge s → Nonempty (Bridge s t)) :
    Manifold.Orientation.PreservesOrientation s.region.chamber.inside.orientation
      t.region.chamber.inside.orientation a.f := by
  apply Manifold.Orientation.positive_of
  intro x
  rcases window_cases s.region x with hx | ⟨⟨x,u⟩,rfl⟩
  · obtain ⟨j⟩ := k (.inl ⟨⟨x, hx⟩⟩)
    exact (j.place.preservesOrientation.pointwise x).germ (a.germ j ⟨x, hx⟩)
  rcases s.cover x with ⟨e,y,rfl⟩ | ⟨l,z,rfl⟩
  · have d :
        g.Y.cylinder.inside.orientation = Manifold.Orientation.rightFirst g.Y.orientation
          Manifold.Orientation.bandOrientation :=
      Manifold.Orientation.withBand_eq _
    have v :
        Manifold.Orientation.PreservesOrientation g.Y.cylinder.inside.orientation
          g.Y.cylinder.inside.orientation
        (Prod.map id (p.profiles e).bandMap) := by
      rw [d]; exact (Manifold.Orientation.PreservesOrientation.identity g.Y.orientation).prod (p.profiles e).bandMap_pos
    have m := v.comp (t.positive (p.dest e))
    exact ((s.positive e).pointwise (y, u)).of_comp_right
      ((m.pointwise (y, u)).germ (.of_forall fun _ => (a.port e _ _).symm))
  · obtain ⟨j⟩ := k (.inr l)
    exact (j.place.preservesOrientation.pointwise _).germ (((s.aux l).slot_here (z, u)).lift
      (.of_forall fun w => (j.aux l _ w).trans (a.aux l w).symm))

def embedding (k : RequiresBridge s → Nonempty (Bridge s t)) : Embedding s.region t.region where
  ambient := ⟨a.f, a.pos k, a.inj⟩
  core := a.core
  base := AffineProfiles.line s t p
  localDiffeo := AffineProfiles.localDiffeo s t p
  profile := AffineProfiles.slide s p
  fin := AffineProfiles.fin s p
  slot x u := a.slot (x, u)
  anchor x b e := by
    simp only [BandEmbedding.activePlacement, AffineProfiles.rev, Bool.false_xor]
    exact AffineProfiles.anchor s t p x b e

theorem match_embedding (k : RequiresBridge s → Nonempty (Bridge s t)) :
    Matches s t p (a.embedding k) :=
  ⟨a.coreAddress, a.port, a.aux⟩

end RealizedLayout

namespace Realization
variable (G : Realization r h)

abbrev targetRegion (c : C) := (G.colorModel c).region

theorem anchored (k : RealizedLayout.RequiresBridge (G.colorModel c)) : r.Anchored c := by
  rcases k with ⟨⟨x,hx⟩⟩ | ⟨e,k⟩
  · obtain ⟨e, _, b, k, -⟩ := G.share (c := c) (x := ⟨x, hx⟩) rfl
    exact ⟨e, b, k⟩
  · exact ⟨e, _, k⟩

def realizedLayout (p : EdgeLayout r c d) : RealizedLayout (G.colorModel c) (G.colorModel d) p :=
  (RealizedLayout.exists_realizedLayout _ _ _ fun k => G.hasBridge (G.anchored (.inl k)) p.can).some

def embedding (p : EdgeLayout r c d) : Embedding (G.targetRegion c) (G.targetRegion d) :=
  (G.realizedLayout p).embedding fun k => G.hasBridge (G.anchored k) p.can

theorem embedding_matches (p : EdgeLayout r c d) :
    Matches (G.colorModel c) (G.colorModel d) p (G.embedding p) :=
  (G.realizedLayout p).match_embedding _

end Realization

namespace Matches

variable {s t p}
variable {q q' : Embedding s.region t.region}

theorem eq_core (k : Matches s t p q) {p' : EdgeLayout r c d}
    (k' : Matches s t p' q') : EqOn q.ambient.f q'.ambient.f s.region.core :=
  fun x hx => congrArg Subtype.val
    (t.inj ((k.core ⟨x, hx⟩).symm.trans (k'.core _)))

theorem unique (k : Matches s t p q) (k' : Matches s t p q') : q = q' := by
  apply Collar.Embedding.ext
  funext x
  rcases window_cases s.region x with hx | ⟨⟨x,u⟩,rfl⟩
  · exact k.eq_core k' hx
  rcases s.cover x with ⟨e,y,rfl⟩ | ⟨l,z,rfl⟩
  · exact (k.slot e y u).trans (k'.slot ..).symm
  · exact (k.aux l (z, u)).trans (k'.aux l _).symm

theorem refl (s : ColorModel r g h c) :
    Matches s s (.id _ _) (.refl _) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem trans {m : C} {w : ColorModel r g h m} {p₂ : EdgeLayout r d m}
    {v : Embedding t.region w.region} (k : Matches s t p q) (l : Matches t w p₂ v) :
    Matches s w (p.trans p₂) (q.seq v) where
  core x := (k.core x).trans (l.core _)
  slot e y u := (congrArg v.ambient.f (k.slot e y u)).trans (l.slot ..)
  aux j z := (congrArg v.ambient.f (k.aux j z)).trans (l.aux (p.can.left j) z)

end Matches

namespace Realization

variable {m : C} (G : Realization r h)

theorem embedding_id (c : C) : G.embedding (.id r c) = .refl _ :=
  (G.embedding_matches _).unique (.refl _)

theorem embedding_trans (p : EdgeLayout r c d) (p₂ : EdgeLayout r d m) :
    G.embedding (p.trans p₂) = (G.embedding p).seq (G.embedding p₂) :=
  (G.embedding_matches _).unique ((G.embedding_matches _).trans (G.embedding_matches _))

abbrev port {c} := (G.colorModel c).port

abbrev aux {c} := (G.colorModel c).aux

theorem f_port (p : EdgeLayout r c d) (e y) :
    (G.embedding p).base ((G.port e).f y) = (G.port (p.dest e)).f y :=
  AffineProfiles.line_port ..

theorem d_port (p : EdgeLayout r c d) (e y) :
    (G.embedding p).profile ((G.port e).f y) = (p.profiles e).slide :=
  AffineProfiles.slide_port ..

theorem f_aux (p : EdgeLayout r c d) (l z) :
    (G.embedding p).base ((G.aux l).f z) = (G.aux (p.can.left l)).f z :=
  AffineProfiles.line_aux _ _ _ l z

theorem d_aux (p : EdgeLayout r c d) (l z) :
    (G.embedding p).profile ((G.aux l).f z) = .refl :=
  AffineProfiles.slide_aux _ _ l z

theorem rev (p : EdgeLayout r c d) (x) : ((G.embedding p).profile x).rev = false :=
  AffineProfiles.rev ..

theorem embedding_same {p p' : EdgeLayout r c d} (dest : p.dest = p'.dest) :
    (G.embedding p).Equivalent (G.embedding p') where
  core := (G.embedding_matches _).eq_core (G.embedding_matches _)
  rev x := by rw [G.rev,G.rev]
  f := by
    funext x
    rcases (G.colorModel _).cover x with ⟨e,y,rfl⟩ | ⟨l,z,rfl⟩
    · rw [G.f_port, G.f_port, dest]
    · rw [G.f_aux, G.f_aux]
  germ x b k := by
    rcases (G.colorModel _).cover x with ⟨e,y,rfl⟩ | ⟨l,z,rfl⟩
    · rw [G.d_port, G.d_port]
      rw [(G.colorModel _).anchor] at k
      have h := p.fixesEnd _ _ k
      rw [dest] at h
      exact h.bandMap_germ (p'.fixesEnd _ _ k)
    · rw [G.d_aux, G.d_aux]

end Realization

end

end OAI.Geometry.Skein.SeamGrammar
