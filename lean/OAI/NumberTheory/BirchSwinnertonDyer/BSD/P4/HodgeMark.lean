module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PsiImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Paint

/-!
# Through the arch slot

At a hard precision, taking the arch prefix through a long enough
mark captures restriction to the leg. Here we compare the gauges
that will express this as an evaluation on pane expansions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context}

namespace WX

variable {W : WX C}

local notation "aq" => Glass.rat C.R

/-! ## Increasing fees for the gauges -/

variable {X : W.RatSh} {a b c : W.vpG (Glass.rat C.R)}
variable {d e f : W.T} {N : W.α → ℝ}

/-- The gauge is unchanged through an increase. -/
def Holds (l : d ≤ e) (r : W.SunGauge X d a) (s : W.SunGauge X e a) : Prop :=
  r.Rel s ((Γ X).go l) (𝟙 _)

namespace Holds

variable {l : d ≤ e} {m : e ≤ f} {r : W.SunGauge X d a} {s : W.SunGauge X e a}
  {u : W.SunGauge X f a}

lemma rel (h : Holds l r s) : r.Rel s ((Γ X).go l) (𝟙 _) := h

lemma trans (h : Holds l r s) (k : Holds m s u) :
    Holds (l.trans m) r u := by
  have j := h.rel.comp k.rel
  rw [Category.id_comp, Functor.go_go] at j
  exact j

lemma tail (h : Holds l r s) (k : Holds (l.trans m) r u) : Holds m s u := by
  rw [Holds, ← RepBy.send_eq]
  have j := k.rel.send
  rw [← Functor.go_go _ l m, RepBy.send_comp _ s, h.rel.send, Category.id_comp] at j
  exact j

lemma ext {t} (h : Holds l r s) (k : Holds l r t) : s = t :=
  r.uniq_post s (e := r.backIso s (Iso.refl _))
    (by rw [RepBy.backIso_hom, Iso.refl_hom]; exact r.rel_back ..)
    (by rw [RepBy.backIso_hom, Iso.refl_hom, h.rel.back]; exact k.rel)

def lift (r : W.SunGauge X d a) (h : IsIso ((Γ X).go l)) :
    W.SunGauge X e a :=
  r.pre (asIso ((Γ X).go l)).symm

lemma holds_lift (r : W.SunGauge X d a) (h : IsIso ((Γ X).go l)) :
    Holds l r (lift r h) :=
  RepBy.Rel.symm (i := Iso.refl _) (r.rel_pre _)

lemma steady (h : Holds l r s) (N) :
    (polish N r).send (polish N s) ((Γ _).go l) = 𝟙 _ := by
  have j := (Gleam.go N l h.rel).send
  rw [portray_map, (W.toPrec N).map_id] at j
  exact j

end Holds

variable {ps qs zs : List (Cut W.T)} {x y z : W.α → Wrd W.I}

namespace Shine
variable {r : W.Gem ps x d a} {s : W.Gem qs y d b} {t : W.Gem zs z d c}
variable {i : W.stone N ps x ⟶ W.stone N qs y} {g : W.RayHom a b}

lemma equation (h : Shine N r s i g) {j k} (e : Shine N r s j k) (m : i = j) :
    W.portray N g = W.portray N k := by
  subst j
  exact h.unique e

lemma follows (h : Shine N r s i g) {j k} (e : Shine N s t j k) :
    Shine N r t (i ≫ j) (g ≫ k) := by
  rw [Shine, Γmap_comp, NatTrans.comp_app]
  exact h.comp e

lemma rise {r' s'} {l : d ≤ e} (h : Shine N r s i g)
    (u : Holds l r r') (v : Holds l s s') :
    Shine N r' s' i g := by
  apply Gleam.of_send
  have j := congrArg ((polish N r).send (polish N s')) ((Γmap i).go_naturality l)
  rw [RepBy.send_comp _ (polish N r'), RepBy.send_comp _ (polish N s),
      u.steady, v.steady, Category.id_comp, Category.comp_id, h.send] at j
  exact j

end Shine

lemma Step.Vault.holds {V : WX C} {p : W.Step V}
    {r : W.Gem ps x d a} {s : W.Gem ps x e a}
    {ps' x'} (A : p.Vault ps ps' x x')
    {d' e'} (ed : p.tm d = d') (ee : p.tm e = e')
    {l : d ≤ e} (h : Holds l r s) (l' : d' ≤ e') :
    Holds l' (A.gem ed r) (A.gem ee s) := by
  rw [Holds, ← (p.pullG aq).map_id]
  exact p.go_rel A.src A.tgt A.sync ed ee l l' (p.along_step ..) (p.along_step ..) h.rel

/-! ## Integral gauges -/

abbrev mount {α : W.vp} (r : RepAt (W.stage (.clear _) ps x) d α) :
    W.Gem ps x d (((aq).pushVP W).obj α) :=
  ((W.shelf ps x).box d).moreRep (g := .clear _) aq r

lemma Step.Vault.gem_mount {V : WX C} {p : W.Step V} {qs y} {d'}
    {α : W.vp} (r : RepAt (W.stage (.clear _) ps x) d α)
    (A : p.Vault ps qs x y) (ed : p.tm d = d')
    (u : (W.shelf ps x).Blank) (v : (V.shelf qs y).Blank) :
    A.gem ed (mount r) = mount (p.stepRep u v (A.sync.box ed) r) :=
  (p.stepRep_more u v (A.sync.box ed) r aq).symm

abbrev mill {α β : W.vp} (f : α ⟶ β) :
    W.RayHom (((aq).pushVP W).obj α) (((aq).pushVP W).obj β) :=
  W.toReal.map (((aq).pushVP W).map f)

lemma holds_mount {α : W.vp}
    {r : RepAt (W.stage (.clear _) ps x) d α} {s : RepAt (W.stage (.clear _) ps x) e α}
    {l : d ≤ e}
    (h : r.Rel s ((Γ _).go l) (𝟙 _)) :
    Holds l (mount r) (mount s) := by
  rw [Holds, ← ((aq).pushVP W).map_id]
  exact (((W.shelf ps x).box d).along_more (g := .clear _) aq r).rel
    (((W.shelf ps x).box e).along_more (g := .clear _) aq s) h
    ((W.shelf ps x).go_more (.clear _) aq l)

lemma shine_mount {α β : W.vp} (N)
    {r : RepAt (W.stage (.clear _) ps x) d α} {s : RepAt (W.stage (.clear _) qs y) d β}
    (i : W.stage (.clear _) ps x ⟶ W.stage (.clear _) qs y) {f}
    (h : r.Rel s ((Γmap i).app d) f) :
    Shine N (mount r) (mount s)
      ((W.shPrec N).map (castMap (.clear _) aq i)) (mill f) :=
  Gleam.pushed N _ ((((W.shelf ps x).box d).along_more (g := .clear _) aq r).rel
    (((W.shelf qs y).box d).along_more (g := .clear _) aq s) h
    (by
      rw [Box.skip_def, Box.skip_def]
      exact ((W.shelf ps x).rel_castHom (W.shelf qs y) (.clear _) aq i).square_skip rfl))

abbrev propπ (W : WX C) (ps x) : W.slat [] x ⟶ W.slat ps x :=
  QSlot.π (W.XQ x) ps

abbrev plaque (W : WX C) (N ps x) : W.stone N [] x ⟶ W.stone N ps x :=
  (W.shPrec N).map (W.propπ ps x)

lemma Chisel.plaque_edge (j : W.Chisel N ps qs) (hx : W.Valid x) :
    W.plaque N ps x ≫ j.edge hx = W.plaque N qs x :=
  j.stoneπ_edge hx

abbrev tool (N : W.α → ℝ) (i : W.stage (.clear _) ps x ⟶ W.stage (.clear _) qs y) :
    W.stone N ps x ⟶ W.stone N qs y :=
  (W.shPrec N).map (castMap (.clear _) aq i)

variable (N)

lemma toolπ : tool N (ps := []) (QSlot.π (W.XG (.clear _) x) ps) = W.plaque N ps x := by
  rw [tool, castMap_π]
  rfl

lemma tool0 (op : ∀ i, WOp (x i) (y i)) :
    tool N (W.station.eval0 ps op) =
      (W.shPrec N).map (W.evalG0 aq ps op) :=
  congrArg (W.shPrec N).map ((W.shelf ps x).castSat_nat (W.shelf ps y) (.clear _) aq _)

lemma tool_comp (i : W.stage (.clear _) ps x ⟶ W.stage (.clear _) qs y)
    (j : W.stage (.clear _) qs y ⟶ W.stage (.clear _) zs z) :
    tool N (i ≫ j) = tool N i ≫ tool N j := by
  rw [tool, castMap, (W.shelf ps x).castHom_comp (W.shelf qs y)]
  exact (W.shPrec N).map_comp _ _

lemma tool_res (j : W.Chisel N ps qs) (hx : W.Valid x) (u : QSlot.Restr (W.XG (.clear _) x) ps qs) :
    tool N (QSlot.res (W.XG (.clear _) x) ps qs u) = j.edge hx := by
  rw [tool, castMap_res]
  exact (j.edge_rat hx _).symm

end WX

namespace Bead.Scroll

open WX

variable (S : Scroll C) (s : Spec) (τ : ℕ) {P Q : Width}

abbrev slate (w : Wrd Unit) : S.W.vpG (.rat _) :=
  (S.via (gq C)).obj (ground C s w τ)

/-- Gauge for the bead at any increased width. -/
def plinth (w : Wrd Unit) (hp : nominal C ≤ P) :
    S.W.Gem [S.band s τ] (fun _ => w) (S.twist P) (S.slate s τ w) :=
  Holds.lift (S.groundQ s w τ) (S.band_datum_iso s w τ hp)

lemma plinth_base (w) (hp : nominal C ≤ P) :
    Holds (S.datum_le hp) (S.groundQ s w τ) (S.plinth s τ w hp) :=
  Holds.holds_lift ..

lemma plinth_holds (w) (hp : nominal C ≤ P) (l : P ≤ Q) :
    Holds (S.twist_mono l) (S.plinth s τ w hp) (S.plinth s τ w (hp.trans l)) :=
  (S.plinth_base s τ w hp).tail (S.plinth_base s τ w (hp.trans l))

abbrev leafVP {w} (A : Book C s w) (P) :=
  ((gq C).pushVP S.W).obj (S.page A P)

abbrev album {w} (A : Book C s w) (hp : eaves C s w ≤ P) :
    S.W.Gem [] (fun _ => w) (S.twist P) (S.leafVP s A P) :=
  mount (S.pageRep A hp)

lemma shine_page (N) {w} (A : Book C s w) (hp : eaves C s w ≤ P) :
    Shine N (S.album s A hp)
      (S.plinth s τ w ((eaves_nominal _ _ _).trans hp)) (S.W.plaque N [S.band s τ] (fun _ => w))
      (S.W.toReal.map (S.pageRestrict A P τ)) := by
  have h := ((S.pageQ A hp).rel_back _ (S.pageRestrict A P τ)).comp
    (S.plinth_base s τ w ((eaves_nominal _ _ _).trans hp)).rel
  rw [S.page_restriction, Category.comp_id] at h
  exact Gleam.pushed N (S.W.propπ _ _) h

section
variable {N : S.W.α → ℝ} (u : S.W.Radiant N)
    (hp : nominal C ≤ P)

lemma holds_jewel :
    Holds (S.datum_le hp) (u.jewel () s τ 1) (S.plinth s τ 1 hp) := by
  have k := S.plinth_base s τ 1 hp
  rw [groundQ, S.ground_scalar] at k
  exact k

lemma holds_jewel_plus (V : Primary) (c) :
    Holds (S.datum_le hp) (u.jewel () s τ (plus V c)) (S.plinth s τ (plus V c) hp) := by
  have k := S.plinth_base s τ (plus V c) hp
  rw [groundQ, S.ground_plus] at k
  exact k

abbrev currentZone (φ : LocallyConstant ArchSector ℤ) :
    S.W.RayHom (S.slate s τ 1) (S.slate s τ 1) :=
  S.stem.pullReal (ripple C s τ φ).sound

abbrev drain (V : Primary) (i : V.obj.ι) : S.W.RayHom (S.slate s τ (plus V s.lo)) (S.slate s τ 1) :=
  S.stem.pullReal (ray C s ((family C s).asc V τ)) ≫
    S.stem.pullReal (sluice C s τ V i).sound

include u

lemma shine_zone (φ) :
    Shine N (S.plinth s τ 1 hp) (S.plinth s τ 1 hp) (S.W.zone N _ () φ)
      (S.currentZone s τ φ) :=
  let h := S.holds_jewel s τ u hp
  Shine.rise ((ripple C s τ φ).shine u ()) h h

lemma shine_drain (V : Primary) (i) :
    Shine N (S.plinth s τ (plus V s.lo) hp) (S.plinth s τ 1 hp)
      (S.W.bar N _ () V (fun _ => s.lo) i) (S.drain s τ V i) := by
  rw [← u.carveAsc_bar () s τ V i]
  exact Shine.rise
    (Shine.follows (u.streams_carveAsc () s τ V) ((sluice C s τ V i).shine u ()))
    (S.holds_jewel_plus s τ u hp V s.lo) (S.holds_jewel s τ u hp)

end

variable {S}

/-! ## Gauges on the arch slot -/

namespace Run

variable (n : S.Run) {h : ℝ}

abbrev sliver (h : ℝ) :=
  ((gq C).pushVP S.W).obj (n.paneVP h)

abbrev lens (e : P infinity = h) :
    S.W.Gem [n.z] 1 (S.twist P) (n.sliver h) :=
  mount (n.paneRep e)

lemma holds_lens (e : P infinity = h) (e' : Q infinity = h) (l : P ≤ Q) :
    Holds (S.twist_mono l) (n.lens e) (n.lens e') :=
  holds_mount (n.paneRep_go e e' l)

variable (N : S.W.α → ℝ) (e : P infinity = h)

/-- Scalar expansion. -/
lemma shine_read (hp : eaves C s 1 ≤ P) :
    Shine N (S.album s (wireBook C s) hp) (n.lens e)
      (S.W.plaque N _ _) (mill (n.read e)) := by
  rw [← toolπ]
  exact shine_mount N _ (n.rel_readPage s hp e)

/-- Painting. -/
lemma shine_paint (φ) :
    Shine N (n.lens e) (n.lens e)
      ((S.W.shPrec N).map (S.W.evalG0 (.rat _) [n.z] (n.paintOp φ)))
      (mill (n.paint h φ)) := by
  rw [← tool0]
  exact shine_mount N _ (n.paneRep_paint φ e)

lemma shine_primary (V : Primary) (hp : eaves C s (plus V s.lo) ≤ P) (i : V.obj.ι) :
    Shine N (S.album s (primaryBook C s V) hp) (n.lens e)
      (S.W.plaque N _ _ ≫
        (S.W.shPrec N).map (S.W.evalG0 (.rat _) [n.z] (n.rowOp V s.lo i)))
      (mill (n.readPrimary s V i hp e)) := by
  rw [← tool0, ← toolπ, ← tool_comp]
  exact shine_mount N _ (n.rel_readPrimary s V i hp e)

lemma chisel_crop (m : S.Run) (l : m.j ≤ n.j) :
    S.W.Chisel N [n.z] [m.z] :=
  Chisel.mono (.refl _ _ _) (by simpa using z_mono l)

lemma shine_crop (m : S.Run) (l : m.j ≤ n.j) :
    Shine N (n.lens e) (m.lens e)
      ((n.chisel_crop N m l).edge S.W.valid_paper) (mill (n.crop m h)) := by
  have u : QSlot.Restr (S.W.XG (.clear _) 1) [n.z] [m.z] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact (QSlot.killed _ (List.mem_singleton_self _)).mono (z_mono l)
  rw [← tool_res N _ _ u]
  exact shine_mount N _ (n.paneRep_crop m e l)

end Run

/-! ## Compatibility with steps -/

namespace Batch

variable (f : S.Batch) (n : S.Run)

abbrev paneVault : f.step.Vault [n.z] [(f.run n).z] 1 1 where
  src := (n.paneSolid _).blank.push (Glass.rat _)
  tgt := ((f.run n).paneSolid _).blank.push (Glass.rat _)
  sync := f.paneTrayMatch n

lemma lens_step {h} (e : P infinity = h) :
    (f.paneVault n).gem (step_twist f.step P) (n.lens e) =
      (f.run n).lens e := by
  exact ((f.paneVault n).gem_mount (n.paneRep e) (step_twist f.step P)
    (n.paneSolid 1).blank ((f.run n).paneSolid 1).blank).trans
      (congrArg mount (f.stepRep_pane n e))

abbrev plinthVault (w : Wrd Unit) :
    f.step.Vault [S.band s τ] [f.dst.band s τ] (fun _ => w) (fun _ => w) where
  src := S.band_blank _ _ _ S.W.loose_rat
  tgt := f.dst.band_blank _ _ _ f.dst.W.loose_rat
  sync := f.band_match w s τ

lemma ground_step (w) :
    (f.plinthVault s τ w).gem f.step.tm_base (S.groundQ s w τ) = f.dst.groundQ s w τ :=
  S.fromMaster.step.stepRep_trans f.step
    ((hub_blank ..).push (gq C))
    (f.plinthVault s τ w).src
    (f.plinthVault s τ w).tgt
    ((S.fromMaster.band_match w s τ).box S.fromMaster.step.tm_base)
    ((f.band_match w s τ).box f.step.tm_base)
    ((groundLeaf C s w τ).more (gq C))

lemma plinth_step (w) (hp : nominal C ≤ P) :
    (f.plinthVault s τ w).gem (step_twist f.step P) (S.plinth s τ w hp) =
      f.dst.plinth s τ w hp := by
  have g := (f.plinthVault s τ w).holds f.step.tm_base (step_twist f.step P)
    (S.plinth_base s τ w hp) (f.dst.datum_le hp)
  rw [ground_step] at g
  exact g.ext (f.dst.plinth_base s τ w hp)

end Batch

/-! ## Evaluation -/

namespace Run

variable {h : ℝ}

/-- Real evaluation at fixed width, at this precision.
Defined by the formula "further restrict to the leg". -/
structure Focus (n : S.Run) (N : S.W.α → ℝ)
    (hp : nominal C ≤ P) (e : P infinity = h)
    (f : S.W.RayHom (n.sliver h) (S.slate s τ 1)) : Prop where
  chisel : S.W.Chisel N [n.z] [S.band s τ]
  shine : Shine N (n.lens e) (S.plinth s τ 1 hp) (chisel.edge S.W.valid_paper) f

variable {s τ} {N : S.W.α → ℝ} {n m : S.Run}

lemma chisel_of (u : S.W.Radiant N) (long : ∀ i, s.beamCost C * N i ≤ n.j i) :
    S.W.Chisel N [n.z] [S.band s τ] :=
  u.bead_chisel () s τ (List.mem_singleton_self _) n.t long

lemma focus_of (hp : nominal C ≤ P) (e : P infinity = h)
    (v : S.W.Chisel N [n.z] [S.band s τ]) : ∃ f, n.Focus s τ N hp e f :=
  (Gleam.exists_real _ _ _).imp fun _ k => ⟨v, k⟩

namespace Focus

variable {hp : nominal C ≤ P} {e : P infinity = h}
    {f : S.W.RayHom (n.sliver h) (S.slate s τ 1)}

lemma change_width (w : n.Focus s τ N hp e f) (l : P ≤ Q) (e' : Q infinity = h) :
    n.Focus s τ N (hp.trans l) e' f :=
  ⟨w.chisel, Shine.rise w.shine (n.holds_lens e e' l) (S.plinth_holds s τ 1 hp l)⟩

lemma batch (w : n.Focus s τ N hp e f) (b : S.Batch)
    {M : b.dst.W.α → ℝ} (le : ∀ i, M i ≤ N (b.r i))
    (v : b.dst.W.Chisel M [(b.run n).z] [b.dst.band s τ]) :
    (b.run n).Focus s τ M hp e (b.step.pullReal f) :=
  ⟨v, (b.paneVault n).shine (b.plinthVault s τ 1) (b.step.precPass le) (step_twist b.step P)
    (b.lens_step n e) (b.plinth_step s τ 1 hp)
    ((b.paneVault n).hard_edge _ (b.plinthVault s τ 1) w.chisel v) w.shine⟩

/-- Compatible to a shorter duration. -/
lemma cropped (w : n.Focus s τ N hp e f) (l : m.j ≤ n.j) {g}
    (k : m.Focus s τ N hp e g) :
    S.W.portray N f = S.W.portray N (mill (n.crop m h) ≫ g) :=
  w.shine.equation ((n.shine_crop N e m l).follows k.shine)
    ((n.chisel_crop N m l).edge_trans k.chisel S.W.valid_paper)

/-- Effect on a scalar page. -/
lemma scalar (w : n.Focus s τ N hp e f) (hp' : eaves C s 1 ≤ P) :
    S.W.portray N (S.W.toReal.map (S.pageRestrict (wireBook C s) P τ)) =
      S.W.portray N (mill (n.read e) ≫ f) :=
  (S.shine_page s τ N _ hp').equation ((n.shine_read s N e hp').follows w.shine)
    (w.chisel.plaque_edge _).symm

abbrev vane (w : n.Focus s τ N hp e f) : S.W.Gnomon N [S.band s τ] () :=
  ⟨n.t, w.chisel⟩

/-- Sector weights commute through. -/
lemma sector (w : n.Focus s τ N hp e f) (u : S.W.Radiant N) (φ) :
    S.W.portray N (mill (n.paint h φ) ≫ f) =
      S.W.portray N (f ≫ S.currentZone s τ φ) :=
  ((n.shine_paint N e φ).follows w.shine).equation
    (w.shine.follows (S.shine_zone s τ u hp φ))
    ((S.W.good_zone () φ).edge_from w.vane).symm

/-- Effect on a lower primary page. -/
lemma primary (w : n.Focus s τ N hp e f) (u : S.W.Radiant N)
    (V : Primary) (hp' : eaves C s (plus V s.lo) ≤ P) (i) :
    S.W.portray N
        (S.W.toReal.map (S.pageRestrict (primaryBook C s V) P τ) ≫ S.drain s τ V i) =
      S.W.portray N (mill (n.readPrimary s V i hp' e) ≫ f) := by
  have good := S.W.good_bar S.light () V (.const _ s.lo) i
  refine ((S.shine_page s τ N _ hp').follows (S.shine_drain s τ u hp V i)).equation
    ((n.shine_primary s N e V hp' i).follows w.shine) ?_
  rw [← w.chisel.plaque_edge (S.valid (plus V s.lo)), Category.assoc, Category.assoc]
  exact congrArg (S.W.plaque N _ _ ≫ ·) (good.edge_from w.vane)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Scroll.Run.Focus
