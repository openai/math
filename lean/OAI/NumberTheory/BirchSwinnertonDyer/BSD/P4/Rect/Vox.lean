module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Hoist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.ExposureBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SightLaw.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.WideProbe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Section.FixedLift


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Stars

universe v

open scoped QuickProLimit

/-- Drapery over a rectangle, providing a reading from a wide star. -/
def Cfg.Drape (p : Cfg) (s : Scene) (A : Plate) : Prop :=
  Plate.Tiled (fun B => ∃ j : p.Crew s, Thick p.height j.val B) A

lemma Cfg.drape (p : Cfg) (A : Plate) (t : Scene) (e : t.face = A.face) :
    ∃ s, Trim s t ∧ p.Drape s A := by
  induction Plate.Tiled.small A zero_lt_one generalizing t with
  | dead d => exact ⟨t, .refl t, .dead d⟩
  | @leaf A sm =>
    obtain ⟨u, root, b⟩ := sm.exists_thick_root (p := p)
      (by linarith [p.bound]) (e.le t.root_mem)
    -- A common actual extension of t and u.
    let sum (x y : Window) : Window :=
      ⟨x.toFun + y.toFun, fun _ => add_nonneg (x.nonneg' _) (y.nonneg' _),
        x.smooth'.add y.smooth', x.compact'.add y.compact'⟩
    let s := { t with wind := fun i g => sum (t.wind i g) (u.val.wind i g) }
    have st : Trim s t := ⟨rfl, rfl, fun i _ g _ =>
      le_add_of_nonneg_right ((u.val.wind i g).nonneg' _)⟩
    have su : Trim s u.val := ⟨e.trans b.face.symm, root.symm, fun i _ g _ =>
      le_add_of_nonneg_left ((t.wind i g).nonneg' _)⟩
    exact ⟨s, st, .leaf ⟨⟨_, u.property, su⟩, b⟩⟩
  | cut hi c _ _ l r =>
    obtain ⟨u, ut, d⟩ := l t e
    obtain ⟨s, su, f⟩ := r u (ut.face.trans e)
    refine ⟨s, su.trans ut, .cut hi c (Plate.Tiled.of_le d ?_) f⟩
    rintro _ ⟨j, b⟩
    exact ⟨⟨_, j.property.1, su.trans j.property.2⟩, b⟩

namespace Valid

attribute [local instance_reducible] IP.const PIP.const

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
    {X : Raw p C} (x : Valid X)

variable {i : Finset ℝ}

private lemma wGG_epic (s : Scene) (e : i = s.face) : Epi (x.wGG s e.le) :=
  Truss.project_epi x.G (x.g_tests.post Pro.const).regular s e

/-- The draped plate descends from the wide step. -/
lemma drape_factors (s : Scene) (A : Plate) (dr : p.Drape s A)
    (e : s.face = A.face)
    (I) (c : I ≤ A.slab s.root) (ord : I.lo ≤ I.hi) (e' : i = s.face) :
    ∃ f, x.wSee s e'.le I ≫ f = x.pl A (e'.le.trans e.le) := by
  have := (x.wGS_ses s I ord).epi
  have := epi_of_epi (x.wCG s I.hi) (x.wGS s I)
  have := x.wGG_epic s e'
  let h := e'.le.trans e.le
  let q := x.wSee s e'.le I
  suffices k : kernel.ι q ≫ x.pl A h = 0 from
    ⟨Abelian.epiDesc _ _ k, Abelian.comp_epiDesc _ _ _⟩
  refine (x.sight.post PIP.const).joint dr ?_
  rintro B ab _ _ ⟨j, b⟩
  let l := e'.le.trans j.property.2.face.le
  have J : I ≤ B.slab j.val.root :=
    j.property.2.root ▸ c.trans (ab.2 _ (e.le s.root_mem))
  have fac : x.opt (p.hand j) l I ≫
      PIP.const.map (X.sight.proj (p.hand j) J) ≫ PIP.const.map (X.sight.showCell b)
      = x.pl A h ≫ PIP.const.map (X.sight.act ab) := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) ((x.beamer.beam x.G _).turn (.self (p.hand j) J) l)).trans
      ((x.beamer.formalSee_show x.G b l).trans (x.beamer.plate_act _ ab h).symm)
  rw [Category.assoc, View.post_act, ← fac, ← Category.assoc (kernel.ι q)]
  have z : kernel.ι q ≫ x.opt (p.hand j) l I = 0 := by
    rw [← x.wSee_π s e'.le I j]
    exact (kernel.condition_assoc q (limit.π (x.bStep s I) j)).trans (zero_comp ..)
  rw [z, zero_comp, zero_comp]

-- After an epic refinement, lift on kernels for the last two columns:
-- first lift to the hi stage, then subtract a lift to the lo stage.
private lemma two_lifts
    {Ul Uh Us Vl Vh Vs Z : C}
    {i : Ul ⟶ Uh} {p : Uh ⟶ Us} {j : Vl ⟶ Vh} {q : Vh ⟶ Vs}
    (a : IsSES i p) (b : IsSES j q)
    (l : Ul ⟶ Vl) (h : Uh ⟶ Vh) (s : Us ⟶ Vs) (el : Epi l)
    (L : i ≫ h = l ≫ j) (H : p ≫ s = h ≫ q)
    (f : Z ⟶ Us) (hf : f ≫ s = 0) :
    ∃ (D : C) (e : D ⟶ Z) (k : D ⟶ Uh),
      Epi e ∧ k ≫ p = e ≫ f ∧ k ≫ h = 0 := by
  have := a.epi
  obtain ⟨_, e, _, y, eq⟩ := surjective_up_to_refinements_of_epi p f
  have t : (y ≫ h) ≫ q = 0 := by
    rw [Category.assoc, ← H, ← Category.assoc, ← eq, Category.assoc, hf, comp_zero]
  obtain ⟨_, d, _, z, eq'⟩ := surjective_up_to_refinements_of_epi l (b.lift _ t)
  refine ⟨_, d ≫ e, d ≫ y - z ≫ i, inferInstance, ?_, ?_⟩
  · rw [Preadditive.sub_comp, Category.assoc, Category.assoc, a.zero, comp_zero,
      sub_zero, ← eq, Category.assoc]
  · rw [Preadditive.sub_comp, Category.assoc, Category.assoc, L,
      ← Category.assoc z, ← eq', Category.assoc, b.lift_f, sub_self]

variable {s t : Scene} {Z : PIP C}

private lemma step_lift (st : Trim s t) (hit : i = s.face)
    (I : Slab) (ord : I.lo ≤ I.hi)
    (f : Z ⟶ x.G.diagram.obj i)
    (hf : f ≫ x.wSee t (hit.le.trans st.face.le) I = 0) :
    ∃ (D : PIP C) (e : D ⟶ Z) (k : D ⟶ x.G.diagram.obj i),
      Epi e ∧ k ≫ x.wSee s hit.le I = e ≫ f ≫ x.wSee s hit.le I ∧
        k ≫ x.wGG t (hit.le.trans st.face.le) = 0 := by
  let pre : x.wStep s I ⟶ x.wStep t I :=
    limit.pre (x.bStep s I) (Truss.trim st)
  have L : x.wRaise s ord ≫ x.wCtrim st I.hi =
      x.wCtrim st I.lo ≫ x.wRaise t ord :=
    limit.map_pre (x.bRaise s ord) (Truss.trim st)
  have S : x.wGS s I ≫ pre = x.wGtrim st ≫ x.wGS t I :=
    limit.map_pre (x.bGS s I) (Truss.trim st)
  have H : (x.wCG s I.hi ≫ x.wGS s I) ≫ pre =
      x.wCtrim st I.hi ≫ x.wCG t I.hi ≫ x.wGS t I := by
    rw [Category.assoc, S, ← Category.assoc, wCG_trim, Category.assoc]
  have z : (f ≫ x.wSee s hit.le I) ≫ pre = 0 := by
    rw [Category.assoc, wSee, Category.assoc (x.wGG ..), S, wGG_trim_assoc]
    exact hf
  obtain ⟨_, e, y, _, eq, z'⟩ := two_lifts
    (x.wGS_ses _ _ ord) (x.wGS_ses _ _ ord) _ _ _ (x.wCtrim_epi st _) L H _ z
  have := x.wGG_epic s hit
  obtain ⟨_, d, _, k, eq'⟩ := surjective_up_to_refinements_of_epi
    (x.wGG s hit.le) (y ≫ x.wCG s I.hi)
  refine ⟨_, d ≫ e, k, inferInstance, ?_, ?_⟩
  · rw [wSee, ← Category.assoc k, ← eq', Category.assoc, Category.assoc,
      eq, Category.assoc d e]
  · rw [← x.wGG_trim hit.le st, ← Category.assoc k, ← eq', Category.assoc,
      Category.assoc, wCG_trim, ← Category.assoc y, z', zero_comp, comp_zero]

private lemma gg_natural (h : i ⊆ s.face) :
    x.G.diagram.map (homOfLE h) ≫ x.wGG s le_rfl = x.wGG s h := by
  apply limit.hom_ext
  intro j
  unfold wGG
  rw [Category.assoc, Truss.project_π, Truss.project_π]
  exact x.G.map_proj ..

variable {A B : Plate}

/-- A reading on the plate that can be lifted (after refinement) to a formal section
with zero restriction to the star. -/
def Quiet (e : s.face = A.face)
    (b : Z ⟶ PIP.const.obj (X.sight.cell A)) : Prop :=
  ∃ (D : PIP C) (d : D ⟶ Z) (k : D ⟶ x.G.diagram.obj s.face),
    Epi d ∧ k ≫ x.pl A e.le = d ≫ b ∧ k ≫ x.wGG s le_rfl = 0

variable {x}

lemma Quiet.activate (st : s ≤ t) (ab : A ≤ B)
    {e : s.face = A.face} (l : t.face = B.face)
    {b : Z ⟶ PIP.const.obj (X.sight.cell A)}
    (q : x.Quiet e b) : x.Quiet l (b ≫ PIP.const.map (X.sight.act ab)) := by
  obtain ⟨D, d, k, epi, eq, z⟩ := q
  refine ⟨_, _, k ≫ x.G.diagram.map (homOfLE st.1), epi, ?_, ?_⟩
  · rw [Category.assoc, pl, x.beamer.map_plate, ← x.beamer.plate_act _ ab e.le,
      ← Category.assoc, eq, Category.assoc]
  · obtain ⟨u, h⟩ := Truss.project_refine x.G (x.g_tests.post Pro.const).regular le_rfl st
    rw [Category.assoc, gg_natural, wGG, ← h, ← Category.assoc, z, zero_comp]

variable (x)

/-- Any step vanishing implies quietness at all plates on that face with narrower root. -/
lemma quiet (f : Z ⟶ x.G.diagram.obj i)
    (h : i ⊆ t.face) (I : Slab) (hf : f ≫ x.wSee t h I = 0)
    (e : t.face = A.face) (c : I ≤ A.slab t.root) (ord : I.lo ≤ I.hi) :
    x.Quiet e (f ≫ x.pl A (h.trans e.le)) := by
  obtain ⟨s, st, dr⟩ := p.drape A t e
  obtain ⟨w, eq⟩ := x.drape_factors s A dr (st.face.trans e)
    I (st.root.symm ▸ c) ord st.face.symm
  let g := f ≫ x.G.diagram.map (homOfLE h)
  have gp : g ≫ x.pl A e.le = f ≫ x.pl A (h.trans e.le) := by
    dsimp only [g]
    rw [Category.assoc, pl, x.beamer.map_plate]
  have gs : g ≫ x.wSee t le_rfl I = 0 := by
    dsimp only [g]
    rw [Category.assoc, wSee, ← Category.assoc (x.G.diagram.map _), gg_natural]
    exact hf
  obtain ⟨_, _, _, epi, pk, z⟩ := x.step_lift st st.face.symm I ord g gs
  refine ⟨_, _, _, epi, ?_, z⟩
  rw [← gp, ← eq]
  exact ((Category.assoc ..).symm.trans (congrArg (· ≫ w) pk)).trans (by
    simp only [Category.assoc])

private lemma quiet_of_star (f : Z ⟶ x.G.diagram.obj i)
    (st : s ≤ t) (hs : i ⊆ s.face) (I : Slab)
    (hf : f ≫ x.wSee s hs I = 0)
    (e : t.face = B.face) (c : I ≤ B.slab s.root) (live : B.Live) :
    x.Quiet e (f ≫ x.pl B ((hs.trans st.1).trans e.le)) := by
  let A : Plate := ⟨s.face, ⟨_, s.root_mem⟩, B.slab⟩
  have ab : A ≤ B := ⟨st.1.trans e.le, fun _ _ => le_rfl⟩
  have ord := c.1.trans ((live _ (ab.1 s.root_mem)).le.trans c.2)
  have q := (x.quiet (A := A) f hs I hf rfl c ord).activate st ab e
  rw [Category.assoc, pl, x.beamer.plate_act] at q
  exact q

private lemma silent_on_tile
    {P : Plate → Prop} {S : Sight p C} (h : SightLaw S)
    (tiles : Plate.Tiled P A)
    {U V : C} (f : U ⟶ S.cell A) (g : S.cell A ⟶ V)
    (k : ∀ (D : Plate) (ad : A ≤ D) (e : A.face = D.face), D.Live → P D →
      (f ≫ S.act ad) ≫ h.inset ad e ≫ g = 0) : f ≫ g = 0 := by
  have key {B} (t : Plate.Tiled P B) (ab : A ≤ B) (e : A.face = B.face) :
      (f ≫ S.act ab) ≫ h.inset ab e ≫ g = 0 := by
    induction t with
    | dead d => rw [(h.cell_empty _ d).eq_of_tgt (f ≫ _) 0, zero_comp]
    | @leaf B b =>
      by_cases d : B.Live
      · exact k B ab e d b
      · rw [(h.cell_empty _ d).eq_of_tgt (f ≫ _) 0, zero_comp]
    | @cut B r hr c _ _ l m =>
      have z {D} (bd : B ≤ D) (w : B.face = D.face)
          (v : (f ≫ S.act (ab.trans bd)) ≫ h.inset (ab.trans bd) (e.trans w) ≫ g = 0) :
          (f ≫ S.act ab) ≫ (S.act bd ≫ h.inset bd w) ≫ h.inset ab e ≫ g = 0 := by
        rw [Category.assoc (S.act bd), h.inset_inset_assoc, ← Category.assoc (f ≫ _),
          Category.assoc f, h.act_act]
        exact v
      rw [← Category.id_comp (h.inset ab e ≫ _), ← h.act_inset_add B hr c,
        Preadditive.add_comp, Preadditive.comp_add,
        z (B.le_left r c) rfl (l (ab.trans (B.le_left r c)) e),
        z (B.le_right r c) rfl (m (ab.trans (B.le_right r c)) e), add_zero]
  simpa only [h.act_id, Category.comp_id, h.inset_id, Category.id_comp]
    using key tiles le_rfl rfl

private lemma split_projector {r : p.Plays} (g : Gen r A)
    (ab : A ≤ B) (e : A.face = B.face) :
    ∃ k, PIP.const.map (X.sight.skim g) ≫ k =
      PIP.const.map (X.sight.act ab) ≫ (x.sight.post PIP.const).inset ab e ≫
        PIP.const.map (X.sight.skim g) := by
  obtain ⟨k, eq⟩ : ∃ k, X.sight.skim g ≫ k =
      X.sight.act ab ≫ x.sight.inset ab e ≫ X.sight.skim g := x.spec.split g ab e
  refine ⟨PIP.const.map k, ?_⟩
  rw [← PIP.const.map_comp, eq, PIP.const.map_comp, PIP.const.map_comp,
    x.sight.map_inset PIP.const (x.sight.post PIP.const)]

variable {x}

lemma Quiet.inset_skim_zero (j : p.Crew t) (g : Gen (p.hand j) A)
    (ab : A ≤ B) (e : A.face = B.face)
    {b : Z ⟶ PIP.const.obj (X.sight.cell B)} {e' : t.face = B.face}
    (q : x.Quiet e' b) :
    b ≫ (x.sight.post PIP.const).inset ab e ≫ PIP.const.map (X.sight.skim g) = 0 := by
  obtain ⟨_, d, k, epi, eq, z⟩ := q
  let h := (e'.trans e.symm).le
  obtain ⟨w, ew⟩ := x.split_projector g ab e
  rw [← cancel_epi d, ← Category.assoc, ← eq, Category.assoc, pl,
    ← x.beamer.plate_act _ ab h, Category.assoc, ← ew,
    ← Category.assoc (x.beamer.plate ..), x.beamer.plate_skim]
  have zero (I) :
      k ≫ x.opt (p.hand j) j.property.2.face.le I = 0 := by
    have u : k ≫ x.wSee t le_rfl I = 0 := by
      rw [wSee, ← Category.assoc, z, zero_comp]
    have v : k ≫ x.wSee t le_rfl I ≫ limit.π (x.bStep t I) j = 0 := by
      rw [← Category.assoc k (x.wSee ..), u, zero_comp]
    rw [x.wSee_π] at v
    exact v
  rw [← Category.assoc, ← opt, zero, zero_comp, comp_zero]

variable (x)

/-- Silence. To test vanishing on a wide step, take a generous plate,
and tile. Each live tile may be treated either by direct plate vanishing
or by propagation of silence, also through activation. -/
lemma silence {Z : PIP C} (f : Z ⟶ x.G.diagram.obj i)
    (t : Scene) (h : i ⊆ t.face) (A : Plate) (g : Gen t A)
    {P : Plate → Prop} (tiles : Plate.Tiled P A)
    (works : ∀ B, A ≤ B → ∀ e : t.face = B.face, B.Live → P B →
      (f ≫ x.pl B (h.trans e.le) = 0) ∨
      ∃ s : Scene, ∃ hs : i ⊆ s.face, ∃ I : Slab,
        s ≤ t ∧ I ≤ B.slab s.root ∧ f ≫ x.wSee s hs I = 0) :
    f ≫ x.wSee t h (A.slab t.root) = 0 := by
  apply limit.hom_ext
  intro j
  have gj : Gen (p.hand j) A := g.trim j.property.2
  have z : (f ≫ x.pl A (h.trans g.face.le)) ≫ PIP.const.map (X.sight.skim gj) = 0 := by
    refine silent_on_tile (x.sight.post PIP.const) tiles _ _ ?_
    intro B ab e live b
    rw [View.post_act, Category.assoc f, pl, x.beamer.plate_act, ← pl]
    rcases works B ab (g.face.trans e) live b with u|⟨_, hs, I, st, c, hf⟩
    · rw [u, zero_comp]
    · exact (x.quiet_of_star f st hs I hf (g.face.trans e) c live).inset_skim_zero j gj ab e
  rw [Category.assoc, pl, x.beamer.plate_skim, ← opt] at z
  rw [Category.assoc, x.wSee_π, zero_comp]
  have z' : f ≫ x.opt (p.hand j) (h.trans j.property.2.face.le)
      (A.slab (p.hand j).val.root) = 0 := z
  rw [show (p.hand j).val.root = t.root from j.property.2.root.symm] at z'
  exact z'

/-! ### Epicity onto all compact residues -/

section
variable {s t : p.Plays}

private def playG (hs : i ⊆ s.val.face) (a) :
    x.G.diagram.obj i ⟶ x.Ev s a :=
  x.G.proj s hs ≫ Pro.const.map (x.beamer.tail s a)

private def playK (hs : i ⊆ s.val.face) (a) :
    x.K.diagram.obj i ⟶ x.Ev s a :=
  x.K.proj s hs ≫ (x.panel s).inc a

private lemma playG_go {a b} (hs : i ⊆ s.val.face) (h : Flow s t a b) :
    x.playG hs a ≫ x.EvGo h = x.playG (hs.trans h.le.1) b := by
  rw [playG, Category.assoc, EvGo, ← Pro.const.map_comp, x.beamer.tail_go, Pro.const.map_comp]
  exact x.G.proj_map_assoc (homOfLE h.le) _ _

private lemma playK_go {a b} (hs : i ⊆ s.val.face) (h : Flow s t a b) :
    x.playK hs a ≫ x.EvGo h = x.playK (hs.trans h.le.1) b := by
  rw [playK, Category.assoc, ← x.k_map_inc (homOfLE h.le) h, x.K.proj_map_assoc]
  rfl

private lemma playG_get (hs : i ⊆ s.val.face) (I : Slab) {a} (l : a ≤ I.lo) :
    x.playG hs a ≫ x.EvGet s l = x.opt s hs I := by
  rw [playG, Category.assoc, EvGet, Panel.vGet, ← Pro.const.map_comp, x.beamer.tail_get]
  rfl

private lemma playK_get (hs : i ⊆ s.val.face) (I : Slab) {a} (l : a ≤ I.lo) :
    x.playK hs a ≫ x.EvGet s l = 0 := by
  rw [playK, Category.assoc, EvGet, Panel.inc_get, comp_zero]

end

variable {r : ℝ}

-- Lift K at a fixed root on the face by section exactness.
private lemma lift_tail (hr : r ∈ i) (a) :
    ∃ (D : PIP C) (e : D ⟶ x.K.diagram.obj i) (f : D ⟶ x.G.diagram.obj i), Epi e ∧
      ∀ (s : p.Plays) (hi : s.val.face = i), s.val.root = r →
        f ≫ x.playG hi.ge a = e ≫ x.playK hi.ge a := by
  let q := p.fixed r
  let z : Section (x.eMove.stripe q a ⋙ Pro.const)
      (fun s => s.val.face = i) (x.K.diagram.obj i) :=
    ⟨fun s h => x.playK (s := q.play s) h.ge a,
      fun _ h _ => x.playK_go h.ge _⟩
  have cx := (x.restricted_tests q a).post Pro.const
  have gy := (x.g_tests.post Pro.const).toSubdivision.restrict q.ok
  have ez := (x.e_stripe_tests q a).post Pro.const
  let tail : (restrict q.ok).obj x.g ⟶ x.eMove.stripe q a :=
    ⟨fun s => x.beamer.tail (q.play s) a,
      fun _ _ _ => (x.beamer.tail_go _).symm⟩
  obtain ⟨D, e, y, epi, eq⟩ := z.lift_fixed p.stage.domain cx.toSubdivision
    gy ez.toSubdivision cx.shrink (Functor.whiskerRight (x.restrictedIn q a) Pro.const)
    (Functor.whiskerRight tail Pro.const)
    (fun s _ => (x.ge_ses (q.play s) a).map Pro.const)
  obtain ⟨f, h⟩ := x.section_lift hr y (𝟙 _)
  refine ⟨_, _, f, epi, ?_⟩
  intro s hi rr
  let u : q.Stars := ⟨_, s.property, rr⟩
  have hu : f ≫ x.G.proj s hi.ge = y.proj u hi :=
    (h u hi).trans (Category.comp_id _)
  rw [playG, ← Category.assoc, hu]
  exact eq u hi

private lemma lift_ker [Flooring p] (hr : r ∈ i) :
    ∃ (D : PIP C) (e : D ⟶ x.K.diagram.obj i) (f : D ⟶ x.G.diagram.obj i),
      Epi e ∧ e ≫ x.KR.app i = f ≫ x.GR.app i := by
  obtain ⟨D, e, f, epi, h⟩ := x.lift_tail hr (p.level r)
  have n : i.Nonempty := ⟨_, hr⟩
  have z : (f ≫ x.GR.app i) ≫ x.RA.app i = 0 := by
    -- Panes vanish: all the fixed-root step readings above floor vanish.
    apply (x.paneLimit n).hom_ext
    intro b
    let A := (p.paneSlab b.unop).plate i n
    have above : A.Above p.level := fun _ _ => le_rfl
    have z (s : p.Plays) (hi : s.val.face = i) (rr : s.val.root = r) :
        f ≫ x.opt s hi.ge (A.slab r) = 0 := by
      rw [← x.playG_get _ _ (above _ hr), ← Category.assoc, h s hi rr, Category.assoc,
        playK_get, comp_zero]
    have van : f ≫ x.pl (F := i) A le_rfl = 0 :=
      (x.pl_eq A hr _ le_rfl f 0 fun s hi rr =>
        (z s hi rr).trans (zero_comp ..).symm).trans (zero_comp ..)
    change ((f ≫ x.GR.app i) ≫ x.RA.app i) ≫ ((x.cell A above le_rfl) :
      x.A.obj i ⟶ PIP.const.obj (X.sight.cell A)) =
      (0 : D ⟶ x.A.obj i) ≫ _
    rw [zero_comp, Category.assoc, Category.assoc]
    exact (congrArg _ (x.GR_cell i A above le_rfl)).trans van
  obtain ⟨g, hg⟩ := x.lift_KR _ z
  refine ⟨D, e, f, epi, ?_⟩
  suffices e = g by rw [this, hg]
  -- Detect K at the fixed root.
  apply (x.K.fixed p.stage.domain x.k_tests_impl.toSubdivision i _ hr).hom_ext
  intro s hi
  obtain ⟨a, ha⟩ := (eventually_clear p.level s).exists
  have hw := Flow.self s (show p.level r ≤ a from hi.2 ▸ ha.le)
  have w : f ≫ x.playG hi.1.ge a = e ≫ x.playK hi.1.ge a := by
    rw [← x.playG_go hi.1.ge hw, ← x.playK_go hi.1.ge hw, ← Category.assoc,
      h s hi.1 hi.2, Category.assoc]
  change e ≫ x.K.proj s hi.1.ge = g ≫ x.K.proj s hi.1.ge
  rw [← cancel_mono ((x.panel s).inc a), Category.assoc, Category.assoc]
  refine w.symm.trans ?_
  rw [← KR_probe _ _ _ _ _ ha, ← Category.assoc g, hg, Category.assoc, GR_probe]
  rfl

/-- The whole compact reading map is epic. -/
lemma GR_epi [fl : Flooring p] (i) : Epi (x.GR.app i) := by
  obtain rfl | ⟨r, hr⟩ := i.eq_empty_or_nonempty
  · exact x.R_empty.epi _
  rw [Preadditive.epi_iff_cancel_zero]
  intro W k h
  obtain ⟨_, e, f, epi, eq⟩ := x.lift_ker hr
  have hk : x.KR.app i ≫ k = 0 := by
    rw [← cancel_epi e, ← Category.assoc, eq, Category.assoc, h, comp_zero, comp_zero]
  have t := x.KR_RA_ses.app i
  have := x.GA_epi i
  have zero : t.desc k hk = 0 := by
    rw [← cancel_epi (x.GR.app i ≫ x.RA.app i), Category.assoc, t.g_desc, h, comp_zero]
  exact (t.g_desc k hk).symm.trans (by rw [zero, comp_zero])

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
