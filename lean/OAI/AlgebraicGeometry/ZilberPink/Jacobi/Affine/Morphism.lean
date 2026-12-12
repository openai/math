module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Model
import OAI.AlgebraicGeometry.ZilberPink.AG.QDescent
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Chart
import OAI.NumberTheory.Transcendence.Geo.Limit.Local

/-!
# Maps rendered at huts
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

open CategoryTheory _root_.AlgebraicGeometry Filter Fieldlet
variable {X Y : Type} [Var X] [Var Y] [QForm X] [QForm Y]
variable {k l m : Fieldlet}
variable (M : Model (qmodel X) k) (N : Model (qmodel Y) l)

/-- The composite with spot is given by a morphism (all we need to
transport routes). -/
def Painted (H : Hall) (p : H.Pt → X) : Prop :=
  ∃ f : Sp H.A ⟶ M.V.X, ∀ x, f.pt x.pt = M.spot (p x)

lemma Model.ev_painted {p : X → Y} (hp : QMorph p) :
    ∀ᶠ l in atTop, ∀ (h : k ≤ l) (D : Display (M.raise h)),
      Painted N D.U.H (p ∘ D.map) := by
  filter_upwards [M.drop N hp] with _ hh h D
  obtain ⟨f,c⟩ := hh h
  exact ⟨D.iso.hom.hom ≫ f, fun x => by rw [Scheme.pt.pt_comp,← D.spot,c]; rfl⟩

lemma Model.ev_scalar {p : X → ℂ} (hp : QMorph p) :
    ∀ᶠ l in atTop, ∀ (h : k ≤ l) (D : Display (M.raise h)),
      ∃ f : D.U.A, ∀ x : D.U.Pt, x f = p (D.map x) := by
  let L : Model (qmodel ℂ) k := ⟨_, SFT.Cart.affSpace _ _⟩
  filter_upwards [M.ev_painted L hp] with _ hh h D
  obtain ⟨f,c⟩ := hh h D
  obtain ⟨a,e⟩ := Sp.global.surjective (f.appTop (AffineSpace.coord _ ()))
  refine ⟨a,fun x => ?_⟩

  have : x a = x.pt.evalΓ (Sp.global a) := by rw [Scheme.pt.evalΓ_global,Sol.toRingHom_pt]; rfl
  rw [this,e]
  change AffineSpace.ptCoord (f.pt x.pt) _ = _
  rw [c]
  exact (AffineSpace.ptCoord_pt_map (qpoints ℂ (p _)).val k.top ()).trans
    (qvalΓ_lineCoord _)

lemma AffineChart.sch_rep {U V : AffineChart k.E} (f : U.sch ⟶ V.sch) :
    ∃ g : PeriodBounds.MarkedSystems.Hom U.H V.H, ∀ x : U.Pt, f.hom.pt x.pt = (g.pt x).pt := by
  obtain ⟨a,rfl⟩ := SFT.affHomEquiv.surjective f
  refine ⟨AffineChart.hom a,fun x => ?_⟩
  change (Sp.map _).pt _ = _
  rw [Sp.map_pt,Sol.toRingHom_pt]; rfl

lemma Model.ev_map {p : X → Y} (hp : QMorph p) :
    ∀ᶠ b in atTop, ∀ (h : k ≤ b) (i : l ≤ b)
      (D : Display (M.raise h)) (C : Display (N.raise i)),
      ∃ f : PeriodBounds.MarkedSystems.Hom D.U.H C.U.H, ∀ x, C.map (f.pt x) = p (D.map x) := by
  filter_upwards [M.pass N hp] with b hb h i D C
  obtain ⟨g,c⟩ := hb h i
  obtain ⟨f,e⟩ := AffineChart.sch_rep (D.iso.hom ≫ g ≫ C.iso.inv)
  refine ⟨f,fun x => (N.raise i).spot_injective ?_⟩
  rw [C.spot,← c,D.spot,← e,← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,
    ← SFT.comp_hom, ← SFT.comp_hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {H : Hall}

lemma Painted.pre {M : Model (qmodel X) k} {p : H.Pt → X} (h : Painted M H p)
    {H' : Hall} (f : PeriodBounds.MarkedSystems.Hom H' H) : Painted M H' (p ∘ f.pt) := by
  obtain ⟨g,c⟩ := h
  refine ⟨Sp.map f.ψ ≫ g,fun x => ?_⟩
  rw [Scheme.pt.pt_comp,Sp.map_pt,Sol.toRingHom_pt]; exact c (f.pt x)

variable {Z : Type} [Var Z] [QForm Z]

/-- Paint after restriction into an open target. -/
lemma Model.ev_open {p : X → Z} (hp : QMorph p) {u : Y → Z} (hu : QMorph u)
    (op : OpenImm u) :
    ∀ᶠ b in atTop, ∀ (h : k ≤ b) (D : Display (M.raise h)) (H : Hall)
      (f : PeriodBounds.MarkedSystems.Hom H D.U.H) (g : H.Pt → Y),
      (∀ x, u (g x) = p (D.map (f.pt x))) → Painted N H g := by
  obtain ⟨i,⟨P⟩⟩ := (eventually_model (qmodel Z)).exists
  obtain ⟨b,hb,a,j⟩ := ((N.descend P hu.arrow @IsOpenImmersion
    (hu.openImm_arrow op)).and ((eventually_ge_atTop l).and (eventually_ge_atTop i))).exists
  obtain ⟨v,c,_⟩ := hb a j
  filter_upwards [M.ev_painted (P.raise j) hp] with _ hm h D H f g e
  obtain ⟨r,d⟩ := (hm h D).pre f
  have sq (x : H.Pt) : v.hom.pt ((N.raise a).spot (g x)) = r.pt x.pt := by
    rw [d]
    change _ = (P.raise j).spot (p _)
    rw [← e,spot_def,spot_def,← hu.arrow_qpoints,SFT.pt_val]
    exact c.pb.pt_comm _
  have sub : Set.range r ⊆ Set.range v.hom := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := support_hall H x
    exact ⟨_,congrArg Scheme.pt.support (sq x)⟩

  refine ⟨IsOpenImmersion.lift _ _ sub ≫ N.cas a,fun x => ?_⟩
  rw [Scheme.pt.pt_comp,← N.cas_spot a]
  congr 1
  apply v.hom.pt_injective
  rw [sq, ← Scheme.pt.pt_comp, IsOpenImmersion.lift_fac]

variable {α β : Type} [Finite α] [Finite β]

lemma Model.ev_vec {p : X → α → ℂ} (hp : QMorph p) :
    ∀ᶠ l in atTop, ∀ (h : k ≤ l) (D : Display (M.raise h)),
      ∃ f : α → D.U.A, ∀ x : D.U.Pt, x ∘ f = p (D.map x) := by
  filter_upwards [eventually_all.mpr (fun i => M.ev_scalar (qmorph_pi_iff.mp hp i))]
    with b hb h D
  choose f e using fun i => hb i h D
  exact ⟨f,fun x => funext fun i => e i x⟩

lemma Model.ev_mat {p : X → Matrix α β ℂ} (hp : ∀ i j, QMorph (fun x => p x i j)) :
    ∀ᶠ l in atTop, ∀ (h : k ≤ l) (D : Display (M.raise h)),
      ∃ f : Matrix α β D.U.A, ∀ x : D.U.Pt, f.map x = p (D.map x) := by
  have q : QMorph (fun x => fun i : α × β => p x i.1 i.2) := qmorph_pi_iff.mpr fun _ => hp ..
  filter_upwards [M.ev_vec q] with b hb h D
  obtain ⟨f,e⟩ := hb h D
  exact ⟨Matrix.of fun i j => f (i,j),fun x => Matrix.ext fun i j => congrFun (e x) (i,j)⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
