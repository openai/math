module

public import OAI.NumberTheory.Langlands.Fock.Prism
public import OAI.NumberTheory.Langlands.Fock.Mural.GlassHotel
public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch
import OAI.NumberTheory.Langlands.Probe.SubLine.Discrete

/-! The high-line criterion for probe diagrams. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Mural

open DG _root_.CategoryTheory LatticeModifications Probe Filter

set_option backward.isDefEq.lazyProjDelta false

variable {α : Type} (d : α → ℕ) (C : DGCat.{0})

@[instance_reducible]
def ladder : Ladder (Tick d) (shape ℚ d) C where
  v := corner d
  step U := (lines U).map

theorem shaded : (ladder d C).Shaded := by
  intro p
  refine ⟨fun _ _ _ => p.shade_ob .., fun _ _ _ => p.shade_tip .., ?_⟩
  intro i T x y e
  rw [Bia.shade_obj, Bia.twin_left]
  exact congrArg (fun f => cord (f.map e)) (lines_comp (p.left i) T)

variable [Stable C] {d C} {E : Ac.{0}} {j : E ⥤ C.Obj}

private theorem clean
    (n : ∀ x y, C.NoNeg (j.obj x) (j.obj y))
    {U V} (u : (ladder d C).High j U) (v : (ladder d C).High j V) :
    ∀ᶠ z in atTop, SubLine.Clean (Set.Ici z) U V := by
  filter_upwards [eventually_forall_ge_atTop.mpr u, eventually_forall_ge_atTop.mpr v]
    with z uz vz x hx y hy
  obtain ⟨i,_,a⟩ := uz x hx
  obtain ⟨k,_,b⟩ := vz y hy
  exact (n i k).of_iso a.links.iso b.links.iso

theorem tests [Finite α] [SubLine.PatchAPI.{0}]
    (n : ∀ x y, C.NoNeg (j.obj x) (j.obj y)) : (ladder d C).Tests j where
  detect := by
    rintro _ _ u v ⟨_,_,f⟩ ⟨_,_,g⟩ rfl s rfl t h
    cases s
    cases t
    obtain ⟨z,a,b⟩ := ((clean n u v).and (eventually_forall_ge_atTop.mpr h)).exists
    exact Cord.congr ((SubLine.Patch.tail z .rfl).ext a (fun x hx => Cord.eq (b x hx)))
  lift := by
    intro U V u v p k h
    obtain ⟨z,⟨⟨a,b⟩,s,t⟩,l,r⟩ :=
      (((clean n u v).and (clean n v u)).and ((clean n u u).and (clean n v v)) |>.and
        ((eventually_forall_ge_atTop.mpr k).and h)).exists
    have patch := SubLine.Patch.tail z .rfl
    have nat (x hx y hy) (e : Tick d x y) :
        Through (l x hx).iso (l y hy).iso ((lines U).map e) ((lines V).map e) := by
      apply Cord.eq
      rw [← Cord.seq_cord, ← Cord.seq_cord]
      have g := r hx hy e
      rw [← (l x hx).iso_cord, ← (l y hy).iso_cord] at g
      exact g
    obtain ⟨f,hf⟩ := patch.exists_lift a (fun x hx => (l x hx).iso.hom)
      (fun x hx y hy m => nat x hx y hy m.edge)
    obtain ⟨g,hg⟩ := patch.exists_lift b (fun x hx => (l x hx).iso.inv)
      (fun x hx y hy m => (nat x hx y hy m.edge).symm)
    have fg : f ≫ g = 𝟙 _ := patch.ext s (fun x hx => by
      rw [atV_comp, atV_id, hf x hx, hg x hx]; exact (l x hx).iso.hom_inv_id)
    have gf : g ≫ f = 𝟙 _ := patch.ext t (fun x hx => by
      rw [atV_comp, atV_id, hg x hx, hf x hx]; exact (l x hx).iso.inv_hom_id)
    exact ⟨_,Cord.links ⟨f,g,fg,gf⟩,(eventually_ge_atTop z).mono fun x hx =>
      (Cord.congr (hf x hx)).trans (l x hx).iso_cord⟩

private theorem plots {A : DGCat.{0}} {j : E ⥤ A.Obj} {x y : E} {X Y : A.Obj}
    {u : j.obj x ⟶ X} {v : j.obj y ⟶ Y} {f : Mor x y} {g : X ⟶ Y}
    (hu : IsIso u) (hv : IsIso v) (e : j.map f.cat ≫ v = u ≫ g) :
    Plots j (cord u) (cord v) f (cord g) :=
  ⟨(Cord.isIso_iff u).mp hu,(Cord.isIso_iff v).mp hv,(Cord.seq_cord ..).trans
    ((Cord.congr e.symm).trans (Cord.seq_cord ..).symm)⟩

variable {Q : DG.Graph} {I : Type} {B : VenueBook Q d C I} {s : Seal B.base}
    {wire : Q.Obj → Q.Obj → Type} {u : Mural s wire}
    {w : Wallpaper E wire (Tick d)} {i : AF E C.triCat.ac}

theorem FitsInk.marks {ink : Ink s w i} (h : u.FitsInk ink) :
    ∃ c : (ladder d C).Marks (enter i) (u.palette.push (display s)) w,
    ∀ v x, c.ink v x = cord (ink v x) := by
  obtain ⟨b,c,e⟩ := h
  refine ⟨⟨fun v x => cord (ink v x), fun v => (b v).mono (fun _ => (Cord.isIso_iff _).mp),
    ?_, ?_⟩, fun _ _ => rfl⟩
  · intro v w f
    filter_upwards [b v, b w, e f] with _ bv bw r
    exact plots bv bw r
  · intro v
    obtain ⟨z,p⟩ := c v
    filter_upwards [eventually_ge_atTop z, eventually_forall_ge_atTop.mpr (b v)]
      with _ hz k x y hx hy t
    exact plots (k x hx) (k y hy) ((p (hz.trans hx) (hz.trans hy) t).trans
      (congrArg (ink v x ≫ ·) ((Probe.spec ℚ d).screen_map t _)))

theorem marks (h : u.Fits i w) :
    Nonempty ((ladder d C).Marks (enter i) (u.palette.push (display s)) w) := by
  obtain ⟨ink,b,c,e⟩ := h
  exact ⟨(FitsInk.marks (show u.FitsInk ink from ⟨b,c,@e⟩)).choose⟩

theorem solved [Fintype α] [Abel E] [QLinear E]
    [PricingAPI] [FrontAPI] [SubLine.PatchAPI.{0}] [WardrobeLaw] [MoritaLaw]
    {r : Length E ℝ} {P : Val C} {k : Mirror u.palette (display s)}
    (v : Venue r P.1 i) (g : u.Glass r P i k) (h : u.Fits i w) :
    u.Solved r w :=
  g.solved v (marks h).some (tests v.noNeg) (shaded d C)

end OAI.NumberTheory.Langlands.Fock.Mural
