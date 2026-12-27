module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Scale.Ascend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Camera.Spotlight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Steam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Negative.Develop

/-!
# Calibrating the flags on the total stages

On passing to a quotient by clique relations at fixed widths,
the two cursor bounds become total-*only*. Both statements
(for k and b) use the *same* portrait fact: above a total threshold,
a single scene maps onto every higher piece.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute

open P2 SharedCat Formal
open Raw (Curr Book)
open Mobile
open scoped Cut Classical FastTower FastRoll

variable {C : P4.Context} {J : Finset ℝ} {p : Nat.Primes} {I : Type}
variable {W : Coloring}

variable {P Q : Runs I p} {D E : T I p} {τ : Prop}
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding le_inf

section
variable {A : Type*} [Category* A] [Abelian A]
variable {X Y : A} {ι : Type*} {S : ι → Subobject Y} {f : X ⟶ Y}

lemma Join.restore [Mono f] {U : Subobject X}
    (h : Join (U.push f) S) : Join U (fun i => (S i).pull f) where
  le i := by rw [← push_le_push_iff f,push_pull]; exact inf_le_right.trans (h.le i)
  out k := by
    rw [← push_le_push_iff f]
    refine h.out (fun i => le_trans ?_ (push_mono _ (k i)))
    rw [push_pull]
    exact le_inf ((h.le i).trans (push_le_image ..)) le_rfl

lemma Meet.pull {T : Subobject Y} (h : Meet T S) (f : X ⟶ Y) :
    Meet (T.pull f) (fun i => (S i).pull f) where
  le i := pull_mono _ (h.le i)
  into k := push_le_iff_le_pull.mp (h.into (fun i => push_le_iff_le_pull.mpr (k i)))

end

section
variable {L X Y : Curr C} (f : X ⟶ L) (g : X ⟶ Y)

abbrev shade (U : Subobject L) := (U.pull f).push g

lemma shade_mono : Monotone (shade f g) := fun _ _ h => push_mono _ (pull_mono _ h)

lemma shade_strict [Mono f]
    (S : ℕ → Subobject L) (H : ℝ → Subobject L)
    (T : ℕ → Subobject ((incl C).obj L)) (V : ℝ → Subobject Y)
    {x : FTag ((incl C).obj X)} {y : FTag ((incl C).obj Y)}
    (xb : Join (x.bs.push ((incl C).map f)) (fun i => (S i).fmap (incl C)))
    (xk : Join (x.ks.push ((incl C).map f)) T)
    (cap : ∀ i, Meet (T i) (fun j => (S i ⊓ H j).fmap (incl C)))
    (yb : Join y.bs (fun j => (V j).fmap (incl C)))
    (yk : Meet y.ks (fun j => (V j).fmap (incl C)))
    (anti : Antitone H)
    (placed : ∀ i, ∃ j, S i ≤ H j)
    (into : ∀ j, shade f g (H j) = V j)
    (span : ∀ a, ∃ i, ∀ j ≥ a, V j ≤ shade f g (S i ⊓ H j)) :
    x.Strict y ((incl C).map g) := by
  have m i :
      Meet (((T i).pull ((incl C).map f)).push ((incl C).map g))
        (fun j => (shade f g (S i ⊓ H j)).fmap (incl C)) := by
    have d : Antitone (fun j => (S i ⊓ H j).pull f) :=
      fun _ _ h => pull_mono _ (inf_le_inf le_rfl (anti h))
    apply Meet.cast d.dual_left
    change Meet _ (fun j => ((S i ⊓ H j).pull f).fmap (incl C))
    simp only [fmap_pull]
    exact (cap i).pull _
  have k := xk.restore.push ((incl C).map g)
  have b : Join (x.bs.push ((incl C).map g))
      (fun i => (shade f g (S i)).fmap (incl C)) := by
    simp only [shade,fmap_push,fmap_pull]
    exact xb.restore.push _
  constructor
  · apply le_antisymm
    · exact k.out fun i => (m i).rel yk fun j =>
        ⟨j,fmap_mono _ ((shade_mono _ _ inf_le_right).trans (into j).le)⟩
    · obtain ⟨i,l⟩ := span 0
      refine le_trans (yk.rel (m i) (fun j => ⟨max 0 j,fmap_mono _ ?_⟩)) (k.le i)
      exact (l _ (le_max_left ..)).trans
        (shade_mono _ _ (inf_le_inf le_rfl (anti (le_max_right ..))))
  · apply le_antisymm
    · refine b.rel yb (fun i => ?_)
      obtain ⟨j,l⟩ := placed i
      exact ⟨j,fmap_mono _ ((shade_mono _ _ l).trans (into j).le)⟩
    · refine yb.rel b (fun j => ?_)
      obtain ⟨i,l⟩ := span j
      exact ⟨i,fmap_mono _ ((l _ le_rfl).trans (shade_mono _ _ inf_le_left))⟩

end

open Radial Mesh

namespace Negative

variable [Fintype I]
variable {Z : Curr C} (N : Negative J I p τ Z)
variable (ok : N.Ok) (s : Faces J) (a : ℝ → Tile p W) (d : Wind I)

private lemma back_shade (H) :
    (N.panel ok a d).back s
      (shade ((N.desk a).insertFace τ (N.axes s)) ((N.shutter s a).q d) H) =
    N.roomFor a (N.axes s) ⊓ H ⊔ (N.labFor ok a).rel .full (N.width a d) s := by
  rw [shade, ← N.enter_arrow,← N.enter_send,pull_comp,push_comp,push_pull,
    image_eq_top_iff.mpr inferInstance, top_inf_eq]
  rw [Lab.Panel.back]
  change ((Subobject.pull (N.send ..) _).push _) = _
  rw [pull_push,push_sup,N.kernel_send,push_pull,image_arrow,sup_comm]

attribute [local instance] Desk.mono_insert

private theorem calibration
    (y : FTag ((incl C).obj (((N.camera.lab W).stage a d).obj s)))
    (yk : Meet y.ks (fun j => ((N.panel ok a d).scale.val j s).fmap (incl C)))
    (yb : Join y.bs (fun j => ((N.panel ok a d).scale.val j s).fmap (incl C))) :
    (N.B.flag τ (N.atRow s a) N.D).Strict y ((incl C).map ((N.shutter s a).q d)) := by
  let G := N.desk a
  let S := N.axes s
  let w := N.width a d
  let g := N.panel ok a d
  refine shade_strict (G.insertFace τ S) _ _ G.mesh.highPart _ _ (G.insert_bs ..)
    (G.insert_ks ..) (G.jump_high τ S) yb yk G.mesh.highPart_anti ?_ ?_ ?_
  · intro i
    exact ⟨_,G.mesh.box_paint (fun _ h => total_mono (Shape.lo_le h))⟩
  · intro j
    rw [le_antisymm_iff, ← g.back_le,← g.back_le (s := s),back_shade,g.back_scale]
    exact ⟨le_rfl,le_rfl⟩
  · intro b
    obtain ⟨r,hr⟩ := s.prop.2
    let ρ := N.axis r
    have root : ρ ∈ S := N.here hr
    have k : Wide G.basic w := g.wide
    obtain ⟨i,e⟩ := rays_scene τ G.basic S (starts τ G.basic ρ (anchor k ρ b))
    have sub :
        G.mesh.portraits τ k ρ (anchor k ρ b) S ≤ G.mesh.box (G.scene τ S i) := by
      rw [portraits, ← G.mesh.paint_zone]
      exact G.mesh.paint_mono ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans e)
    refine ⟨i,fun j l => ?_⟩
    rw [← g.back_le,g.back_scale,back_shade]
    refine sup_le ((G.mesh.portraits_cover (τ := τ) (N.labFor ok a).h ok.card k root l).trans
      (sup_le_sup ?_ le_rfl)) le_sup_right
    exact le_inf (inf_le_left.trans G.mesh.portraits_le) (inf_le_inf sub le_rfl)

include ok

abbrev charge (C : P4.Context) : Fee (IP C) :=
  (Mobile.fee.post Pro.const).post Ind.yoneda

theorem rich (r : FTag ((incl C).obj Z)) [IsIso r.ba] [IsIso r.bf] :
    Rich τ (((N.coat r).form.lab W).wire a d) (charge C) := by
  have size : 4 ≤ J.card := le_trans (by decide) ok.size
  let g := N.panel ok a d
  obtain ⟨u,e⟩ := g.seed size
  obtain ⟨y,k,b,c,l,h⟩ := g.scale.ascend Pro.const Ind.yoneda size u e
  exact (N.coat r).rich y (fun s => N.calibration ok s a d _ (k s) (b s)) size c l h


abbrev fare (C : P4.Context) : Fee (PIP C) := (charge C).post Pro.const

omit ok in
lemma fare_upgrade : (fare C).Upgrade :=
  ((upgrade.post _).post _).post _

variable (r : FTag ((incl C).obj Z)) [IsIso r.ba] [IsIso r.bf]

/-- Absolute calculation; arbitrary suites and full range through
`reach J`. -/
theorem expect_suite {S : Set (ℝ → Tile p W)} (suite : Wallpaper.Suites J S) :
    Expect τ (reach J) (((N.coat r).form.board W).hang S) (fare C) :=
  ((N.coat r).form.lab W).expect N.inj (le_trans (by decide) ok.size)
    (fun _ _ _ _ => (N.coat r).form.agree _ _ _ _) (fun a d => N.rich ok a d r) suite

end Negative
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
