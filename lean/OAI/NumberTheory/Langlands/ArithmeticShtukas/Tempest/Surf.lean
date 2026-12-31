module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Radio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sky
import OAI.NumberTheory.Langlands.WireSys.Pull

/-!
# Surfacing a horizontal row from the parent into the stage fiber

Given the expansion and horizontal embedding, we get a partially
defined lift of horizontal parent cuts varying with the angle into
the stage, by expansion specifying what to see there. In fact, this
is totally defined by the floor reading of matrices.

`Surf`: relation of surfacing from a whole horizontal row into
one fiber of vertical.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter Diagonal
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} {G H : Stock K S}

@[instance_reducible]
def roof (H : Stock K S) : Cabin K S.Region :=
  ⟨H.port.sys, fun r p => H.ctrl.Supports r p⟩

private theorem presents (H : Stock K S) [H.Sound] {X : H.C} (p : Sb X) :
    ∃ f : Mor X X, f.range = p := by
  obtain ⟨g,e⟩ := Stock.Sound.split _ p.proj_epic
  refine ⟨aid X - (p.proj ≫ₐ g), le_antisymm ?_ ?_⟩
  · conv_rhs => rw [← p.ker_proj]
    rw [Mor.range_le_ker_iff, Mor.sub_seq]
    simp [e]
  · simpa [Mor.seq_sub] using Mor.range_seq_le p.incl (aid X - (p.proj ≫ₐ g))

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  (g : Sky s G H) {d : ℝ} (hd : 0 < d)

/-- Expansion, evaluated at each horizontal angle. -/
abbrev sight := echo g.exp.ex hd

abbrev address (s : Stage σ S) (i) :=
  s.U.passTFun (fun _ => s.D) s.spread i

abbrev plate (s : Stage σ S) (H : Stock K S) (i) :=
  (roof H).pull (s.atAngle i)

def slant (i) : (plate s H i).sys.Emb (((radio s.D hd).pull (address s i)).sys) where
  toHom := (g.w.hor hd).toHom.pull (s.atAngle i).toAF
  rk_app := (g.w.hor hd).rk_app
  app_cyl Y X p := by
    let T := H.port.sys
    let h := (g.w.hor hd).app_cyl (s.atAngle i Y) p
    change g.w.hor hd (T.map (aid _) (T.ten.cyl _ p)) = _
    rw [T.map_aid]
    exact h

/-- Relation of surfacing from a whole horizontal row into one fiber of vertical. -/
def Surf {X} (p : ∀ i, (plate s H i).sys.pred X) (q : (radio s.D hd).sys.pred X) : Prop :=
  (sight g hd).rel q fun i => slant g hd i (p i)

theorem surf_iff {X} (p) (q : (radio s.D hd).sys.pred X) :
    Surf g hd p q ↔ g.exp.ex.Echoes q (fun i => (g.w.hor hd).sb (p i)) := .rfl

theorem valid_sight : (sight g hd).Valid s.U :=
  g.exp.ex.valid_junction hd

namespace Surf

variable {g hd} {X Y : s.D.N}
  {p p' : ∀ i, (plate s H i).sys.pred X} {q q' : (radio s.D hd).sys.pred X}

theorem rank (h : Surf g hd p q) :
    Tendsto (fun i => rk (p i)) s.U.f (𝓝 (rk q)) := by
  simpa using (valid_sight g hd).rank h

theorem top : Surf g hd (fun _ => ⊤) (⊤ : (radio s.D hd).sys.pred X) := by
  simpa [Surf] using (valid_sight g hd).top

theorem bot : Surf g hd (fun _ => ⊥) (⊥ : (radio s.D hd).sys.pred X) := by
  simpa [Surf] using (valid_sight g hd).bot

theorem sup (h : Surf g hd p q) (h' : Surf g hd p' q') :
    Surf g hd (fun i => p i ⊔ p' i) (q ⊔ q') := by
  simpa [Surf] using (valid_sight g hd).sup h h'

theorem inf (h : Surf g hd p q) (h' : Surf g hd p' q') :
    Surf g hd (fun i => p i ⊓ p' i) (q ⊓ q') := by
  simpa [Surf] using (valid_sight g hd).inf h h'

theorem map (h : Surf g hd p q) (f : Mor X Y) :
    Surf g hd (fun i => (plate s H i).sys.map f (p i)) ((radio _ _).sys.map f q) := by
  simpa [Surf] using! (valid_sight g hd).map f h

theorem pre (h : Surf g hd p q) (f : Mor Y X) :
    Surf g hd (fun i => (plate s H i).sys.pre f (p i)) ((radio _ _).sys.pre f q) := by
  simpa [Surf] using! (valid_sight g hd).pre f h

theorem cyl (h : Surf g hd p q) (Y) :
    Surf g hd (fun i => (plate s H i).sys.ten.cyl Y (p i)) ((radio _ _).sys.ten.cyl Y q) := by
  simpa [Surf] using! (valid_sight g hd).cyl Y h

end Surf

/-- Range test for any through matrix expanding to the row `k`. -/
theorem splash {X Y : s.D.N} (f : s.D.W.Mat X Y)
    (k : ∀ i, s.D.W.Mat (address s i X) (address s i Y))
    (e : g.exp.ex.mat f = s.U.bmat _ _ _ k) :
    (sight g hd).rel (s.D.W.coeff f d).range
      (fun i => (s.D.W.coeff (k i) d).range) := by
  change g.exp.ex.Echoes _ _
  unfold Cloud.Emb.Echoes
  rw [g.exp.ex.sub_range, g.exp.ex.arr_coeff, e, ← s.U.bedge_coeff]
  exact s.U.bsub_range (fun _ => s.D) d d (g.exp.ex.F X) (g.exp.ex.F Y)
    (fun i => s.D.W.coeff (k i) d)

variable {g} {t : Tie G H} (hg : g.Laws t)
include hg

theorem surf_range {X Y} (f : s.Row H.F X Y) :
    Surf g hd (fun i => (f i).range) (s.D.W.coeff (g.floor.hmat _ _ f) d).range := by
  refine (valid_sight g hd).congr (splash g hd _ _ (hg.respects X Y f)) ?_
  apply Eventually.of_forall
  intro i
  change (s.D.W.coeff _ _).range = (g.w.hor hd).sb (f i).range
  rw [← hg.fixed hd, ← Mor.push_top (f i), Porthole.Emb.push]
  rw [show (g.w.hor hd).sb (⊤ : Sb (H.F (s.atAngle i X))) = ⊤ from
    (g.w.hor hd).app_top, Mor.push_top]

theorem exists_surf [H.Sound] {X} (p : ∀ i, (plate s H i).sys.pred X) :
    ∃ q, Surf g hd p q := by
  choose f ef using fun i => presents H (p i)
  have e : (fun i => (f i).range) = p := funext ef
  rw [← e]
  exact ⟨_, surf_range hd hg f⟩

/-- Supports lift, even though the row of idempotents presenting
  a supported cut need not itself be chosen with small support. -/
theorem Surf.support {X} {p : ∀ i, (plate s H i).sys.pred X} {q}
    (h : Surf g hd p q)
    (ht : t.Laws) {r : s.I → S.Region}
    (hp : ∀ᶠ i in s.U.f, (plate s H i).Holds (r i) (p i)) :
    (radio s.D hd).Holds (s.U.cls r) q := by
  intro m n he
  obtain ⟨m,rfl⟩ := s.U.cls_surjective m
  obtain ⟨n,rfl⟩ := s.U.cls_surjective n
  rw [surf_iff] at h
  unfold Cloud.Emb.Echoes at h
  apply g.exp.ex.sub_injective
  unfold Stage.Repeat.ex at h ⊢
  rw [(g.exp.move m).sub, (g.exp.move n).sub, ← h]
  refine (s.U.bsub_move (fun _ => s.D) _ _ _ (fun i => s.U.cls fun _ => m i)).symm.trans
    (Eq.trans ?_ (s.U.bsub_move (fun _ => s.D) _ _ _ (fun i => s.U.cls fun _ => n i)))
  apply s.U.bsub_congr_ae
  filter_upwards [hp, (s.U.store_agree _ _ _ _).mp he] with i hi hi'
  rw [hg.weather.horizontal, ← hg.move, ← hg.move,
    ← ht.move_inc, ← ht.move_inc]
  exact congrArg (fun q => g.w.cut d (t.inc.sb q)) (hi hi')

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
