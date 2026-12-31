module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lighting
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.API

/-! The edge discrepancy identity passes from level data. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN
namespace Bench

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Studio.Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {Q : Bench A p I} {P : Q.Principal} {E T T' : Ob A.E.R} {u : Q.Places} {z : E → Prop}

def Program.retune (d : Program P E T) (w : T ≃ₗ[A.E.R] T') :
    Program P E T' where
  nom := w.toLinearMap ∘ₗ d.nom
  paper := d.paper
  flash := d.flash ∘ₗ w.symm.toLinearMap

lemma Program.Right.retune {d : Program P E T} (h : d.Right u z) (w : T ≃ₗ[A.E.R] T') :
    (d.retune w).Right u z where
  exam t y := by
    change P.diff y = d.flash (w.symm t) ↔ ∃ e, w (d.nom e) = t ∧ d.paper e = y
    rw [h.exam]
    exact exists_congr fun _ => and_congr
      ⟨fun a => by rw [a,w.apply_symm_apply],fun a => by rw [← a,w.symm_apply_apply]⟩ Iff.rfl
  joint e a := h.joint e ((map_eq_zero_iff w w.injective).mp a)
  day e a := ⟨show w (d.nom e) = 0 by rw [(h.day e a).1,map_zero],(h.day e a).2⟩

lemma diff_apply_edge (y : P.VP) (e) :
    P.diff y e = P.see _ (.vertex e.y) (y e.y) - P.see _ (.vertex e.x) (y e.x) := rfl

lemma flash_apply_edge (d : Program P E T) (w : T ≃ₗ[A.E.R] T') (t e) :
    (d.retune w).flash t e = d.flash (w.symm t) e := rfl

end Bench

open Studio CMP Local ENV BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {F : Festival A p I}

open scoped NNReal
namespace Festival.Hyp
variable (h : F.Hyp)
  {b : Board} {D : ℝ≥0} (g : (F.bench b D).Cool (F.pass b))

local notation "Q" => F.bench b D

open Wald Function
open scoped Tower
variable (j : Office F)
local notation "N" => h.net j b D
local notation "P" => Bench.Net.wire (h.net j b D)
open Bench

open Lab Channel

variable (o : F.Opus b)
local notation "B" => F.band
local notation "T" => h.trio g o
local notation "G" => Trio.pilot (h.trio g o)

lemma shines (n : b.Fine) (valid : (T).Valid) (e : Edge F.J) (m t x) (y : (Col F e.y).X.X m) (z)
    (nom : ∀ i, (y (.inr i)).val =
      ((((A.spools.warp p).F m).slotCap [timer p (tack K e.y)] ∅ 0).f
        (A.spools.mark p F.kit.Pos m i ∅ t).val))
    (eq : h.credited g o e m z = h.way g o e m y - h.wax g o e m x) :
    j.H.ins (e.long b) e.x (b.rim K e) b.B b.C (Q).cold
      (rat p).toPlace (tuner p) m z =
    (F.B.switch (F.ink.a m) (Fan.test_mono (show e.long b ≤ .vertex e.y from e.fan_y _))).loc (rat p).toPlace
      (j.U.upper e.y b.C m y) -
    (F.B.switch (F.ink.a m) (Fan.test_mono (show e.long b ≤ .vertex e.x from e.fan_x _))).loc (rat p).toPlace
      (j.U.upper e.x b.C m x) +
    F.B.flash (F.ink.a m) (rat p).toPlace (F.ink.l m) (e.long b).test e.x e.y t := by
  have step : (Shader.ofKit F.wing.over).Step b.C b.C b.B b.C :=
    ⟨fun _ => n.c_lt_B.le,fun _ => le_rfl⟩
  have tick := h.difference g o e m x y z eq
  have turn_eq : turn (((e.long b).win e.y).run K) = b.ribbon K e := rfl

  have run := j.wing.edge (e.long b) (e.fan_root _) (e.fan_leaves _) turn_eq
    (Fan.test_mono (e.fan_x _)) (Fan.test_mono (e.fan_y _)) e.val_ne
    (n.sash h.card e K) n.maxRoot_pos step ((T).fee e) ((T).charge e) (valid.flapHop e) m
    (((T).lanes e 0).1 m) (((T).lanes e 0).2 m) x y (h.fileUp g o e m z) tick t nom
  have s := Site.long («Q» := (Q)) e
  have bp : Base (e.long b) e.x (b.rim K e) := ⟨s.root,s.cut⟩
  have u := j.flows.up bp b.B b.C (((T).small e).trans (T).nonneg)
    (u := tuner p) rfl m z
  rw [h.switch_same (e.long b) _ (e.fan_x _) (e.fan_root _)]
  exact u.symm.trans run

lemma shining (n : b.Fine) (thin : 16*b.τ < F.h) (pl : (panel p b).Placed b)
    (valid : (T).Valid) (e : Edge F.J) :
    Line.Show (h.ask e.x) (h.ask e.y)
      (pick F e.x) (pick F e.y)
      ((T).wx e) ((T).wy e)
      (h.credit g o e) ((P).iy g.near e)
      (h.signal.see (e.long b) (.vertex e.x) ∘ₗ h.capella j e.x b.C)
      (h.signal.see (e.long b) (.vertex e.y) ∘ₗ h.capella j e.y b.C)
      (h.ray b e) := by
  have sh := e.fan_short (n.short h.card e thin)
  refine Line.show_pass (h.reaches_ask e.x) (h.reaches_ask e.y)
    (reaches_pick F e.x) (reaches_pick F e.y)
    (h.reaches_wax g o pl e) (h.reaches_way g o e)
    (h.reaches_credit g o e) (h.reaches_output g j e)
    (h.sailing j e.x b.C (e.long b) (e.fan_x _) sh)
    (h.sailing j e.y b.C (e.long b) (e.fan_y _) sh)
    (h.flashes b e) ?_
  intro m t x y z _ py eq
  have k := h.shines g j o n valid e m t x y z
    (fun i => congrArg Subtype.val (congrFun py i)) eq
  have u := congrArg ((h.spine (e.long b)).f m) k
  erw [map_add,map_sub] at u
  exact u

def pitch : Program (P) ((h.signal.exams F.J).L p)
    ((show Ob A.E.R from ⟨F.kit.Pos → master (A.spools.warp p) p⟩)) :=
  (N).program.retune h.renameNom

def μ (a : (G).Iris) : (G).«T» →ₗ[A.E.R] (P).VP :=
  LinearMap.pi fun x => h.capella j x b.C ∘ₗ a.s x

lemma hits_pick {a : (G).Iris} (reads : (G).Reads (panel p b) a)
    (x : ↥F.J) (t) :
    pick F x (a.s x t) = h.ask x (h.renameNom.symm t) := by
  have k := h.renameNom.apply_symm_apply t
  change _ = Lab.across ((G).ins x) (h.renameNom (h.renameNom.symm t))
  rw [k]
  exact funext (reads.proj x t)

lemma pays_credit {a : (G).Iris} (reads : (G).Reads (panel p b) a)
    (e t z) (play : h.play g e z = a.β e t) :
    h.credit g o e (-z) = (T).wy e (a.s _ t) - (T).wx e (a.s _ t) := by
  have eq : (T).wx e (a.s e.x t) - (T).wy e (a.s e.y t) = h.credit g o e z := by
    rw [credit_apply, play]
    have w := reads.period e t
    exact w
  rw [map_neg]
  have w := congrArg Neg.neg eq
  rw [neg_sub] at w
  exact w.symm

lemma shines_link (n : b.Fine) (thin : 16*b.τ < F.h) (pl : (panel p b).Placed b)
    (valid : (T).Valid) {a : (G).Iris} (reads : (G).Reads (panel p b) a)
    (e t z) (play : h.play g e z = a.β e t) :
    - (P).iy g.near e z =
      (h.pitch (b := b) (D := D) j).flash t e + (P).diff (h.μ g j o a t) e := by
  have u := h.shining g j o n thin pl valid e (h.renameNom.symm t)
    (a.s e.x t) (a.s e.y t) (-z)
    (h.hits_pick g o reads e.x t) (h.hits_pick g o reads e.y t)
    (h.pays_credit g o reads e t z play)
  rw [map_neg] at u
  erw [add_comm,diff_apply_edge,pitch,flash_apply_edge]
  dsimp only [μ, LinearMap.pi_apply, LinearMap.comp_apply, Net.wire, Net.program]
  dsimp only [LinearMap.comp_apply] at u
  exact u

end Festival.Hyp

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
