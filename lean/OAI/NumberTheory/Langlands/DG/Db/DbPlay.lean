module

public import OAI.NumberTheory.Langlands.PlayLaws
public import OAI.NumberTheory.Langlands.IntegerDb
public import OAI.NumberTheory.Langlands.Price.Factor
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.DG.PlayExtend
import OAI.NumberTheory.Langlands.DG.Db.IntegerShows
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.AFExact

/-! # The coherent play on Db -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Db
open _root_.CategoryTheory

variable [Law] {H : Ac.{0}} [Abel H] [Measured H] [QLinear H]

local notation "P" => price H

lemma factor {f : AF H H} {w} (h : f.Scales w)
    {F : (Db H).triCat ⥤ (Db H).triCat} (e : TriCat.Exact F)
    (m : ∀ x, F.obj ((up H).obj x) ≅ (up H).obj (f x)) :
    (P).Factor (P) F.obj w := by
  have k (x) : (P).Icc 0 0 (F.obj ((up H).obj x)) :=
    let b := (integral H).pure_iHeart (unit H (f x))
    ⟨fun _ a => (P).high_iso (b.1 a) (m x).symm,(P).low_iso b.2 (m x).symm⟩
  have g := high_low e k
  refine ⟨h.nonneg,charge _ e ?_,?_,fun {_ _} => (g _ _).1,fun {_ _} => (g _ _).2⟩
  · intro x
    rw [(P).Z_iso (m x),up_Z,h.len_mul,Complex.ofReal_mul]
  · refine (P).by_hearts (-1/2) ?_ ?_
    · intro n X Y j
      rw [← (P).mass_iso j,← (P).mass_iso (F.mapIso j)]
      clear j
      induction n using TriCat.shift_ind with
      | h =>
        obtain ⟨x,⟨z⟩⟩ := lifts_unit X
        rw [TriCat.shift_zero,← (P).mass_iso z,← (P).mass_iso (F.mapIso z),
          (P).mass_iso (m x),up_mass,h.len_mul,up_mass]
      | step n =>
        have d := (Db H).triCat.susp_shift X.1 n
        rw [(P).mass_susp d,(P).mass_susp (d.map e)]
    · intro p x y z t a b
      have s : (P).IsCut p (F.obj x) (F.obj y) (F.obj z) :=
        ⟨(g _ _).1 t.high,(g _ _).2 t.low,t.ext.map e⟩
      rw [(P).mass_split s,(P).mass_split t,mul_add,a,b]

private lemma recorder : Records (embed H) (Returns (embed H)) := by
  let c := Law.control H (Db H)
  have n (F G : Enh (Db H) (Db H)) (f : Returns (embed H) F) (g : Returns (embed H) G)
      (x y : H) : (Db H).NoNeg (F.ob ((up H).obj x)) (G.ob ((up H).obj y)) := by
    obtain ⟨a,⟨i⟩⟩ := f x
    obtain ⟨b,⟨j⟩⟩ := g y
    exact ((P).noNeg_heart (unit H a) (unit H b)).of_iso i.symm j.symm
  refine ⟨fun f g => c.ext (n _ _ f g),fun f g t => ?_⟩
  exact c.lift_app (n _ _ f g) _ fun u => t.natural (.ofCat u)

private lemma actor {f : AF H H} (h : f.Exact) :
    ∃ G : Enh (Db H) (Db H), Nonempty ((embed H).Link (embed H) f (acFunctor G.h)) := by
  obtain ⟨G,k⟩ := realize (h.seq (unit_exact H))
  let e := eqToIso k
  refine ⟨G,⟨⟨⟨fun x =>
    ⟨(e.app x).hom,(e.app x).inv,(e.app x).hom_inv_id,(e.app x).inv_hom_id⟩,
    fun g => e.hom.naturality g.cat⟩⟩⟩⟩

variable {A : Ac.{0}} [Tensor A]

structure Backing (T : ActionA H A) (w : A → ℝ) (p : Play (Db H) A) : Prop where
  coherent : p.Coherent
  through : Nonempty (T.ModData p.action (embed H))
  factor (a) : (P).Factor (P) (p.obj a).ob (w a)

lemma backs {T : ActionA H A} {w : A → ℝ} (c : T.Coherent)
    (s : ∀ a, (T.right a).Scales (w a)) : ∃ p, Backing T w p := by
  obtain ⟨p,h,m⟩ := recorder.extend T c (fun a => actor (s a).exact)
  exact ⟨p,h,m,fun a => factor (s a) (p.obj a).exact fun x => (m.some.move x a).untri⟩

end OAI.NumberTheory.Langlands.DG.Db
