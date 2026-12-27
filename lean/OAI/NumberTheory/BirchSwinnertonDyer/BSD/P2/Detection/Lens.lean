module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Rows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Crossing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Positions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Jets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap

/-! Collision rules and rank invariance on the tape. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset Polynomial Real
open scoped Classical

namespace BSD.P2.Detection
open SharedCat Collision H

structure Lens {A : Arith} (T : Tape A) (η : ℚ) where
  pos : 0 < η
  u : Factorial
  J : T.Jets family
  models : J.Models (reference u family (fun _ => η))

variable {A : Arith} {T : Tape A}

namespace Lens

variable {η : ℚ} (G : Lens T η)

/-- Jet predicate at normalized depth. -/
def glass (w : ℝ) (z : Qbar) (a : ℝ) : Cut (T.obj w) :=
  G.J.jet w () (some z) (a * η)

section levels
variable (w : ℝ) {p : Pole} (hp : 0 ≤ p)

def v := ((G.models.tables w).law hp).scores

def layer (e : Expr) (a : ℝ) : Cut (T.obj w) :=
  ((e.eval (G.v w hp)).level a).val

lemma rank (e : Expr) (a) :
    size (G.layer w hp e a) = reference G.u family (fun _ => η) (w-p.width) e a :=
  ((G.models.tables w).law hp).size_eval e a

lemma rank₀ (e : Expr) (a) :
    size (G.layer w (le_refl 0) e a) = reference G.u family (fun _ => η) w e a := by
  rw [rank,Pole.width_zero,sub_zero]

lemma inf (e d t) :
    G.layer w hp (e.inf d) t = G.layer w hp e t ⊓ G.layer w hp d t := rfl

lemma meet {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → Expr) (t) :
    G.layer w hp (Collision.meet s f) t = ⨅ i ∈ s, G.layer w hp (f i) t := by
  refine eq_of_forall_le_iff fun u => ?_
  simp only [le_iInf_iff]
  exact all_meet hs f (fun e => u ≤ G.layer w hp e t) (fun _ _ => le_inf_iff)

lemma add (e d : Expr) {a b t : ℝ} (hle : a+b ≤ t) :
    G.layer w hp (e.add d) t ≤ G.layer w hp e a ⊔ G.layer w hp d b :=
  Score.level_add_le_sup (f := e.eval (G.v w hp)) (g := d.eval (G.v w hp)) hle

lemma scale (e : Expr) {c : ℝ} (hc : 0 < c) (t) :
    G.layer w hp (e.scale c) t = G.layer w hp e (t/c) := by
  simp only [layer, Term.eval, Score.level_scale _ hc]

lemma layer_atom (a t) :
    G.layer w hp (.atom a) t = (G.J.table w).raw p a t :=
  ((G.models.tables w).law hp).level a t

lemma via {e d s t} (h : LevelLe G.u η w e s d t) :
    G.layer w (le_refl 0) e s ≤ G.layer w (le_refl 0) d t := by
  rw [LevelLe, ← G.rank₀, ← G.rank₀, G.inf] at h
  simpa [layer] using inf_eq_left.mp (eq_of_le_of_size_eq inf_le_left h)

lemma layer_jet (z a) :
    G.layer w hp (jet η z) a = G.glass w z a ⊓ T.cut w p := by
  rw [jet,G.scale _ _ _ (by have := G.pos; positivity),atX,layer_atom,div_inv_eq_mul]
  rfl

lemma layer_pin {q : Pole} (hq : Collision.Valid q) {t : ℝ} (ht : 0 ≤ t) :
    G.layer w (le_refl 0) (pin q) t = T.cut w (t • q) := by
  rw [pin,layer_atom,Table.raw,_root_.ite_eq_left hq,zero_add,posPart_eq_self.mpr ht]
  rfl

end levels

variable [T.Base] (w : ℝ)

lemma layer_glass (z a) :
    G.layer w (le_refl 0) (jet η z) a = G.glass w z a := by
  rw [layer_jet,T.cut_zero,inf_top_eq]

omit [T.Base] in
lemma clear (z a) : Clear (G.glass w z a) :=
  G.models.clear ..

omit [T.Base] in
lemma push {w v} {Q : Pole} (hw : 0 ≤ w) (h : Q.Drop w v) (z a) :
    pushCut (T.incl w v Q) (G.glass w z a) ≤ G.glass v z a := by
  unfold glass
  rw [G.models.push hw h.nonneg h.isPin h.eq]
  exact inf_le_left


variable {w} (hw : 0 < w) {p : Pole}
include hw

lemma upper (j : ℕ) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) :
    dirDist ⊤ (G.glass w j h) ≤ h * (w + η * pad j) := by
  simpa [← G.layer_glass, dirDist_top_left,posPart_eq_self.mpr hw.le, rank₀] using
    jet_upper G.u G.pos hw j hh

omit hw in
lemma joint {J : ℕ} (pos : 0 < J) (j : Fin J → ℕ) (inj : Function.Injective j) :
    (⨅ i, G.glass w (j i) (J:ℝ)⁻¹) = ⊥ := by
  have : Nonempty (Fin J) := ⟨⟨0,pos⟩⟩
  have h := Collision.joint G.u G.pos (w := w) pos j inj
  rw [← G.rank₀,G.meet _ _ univ_nonempty] at h
  simpa [G.layer_glass] using size_eq_zero.mp h

lemma lower (j : ℕ) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 ≤ p) (hm : p.width ∈ Set.Ioc (0:ℝ) w) :
    h*p.width ≤ dirDist ⊤ (T.cut w p ⊔ G.glass w j h) := by
  have hi := jet_lower G.u G.pos j hh hm
  rw [← G.rank₀, ← G.rank w hp,G.layer_glass,G.layer_jet] at hi
  rw [sup_comm,dirDist_top_left]
  simp [posPart_eq_self.mpr hw.le]
  linarith only [hi,T.size_cut_of_le hp hm.2,size_inf_add_size_sup (G.glass w j h) (T.cut w p)]

omit hw

lemma infinity (j : ℕ) {D : Qbar} (hD : D ≠ 0) (hp : Valid p)
    (pay : (η:ℝ) • ((Pole.growth D)⁺ + pad j • Pole.H) ≤ p) (h : ℝ) :
    T.cut w p ≤ G.glass w j h ⊔ G.glass w (node j D) (1-h) := by
  have k := G.via w (Collision.infinity G.u G.pos j hD hp pay)
  have q := k.trans (G.add _ _ _ _ (add_sub_cancel h (1:ℝ)).le)
  rwa [G.layer_pin _ hp zero_le_one,one_smul,G.layer_glass,G.layer_glass] at q

lemma collision (j : ℕ) (z : Qbar) {h b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hp : Valid p)
    (small : p.width + η * pad j < w)
    (close : ∀ v : AbsPlace, 0 < p (.inl v) →
      ¬ v.IsArch ∧ v.abs (z-j) ≤ exp (-(p (.inl v) / η)))
    (hle : h ≤ b) :
    G.glass w z b ≤ G.glass w j h ⊔ T.cut w ((b-h) • p) := by
  have k := G.via w (Collision.collision G.u G.pos j z hb hp small close)
  have q := k.trans (G.add _ _ _ _ (add_sub_cancel h b).le)
  rwa [G.layer_glass,G.layer_glass,G.layer_pin _ hp (sub_nonneg.mpr hle)] at q

end Lens
end BSD.P2.Detection

end OAI.NumberTheory.BirchSwinnertonDyer
