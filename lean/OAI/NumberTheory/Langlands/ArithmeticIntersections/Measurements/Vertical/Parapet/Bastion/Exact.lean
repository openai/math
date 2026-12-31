module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bastion.Plot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Split
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Echo

/-!
Attempts at finite precision suffice for W:split.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

namespace Bastion

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {t b : ℝ}
variable {G : Plot M w a t} {Y : Raw p Ls} {x y : M.A v t} {τ : ℝ}
variable [Engine] [Nontrivial N] [Good M]

private lemma approximate_display (g : G.Attempts) (hb : 0 < b) {r : ℝ} (hr : 0 < r) :
    ∃ v, w.Cost v r ∧ ∃ Y, Display v a G.C t 0 Y ∧ v.Val t (G.raw Y) b := by
  obtain ⟨v,h,_,k⟩ := g b hb r hr
  obtain ⟨_,u,Y,d,e⟩ := display_free k.grade k.on_target
  refine ⟨_,(h.trans u).mono (by simp),Y,d,(G.val_raw_iff (h.trans u).le d.val.1 _).mpr ?_⟩
  rw [← e, ← G.map h.le]
  exact grade_map _ k.good

theorem exact_root (g : G.Attempts) :
    ∃ v, w.Free v ∧ ∃ y : M.A v t,
      Grade y 0 ∧ (M.cuts v t a).On G.C y ∧ G.value y = 0 := by
  choose v h Y d k using fun n : ℕ =>
    approximate_display g (show 0 < (n:ℝ)+1 by positivity)
      (show 0 < ((n:ℝ)+1)⁻¹ by positivity)
  have large (b : ℝ) : ∀ᶠ n : ℕ in atTop, b ≤ (n:ℝ)+1 :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)).mono
      fun _ hn => le_trans hn (le_add_of_nonneg_right zero_le_one)
  have cf := World.diag_cost_of_gt (fun r (hr : 0 < r) => (large r⁻¹).mono
    fun n hn => (h n).mono (inv_le_of_inv_le₀ hr hn))
  simp only [World.diag_const] at cf

  have nf := diag_null (X := fun n => G.raw (Y n)) (f := v) (t := t)
    (fun b => (large b).mono fun n hn => ⟨(k n).1,(k n).2.mono hn⟩)
  obtain ⟨_,⟨h',d'⟩,n'⟩ := ((cf.and (diag_display (.of_forall d))).and nf).exists
  rw [← G.raw_diag] at n'
  exact ⟨_,h',_,(grade_val d'.val.1 _).mpr d'.val,d'.on,eq_zero_of_grade
    fun b => (G.val_raw_iff h'.le d'.val.1 _).mp (n' b)⟩

private lemma representatives (z : ℕ → M.A w t) :
    ∃ v, ∃ h : w.Free v, ∀ i, ∃ X, v.Live t X ∧ M.map h.le (z i) = M.val v t X :=
  gather (fun i v hv => ∃ X, v.Live t X ∧ M.map hv (z i) = M.val v t X) (fun i v hv => by
    obtain ⟨u,k,X,l,e⟩ := Good.represent (M.map hv (z i))
    rw [Good.map_trans] at e
    exact ⟨_,k,X,l,e⟩)
    (by
      rintro i v u hv ⟨X,l,e⟩ k
      exact ⟨X,l.extend k,by rw [← Good.map_trans hv k,e,Good.map_val _ l]⟩)

lemma split_of_attempts (g : ∀ ⦃w a t⦄ (G : Plot M w a t), G.Attempts) : Split M where
  root {w t a C} hc n hn z gr onC := by
    obtain ⟨u,h,k⟩ := representatives z
    choose X l e using k

    let G : Plot M u a t :=
      { C := C
        nc := hc
        n := n
        pos := hn
        z := X
        val := fun i hi => (grade_val (M := M) (l i) _).mp
          (by rw [← e]; exact grade_map h.le (gr i hi))
        on_c := fun i hi => by rw [← e]; exact on_map h.le (onC i hi) }
    obtain ⟨v,q,y,b,o,r⟩ := exact_root (g G)
    refine ⟨_,h.trans q,y,b,o,?_⟩
    have eq (i) : M.map (h.le.trans q.le) (z i) = M.val v t (G.z i) := by
      rw [← Good.map_trans h.le q.le,e,Good.map_val _ (l i)]
    simp only [eq]
    exact r

end Bastion

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
