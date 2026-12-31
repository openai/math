module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Recital
public import OAI.NumberTheory.Langlands.BlochKato.TP.Bearing

/-!
# Reflection

An integral note supported only at one local component presents
itself in papers by columns reflected at that place.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open CMP Tower Notes

variable {R : Type} [Ring R] {W : Nominal R}
open scoped Classical

section
variable {S : Finset VPlace} {B : Album W} {M T : Coef}
  {J : Finset ℕ} {a : Dye M} {v : ↥S} {l : Lens T M}

def Focused (z : B.Paper S M T J) (w : ↥S) :=
  z.1 = 0 ∧ ∀ i : ↥J, ∃ x ∈ (B.fil M (Fan.vertex i).test).tail w 0,
    (B.fil M (Fan.vertex i).test).light S w x = z.2 i

lemma Displays.focused (o : B.Basic) {z : B.Paper S M T J} {w : ↥S} {y}
    (d : Displays B a v l z 0 0 y) (hy : ∀ u, u ≠ w → y u = 0) :
    Focused z w := by
  refine ⟨d.first, fun i => ?_⟩
  obtain ⟨x, hx, ex⟩ := d.vertices i
  refine ⟨x w, (ex w).1, ?_⟩
  rw [Curve.Fil.light, LinearMap.comp_apply, ← hx]
  congr 1
  ext u
  by_cases hu : u = w
  · subst u; simp
  · symm
    rw [LinearMap.single_apply, Pi.single_eq_of_ne hu]
    exact o.at_ext fun g => by simpa [tag, hy _ hu] using (ex u).2 g
end

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {S : Finset (Place ℚ)}
namespace School
variable {B : Album W} {s : Arcs p ι κ} {I : Ink p ι κ} {v : ↥S} {h : ℝ} {J : Finset ℕ}
  (r : School B s I v h J) {w : ↥S}

lemma focused (b : lattice s v) (hb : Silent s v w b.val) (n : ℕ) (x) :
    Focused (r.play n b x).val w := by
  have t0 : T s v b = 0 := funext fun i => Subtype.ext (congrFun hb.1 i)
  have c0 g : C s v g b = 0 := funext fun i => Subtype.ext (congrFun (hb.2.1 g) i)
  have y0 u (h : u ≠ w) : Y s v u b = 0 := funext fun i => Subtype.ext (congrFun (hb.2.2 u h) i)
  have d := r.displays n b x
  simp only [t0, c0, vec_zero n r.operates.exact, LinearMap.zero_apply] at d
  exact Displays.focused r.operates.toBasic d
    (fun u h => by rw [y0 u h, vec_zero n r.operates.exact]; rfl)

private lemma lift_aux {A D : Tower R} (f : A ⟶t D) (hi : ∀ n, Function.Injective (f.f n))
    (P : ∀ n, A.X n → Prop) (y : D.lim)
    (h : ∀ n, ∃ x, P n x ∧ f.f n x = D.π n y) :
    ∃ z : A.lim, (∀ n, P n (A.π n z)) ∧ f.lim z = y := by
  obtain ⟨z, rfl⟩ := (f.mem_range_lim hi y).mpr (fun n =>
    let ⟨x, _, e⟩ := h n; ⟨x,e⟩)
  refine ⟨z, fun n => ?_, rfl⟩
  obtain ⟨x, px, e⟩ := h n
  rw [← hi n e]; exact px

lemma reflect_of_focused (z : r.papers.lim) (hz : ∀ n, Focused (r.papers.π n z).val w) :
    r.operates.Reflected r.scene v r.good J w (r.papers.lim.inc p z) := by
  let b := (r.operates.graded r.scene v r.good J).incl.lim z
  have h0 : (fst _ _).lim b = 0 := Tower.ext _ fun n => by rw [map_zero]; exact (hz n).1
  choose g tail tail_eq using fun i : ↥J =>
    lift_aux (r.operates.lightHom p ι S (Fan.vertex i) w)
      (fun n => (r.operates.good _ _).light_inj r.places w)
      (fun n x => x ∈ (B.fil _ _).tail w 0)
      ((proj _ i).lim ((snd _ _).lim b))
      (fun n => (hz n).2 i)
  refine ⟨g,tail,?_⟩
  simp only [Album.Operates.inspect, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Album.Operates.paperEquiv, LinearEquiv.trans_apply, prodL_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, piL_apply, Tower.Hom.L_inc]
  rw [h0, map_zero]
  exact Prod.ext rfl (funext fun i => congrArg _ (tail_eq i).symm)

lemma reflects (b : lattice s v) (hb : Silent s v w b.val) (x : r.amps.lim) :
    r.operates.Reflected r.scene v r.good J w (r.papers.lim.inc p ((r.recite b).lim x)) :=
  r.reflect_of_focused _ (fun n => r.focused b hb n (r.amps.π n x))

end School

lemma Notes.Silent.nsmul {s : Arcs p ι κ} {v w : ↥S} {b} (h : Silent s v w b) (n : ℕ) :
    Silent s v w (n • b) :=
  ⟨by rw [map_nsmul, h.1, smul_zero],
    fun g => by rw [map_nsmul, h.2.1, smul_zero],
    fun u hu => by rw [map_nsmul, h.2.2 u hu, smul_zero]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
