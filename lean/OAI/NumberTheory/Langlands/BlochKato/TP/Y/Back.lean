module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Strum

/-!
# Retract with an off-growth unary read
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Pad
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [SMulCommClass K0 E.R R] [Quartic] [Package] [RadAPI]
variable {M : ℕ} [NeZero M] {H r : ℝ}

lemma back (pack : Pack.Statement) (h : Excellent A w B E)
    {p a : P} {x : ℕ} {d : Cost P} (hp : Apart p a)
    (hw : A.width p = A.wide w (.inl x) d)
    (hH : 1 < H) (hr : 0 < r) {c : ℝ} {y z : Pulse B (J M)}
    (hy : y ∈ B.slot E (J M) d)
    (diff : y - z ∈ B.slot E (J M) (d + poi x a - poi x p))
    (radius : E.Force c (fun g => B.Gauge (d + poi x a) r (g • z))) :
    E.Force (c + 32 * A.vol w d / H) (fun g => B.Gauge d (100 * H * r) (g • y)) := by
  refine radius.bind (fun m hm => ?_)
  simp only [mul_smul]
  refine get_unary M pack h x d (fun _ : Unit => p) (fun _ => hp.fst)
    (fun i j ne => (ne (Subsingleton.elim i j)).elim) (by simpa) hH hr
    ((Budget.mem_slot (E := E) h.radial.closed).mp ?_)
    (fun _ => ⟨a, hp.snd, hp, m • z, hm,
      (Budget.mem_slot (E := E) h.radial.closed).mp ?_⟩)
  · exact Submodule.smul_mem _ (E.of m) hy
  · rw [← smul_sub]
    exact Submodule.smul_mem _ (E.of m) diff

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
