module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Screen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.YPack

/-!
# Packing in a flat middle budget
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Shape

variable {R : Type} [CommRing R] {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

structure Bazaar (B : Budget R (Cost P)) (ι κ : Type) where
  L : Shape B ℝ
  T : ι → κ → Shape B ℝ
  d : Cost P
  m : ι → Cost P
  D : ι → Set (Cost P)

namespace Bazaar

variable {B : Budget R (Cost P)} {ι κ : Type}
variable (Q : Bazaar B ι κ)

def pack : Pack B ι κ where
  L := Q.L
  v := Q.d
  F _ := flat B ℝ
  u := Q.m
  T := Q.T
  D i _ := Q.D i

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable (A : Chart P) (w : Widths)
variable (E : Point) [Module E.R R]

variable {A w E} in
abbrev Played {G : Type} [AddCommGroup G] [Module E.R G] {W c read}
    (_ : Screen A w B E (G := G) W c read) : Prop :=
  Table W Q.d Q.D (read Q.L) (fun i n => read (Q.T i n))

structure Valid : Prop where
  ex : Excellent A w B E
  left : Q.L.Sound E
  test (i n) : (Q.T i n).Sound E
  bound (i) : Q.d ≤ Q.m i
  reaches (i) : Q.m i ∈ Q.D i
  dir (i) : DirectedOn (· ≤ ·) (Q.D i)
  positive {I : Band} : I.Pos →
    Table (B.aura E I) Q.d Q.D (auraRead B E I Q.L)
      (fun i n => auraRead B E I (Q.T i n))

namespace Valid

variable {Q A w E} (h : Valid Q A w E)

include h

lemma nonempty (i) : (Q.D i).Nonempty := ⟨_, h.reaches i⟩

variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

omit [B.toSpectrum.Resonates E] in
lemma regular : Q.pack.Regular where
  left := h.left.toRegular
  mid _ := (flat_sound h.ex.radial).toRegular
  test i n := (h.test i n).toRegular
  directed i _ := h.dir i
  reaches i _ := ⟨_, h.reaches i, le_rfl⟩

lemma interp {b : ℝ} (hb : 0 < b) : Q.pack.Interpolates b := by
  intro I _ hi x hx
  have hd := screen_aura h.ex hi
  have hf (a) {z : R} :
      z ∈ (flat B ℝ).cone I a 1 ↔ z ∈ B.aura E I a := by
    rw [← (flat_sound h.ex.radial).mem_aura, flat_aura]
  obtain ⟨y, hy, hm⟩ := (h.positive hi).play x
    (fun i => widen.reach (B.aura E I) (h.reaches i) ((hf _).mp (hx i))) (sub_lt_self 1 hb)
  refine ⟨y, h.left.mem_aura.mp hy, fun i => (hf _).mpr
    (hd.mono (h.bound i) ((hd.valid h.left).le _ _ hy)), fun i n => ?_⟩
  obtain ⟨a, ha, he⟩ := widen.exists_of_mem (h.nonempty i) (h.dir i)
    ((hd.valid (h.test i n)).mono _) (hm i n)
  exact ⟨a, ha, (h.test i n).mem_aura.mp he⟩

lemma width : Q.pack.Width E (A.vol w Q.d) where
  nonneg := A.vol_nonneg ..
  bound I _ hi δ hδ hδ' := by
    have hd := screen_aura h.ex hi
    let K := Submodule.span E.R (Q.pack.strip I δ)
    have kl : K ≤ auraRead B E I Q.L Q.d 1 :=
      Submodule.span_le.mpr fun _ hx => h.left.mem_aura.mpr hx.1
    have hf := hd.finite_of_le (kl.trans ((hd.valid h.left).le ..))
    refine (E.h_mono (show Q.pack.strip I δ ⊆ (K : Set R) from Submodule.subset_span)
      le_rfl).trans ?_
    rw [← Point.length_submodule, ← ENNReal.ofReal_toReal hf]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc, ← hd.mass]
    refine (h.positive hi).width K kl hδ hδ'
      (fun i n => Submodule.span_le.mpr fun x hx => ?_)
    obtain ⟨a, ha, he⟩ := hx.2 i n
    exact widen.reach (fun d => auraRead B E I (Q.T i n) d (1 - δ)) ha
      ((h.test i n).mem_aura.mpr he)

end Valid

end Bazaar

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
