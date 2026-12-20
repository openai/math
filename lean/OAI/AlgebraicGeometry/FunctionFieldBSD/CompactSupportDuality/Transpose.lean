module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Steps

/-! # Cartier–Artin-Schreier transposition -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable {p : ℕ} [Fact p.Prime] {X Y X' Y' : AGp (Sp (G p))}
  {U : X.UVE} {B : Biext X Y} (P : Pulse p B U)

variable {R S : Type} [CommRing R] [CommRing S] {s : G p →+* R} {t : G p →+* S}

variable (U)

/-- AS operator on global columns. -/
def asOp : (Fin U.n → G p) →+ Fin U.n → G p :=
  (basePC U).comp (U.i _)

lemma asOp_def (z : Fin U.n → G p) :
    asOp U z = basePC U (U.i _ z) := rfl

lemma asOp_move (s : G p →+* R) (z : Fin U.n → G p) :
    U.pc p (char_of s) s (U.i (Sp.pt s) (s ∘ z)) = s ∘ asOp U z := by
  rw [i_rat,pc_rat,asOp_def]

variable {U}

open Column

lemma transpose_local (h : Seed s) (z w : Fin U.n → R) :
    dotProduct z (h.C P.basis (J Y s) w) =
      h.C₁ (dotProduct (fro p h.char ∘ z) w) +
        dotProduct (U.pc p h.char s (U.i _ z)) w := by
  obtain ⟨v,rfl⟩ := (P.basis.coord (twist s)).surjective w
  rw [h.C_coord,h.C₁_apply,dotProduct_sub,P.pc_vec _ (fro_eq s),
      ← add_sub_assoc,sub_add_cancel,J]
  congr 1
  simp [dotProduct,fro_apply,h.π_pow_mul]

lemma fro_pow_column {ι : Type} (s : G p →+* R) (z : ι → G p) :
    fro p (char_of s) ∘ s ∘ z = s ∘ (z ^ p) :=
  funext fun i => by simp [fro_apply]

lemma transpose_move (h : Seed s) (z : Fin U.n → G p) (w : Fin U.n → R) :
    dotProduct (s ∘ z) (h.C P.basis (J Y s) w) =
      h.C₁ (dotProduct (s ∘ (z ^ p)) w) + dotProduct (s ∘ asOp U z) w := by
  rw [transpose_local, asOp_move, fro_pow_column]

lemma transpose_square (z : Fin U.n → G p) (hz : asOp U z = 0) :
    (wild p).pocket.comp (dot (z ^ p)).pocket = (dot z).pocket.comp (cLaw P).pocket := by
  symm
  refine Law.joint ((dot z).comp (cLaw P)) ((wild p).comp (dot (z ^ p))) ?_
  intro R _ _ s h w
  refine (transpose_move P h z w).trans ?_
  rw [hz, show s ∘ (0 : Fin U.n → G p) = 0 from funext fun _ => map_zero s,
    zero_dotProduct, add_zero]
  rfl

lemma transpose [Syn.Cartier] (tr : Trace p)
    (x : HC (bundle p U.n) 1) (z : Fin U.n → G p) :
    dual tr ((cLaw P).compact 1 x) z = dual tr x (asOp U z) := by
  rw [dual_apply,dual_apply, ← AddMonoidHom.comp_apply _ _ x, ← Law.compact_comp,
      Law.compact_joint _ (((wild p).comp (dot (z ^ p))).add (dot (asOp U z)))
        (fun h w => transpose_move P h z w),
      Law.compact_add,Law.compact_comp]
  simp
  exact signal_wild ..

variable [Syn.Cartier] [QCEt] {tr : Trace p}

lemma transpose_detect (h : Rich tr) (x : HC (bundle p U.n) 1)
    (hx : ∀ z, asOp U z = 0 → dual tr x z = 0) :
    ∃ y, (cLaw P).compact 1 y = x := by
  obtain ⟨χ,e⟩ := Circ.factor _ _ hx
  obtain ⟨y,hy⟩ := source h χ
  refine ⟨y, sub_eq_zero.mp (detect h _ (fun z => ?_))⟩
  rw [dual_apply,map_sub,map_sub,← dual_apply,← dual_apply,transpose,hy]
  exact sub_eq_zero.mpr (DFunLike.congr_fun e z)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
