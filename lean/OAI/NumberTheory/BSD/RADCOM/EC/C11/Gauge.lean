module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Cover
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Deck
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PicDiv
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Basis

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

section Deck

variable [CubeLaw] [Unary] [UnaryDeck] (n : ℕ) [NeZero n]

private abbrev deckLine (i : Γ.grid n) : Line M := P (tor i.val) (𝟙 M)

omit [NeZero n] [Unary] [UnaryDeck] in
private lemma deckLine_pic_pull (i : Γ.grid n) :
    ((deckLine n i).pull (n • 𝟙 M)).pic = 0 := by
  rw [deckLine, pull_P, comp_tor, Category.comp_id, pic_P_nsmul_right,
    ← pic_P_nsmul_left, ← tor_nsmul, Γ.mem_grid.mp i.property]
  simp

omit [CubeLaw] in
private lemma deckLine_matrix [DecidableEq Γ] (u : Γ.grid n → M.Fn)
    (hu : ∀ i, u i ∈ (0 - (deckLine n i).pull (n • 𝟙 M)).sects)
    (hu' : ∀ i, IsUnit (u i)) (x : Γ) :
    let A := Matrix.of (fun (y : Γ.zfiber n x) i => evalT (u i) y.val)
    ∃ v : Matrix (Γ.grid n) (Γ.zfiber n x) KB, v * A = 1 ∧ A * v = 1 := by
  have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact (UnaryDeck.curve Curve.aux KB).matrix (n := n) (by exact_mod_cast hn)
    (by simp [Γ.card_grid]) (by simp [Γ.card_zfiber hn])
    0 (deckLine n) (pic_P_injective.comp Subtype.val_injective) u
    (by rw [natCast_zsmul]; exact hu) hu'
    (torpt x) (fun y : Γ.zfiber n x => torpt y.val)
    (torpt_injective.comp Subtype.val_injective)
    (fun y => by rw [← torpt_zsmul, (Γ.mem_zfiber hn).mp y.property])

lemma code_deck [DecidableEq Γ] :
    ∃ (J : Γ.grid n → Line M) (u : Γ.grid n → Γ → KB),
      (∀ i, IsTwist (J i) 0) ∧
      (∀ x : Γ, ∃ v : Matrix (Γ.grid n) (Γ.zfiber n x) KB,
        v * Matrix.of (fun (y : Γ.zfiber n x) i => u i y.val) = 1 ∧
        Matrix.of (fun (y : Γ.zfiber n x) i => u i y.val) * v = 1)
      ∧ ∀ (i : Γ.grid n) (L : Line M), ∀ s ∈ code (L + J i),
        u i * (fun y => s (n • y)) ∈ code (L.pull (stepM 0 n)) := by
  have e (i) : ((deckLine n i).pull (n • 𝟙 M)).pic = (0 : Line M).pic := by
    rw [deckLine_pic_pull, map_zero]
  choose u hu hu' using fun i => Line.pic_eq.mp (e i)
  refine ⟨deckLine n,fun i => evalT (u i),fun i => isTwist_P_tor i.val,
    deckLine_matrix n u hu hu',?_⟩
  intro i L s hs
  have h := code_mul (evalT_mem (hu i)) (code_stepM hs 0 n)
  simp only [stepM_mul, natCast_zsmul, Line.pull_add, zero_sub, zero_add] at h
  rw [add_left_comm, neg_add_cancel, add_zero] at h
  rwa [stepM_mul, natCast_zsmul]

end Deck

/-- A column of measurements at a fixed dual point is a codeword. -/
lemma pathRow_code {I : Type} [Fintype I] [PathFacts]
    {L : Line M} {d} (h : IsTwist L d) (hd : 0 < d)
    (a : I → Γ) (w : I → ℤ) (y : I → Γ) (i : Fin d.toNat) :
    (fun x => pathRow a w L d x () i (torspt y)) ∈
      code (L + (torLine y).pull (path a w)) := by
  have hr := PathFacts.hasRel_path h hd a w
  have he : (family (path a w) L).pull (Hom.pair (𝟙 M) (M.toPt ≫ tors y)) =
      L + (torLine y).pull (path a w) := by
    rw [comp_tors, pull_family, Line.pull_id, Category.id_comp, pull_torLine, Psum_comm]
  let s := hr.pointEquiv (tors y) he (Mat.vecOne KB i)
  refine mem_code.mpr ⟨s.val,s.property,funext fun x => ?_⟩
  rw [pathRow_testKB, ← value_tors]
  exact hr.pointEquiv_vecOne (tors y) he i (torpt x)

variable (n : ℕ) [NeZero n] {L : Line surf}

private lemma upstairs_eq (a : Tor2) (w : BVec) (c : Fin (n^2)) :
    path (start n a w c) w ≫ (n • 𝟙 surf) =
      stepM 0 n ≫ path a w := by
  refine axes_ext fun i => ?_
  rw [Hom.comp_nsmul, Category.comp_id, (additive_axis i).nsmul_comp,
    path_axis, Category.assoc, path_axis, comp_stepM, stepM_mul, natCast_zsmul]
  rw [stepM, smul_add, smul_comm n, ← tor_nsmul,
    ← Pi.smul_apply, start_spec]

/-- The path compatibility of a gauge column defined from a section. -/
private lemma upstairs_code [PathFacts] {y : Tor2} {u : Tor2 → KB}
    (hu : u ∈ codeP (L - (torLine y).pull (n • 𝟙 surf)))
    {H d} (h : IsTwist H d) (hd : 0 < d) (a : Tor2) (w : BVec)
    (l : Fin d.toNat) (c : Fin (n^2)) :
    (fun s =>
      u (branch n (pathT a w (n • s)) (slot n a w c s)) *
        pathRow a w H d (n • s) () l (torspt y)) ∈
    code (L.pull (path (start n a w c) w) + H.pull (stepM 0 n)) := by
  have h₁ := codeP_path hu (start n a w c) w
  rw [Line.pull_sub, ← Line.pull_comp, upstairs_eq, Line.pull_comp] at h₁
  have h₂ := code_stepM (pathRow_code h hd a w y l) 0 n
  simp only [Line.pull_add, natCast_zsmul, zero_add] at h₂
  have hm := code_mul h₁ h₂
  rw [sub_eq_add_neg, add_assoc, add_left_comm (-_), neg_add_cancel, add_zero] at hm
  simp only [branch_slot]
  exact hm

variable [CubeLaw] [Unary] [UnaryDeck]

private lemma gauge_unit (y : Fin (n^4) → Tor2) (hy : Function.Injective y)
    (u : Fin (n^4) → surf.Fn)
    (hu : ∀ i, u i ∈ (L - (torLine (y i)).pull (n • 𝟙 surf)).sects)
    (hu' : ∀ i, IsUnit (u i)) (t : Tor2) :
    IsUnit (Matrix.of (fun i j => evalTs (u j) (branch n t i))) := by
  have deck := UnaryDeck.pi (fun _ : Fin 2 => Curve.aux) KB
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at deck
  have card : (Fintype.card (Fin (n^4)) : ℤ) = ((n:ℤ)^2)^2 := by simp [← pow_mul]
  obtain ⟨v,hv,hv'⟩ := deck.matrix (n := n) (by exact_mod_cast NeZero.ne n)
    card card L (fun i => torLine (y i)) (pic_torLine_injective.comp hy)
    u (fun i => by rw [natCast_zsmul]; exact hu i) hu'
    (torspt t) (fun j => torspt (branch n t j)) (torspt_injective.comp (branch_injective n t))
    (fun j => by rw [natCast_zsmul, ← torspt_nsmul, branch_spec])
  exact ⟨⟨_,v,hv',hv⟩,rfl⟩

private lemma exists_gauge [PathFacts] (h : IsMat L 0) :
    Nonempty (GaugeCover L n) := by
  obtain ⟨b,hb⟩ := h.exists_torLine
  let y := branch n b
  have he (i) : ((torLine (y i)).pull (n • 𝟙 surf)).pic = L.pic := by
    have hy : n • y i = b := branch_spec n b i
    rw [hb, pull_torLine, pic_Psum_nsmul_right,
      ← pic_Psum_nsmul_left, ← tors_nsmul, hy, torLine]
  choose u hu hu' using fun i => Line.pic_eq.mp (he i)
  exact ⟨{
    y := y
    F := fun t => Matrix.of (fun i j => evalTs (u j) (branch n t i))
    unitF := gauge_unit n y (branch_injective n b) u hu hu'
    to_code := fun h hd a w j => upstairs_code n (evalTs_mem (hu j)) h hd a w
  }⟩

theorem coverFacts [PathFacts] : CoverFacts where
  exists_cover h n := exists_gauge n h

end OAI.NumberTheory.BSD.RADCOM.C11EC
