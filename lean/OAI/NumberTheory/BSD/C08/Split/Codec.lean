module

public import OAI.NumberTheory.BSD.C08.Split.Channel
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
import OAI.NumberTheory.BSD.C08.Split.Feed
import OAI.NumberTheory.BSD.C08.Split.CodecBase
import OAI.NumberTheory.BSD.Cat.LinkCut

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C08.Split.Codec
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor] {A S B U V X Y Z M : C.Obj}

/-! ## Combining two encodings -/

def both (f : X ⟶ₒ S ⊗ₒ Y) (g : X ⟶ₒ S ⊗ₒ Z) : X ⟶ₒ S ⊗ₒ (Y ×ₒ Z) :=
  (S.id ⊗ₕ inl Y Z ∘ₒ f) + (S.id ⊗ₕ inr Y Z ∘ₒ g)

theorem both_sq {f : X ⟶ₒ S ⊗ₒ Y} {g : X ⟶ₒ S ⊗ₒ Z}
    {f' : U ⟶ₒ S ⊗ₒ Y} {g' : U ⟶ₒ S ⊗ₒ Z}
    {u : X ⟶ₒ U} {v : Y.End} {w : Z.End}
    (h : Sq u (S.id ⊗ₕ v) f f') (k : Sq u (S.id ⊗ₕ w) g g') :
    Sq u (S.id ⊗ₕ v.prodMap w) (both f g) (both f' g') := by
  have l : Sq v (v.prodMap w) (inl Y Z) (inl Y Z) := .of_apply (by simp)
  have r : Sq w (v.prodMap w) (inr Y Z) (inr Y Z) := .of_apply (by simp)
  exact (h.horiz ((Sq.vid _).tens l)).hadd (k.horiz ((Sq.vid _).tens r))

theorem feed_post (q : A ⊗ₒ S ⟶ₒ B) {f : X ⟶ₒ S ⊗ₒ Y} {g : X ⟶ₒ S ⊗ₒ Z} {p : Y ⟶ₒ Z}
    (h : S.id ⊗ₕ p ∘ₒ f = g) :
    B.id ⊗ₕ p ∘ₒ feed q f = feed q g :=
  by simpa using (feed_sq q (show Sq X.id _ f g from ⟨h⟩)).w

variable (q : A ⊗ₒ S ⟶ₒ B) (f : X ⟶ₒ S ⊗ₒ Y) (g : X ⟶ₒ S ⊗ₒ Z) in
theorem both_feed :
    B.id ⊗ₕ fst Y Z ∘ₒ feed q (both f g) = feed q f ∧
    B.id ⊗ₕ snd Y Z ∘ₒ feed q (both f g) = feed q g := by
  constructor
  · apply feed_post
    simp [both, Hom.comp_add, Hom.tens_comp_tens_assoc,
      show fst Y Z ∘ₒ inl Y Z = Y.id from rfl, show fst Y Z ∘ₒ inr Y Z = 0 from rfl]
  · apply feed_post
    simp [both, Hom.comp_add, Hom.tens_comp_tens_assoc,
      show snd Y Z ∘ₒ inl Y Z = 0 from rfl, show snd Y Z ∘ₒ inr Y Z = Z.id from rfl]

theorem both_ker (q : A ⊗ₒ S ⟶ₒ B) (f : X ⟶ₒ S ⊗ₒ Y) (g : X ⟶ₒ S ⊗ₒ Z)
    (i : U ⟶ₒ A ⊗ₒ X) (h : i.Exact (feed q f)) :
    len (feed q (both f g)).ker ≤ U.vol - (feed q g ∘ₒ i).rk := by
  have hl : (feed q (both f g)).ker ≤ i.range ⊓ (feed q g).ker := by
    rw [h.range, ← (both_feed q f g).1, ← (both_feed q f g).2]
    intro x hx
    have hx' := Hom.mem_ker.mp hx
    simp [Cut.mem_inf, Hom.mem_ker, hx']
  rw [le_sub_iff_add_le', Hom.rk_comp]
  refine (add_le_add le_rfl (len_mono hl)).trans ?_
  rw [Hom.rank]
  exact i.rk_le_src

def spill (S : C.Obj) (e : U ⟶ₒ M) : U ⊗ₒ S ⟶ₒ S ⊗ₒ M :=
  (braid _ _).hom ∘ₒ e ⊗ₕ S.id

theorem spill_sq {e : U ⟶ₒ M} {e' : X ⟶ₒ M} {f : U ⟶ₒ X} {g : M.End}
    (h : Sq f g e e') (S : C.Obj) :
    Sq (f ⊗ₕ S.id) (S.id ⊗ₕ g) (spill S e) (spill S e') :=
  (h.tens (Sq.vid S.id)).horiz (braid_sq ..).flip

theorem spill_feed (q : A ⊗ₒ S ⟶ₒ B) (e : U ⟶ₒ M) (i : X ⟶ₒ A ⊗ₒ U) :
    feed q (spill S e) ∘ₒ (assoc A U S).hom ∘ₒ i ⊗ₕ S.id =
    feed q (braid M S).hom ∘ₒ (assoc A M S).hom ∘ₒ (A.id ⊗ₕ e ∘ₒ i) ⊗ₕ S.id := by
  rw [spill, feed_comp, Hom.assoc, ← (assoc_sq A.id e S.id).w_assoc,
      Hom.tens_comp_tens, Hom.comp_id]

/-- Add a row. -/
def grow (w : U ⟶ₒ S ⊗ₒ V) (e : U ⟶ₒ M) :
    U ⊗ₒ S ⟶ₒ S ⊗ₒ ((V ⊗ₒ S) ×ₒ M) :=
  both (extend w S) (spill S e)

variable [C.TensorFlat]

theorem extend_kernel (q : A ⊗ₒ S ⟶ₒ B) (w : U ⟶ₒ S ⊗ₒ V) (Z : C.Obj) :
    ((assoc A U Z).hom ∘ₒ (feed q w).ker.incl ⊗ₕ Z.id).LExact (feed q (extend w Z)) :=
  Sq.lexact (t := Iso.refl _) ⟨rfl⟩ (feed_extend_sq q w Z).flip
    ((feed q w).lexact_ker.tens_id Z.flat)

variable [C.TensorVol] {θ ζ : ℝ}

theorem extend_len (q : A ⊗ₒ S ⟶ₒ B) (w : U ⟶ₒ S ⊗ₒ V) (Z : C.Obj) :
    len (feed q (extend w Z)).ker = len (feed q w).ker * Z.vol := by
  have h := extend_kernel q w Z
  rw [← h.exact.range, ← Hom.rk_eq, Hom.rk_of_injective h.injective]
  simp

theorem grow_bound {q : A ⊗ₒ S ⟶ₒ B} (hq : Channel q θ ζ) (hS : S.vol = 1) (hM : M.vol = 1)
    (w : U ⟶ₒ S ⊗ₒ V) (e : U ⟶ₒ M) :
    len (feed q (grow w e)).ker ≤
    len (feed q w).ker - (θ * len ((A.id ⊗ₕ e).map (feed q w).ker) - ζ) := by
  refine (both_ker q _ _ _ (extend_kernel q w S).exact).trans ?_
  rw [spill_feed]
  refine sub_le_sub (by simp [hS]) ?_
  refine le_trans ?_ (hq M _ _)
  rw [Hom.rk_comp, Cut.range_incl, hM, mul_one]

/-! ## Polynomial ingredients -/

namespace Book

omit [C.Tensor] [C.TensorVol] [C.TensorFlat] in
theorem map_lift (L : Book C) (F : AddFun C C) [F.Exact] (b i : ℕ) :
    (F.map (L.e (b+1) i)).ker ≤ (F.map (L.j b i)).range := by
  rw [← F.cut_ker, ← F.cut_range]
  exact F.cut_mono (L.lift b i)

def tensor (L : Book C) {S : C.Obj} (hS : S.vol = 1) : Book C where
  M := L.M ⊗ₒ S
  U b := L.U b ⊗ₒ S
  vol_M := by simp [hS, L.vol_M]
  vol_U b := by simp [hS, L.vol_U]
  e b i := L.e b i ⊗ₕ S.id
  j b i := L.j b i ⊗ₕ S.id
  eval b i i' := by
    rw [Hom.tens_comp_tens, Hom.comp_id, L.eval]
    exact map_zsmul (S.tensRight.mapAdd _ _) ..
  lift := L.map_lift S.tensRight

omit [C.Tensor] [C.TensorVol] [C.TensorFlat] in
theorem fresh [C.Rational] (L : Book C) (b : ℕ) {i n : ℕ} (hi : n < i) :
    ∃ g : L.M.End, Function.Injective g ∧ Sq (L.j b i) g (L.e b n) (L.e (b+1) n) := by
  let z : ℤ := (n : ℤ) - i
  refine ⟨(z : L.M.End), ?_, ⟨?_⟩⟩
  · have hz : (z : ℚ) ≠ 0 := by exact_mod_cast (show z ≠ 0 by unfold z; omega)
    let r := C.rat.map L.M
    rw [← map_intCast r]
    have h : r ((z : ℚ)⁻¹) * r (z : ℚ) = 1 := by rw [← map_mul, inv_mul_cancel₀ hz, map_one]
    exact (show Function.LeftInverse (r ((z : ℚ)⁻¹)) (r (z : ℚ)) from
      fun x => DFunLike.congr_fun h x).injective
  · rw [L.eval]
    apply Hom.ext
    intro x
    rw [Hom.comp_apply, End.intCast_apply]
    exact (map_zsmul (evalAt x) z (L.e b n)).symm

end Book

/-! ## Induction on rows -/

/-- An encoding, with freshness property for adding the next rows.
Also carries the kernel bound. -/
structure Family (S : C.Obj) (n : ℕ) extends Book C where
  V : C.Obj
  vol_V : V.vol = n
  w (b : ℕ) : U b ⟶ₒ S ⊗ₒ V
  fresh (b : ℕ) {i : ℕ} : n ≤ i →
    ∃ g : V.End, Function.Injective g ∧ Sq (j b i) (S.id ⊗ₕ g) (w b) (w (b+1))
  bound {θ ζ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hζ : 0 ≤ ζ)
    {A B : C.Obj} (hA : A.vol ≤ 1) {q : A ⊗ₒ S ⟶ₒ B} (hq : Channel q θ ζ) (b : ℕ) :
    len (feed q (w b)).ker ≤ bound θ ζ n b

namespace Family

variable {n : ℕ}

omit [C.TensorVol] in
theorem gain (F : Family S n) (q : A ⊗ₒ S ⟶ₒ B) (b : ℕ) :
    len (feed q (F.w (b+1))).ker - len (feed q (F.w b)).ker ≤
      len ((A.id ⊗ₕ F.e (b+1) n).map (feed q (F.w (b+1))).ker) := by
  obtain ⟨g, hg, hs⟩ := F.fresh b le_rfl
  exact Book.ker_gain (F.toBook.map_lift A.tensLeft b n) (feed_sq q hs).w.symm
    (Hom.id_tens_injective hg B.flat)

def succ [C.Rational] (F : Family S n) (hS : S.vol = 1) : Family S (n+1) where
  toBook := F.toBook.tensor hS
  V := (F.V ⊗ₒ S) ×ₒ F.M
  vol_V := by simp [F.vol_V, hS, F.vol_M]
  w b := grow (F.w b) (F.e b n)
  fresh b i hi := by
    obtain ⟨g, hg, hs⟩ := F.fresh b (Nat.le_of_succ_le hi)
    obtain ⟨g', hg', hs'⟩ := F.toBook.fresh b hi
    refine ⟨_, ?_, both_sq (extend_sq hs S) (spill_sq hs' S)⟩
    intro x y h
    exact Prod.ext (Hom.tens_id_injective hg S.flat (congrArg Prod.fst h))
      (hg' (congrArg Prod.snd h))
  bound hθ hζ _ _ hA _ hq b := by
    cases b with
    | zero =>
      refine (Cut.len_le_vol _).trans ?_
      simp only [Book.tensor, TensorVol.vol_tens, F.vol_U,
        Nat.cast_zero, zero_mul, mul_zero]
      exact bound_nonneg hζ _ _
    | succ b =>
      have ih := F.bound hθ hζ hA hq
      exact (grow_bound hq hS F.vol_M ..).trans <|
        le_trans (sub_le_sub le_rfl (sub_le_sub
          (mul_le_mul_of_nonneg_left (F.gain _ b) hθ.1) le_rfl))
          (bound_step hθ (ih _) (ih _))

theorem exists_family [C.Rational] (hS : S.vol = 1) (n : ℕ) : Nonempty (Family S n) := by
  induction n with
  | zero =>
    obtain ⟨L⟩ := Book.exists_basic S hS
    exact ⟨{
      toBook := L
      V := L.U 0
      vol_V := L.vol_U 0
      w := fun _ => 0
      fresh _ _ _ := ⟨(L.U 0).id, Function.injective_id, ⟨by simp⟩⟩
      bound _ _ _ _ hA _ _ b := by
        refine (Cut.len_le_vol _).trans ?_
        rw [TensorVol.vol_tens, L.vol_U, bound_zero]
        exact mul_le_of_le_one_left (Nat.cast_nonneg b) hA
    }⟩
  | succ n ih =>
    exact ih.map (fun F => F.succ hS)

end Family

/-- Normalized code. The input U has volume close to θ. The output V has volume 1.
A single code works for all channels. -/
public theorem normalized [C.Rational] (hV : ∀ x : ℝ, 0 < x → ∃ X : C.Obj, X.vol = x)
    (hS : S.vol = 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hζ : 0 < ζ) :
    ∃ (U V : C.Obj) (w : U ⟶ₒ S ⊗ₒ V), U.vol ≤ θ ∧ θ ≤ U.vol + ζ ∧ V.vol = 1 ∧
      ∀ {A B : C.Obj}, A.vol ≤ 1 → ∀ q : A ⊗ₒ S ⟶ₒ B,
        Channel q θ ζ → len (feed q w).ker ≤ 2*ζ := by
  obtain ⟨n,b,ρ,hρ,hn,hb,hb',hc⟩ := parameters hθ hζ
  obtain ⟨Z,hZ⟩ := hV _ hρ
  obtain ⟨F⟩ := Family.exists_family hS n
  refine ⟨_, _, extend (F.w b) Z, ?_⟩
  rw [TensorVol.vol_tens, TensorVol.vol_tens, F.vol_U, F.vol_V, hZ]
  refine ⟨hb, hb', hn, ?_⟩
  intro A B hA q hq
  rw [extend_len, hZ]
  exact (mul_le_mul_of_nonneg_right (F.bound hθ hζ.le hA hq b) hρ.le).trans hc

end OAI.NumberTheory.BSD.C08.Split.Codec
