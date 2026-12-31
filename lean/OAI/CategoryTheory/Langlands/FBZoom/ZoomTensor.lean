module

public import OAI.CategoryTheory.Langlands.FBZoom.Zoom
public import OAI.NumberTheory.Langlands.BFTensor

/-! # Passing bounded maps and tensoring -/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.FBZoom

open NumberTheory.Langlands

open scoped Ac

section Product

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C]

abbrev MulId (A B Z : FB C) := IsoA (A ⊗ₒ B) Z

variable {A B Z A' B' Z' : FB C} (m : MulId A B Z) (m' : MulId A' B' Z')

def mulI (p : Mor A A') (q : Mor B B') : Mor Z Z' :=
  m.inv ≫ₐ p ⊗ₐ q ≫ₐ m'.hom

def mulB (f : Mor (bd C A) (bd C A')) (g : Mor (bd C B) (bd C B')) :
    Mor (bd C Z) (bd C Z') :=
  (bd _).map m.inv ≫ₐ f ⊗ₐ g ≫ₐ (bd _).map m'.hom

theorem mul_bd (p : Mor A A') (q : Mor B B') :
    (bd C).map (mulI m m' p q) = mulB m m' ((bd C).map p) ((bd C).map q) := by
  rw [mulI, mulB, AF.map_seq, AF.map_seq, BF.bd_tensor]

theorem mulI_tau {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    tau (t+u) Z = mulI m m (tau t A) (tau u B) := by
  rw [mulI, ← wr_seq_wl, ← FB.tau_tensor_right, ← FB.tau_tensor, ← tau_add ht hu,
    tau_nat, IsoA.inv_hom_seq]

theorem mulB_tau {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    tau (t+u) (bd C Z) = mulB m m (tau t _) (tau u _) := by
  rw [← BF.bd_tau, mulI_tau m ht hu, mul_bd, BF.bd_tau, BF.bd_tau]

set_option backward.isDefEq.respectTransparency.types false in
theorem mulB_seq (p : Mor (bd C A) (bd C A)) (q : Mor (bd C B) (bd C B))
    (f : Mor (bd C A) (bd C A')) (g : Mor (bd C B) (bd C B')) :
    mulB m m p q ≫ₐ mulB m m' f g = mulB m m' (p ≫ₐ f) (q ≫ₐ g) := by
  unfold mulB
  rw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc ((bd _).map m.hom),
    ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_seq, tMap_seq, Mor.seq_assoc]
end Product

variable {I : Type*} {C : I → Ac} {D : Ac} [∀ i, Abel (C i)]
  [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [Abel D] [TauDepth D] [Measured D] [LocalCore D] [SemTensor D] [TailTensor D]
  {O : Type*} {X : O → ∀ i, FB (C i)} {Y : O → FB D}
  {l : Filter I} {s : I → ℝ → ℝ} {z : FBZoom X Y l s}
  {a a' b b' c c' : O}

theorem Maps.tensor
    (m : ∀ i, MulId (X a i) (X b i) (X c i))
    (n : MulId (Y a) (Y b) (Y c))
    (m' : ∀ i, MulId (X a' i) (X b' i) (X c' i))
    (n' : MulId (Y a') (Y b') (Y c'))
    (compat : ∀ (p : IMs X a a') (q : IMs X b b'),
      z.lim c c' (fun i => mulI (m i) (m' i) (p i) (q i)) =
      mulI n n' (z.lim a a' p) (z.lim b b' q))
    (compat₀ : ∀ (p : IMs X a a) (q : IMs X b b),
      z.lim c c (fun i => mulI (m i) (m i) (p i) (q i)) =
      mulI n n (z.lim a a p) (z.lim b b q))
    {f F g G} (hf : z.Maps a a' f F) (hg : z.Maps b b' g G) :
    z.Maps c c' (fun i => mulB (m i) (m' i) (f i) (g i)) (mulB n n' F G) := by
  obtain ⟨t,ht,p,hp,hF⟩ := hf
  obtain ⟨u,hu,q,hq,hG⟩ := hg
  refine ⟨_,add_nonneg ht hu,(fun i => mulI (m i) (m' i) (p i) (q i)),?_,?_⟩
  · refine (hp.and hq).mono fun i hi => ?_
    rw [z.add, mulB_tau (m i) (z.nonneg i ht) (z.nonneg i hu), mulB_seq, hi.1, hi.2, mul_bd]
  · have : z.den c (t+u) = mulB n n (z.den a t) (z.den b u) := by
      unfold den
      rw [← mul_bd, ← compat₀]
      congr 2
      funext i
      rw [z.add, ← mulI_tau _ (z.nonneg i ht) (z.nonneg i hu)]
    rw [this, mulB_seq, hF,hG, compat, mul_bd]

end OAI.CategoryTheory.Langlands.FBZoom
