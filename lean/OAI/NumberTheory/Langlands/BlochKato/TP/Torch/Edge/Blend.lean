module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Edge

/-!
# +-convolution of bounded bands in any complete lattice

Same cuts as addition of scored flags, here without endpoint axioms or rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Edge

variable {L : Type*} [CompleteLattice L] {d e : ℝ → L} {s t a b : ℝ}

def burst (d e : ℝ → L) (t : ℝ) : L :=
  ⨆ p : ℝ × ℝ, ⨆ (_ : t < p.1 + p.2), d p.1 ⊓ e p.2

lemma burst_le {x} (h : ∀ a b, t < a + b → d a ⊓ e b ≤ x) :
    burst d e t ≤ x := iSup₂_le (fun p => h p.1 p.2)

lemma le_burst (d e : ℝ → L) (h : t < a + b) :
    d a ⊓ e b ≤ burst d e t := le_iSup₂_of_le (a,b) h le_rfl

lemma burst_anti (d e : ℝ → L) : Antitone (burst d e) :=
  fun _ _ h => burst_le (fun _ _ h' => le_burst d e (h.trans_lt h'))

def blend (d e : ℝ → L) := close (burst d e)

lemma closed_blend (d e : ℝ → L) : Closed (blend d e) := closed_close _
lemma le_blend (d e : ℝ → L) (h : t ≤ a + b) :
    d a ⊓ e b ≤ blend d e t := le_close_iff.mpr fun _ hs => le_burst d e (hs.trans_le h)
lemma blend_le (d e : ℝ → L) (h : s < t) :
    blend d e t ≤ burst d e s := close_le _ h
lemma blend_le_of (h : s < t) {x} (hx : ∀ a b, s < a + b → d a ⊓ e b ≤ x) :
    blend d e t ≤ x := (blend_le d e h).trans (burst_le hx)

lemma blend_high {D E : ℝ} (hd : ∀ t, D < t → d t = ⊥)
    (he : ∀ t, E < t → e t = ⊥) (h : D + E < t) : blend d e t = ⊥ := by
  refine bot_unique (blend_le_of h fun a b hab => ?_)
  rcases lt_or_ge D a with h'|h'
  · exact inf_le_left.trans (hd a h').le
  · exact inf_le_right.trans (he b (by linarith)).le

/-- Finite inner blend. -/
def bits (d e : ℝ → L) (S : Finset (ℝ × ℝ)) : L := S.sup fun p => d p.1 ⊓ e p.2

lemma bits_le {S : Finset (ℝ × ℝ)} {x} (h : ∀ a b, (a,b) ∈ S → d a ⊓ e b ≤ x) :
    bits d e S ≤ x := Finset.sup_le fun p => h p.1 p.2

lemma le_bits (d e : ℝ → L) {S : Finset (ℝ × ℝ)} (h : (a,b) ∈ S) :
    d a ⊓ e b ≤ bits d e S := 
  Finset.le_sup (f := fun p : ℝ × ℝ => d p.1 ⊓ e p.2) (b := (a,b)) h

structure Mesh (D E s t : ℝ) where
  nodes : Finset (ℝ × ℝ)
  above : ∀ a b, (a,b) ∈ nodes → s < a + b
  hits : ∀ a b, a ≤ D → b ≤ E → t < a + b →
    ∃ p ∈ nodes, p.1 ≤ a ∧ p.2 ≤ b


lemma mesh (D E : ℝ) (h : s < t) : Nonempty (Mesh D E s t) := by
  let r := (t-s)/3
  have hr : 0 < r := by unfold r; linarith
  let U (x : ℝ) := Set.Ioo (x-r) (x+r)
  have ha : Set.Icc (t-E) D ⊆ ⋃ x, U x :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, by constructor <;> linarith⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) ha
  refine ⟨⟨S.image (fun x => (x-r, t-x-r)), ?_, ?_⟩⟩
  · rintro a b hab
    obtain ⟨x, -, h⟩ := Finset.mem_image.mp hab
    cases h
    unfold r
    linarith
  · intro a b ha hb hab
    obtain ⟨x,hx,hx',hx''⟩ := Set.mem_iUnion₂.mp (hS (a := a) ⟨by linarith,ha⟩)
    exact ⟨_, Finset.mem_image_of_mem _ hx, hx'.le, by dsimp only; linarith⟩

variable {D E : ℝ}

lemma Mesh.sandwich (z : Mesh D E s t) (hd : Antitone d) (he : Antitone e)
    (hD : ∀ t, D < t → d t = ⊥) (hE : ∀ t, E < t → e t = ⊥) :
    burst d e t ≤ bits d e z.nodes ∧ bits d e z.nodes ≤ burst d e s := by
  refine ⟨burst_le fun a b hab => ?_, bits_le fun a b h => le_burst d e (z.above a b h)⟩
  rcases lt_or_ge D a with ha|ha
  · rw [hD a ha, bot_inf_eq]; exact bot_le
  rcases lt_or_ge E b with hb|hb
  · rw [hE b hb, inf_bot_eq]; exact bot_le
  obtain ⟨⟨x,y⟩, hxy, hx,hy⟩ := z.hits a b ha hb hab
  exact (inf_le_inf (hd hx) (he hy)).trans (le_bits d e hxy)

theorem blend_rule (P : L → Prop)
    (hP : ∀ a : ℕ → L, Antitone a → (∀ n, P (a n)) → P (⨅ n, a n))
    (hd : Antitone d) (he : Antitone e)
    (hD : ∀ t, D < t → d t = ⊥) (hE : ∀ t, E < t → e t = ⊥)
    (h : ∀ S, P (bits d e S)) (t : ℝ) : P (blend d e t) := by
  obtain ⟨a,h₁,h₂,h₃⟩ := close_seq (burst_anti d e) P (fun s t hst => by
    obtain ⟨z⟩ := mesh D E hst
    have hz := z.sandwich hd he hD hE
    exact ⟨_,hz.1,hz.2,h _⟩) t

  rw [blend, h₃]
  exact hP a h₁ h₂

end Edge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
