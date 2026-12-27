module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Patch

@[expose] public section
noncomputable section

/-!
# Output comb

Sequential bin projection along patch axes. Quantitative purchase of
a wire behaving on positive bands like a given path's operator. Each
path can be purchased independently.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

namespace Mesh

variable {I : Span} (m : Mesh I)

def deck : List Auxiliary → Deck
  | [] => .of Unit
  | _ :: J => .of (m.Index × deck J)

lemma card_deck (J) : (m.deck J).card = ((2:ℝ)*m.n)^J.length := by
  induction J with
  | nil => change (Fintype.card Unit : ℝ) = _; simp
  | cons j J ih =>
    change (Fintype.card (m.Index × m.deck J) : ℝ) = _
    rw [Fintype.card_prod,Nat.cast_mul,m.card,List.length_cons,pow_succ',← ih]
    push_cast
    rfl

def mark : ∀ J, m.deck J → Auxiliary → ℝ
  | [],_,_ => 0
  | j :: J,p,i =>
    if i = j then (m.cell p.1).a else mark J p.2 i

variable {R : Type} [CommRing R] [Spectra R]

def op (l : Auxiliary → Line) (δ : ℝ) : ∀ J, m.deck J → R →+ R
  | [],_ => .id _
  | j :: J,p =>
    (op l δ J p.2).comp (piece (l j) m.g m.n δ p.1)

lemma stroke (l δ J p) : Stroke Set.univ (R := R) (m.op l δ J p) := by
  induction J with
  | nil => rw [op]; exact .id
  | cons j J ih => rw [op]; exact .comp (ih _) (.piece _ _ _ _ _ (Set.mem_univ _))

lemma sum (l δ J) (x : R) : ∑ p, m.op l δ J p x = x := by
  induction J generalizing x with
  | nil =>
    simp only [op]
    change ∑ _ : Unit, x = x
    simp
  | cons j J ih =>
    simp only [op, AddMonoidHom.comp_apply]
    change ∑ p : m.Index × m.deck J, m.op l δ J p.2
      (piece (l j) m.g m.n δ p.1 x) = x
    rw [Fintype.sum_prod_type]
    simp only [ih]
    exact (Finset.sum_attach _ (fun i => piece (l j) m.g m.n δ i x)).trans
      (sum_piece m.pos _ _ _ _)

open Spectral

variable [Spectral R] {l : Auxiliary → Line} {δ : ℝ}
variable {x : R} {L : Set Line} {z : Tone}

lemma live (inc : ∀ i, l i ∈ L)
    {J p} (v : Live L (m.op l δ J p x) z) :
    Live L x z := by
  induction J generalizing x with
  | nil => rw [op] at v; exact v
  | cons j J ih =>
    rw [op,AddMonoidHom.comp_apply] at v
    exact live_piece (by rw [Set.insert_eq_of_mem (inc j)]; exact live_compat v)
      (ih v)

lemma bounds (inc : ∀ i, l i ∈ L)
    {J p} (v : Live L (m.op l δ J p x) z)
    (hd : 0 < δ) {i} (hi : i ∈ J)
    {r} (hw : ∀ k, (m.cell k).width ≤ r)
    {s : ℝ} (es : z.s (l i) = s)
    (ha : I.a*z.r ≤ s) (hb : s ≤ I.b*z.r) :
    m.mark J p i*z.r ≤ s ∧ s ≤ (m.mark J p i+r)*z.r + δ := by
  induction J generalizing x with
  | nil => simp at hi
  | cons j J ih =>
    rw [op,AddMonoidHom.comp_apply] at v
    rw [mark]
    by_cases e : i = j
    swap
    · rw [_root_.ite_eq_right e]
      exact ih v (by simpa [e] using hi)
    subst j
    rw [_root_.ite_eq_left rfl]
    have v' := live_restrict (Set.singleton_subset_iff.mpr (inc i)) (m.live inc v)
    obtain ⟨a,b⟩ := piece_bounds m.mono hd p.1.property v'
      (by rwa [m.left,es,EReal.coe_le_coe_iff])
      (by rwa [m.right,es,EReal.coe_le_coe_iff])
    rw [es,EReal.coe_le_coe_iff] at a b
    refine ⟨a,b.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (live_nonneg v)) le_rfl)⟩
    change (m.cell p.1).b ≤ (m.cell p.1).a + r
    have := hw p.1
    unfold Span.width at this
    linarith

open Filter Topology

lemma run {W : Type} [CommRing W] [Shop W] {M : Clock W}
    (l : Auxiliary → Line) (J : List Auxiliary) (p)
    {d} {x : W} {B} (hx : M.Fits d x B) (hc : m.n ≤ M d) :
    M.Run d (d+J.length) (fun u => ∃ y, M.Fits (d+J.length) y B ∧
      ∀ t ∈ u, ∀ A, ∀ᶠ δ in 𝓝[>] 0,
        listen A (t y) = m.op l δ J p (listen A (t x))) := by
  induction J generalizing x d with
  | nil =>
    exact .pure (by simp) ⟨x,hx,fun _ _ _ =>
      Eventually.of_forall fun _ => by rw [op]; rfl⟩
  | cons j J ih =>
    rw [List.length_cons,show d+(J.length+1) = d+1+J.length by omega]
    refine (hx.slice (l j) m.g m.pos hc (show d < d+1 by omega)).bind ?_
    rintro u ⟨F,f,c⟩
    refine (ih p.2 (f p.1) (hc.trans (M.mono (by omega)))).map ?_
    rintro v ⟨y,h,g⟩
    refine ⟨y,h,fun t ht A => ?_⟩
    filter_upwards [g t ht.2 A, (c t ht.1).proj A p.1] with δ a b
    rw [a,b,op,AddMonoidHom.comp_apply]

end Mesh
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
