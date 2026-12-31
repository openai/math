module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Roll
public import OAI.NumberTheory.Langlands.BlochKato.TP.SlotProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Pass.Stamp

/-!
# Comparing wall shapes via comparison of integral costs
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Code ED.Torsion Pad

variable {R : Type} [CommRing R] [Algebra K0 R] [Division] [TorsionData] [Phases]
  {E : Point} [Module E.R R] {c f : Wall R}

section
variable {U : Type} [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

/-- Transfer comparison from rectangles to variable cost profiles. -/
private lemma cut_family {B : Budget R U}
    (hc : c.Slice B.toSpectrum)
    (hf : f.Ground B E)
    {a : Bill} {b : DeckMod} {k : ℕ}
    (cmp : ∀ I : Band, I.Pos → ∀ p,
      c.addCut (B.wire I p) a ≤ f.addCut (B.wire I p) (Finsupp.single b k))
    {I : Band} {m : ℝ → U} (hi : I.Pos) (lip : I.Lip m) :
    c.addCut (B.family I m) a ≤ f.addCut (B.family I m) (Finsupp.single b k) := by
  rw [← hf.family b hi lip k]
  intro x hx
  refine ⟨hx.1.1, fun J hj p t hp ht => ?_⟩
  apply (hf.sound b).mono' le_rfl le_rfl (ht _ J.lo_mem)
  rw [hf.level b (hi.mono hj)]
  apply cmp J (hi.mono hj) p
  refine ⟨hx.1.2 J hj p hp, fun u hu => ?_⟩
  obtain ⟨_,hy,h⟩ := hx.2 u hu
  exact ⟨_,hy.2 J hj p hp,hc.theta J hu h⟩

variable [IsReduced R] [RadAPI]

/-- Multiples suffice by power saturation on the target. -/
private lemma shape_mono {B : Budget R U} [B.Resonates E] [B.FiniteLength E]
    (hr : B.Radial E)
    (hf : f.Ground B E)
    {a b : DeckMod} {d : ℕ} (hd : 0 < d)
    (h : ∀ I : Band, I.Pos → ∀ p, ∀ k : ℕ, 0 < k →
      (c.integerShape B a).level I p (d*k) ≤
      (f.integerShape B b).level I p (d*k))
    (I : Band) (p : U) (t : ℝ) :
    (c.shape B a).level I p t ≤ (f.shape B b).level I p t := by
  have g := hf.sound b
  -- The inflated level asks about positive slices. There we test
  -- powers against the integer levels: stretch by an extra d to
  -- access the comparison hypothesis.
  unfold Wall.shape Shape.inflate
  intro x hx
  rw [Shape.mem_fill] at hx ⊢
  refine ⟨hx.1, fun J hj => AddSubgroup.closure_mono ?_ (hx.2 J hj)⟩
  intro y hy n hn k hk
  have pos := hj.stretch n hn
  have wire := (hy n hn k hk).1
  rw [← hf.level b pos]
  rcases Nat.eq_zero_or_pos k with rfl | kpos
  · rw [Nat.cast_zero, g.zero]
    exact wire
  apply ((g.level_pair hr pos (n • p) k d hd).pow_mem wire).mp
  have scale : ((d*k : ℕ) : ℝ) ≤ (d*n) • t⁺ := by
    rw [mul_smul, Nat.cast_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
  have ord : d • (k : ℝ) = ((d*k : ℕ) : ℝ) := by
    rw [nsmul_eq_mul, Nat.cast_mul]
  have power : (y ^ n) ^ d = y ^ (d*n) := by rw [← pow_mul, mul_comm]
  rw [Band.stretch_stretch, ← mul_smul, ord, power, hf.level b (hj.stretch _ (mul_pos hd hn))]
  exact h _ (hj.stretch _ (mul_pos hd hn)) _ k kpos (hy _ (mul_pos hd hn) _ scale)

private lemma roll_of_shift {B : Budget R U} [B.Resonates E] [B.FiniteLength E]
    (hr : B.Radial E) (s : U)
    (hc : c.Slice B.toSpectrum)
    (hf : f.Ground (B.shift hr.closed s) E)
    (anti : ∀ I : Band, I.Pos → ∀ p, Antitone (f.addCut (B.ribbon I s p))) :
    Wall.Roll c f B s := by
  intro a b h
  refine shape_mono hr (Wall.Ground.backshift hr hf)
    (by decide : 0 < 4) ?_
  intro I hi p n hn
  let k := 4*n
  -- Work in the shifted budget; the wires we compare have a common profile.
  change c.addCut (B.wire I p) (Finsupp.single a k) ≤
    f.addCut (B.wire I p) (Finsupp.single b k)
  have back : (B.shift hr.closed s).family I (fun r => r • -s + p) = B.wire I p := by
    rw [B.shift_family _ _ (I.lip_affine ..)]
    simp only [smul_neg, add_neg_cancel, ← add_assoc, zero_add, Budget.family_const]
  rw [← back]
  refine cut_family (B := B.shift hr.closed s) hc hf ?_ hi (I.lip_affine ..)
  intro J hj q
  rw [B.shift_wire]
  obtain ⟨d,dge,sub⟩ := h J hj q n hn
  exact fun _ hx => anti J hj q dge (sub hx)

end

theorem proveRoll [RadAPI] [SeamAPI] [Division.Laws] [TorsionLaws] [InfiniteLaws]
    [Edges.IntegralAPI] : SlotExtensionAPI where
  roll := by
    intro P D V R _ _ _ _ _ _ _ _ _ _ _ c μ A w B E _ _ _ h m
      ex nonneg twins nn scroll width tri panels g gy hz s hf
    have pass : Slot.Pass A w B E c μ h g (g.wall m) :=
      Slot.Feed.pass {
        excellent := ex
        triangular := tri
        width := width
        panes := panels.panes
        gallery := SeamAPI.gallery ex tri width panels.panes
        twins := twins
        nn := nn
        hz := hz
        scroll := scroll
        panels := panels
        nonneg := nonneg }
    exact roll_of_shift ex.radial s (scroll.slice gy)
      ((pass.board hf).ground (Edges.IntegralAPI.raw _) (ex.radial.shift s) pass.slice)
      (fun _ hi p _ _ => (pass.sheet hi hf p).anti)

end OAI.NumberTheory.Langlands.BlochKato.TP
