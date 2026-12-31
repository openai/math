module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall.Column
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Interpolation

import OAI.NumberTheory.Langlands.BlochKato.TP.RayOps

/-!
# Intrinsic wall shapes on positive rectangles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Wall

open ED ED.Torsion ED.Code
variable [Division] [TorsionData] [Phases]
variable {R U : Type} [CommRing R] [Algebra K0 R]
variable [AddCommGroup U] [Lattice U] [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {w : Wall R} {B : Budget R U} {E : Point} [Module E.R R]

section
variable (w)

/-- Commutation hypotheses for projections onto bands. -/
structure Slice (A : Spectrum R) : Prop where
  smul (I : Band) (c : K0) (v : R) : A.slice I (c • v) = c • A.slice I v
  theta (I : Band) {b : Bill} {t : P → K0} {x y : R} :
    t ∈ unary b.total → w.Rel b.total (theta b) t x y →
      w.Rel b.total (theta b) t (A.slice I x) (A.slice I y)
  col (I : Band) (η : P) (f g : code 4 0) {x y : R} :
    w.Rel 4 (Edges.shift4 η f) (Edges.shift4 η g) x y →
    w.Rel 4 (Edges.shift4 η f) (Edges.shift4 η g) (A.slice I x) (A.slice I y)

/-- Ground laws for a wall, independent of the axes.
We will transfer these backwards through slope shift. -/
structure Ground (B : Budget R U) (E : Point) [Module E.R R] : Prop where
  slice : w.Slice B.toSpectrum
  clean {I : Band} : I.Pos → ∀ p, w.Clean (B.wire I p)
  sound (η : DeckMod) : (w.shape B η).Sound E
  level (η : DeckMod) {I : Band} : I.Pos → ∀ p (k : ℕ),
    (w.shape B η).level I p k = (w.integerShape B η).level I p k
  column : w.Column B

end

variable (h : w.Ground B E) {I : Band} {C : ℝ → U}
include h

theorem Ground.clean_family (hi : I.Pos) (hc : I.Lip C) : w.Clean (B.family I C) := by
  obtain ⟨p,hp⟩ := hc.exists_bound
  exact Clean.subset (h.clean hi p) (B.layer.family_le_level hp)

theorem Ground.family (η : DeckMod) (hi : I.Pos) (hc : I.Lip C) (k : ℕ) :
    (w.shape B η).family I C (fun _ => k) =
      w.addCut (B.family I C) (Finsupp.single η k) := by
  obtain ⟨p,hp⟩ := hc.exists_bound
  let r := (h.sound η).toRegular
  apply le_antisymm
  · intro x hx
    have hm := r.family_le_level hp (fun _ _ => le_posPart _) hx
    rw [h.level η hi] at hm
    refine ⟨r.family_le _ _ _ hx,fun f hf => ?_⟩
    obtain ⟨y,hy,rel⟩ := hm.2 f hf
    exact ⟨y,⟨hy.1,fun J hj q hq => by
      have mx := hx.2 J hj q k hq (fun _ _ => le_posPart _)
      rw [h.level η (hi.mono hj)] at mx
      obtain ⟨z,hz,rz⟩ := mx.2 f hf
      rw [h.clean (hi.mono hj) (p ⊔ q) hf
        (B.wire_mono le_rfl le_sup_left (B.slice_mem_wire J hy.2))
        (B.wire_mono le_rfl le_sup_right hz)
        (h.slice.theta J hf rel) rz]
      exact hz⟩,rel⟩
  intro x hx
  refine ⟨hx.1.1, fun J hj q t hq ht => r.mono' le_rfl le_rfl (ht _ J.lo_mem) ?_⟩
  rw [h.level η (hi.mono hj)]
  refine ⟨hx.1.2 J hj q hq,fun f hf => ?_⟩
  obtain ⟨_,hy,s⟩ := hx.2 f hf
  exact ⟨_,hy.2 J hj q hq,h.slice.theta J hf s⟩

theorem Ground.strip (η : DeckMod) (hi : I.Pos) (s p : U) (k : ℕ) :
    (w.shape B η).strip I s p 0 k =
      w.addCut (B.ribbon I s p) (Finsupp.single η k) := by
  simp only [Shape.strip,smul_zero,zero_add]
  exact h.family η hi (I.lip_affine ..) k

theorem Ground.column_family (hi : I.Pos)
    {ι : Type} [Fintype ι] (f : Module.Basis ι K0 (code 4 0))
    (η : P) (v : ι → R) (hv : ∀ i, v i ∈ B.family I C)
    (hr : ∀ i j, w.Rel 4 (Edges.shift4 (-η) (f i)) (Edges.shift4 (-η) (f j)) (v i) (v j))
    (c : ι → K0) (hc : ∑ i, c i * (f i : P → K0) 0 = 0) :
    ∑ i, c i • v i ∈ (w.shape B (red η)).family I C (fun _ => 1) := by
  constructor
  · rw [B.mem_part,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.slice.smul, B.mem_part.mp (hv i).1]
  intro J hj p t hp ht
  apply (h.sound _).mono' le_rfl le_rfl (ht _ J.lo_mem)
  simp only [map_sum,h.slice.smul]
  exact h.column (hi.mono hj) p f η _ (fun i => (hv i).2 J hj p hp)
    (fun i j => h.slice.col J _ _ _ (hr i j)) c hc

theorem Ground.addCut_inf (hi : I.Pos) (p q : U) (b : Bill) :
    w.addCut (B.wire I (p ⊓ q)) b =
    w.addCut (B.wire I p) b ⊓ w.addCut (B.wire I q) b := by
  rw [B.wire_inf]
  refine le_antisymm (le_inf (w.cut_mono inf_le_left b) (w.cut_mono inf_le_right b)) ?_
  intro x hx
  refine ⟨⟨hx.1.1,hx.2.1⟩,fun t ht => ?_⟩
  obtain ⟨u,hu,f⟩ := hx.1.2 t ht
  obtain ⟨v,hv,g⟩ := hx.2.2 t ht
  obtain rfl := h.clean hi (p ⊔ q) ht (B.wire_mono le_rfl le_sup_left hu)
    (B.wire_mono le_rfl le_sup_right hv) f g
  exact ⟨_,⟨hu,hv⟩,f⟩

variable [RadAPI] [IsReduced R] [B.Resonates E] [B.FiniteLength E]
variable (rad : B.Radial E)
include rad

/-- Wall orders commute with intersecting wire costs (at fixed order). -/
theorem Ground.meet (η : DeckMod) (hi : I.Pos) (p q : U) (t : ℝ) :
    (w.shape B η).level I (p ⊓ q) t =
    (w.shape B η).level I p t ⊓ (w.shape B η).level I q t := by
  have k := h.sound η
  refine le_antisymm
    (le_inf (k.mono le_rfl inf_le_left le_rfl) (k.mono le_rfl inf_le_right le_rfl)) ?_
  intro x hx
  rw [AddSubgroup.mem_inf,k.level_test rad hi,k.level_test rad hi] at hx
  refine (k.level_test rad hi ..).mpr fun n hn i gi => ?_
  have e : n • (p ⊓ q) = n • p ⊓ n • q := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Budget.smul_inf (Nat.cast_nonneg _),
        Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  have gn := hi.stretch n hn
  have ee : ∀ a b,
      (w.shape B η).level (I.stretch n hn) (a ⊓ b) i =
      (w.shape B η).level (I.stretch n hn) a i ⊓
      (w.shape B η).level (I.stretch n hn) b i := by
    intro a b
    simp only [h.level η gn]
    exact h.addCut_inf gn a b _
  rw [e, ee]
  exact ⟨hx.1 n hn i gi,hx.2 n hn i gi⟩

theorem Ground.meet_cone (η : DeckMod) (hi : I.Pos) (p q : U) (t : ℝ) :
    (w.shape B η).cone I (p ⊓ q) t =
    (w.shape B η).cone I p t ⊓ (w.shape B η).cone I q t := by
  have m (u : U) (hu : p ⊓ q ≤ u) :
      (w.shape B η).cone I (p ⊓ q) t ≤ (w.shape B η).cone I u t :=
    (h.sound _).family_mono le_rfl
      (fun _ hr => smul_le_smul_of_nonneg_left hu (I.lo_nonneg.trans hr.1)) (fun _ _ => le_rfl)
  refine le_antisymm (le_inf (m _ inf_le_left) (m _ inf_le_right)) ?_
  intro x hx
  refine ⟨hx.1.1, fun J hj a v ha hv => ?_⟩
  let A (u : U) := a + J.hi • (u - (p ⊓ q))
  have hu (u : U) (hle : p ⊓ q ≤ u) (r) (hr : r ∈ J.range) : r • u ≤ A u := by
    have hz := add_le_add (ha r hr)
      (smul_le_smul_of_nonneg_right hr.2 (sub_nonneg.mpr hle))
    rwa [← smul_add,add_sub_cancel] at hz
  have e : A p ⊓ A q = a := by
    unfold A
    rw [← add_inf, ← Budget.smul_inf (J.lo_nonneg.trans J.hi_mem.1),
        ← inf_sub, sub_self, smul_zero, add_zero]
  rw [← e, h.meet rad η (hi.mono hj)]
  exact ⟨hx.1.2 J hj _ _ (hu _ inf_le_left) hv, hx.2.2 J hj _ _ (hu _ inf_le_right) hv⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Wall
