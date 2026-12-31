module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Zip

/-!
# Triangle and profile interchange

Compare families where prior stamps and pole vary along arbitrary Lipschitz
profiles, and the final stamp for triangle varies by a common factor.
We assume this factor nonnegative and nondecreasing to use simple tests
at the left endpoint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

theorem tri_scale_nonneg {L : Type*} [CompleteLattice L]
    (X Y : ℝ → L) {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    tri (fun i => X (a*i)) (fun j => Y (a*j)) s = tri X Y (a*s) := by
  rcases ha.eq_or_lt with rfl|h
  · simp only [zero_mul]
    rw [tri_nonpos (show 0 ≤ (0:ℝ) from le_rfl)]
    exact le_antisymm (le_inf tri_le_left tri_le_right)
      (le_tri inf_le_left inf_le_right (fun _ _ _ _ _ => inf_le_left.trans le_sup_left))
  · exact tri_scale X Y h s

namespace Shape

/-- A common factor profile for last depths. -/
structure Multiplier (I : Band) (f : ℝ → ℝ) : Prop where
  nonneg : ∀ r ∈ I.range, 0 ≤ f r
  mono : MonotoneOn f I.range
  lip_mul (s : ℝ) : I.Lip (fun r => f r * s)

namespace Multiplier

variable {I J : Band} {f : ℝ → ℝ}

theorem left (h : Multiplier I f) (hj : J ≤ I) : 0 ≤ f J.lo :=
  h.nonneg _ (Band.range_mono hj J.lo_mem)

theorem lower (h : Multiplier I f) (hj : J ≤ I) (s : ℝ) {r : ℝ} (hr : r ∈ J.range) :
    f J.lo * s ≤ (f r * s)⁺ := by
  rcases le_total 0 s with hs|hs
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hs) (le_posPart _)
    exact h.mono (Band.range_mono hj J.lo_mem) (Band.range_mono hj hr) hr.1
  · exact (mul_nonpos_of_nonneg_of_nonpos (h.left hj) hs).trans (posPart_nonneg _)

theorem identity (I : Band) : Multiplier I (fun r => r) where
  nonneg _ hr := I.lo_nonneg.trans hr.1
  mono _ _ _ _ hrs := hrs
  lip_mul := I.lip_smul

theorem one (I : Band) : Multiplier I (fun _ => 1) where
  nonneg _ _ := zero_le_one
  mono _ _ _ _ _ := le_rfl
  lip_mul _ := I.lip_const _

end Multiplier

namespace Regular

variable {R U S : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [AddCommGroup S] [Lattice S] [Module ℝ S]
variable {B : Budget R U}
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {X Y : Shape B (S × ℝ)} {I J : Band} {C : ℝ → U} {v : ℝ → S} {f : ℝ → ℝ} {s : ℝ}
variable {x : R}

/-- Test with the final depth anchored to the left endpoint. -/
theorem end_test (h : X.Regular) (hf : Multiplier I f) :
    x ∈ X.family I C (fun r => (v r, f r * s)) ↔
    x ∈ B.part I ∧ ∀ J ≤ I, ∀ p t, (∀ r ∈ J.range, C r ≤ p) →
      (∀ r ∈ J.range, t ≤ (v r)⁺) →
      B.slice J x ∈ X.level J p (t, f J.lo * s) := by
  constructor
  · exact fun hx => ⟨hx.1, fun J hj p t hp ht =>
      hx.2 J hj p _ hp (fun _ hr => ⟨ht _ hr,hf.lower hj _ hr⟩)⟩
  · intro hx
    refine ⟨hx.1,fun J hj p t hp ht => h.mono' le_rfl le_rfl ?_
      (hx.2 J hj p t.1 hp (fun r hr => (ht r hr).1))⟩
    exact ⟨le_posPart t.1,(ht _ J.lo_mem).2⟩

variable (hx : X.Regular) (hy : Y.Regular) (hz : Zip X Y)
include hx hy hz

private theorem joint_test (hf : Multiplier I f) :
    x ∈ (X.joint Y).family I C (fun r => (v r, f r * s)) ↔
    x ∈ B.part I ∧ ∀ J ≤ I, ∀ p t, (∀ r ∈ J.range, C r ≤ p) →
      (∀ r ∈ J.range, t ≤ (v r)⁺) →
      B.slice J x ∈ tri (fun i => X.level J p (t, f J.lo * i))
        (fun j => Y.level J p (t, f J.lo * j)) s := by
  rw [(hx.joint hy hz).end_test hf]
  refine and_congr Iff.rfl (forall_congr' fun J => forall_congr' fun hj =>
    forall_congr' fun p => forall_congr' fun t => forall_congr' fun _ => forall_congr' fun _ => ?_)
  rw [joint_level, ← tri_scale_nonneg _ _ (hf.left hj)]

omit hx hy hz

private theorem low {d : S} (h : I.LipBound v d) {ε : ℝ} (hs : I.span ≤ ε) :
    ∃ t, (∀ r ∈ I.range, t ≤ (v r)⁺) ∧
      (∀ r ∈ I.range, v r - ε • (d + d) ≤ t⁺) := by
  refine ⟨v I.lo - ε • d,
    fun _ hr => (sub_le_iff_le_add.mpr (h.small hs I.lo_mem hr)).trans (le_posPart _), ?_⟩
  intro r hr
  refine le_trans ?_ (le_posPart _)
  rw [smul_add, ← sub_sub]
  exact sub_le_sub (sub_le_iff_le_add.mpr (h.small hs hr I.lo_mem)) le_rfl

private theorem high {d : U} (h : I.LipBound C d) {ε : ℝ} (hs : I.span ≤ ε) :
    ∃ p, (∀ r ∈ I.range, C r ≤ p) ∧
      (∀ r ∈ I.range, p ≤ C r + ε • (d + d)) := by
  refine ⟨C I.lo + ε • d, fun _ hr => h.small hs hr I.lo_mem, ?_⟩
  intro r hr
  rw [smul_add, ← add_assoc]
  exact add_le_add (h.small hs I.lo_mem hr) le_rfl

/-- To belong to a sum of families, it suffices to pass all level-wise
outer tests for the sum. -/
theorem zip_test {X Y : Shape B S} (hx : X.Regular) (hy : Y.Regular) (hz : Zip X Y)
    {w : ℝ → S} (hc : I.Lip C) (hv : I.Lip v) (hw : I.Lip w)
    (hp : x ∈ B.part I)
    (ht : ∀ J ≤ I, ∀ p t u, (∀ r ∈ J.range, C r ≤ p) →
      (∀ r ∈ J.range, t ≤ (v r)⁺) → (∀ r ∈ J.range, u ≤ (w r)⁺) →
      B.slice J x ∈ X.level J p t ⊔ Y.level J p u) :
    x ∈ X.family I C v ⊔ Y.family I C w := by
  obtain ⟨d,hd⟩ := hc
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hw
  refine hz (add_nonneg hd.nonneg hd.nonneg) (add_nonneg ha.nonneg ha.nonneg)
    (add_nonneg hb.nonneg hb.nonneg) (fun ε hε => ?_)
  rw [← B.mem_part.mp hp]
  refine I.induction_small (fun J => B.slice J x ∈ _) hε ?_ ?_
  · intro J hj hs
    obtain ⟨p,hp,hq⟩ := high (hd.mono hj) hs
    obtain ⟨t,ht₁,ht₂⟩ := low (ha.mono hj) hs
    obtain ⟨u,hu₁,hu₂⟩ := low (hb.mono hj) hs
    have xl := (hx.level_le_family hq ht₂).trans (hx.family_mono hj
      (fun _ _ => le_rfl) (fun _ _ => le_rfl))
    have yr := (hy.level_le_family hq hu₂).trans (hy.family_mono hj
      (fun _ _ => le_rfl) (fun _ _ => le_rfl))
    exact sup_le_sup xl yr (ht J hj p t u hp ht₁ hu₁)
  · intro J _ L H hs hL hH
    rw [B.slice_split hs]
    exact AddSubgroup.add_mem _ hL hH

include hx hy hz

theorem joint_family (hc : I.Lip C) (hv : I.Lip v) (hf : Multiplier I f) (s : ℝ) :
    (X.joint Y).family I C (fun r => (v r, f r * s)) =
      tri (fun i => X.family I C (fun r => (v r, f r * i)))
          (fun j => Y.family I C (fun r => (v r, f r * j))) s := by
  ext x
  rw [hx.joint_test hy hz hf]
  constructor
  · rintro ⟨hp,h⟩
    refine mem_tri.mpr ⟨(hx.end_test hf).mpr ⟨hp,?_⟩, (hy.end_test hf).mpr ⟨hp,?_⟩, ?_⟩
    · exact fun J hj p t ha hb => (mem_tri.mp (h J hj p t ha hb)).1
    · exact fun J hj p t ha hb => (mem_tri.mp (h J hj p t ha hb)).2.1
    intro i j hi hj hij
    refine zip_test hx hy hz hc (lip_pair hv (hf.lip_mul _))
      (lip_pair hv (hf.lip_mul _)) hp ?_
    intro J hJ p a b h₁ ha hb
    have ht := h J hJ p (a.1 ⊔ b.1) h₁
      (fun r hr => sup_le (ha r hr).1 (hb r hr).1)
    have ht' := (mem_tri.mp ht).2.2 i j hi hj hij
    have ha' : a ≤ (a.1 ⊔ b.1, f J.lo * i)⁺ :=
      ⟨le_sup_left.trans (le_posPart _), (ha _ J.lo_mem).2⟩
    have hb' : b ≤ (a.1 ⊔ b.1, f J.lo * j)⁺ :=
      ⟨le_sup_right.trans (le_posPart _), (hb _ J.lo_mem).2⟩
    exact sup_le_sup (hx.mono' le_rfl le_rfl ha') (hy.mono' le_rfl le_rfl hb') ht'
  · intro h
    refine ⟨(mem_tri.mp h).1.1,fun J hj p t ha hb =>
      map_mem_tri _ ?_ ?_ h⟩
    · exact fun _ _ _ hv => ((hx.end_test hf).mp hv).2 J hj p t ha hb
    · exact fun _ _ _ hv => ((hy.end_test hf).mp hv).2 J hj p t ha hb

theorem joint_const (hc : I.Lip C) (hv : I.Lip v) (s : ℝ) :
    (X.joint Y).family I C (fun r => (v r, s)) =
      tri (fun i => X.family I C (fun r => (v r, i)))
          (fun j => Y.family I C (fun r => (v r, j))) s := by
  simpa only [one_mul] using hx.joint_family hy hz hc hv (.one I) s

theorem joint_cone (I : Band) (a : U) (b : S) (s : ℝ) :
    (X.joint Y).cone I a (b,s) =
      tri (fun i => X.cone I a (b,i)) (fun j => Y.cone I a (b,j)) s :=
  hx.joint_family hy hz (I.lip_smul a) (I.lip_smul b) (.identity I) s

end Regular
end Shape
end OAI.NumberTheory.Langlands.BlochKato.TP
