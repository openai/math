module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Pipe

/-!
# Gluing the caps in the passive estimate

TP Y5. We pay one increment of slope to patch the projectors. Interpolation
data for the patch fit the intermediate slope by cancellation and a rewind.
Then we pay another increment externally to exploit the common projector.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Cap Shape Projector Projector.Clock ED

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} {X : Shape B ℝ} {d e f g : U} {x y : B.Trunc}

/-- Positive cut point through one. -/
structure Rim where
  r : ℝ
  pos : 0 < r
  le : r ≤ 1

namespace Rim
variable (c : Rim)
abbrev band : Band := ⟨c.r,1,c.pos.le,c.le,one_pos⟩
theorem sub : c.band ≤ .unit := ⟨c.pos.le,le_rfl⟩

theorem lift (h : d ≤ e) (hf : f ≤ c.r • (e-d))
    (u) (hu : u ∈ c.band.range) : u • d + f ≤ u • e :=
  le_sub_iff_add_le'.mp (by
    rw [← smul_sub]
    exact hf.trans (smul_le_smul_of_nonneg_right hu.1 (sub_nonneg.mpr h)))

omit [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

theorem high (x : B.Trunc) :
    B.slice c.band x.val = x.val - B.cut c.r x.val := by
  rw [B.slice_apply]
  simp only [x.below.eq]

theorem high_eq (hx : B.clock.cut c.r x = 0) :
    B.slice c.band x.val = x.val := by
  have hz : B.cut c.r x.val = 0 := congrArg Spectrum.Trunc.val hx
  rw [c.high,hz,sub_zero]

end Rim

variable (c : Rim) {p q k : Mat B.Trunc}

private theorem absorb (h : X.Regular) (de : d ≤ e) (money : f ≤ c.r • (e-d))
    {l : ℝ} (hx : x ∈ pipe X d f l) (hx' : B.clock.cut c.r x = 0) :
    x ∈ (B.ray .unit e).comap B.truncVal := by
  change x.val ∈ B.ray .unit e
  rw [← c.high_eq hx']
  exact B.layer.family_mono c.sub (c.lift de money)
    (B.layer.slice_mem_family _ (pipe_ribbon h hx))

private theorem diff_ok (h : X.Regular) (de : d ≤ e)
    (money : f + f ≤ c.r • (e-d)) (hf : 0 ≤ f)
    (hp : In (pipe X d f 1) p) (hq : In (pipe X d f 1) q)
    (cut : B.clock.matrix.cut c.r (p - q) = 0)
    (hk : In ((B.ray .unit e).comap B.truncVal) k) :
    In ((B.ray .unit e).comap B.truncVal) (interpoland p q k) := by
  have o := @zero_le_one (α := ℝ)
  have diff := hp.sub hq
  have z := B.clock.matrix_entry_zero cut
  refine interpoland_mem _
    (fun i j => absorb c h de ((le_add_of_nonneg_right hf).trans money) (diff i j) (z i j))
    (fun i j a b => absorb c h de money
      (pipe_mul h o o (diff i j) (((In.one (pipe_one h d hf o)).sub hp) a b))
      (B.clock.left c.pos (z i j) _))
    (fun i j a b => absorb c h de money (pipe_mul h o o (diff i j) (hq a b))
      (B.clock.left c.pos (z i j) _)) ?_
  intro i j z hz
  have a (w : B.Trunc) (hw : w.val ∈ B.ray .unit e) : w ∈ pipe X e 0 1 :=
    pipe_trivial h le_rfl (by rwa [B.ribbon_zero])
  have v := pipe_ribbon h (pipe_mul h o o (a _ (hk i j)) (a _ hz))
  rw [add_zero, B.ribbon_zero] at v
  exact v

variable {ι : Type} [Nonempty ι] [Algebra K0 R] [Quartic] [Package]

theorem ferry {a : Line B.Trunc} {C : ι → Shape B ℝ}
    (h : ∀ i, (C i).Regular) (de : d ≤ e) (hf : 0 ≤ f)
    (money : (6:ℝ) • f ≤ c.r • (e-d))
    (pass : ∀ i, Under (pipe (C i) d f 0) a)
    (reach : ∀ v, (∀ i, v i ∈ B.ray c.band e) →
      Interpolates (B.ray c.band e) (fun i => (C i).cone c.band e 1) v) :
    ∃ p, Caps p a ∧ ∀ i, In (pipe (C i) e ((6:ℝ) • f) (2*c.r)) p := by
  let s := Classical.arbitrary ι
  obtain ⟨p,cp,hp⟩ := pass s
  have pe : In ((B.ribbon .unit d f).comap B.truncVal) p :=
    fun i j => pipe_ribbon (h s) (hp i j)
  choose q cq cut pq using fun i => pipe_sync (h i) c.pos c.le hf cp pe (pass i)
  let g := f + f + f
  have hg : 0 ≤ g := add_nonneg (add_nonneg hf hf) hf
  have eq : (6:ℝ) • f = g + g := by
    simp only [show (6:ℝ) = 1+1+1+(1+1+1) by norm_num, add_smul, one_smul,g]
  rw [eq] at money ⊢
  obtain ⟨k,_,_,sim⟩ := B.clock_glue (B.ray .unit e) (fun i => (C i).cone .unit e 1)
    (fun r _ => B.layer.cut_mem_family r)
    (fun i r _ => (h i).cut_mem_family r)
    p q c.pos c.le (fun i => cp.same (cq i)) cut (by
      intro k hk _ j l high
      let v i := interpoland p (q i) k j l
      have fit (i) : (v i).val ∈ B.ray c.band e := by
        have hv : (v i).val ∈ B.ray .unit e := diff_ok c (h i) de money hg
          (fun a b => pipe_trivial (h i) le_rfl
            (B.ribbon_mono le_rfl le_rfl (le_add_of_nonneg_left (add_nonneg hf hf)) (pe a b)))
          ((pq i).mono (pipe_mono (h i) le_rfl le_rfl c.le)) (cut i) hk j l
        rw [← c.high_eq (Spectrum.Trunc.ext (high i))]
        exact B.layer.slice_mem_family _ hv
      obtain ⟨x,hx,hix⟩ := reach _ fit
      exact ⟨x,B.layer.family_mono c.sub (fun _ _ => le_rfl) hx,
        fun i => (h i).cone_mono c.sub le_rfl le_rfl (hix i)⟩)
  · refine ⟨_, cp.sub_adjust k, fun i => ?_⟩
    obtain ⟨y,hy,_,eq⟩ := sim i
    rw [eq]
    have new : In (pipe (C i) e 0 0) y := by rw [pipe_base]; exact hy
    simpa only [add_zero,two_mul] using pipe_adjust (h i) hg le_rfl c.pos.le le_rfl
      ((pq i).mono (pipe_mono (h i) de le_rfl le_rfl)) new


end OAI.NumberTheory.Langlands.BlochKato.TP.Y
