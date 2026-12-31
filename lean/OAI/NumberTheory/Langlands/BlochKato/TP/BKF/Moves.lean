module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.TestBranch
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.CongMat
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Test.Mask
public import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Separation.Profinite

/-!
## Matrix moves via color

`Moves` is equivalent to the simple boundary identity mapped to
any p-nilpotent ring of one color. This also shows uniqueness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open ArithmeticGeometry.Langlands

open TopologicalSpace Filter Topology

universe u
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
variable {T : Test p R}

lemma Test.Sound.checkEdge {ι κ : Type*} {a b : Matrix ι κ T.S} (h : T.Sound)
    (hc : ∀ {B : Type u} [CommRing B], IsNilpotent (p : B) →
      ∀ (f : T.S →+* B) g, T.Color f g → a.map f = b.map f) :
    a = b := by
  ext i j
  apply sub_eq_zero.mp
  refine h.sep_loc _ (fun n => CongMat.entry (A := a) (B := b) ?_ _ _)
  refine CongMat.check (fun {S} _ f hf => h.checkMat f fun {B} _ l g hg =>
    hc ?_ (l.comp f) g hg)
  exact ⟨n, by simpa using congrArg l hf⟩

lemma depth_unit {d : ℝ} {w : AinfC p} (hw : Depth p (residue p w) d)
    {x : AinfC p →+* R} (hz : IsUnit (x (z p))) (hp : IsNilpotent (p : R)) : IsUnit (x w) := by
  obtain ⟨n, e⟩ := hp
  rw [← isCoprime_zero_right, ← e]
  exact (depth_coprime _ hz hw).pow_right

namespace Kit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Kit p ι}

lemma Basic.near (h : K.Basic) (g : Gp p) (n : ℕ) :
    ∃ U : Clopens (Gp p), g ∈ U ∧ ∀ a ∈ U, CongMat ((p : ℤ_[p]) ^ n) (K.ρ a) (K.ρ g) := by
  have he : ∀ᶠ a in 𝓝 g, ∀ i j, (p : ℤ_[p]) ^ n ∣ K.ρ a i j - K.ρ g i j := by
    simp only [eventually_all]
    intro i j
    have hp : 0 < p := (Fact.out : p.Prime).pos
    filter_upwards [Metric.tendsto_nhds.mp
      ((h.continuous.matrix_elem i j).tendsto g) ((p : ℝ) ^ (-(n : ℤ))) (by positivity)] with a ha
    rw [dist_eq_norm_sub] at ha
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp ha.le)
  obtain ⟨U, ⟨hg, hu⟩, sub⟩ := (nhds_basis_clopen g).mem_iff.mp he
  exact ⟨⟨U, hu⟩, hg, fun _ ha => CongMat.of_entry (sub ha)⟩

variable {i : ℤ} {M : Matrix ι ι T.S}

lemma Moves.eval (hm : K.Moves T i M) (hk : K.Basic) {B : Type*} [CommRing B]
    (hp : IsNilpotent (p : B)) (f : T.S →+* B) {g} (hc : T.Color f g) :
    f (T.xl (δ p i)) ^ K.n • (M.map f * (K.up ⊥ i).map (f.comp T.yl)) =
    f (T.yl (δ p i)) ^ K.n • ((K.up ⊥ i).map (f.comp T.xl) * (K.ρ g).map (f.comp T.coeff)) := by
  obtain ⟨n, hn⟩ := hp
  obtain ⟨U, hg, h⟩ := hk.near g n
  have := (hm n U _ h).spec f (by simpa using hn)
  simpa only [mmap_smul, Matrix.map_mul, mmap_comp, hc U hg, one_smul, map_pow] using this

lemma moves_of_eval (h : T.Sound)
    (he : ∀ {B : Type u} [CommRing B], IsNilpotent (p : B) →
      ∀ (f : T.S →+* B) g, T.Color f g →
        f (T.xl (δ p i)) ^ K.n • (M.map f * (K.up ⊥ i).map (f.comp T.yl)) =
        f (T.yl (δ p i)) ^ K.n • ((K.up ⊥ i).map (f.comp T.xl) * (K.ρ g).map (f.comp T.coeff))) :
    K.Moves T i M := by
  intro n U L hL
  apply CongMat.check
  intro S _ f hf
  apply h.checkMat f
  intro B _ l g hc
  rw [mmap_comp, mmap_comp]
  have pn : (p : B) ^ n = 0 := by simpa using congrArg l hf
  simp only [mmap_smul, Matrix.map_mul, mmap_comp, map_pow]
  by_cases hg : g ∈ U
  · rw [he ⟨n, pn⟩ (l.comp f) g hc, (hL g hg).spec _ (by simpa using pn)]
  · rw [h.color_zero hc hg, zero_smul, zero_smul]

lemma Basic.cancel {B : Type*} [CommRing B] (hk : K.Basic) (x y : AinfC p →+* B)
    (hp : IsNilpotent (p : B)) (hx : IsUnit (x (z p))) (hy : IsUnit (y (z p)))
    {κ : Type*} {L M : Matrix κ ι B}
    (e : (x (δ p i)) ^ K.n • (L * (K.up ⊥ i).map y) =
      (x (δ p i)) ^ K.n • (M * (K.up ⊥ i).map y)) :
    L = M := by
  have d := depth_δ p i
  have eq := smul_cancel ((depth_unit d hx hp).pow _).isRegular e
  refine mul_mat_cancel ((depth_unit d hy hp).pow K.w).isRegular
    (Y := (K.dn ⊥ i).map y) ?_ eq
  rw [← Matrix.map_mul, hk.up_dn bot_le, jump_bot, mmap_smul, map_pow, mmap_one]

lemma Moves.unique {L} (hm : K.Moves T i M) (hl : K.Moves T i L)
    (hk : K.Basic) (h : T.Sound) : M = L := by
  apply h.checkEdge
  intro B _ hp f g hc
  apply hk.cancel (i := i) (f.comp T.xl) (f.comp T.yl) hp (T.Z_unit.map f) (h.Y_unit.map f)
  exact (hm.eval hk hp f hc).trans (hl.eval hk hp f hc).symm

open Matrix

lemma Moves.triangular {κ : Type} [Fintype κ] [DecidableEq κ]
    {H : Kit p (ι ⊕ κ)} (hk : K.Basic) (hh : H.Basic) (h : T.Sound)
    (hn : H.n = K.n)
    (hr : ∀ g, ∃ b, H.ρ g = fromBlocks (K.ρ g) b 0 1)
    (hu : ∃ b, H.up ⊥ i = fromBlocks (K.up ⊥ i) b 0 (δ p i ^ K.n • 1))
    (hm : K.Moves T i M) {N} (hn' : H.Moves T i N) :
    ∃ b, N = fromBlocks M b 0 1 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, N = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks N).symm⟩
  obtain ⟨u, eu⟩ := hu
  refine ⟨b, h.checkEdge fun {S} _ hp f g hc => ?_⟩
  obtain ⟨r, er⟩ := hr g
  have e := hn'.eval hh hp f hc
  simp only [eu, er, hn, fromBlocks_map, mmap_zero, mmap_one, mmap_smul, map_pow,
    RingHom.comp_apply, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add,
    add_zero, fromBlocks_smul, fromBlocks_inj] at e
  have hx : IsUnit ((f.comp T.xl) (z p)) := T.Z_unit.map f
  have hy : IsUnit ((f.comp T.yl) (z p)) := h.Y_unit.map f
  obtain ⟨e₁, -, e₂, e₃⟩ := e
  rw [fromBlocks_map, fromBlocks_map, mmap_zero, mmap_one, fromBlocks_inj]
  have ec : c.map f = 0 := hk.cancel (i := i) _ _ hp hx hy
    (e₂.trans (by rw [Matrix.zero_mul, smul_zero, smul_zero]))
  refine ⟨hk.cancel _ _ hp hx hy (e₁.trans (hm.eval hk hp f hc).symm), rfl, ec, ?_⟩
  rw [ec, Matrix.zero_mul, zero_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_one, smul_comm _ _ (1 : Matrix κ κ S)] at e₃
  have hd := depth_δ p i
  exact smul_cancel ((depth_unit hd hy hp).pow _).isRegular
    (smul_cancel ((depth_unit hd hx hp).pow _).isRegular e₃)

lemma Sound.transport_of_moves (hk : K.Sound.{u}) (h : T.Sound)
    (hi : T.Clean i) (hm : K.Moves T i M) : K.Transports T i M := by
  obtain ⟨L, hl⟩ := hk.transport T h hi
  exact hm.unique hl.moves hk.toBasic h ▸ hl

lemma Tate.scalar (ht : K.Tate) (hk : K.Basic) (h : T.Sound)
    (hm : K.Moves T i M) (k : ι) : M = M k k • 1 := by
  apply h.checkEdge
  intro B _ hp f g hc
  have he := hm.eval hk hp f hc
  simp only [ht.n, ht.up bot_le, jump_bot, ht.ρ,
    pow_zero, one_smul, mmap_smul, mmap_one, Matrix.mul_smul, Matrix.mul_one,
    ← smul_assoc] at he
  rw [mmap_smul, mmap_one]
  have ed := Matrix.ext_iff.mpr he k k
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at ed
  have hu := depth_unit (depth_δ p i) (x:= f.comp T.yl) (h.Y_unit.map f) hp
  apply smul_cancel hu.isRegular
  rw [he, ← smul_assoc, smul_eq_mul, smul_eq_mul, ed]

lemma Tate.transport (ht : K.Tate) (hk : K.Sound.{u}) (h : T.Sound)
    (hi : T.Clean i) :
    ∃ a : Rˣ, K.Transports T i (T.loc a.val • 1) := by
  obtain ⟨M, hm⟩ := hk.transport T h hi
  cases isEmpty_or_nonempty ι with
  | inl hemp =>
    refine ⟨1, ?_⟩
    convert hm
    ext k
    exact isEmptyElim k
  | inr hn =>
    obtain ⟨k⟩ := hn
    have he := ht.scalar hk.toBasic h hm.moves k
    have fee : K.Fee T 1 := Or.inl ht.spotless
    obtain ⟨A, hA⟩ := hm.clear fee
    obtain ⟨N, -, hn, hc⟩ := hm.inverse
    obtain ⟨B, hB⟩ := hc fee
    rw [map_one, one_smul] at hA hB
    have ha : T.loc (A k k) = M k k := Matrix.ext_iff.mpr hA k k
    have hb : T.loc (B k k) = N k k := Matrix.ext_iff.mpr hB k k
    rw [he, Matrix.smul_mul, Matrix.one_mul] at hn
    have eq : A k k * B k k = 1 := by
      apply h.loc_inj
      rw [map_mul, ha, hb, map_one]
      simpa using Matrix.ext_iff.mpr hn k k
    refine ⟨⟨A k k, B k k, eq, by rw [mul_comm, eq]⟩, ?_⟩
    change K.Transports T i (T.loc (A k k) • 1)
    rwa [ha, ← he]

end Kit
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
