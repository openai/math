module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Clips
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.MassAPI


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MvPolynomial Filter Topology Set

namespace BSD.P3.Jump
open Common.Hodge Clip

variable {ι : Type} {p : Nat.Primes} [Fintype ι]

/-- We calculate frequencies on a box of apertures A; the vector s of extra
scale factors multiplies these apertures to the physical apertures of the markers. -/
structure Meter (p : Nat.Primes) (ι : Type) where
  ori : ι → Marker.Ori
  A : ι → ℝ
  s : ι → ℝ
  T : Tri ι (Cp p)
  spos (i) : 0 < s i
  aperture (i) : (ori i).aperture = s i * A i

namespace Meter

variable (m : Meter p ι)

section
omit [Fintype ι]

abbrev box := Icc 0 m.A

lemma pos (i) : 0 < m.A i :=
  (mul_pos_iff_of_pos_left (m.spos i)).mp (by rw [← m.aperture]; exact (m.ori i).aperture_pos)

abbrev fr := Grid.freq m.s

lemma fr_nonneg (n k) : 0 ≤ m.fr n k := fun i => by
  change 0 ≤ _ / _ / m.s i; have := m.spos i; positivity

lemma mem_box {n : ℕ} (hn : 0 < n) (k) :
    m.fr n k ∈ m.box ↔ ∀ i, (k i : ℝ) ≤ n * (m.ori i).aperture := by
  simp only [m.aperture]; exact Grid.aperture_iff m.spos hn k

def wgt (r : ℝ) (w : ι → ℝ) : ι → ℝ := fun i => r * w i / m.s i

def test (r : ℝ) (h : Clip ι) : TriTest p ι := ⟨m.T, m.wgt r h.w, r * h.b⟩

end

lemma weight_eq (r w) {n : ℕ} (hn : 0 < n) (k) :
    Tri.weight (m.wgt r w) k = (n : ℝ) * (r * (w ⬝ᵥ m.fr n k)) := by
  simp only [Tri.weight, wgt, fr, Grid.freq, dotProduct, Finset.mul_sum]
  congr 1; ext
  field_simp

abbrev ix := Grid.indices m.A m.s

lemma card_ix_none {n : ℕ} (hn : 0 < n) : Nat.card (m.ix [] n) = boxCount m.ori n := by
  classical
  let b i := (n : ℝ) * (m.ori i).aperture
  have H (k) : k ∈ m.ix [] n ↔ ∀ i, k i < ⌊b i⌋₊ + 1 := by
    rw [ix, Grid.indices, cut_nil, inter_univ, mem_preimage, m.mem_box hn]
    exact forall_congr' fun i => by
      rw [Nat.lt_succ_iff, Nat.le_floor_iff
        (mul_nonneg (by positivity) (m.ori i).aperture_pos.le)]
  let e : m.ix [] n ≃ (∀ i, Fin (⌊b i⌋₊ + 1)) := {
    toFun := fun k i => ⟨_, (H _).mp k.2 i⟩
    invFun := fun x => ⟨_, (H _).mpr fun i => (x i).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp [Nat.card_eq_fintype_card, boxCount, b]


variable {u : Ultrafilter ℕ}

lemma tendsto_card (hu : (u : Filter ℕ) ≤ atTop) (d : ℝ) (hs : List (Clip ι)) :
    Tendsto (fun n => d * Nat.card (m.ix hs n) / boxCount m.ori n)
      (u : Filter ℕ) (𝓝 (d * frac m.A (cut hs))) := by
  refine Tendsto.mono_left ?_ hu
  refine ((Grid.tendsto_frac m.pos m.spos hs).const_mul d).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [m.card_ix_none hn, mul_div_assoc]

abbrev rep := m.T.basis.repr

lemma rep_int {n f} (hf : f ∈ cube p m.ori n) :
    ∀ k, ‖m.rep f k‖ ≤ 1 :=
  (m.T.norm_le_iff ..).mpr ((mem_cube ..).mp hf).2


/-- The coefficients in the triangular basis *inside* the aperture suffice to
test divisibility by scalars. An offending coefficient outside the aperture, of
maximal triangular rank, would give a nonzero ordinary coefficient there. -/
lemma detect {n : ℕ} (hn : 0 < n) {d} {f} (hf : f ∈ cube p m.ori n)
    (h : ∀ k, m.fr n k ∈ m.box → ↑((n : ℝ) * d) ≤ valp p (m.rep f k)) :
    f ∈ tailLat p m.ori d n := by
  classical
  let L := valModule p (Cp p) (n * d)
  let v := (m.rep f).support
  let c (j : ι →₀ ℕ) k := m.rep f k * AddMonoidAlgebra.coeff (m.T.mono k) j
  have hc (j) : ∑ k ∈ v, c j k = AddMonoidAlgebra.coeff f j := by
    simpa [coeff_sum, coeff_smul] using congrArg (AddMonoidAlgebra.coeff · j) (m.T.repr_sum f)
  have cm (j k) (hk : m.rep f k ∈ L) : c j k ∈ L := by
    dsimp only [c]; rw [mul_comm]
    exact L.smul_mem ⟨_, m.T.mono_norm k j⟩ hk
  suffices hk : ∀ k ∈ v, m.rep f k ∈ L by
    refine ⟨hf, fun j => ?_⟩
    rw [← hc]
    exact L.sum_mem fun _ hi => cm _ _ (hk _ hi)
  by_contra! bad
  obtain ⟨k,hk,hb⟩ := bad
  obtain ⟨l,hl,hmax⟩ := Finset.exists_max_image
    (v.filter (fun k => m.rep f k ∉ L)) m.T.rate ⟨k, Finset.mem_filter.mpr ⟨hk,hb⟩⟩
  obtain ⟨hl,bad⟩ := Finset.mem_filter.mp hl

  let j := Finsupp.equivFunOnFinite.symm l
  have hj : AddMonoidAlgebra.coeff f j = 0 := by
    by_contra nz
    exact bad (h _ ((m.mem_box hn _).mpr (((mem_cube ..).mp hf).1 j
      (mem_support_iff.mpr nz))))
  have eq : c j l = m.rep f l := by
    simp [c, show AddMonoidAlgebra.coeff (m.T.mono l) j = 1 from m.T.coeff_mono j]
  have E := hc j
  rw [hj, ← Finset.add_sum_erase _ _ hl, eq, add_eq_zero_iff_eq_neg] at E
  apply bad
  rw [E]
  refine L.neg_mem (L.sum_mem fun i hi => ?_)
  by_cases hi' : m.rep f i ∈ L
  · exact cm _ _ hi'
  obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hi
  have zero : AddMonoidAlgebra.coeff (m.T.mono i) j = 0 := by
    by_contra nz
    exact not_le_of_gt (m.T.mono_lt (mem_support_iff.mpr nz) ne.symm)
      (hmax i (Finset.mem_filter.mpr ⟨hi,hi'⟩))
  simp [c, zero]

/-- Exact support. -/
def supp (S : Set (ι → ℝ)) (n : ℕ) : Mlat p ι where
  carrier := {f | ∀ k ∈ (m.rep f).support, m.fr n k ∈ S}
  zero_mem' := by simp
  add_mem' {f g} hf hg k hk := by
    classical
    rw [map_add] at hk
    exact (Finset.mem_union.mp (Finsupp.support_add hk)).elim (hf k) (hg k)
  smul_mem' c f hf k hk := by
    apply hf
    rw [Finsupp.mem_support_iff] at *
    change m.rep (c.val • f) k ≠ 0 at hk
    contrapose! hk
    simp [hk]

lemma mem_supp (S n f) :
    f ∈ m.supp S n ↔ ∀ k ∈ (m.rep f).support, m.fr n k ∈ S := Iff.rfl

def slopeTests (r : ℝ) (hs : List (Clip ι)) (h : {h // h ∈ hs}) :=
  m.test r h

abbrev slope (r : ℝ) (hs : List (Clip ι)) := levels (m.slopeTests r hs)

omit [Fintype ι] in
instance finite_clips (hs : List (Clip ι)) : Finite {h // h ∈ hs} :=
  by classical infer_instance

lemma replica_slope (hu : (u : Filter ℕ) ≤ atTop) (r hs) :
    Replica u m.ori (m.slope r hs) := replica_levels hu _ _


lemma mem_level (r h) {n} (hn : 0 < n) (f) :
    f ∈ (m.test r h).level n ↔ ∀ k,
      ↑((n : ℝ) * (r * (h.b - h.w ⬝ᵥ m.fr n k))) ≤ valp p (m.rep f k) := by
  unfold TriTest.level test
  rw [Tri.mem_level]
  simp only [m.weight_eq _ _ hn, mul_sub]

lemma mem_slope (r hs n f) :
    f ∈ m.slope r hs n ↔ ∀ h ∈ hs, f ∈ (m.test r h).level n := by
  rw [slope, levels, Submodule.mem_iInf]
  exact Subtype.forall

lemma supp_le_slope {r} (hr : 0 ≤ r) (hs) {n} (hn : 0 < n) :
    cube p m.ori n ⊓ m.supp (cut hs) n ≤ m.slope r hs n := by
  rintro f ⟨hf,h⟩
  rw [mem_slope]
  intro g hg; rw [mem_level _ _ _ hn]
  intro k
  by_cases he : m.rep f k = 0
  · simp [he]
  have hi := h k (Finsupp.mem_support_iff.mpr he) g hg
  have hv := (valp_nonneg p).mpr (m.rep_int hf k)
  exact le_trans (WithTop.coe_le_coe.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hi)))) hv


lemma slope_tail {r} (hr : 0 < r) (hs) (d : ℝ) {n} (hn : 0 < n)
    {f} (hf : f ∈ m.slope r hs n)
    (k) (hk : m.fr n k ∉ cut (hs.map (slack (d / r)))) :
    ↑((n : ℝ) * d) ≤ valp p (m.rep f k) := by
  simp only [cut, _root_.Set.mem_ofPred, List.mem_map] at hk
  push Not at hk
  obtain ⟨_, ⟨h,hh,rfl⟩, he⟩ := hk
  refine le_trans (WithTop.coe_le_coe.mpr ?_)
    ((m.mem_level _ _ hn _).mp ((m.mem_slope ..).mp hf h hh) k)
  gcongr
  rw [mul_comm, ← div_le_iff₀ hr]
  change ¬ h.b - d / r ≤ h.w ⬝ᵥ m.fr n k at he
  linarith


lemma mass_slope (hu : (u : Filter ℕ) ≤ atTop) {r d} (hr : 0 < r) (hd : 0 ≤ d) (hs) :
    limitMass u m.ori d (m.slope r hs) ≤ d * frac m.A (cut (hs.map (slack (d / r)))) := by
  let cs := hs.map (slack (d / r))
  refine le_of_tendsto_of_tendsto (tendsto_mass ..) (m.tendsto_card hu d cs) (hu ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : Fintype (m.ix cs n) := (Grid.finite_indices _ m.spos cs hn).fintype
  change mass _ _ _ _ ≤ _ * (Nat.card (m.ix cs n) : ℝ) / _
  rw [Nat.card_eq_fintype_card]
  apply mass_le_coord hd (fun k : m.ix cs n => m.T.basis.coord k) (fun _ hf k => m.rep_int hf k)
  rintro f ⟨hf,h⟩ hk
  refine m.detect hn hf fun k hb => ?_
  by_cases hc : m.fr n k ∈ cut cs
  · exact hk ⟨k,hb,hc⟩
  · exact m.slope_tail hr hs d hn h k hc

/-- A region where individual triangular basis terms can be split off.
We typically take the region to be a simplex in valid weights. -/
structure Fits (S : Set (ι → ℝ)) : Prop where
  mono_mem {n} (hn : 0 < n) (k) (hk : m.fr n k ∈ m.box ∩ S) :
    m.T.mono k ∈ cube p m.ori n
  inside {n} (hn : 0 < n) {f} (hf : f ∈ cube p m.ori n) {k} (hk : k ∈ (m.rep f).support)
    (hs : m.fr n k ∈ S) : m.fr n k ∈ m.box


namespace Fits

variable {m} {S S' : Set (ι → ℝ)}

lemma mono (hf : m.Fits S) (h : S' ⊆ S) : m.Fits S' where
  mono_mem hn k hk := hf.mono_mem hn k ⟨hk.1,h hk.2⟩
  inside hn _ hg _ hk hs := hf.inside hn hg hk (h hs)

lemma mass_supp {hs} (hf : m.Fits (cut hs)) (hu : (u : Filter ℕ) ≤ atTop) (d : ℝ) :
    d * frac m.A (cut hs) ≤ limitMass u m.ori d (m.supp (cut hs)) := by
  classical
  refine le_of_tendsto_of_tendsto (m.tendsto_card hu d hs) (tendsto_mass ..) (hu ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : Fintype (m.ix hs n) := (Grid.finite_indices _ m.spos hs hn).fintype
  rw [Nat.card_eq_fintype_card]
  apply coord_le_mass hn (fun k : m.ix hs n => m.T.basis.coord k) (fun _ h k => m.rep_int h k)
  intro i
  refine ⟨m.T.basis i, ⟨?_, ?_⟩, ?_⟩
  · rw [Tri.basis_apply]; exact hf.mono_mem hn i i.2
  · simp [mem_supp, rep]; exact i.2.2
  intro j
  change m.T.basis.repr (m.T.basis i) j = _
  simp [Finsupp.single_apply, eq_comm, Subtype.val_inj]


end Fits

lemma slack_tendsto {d} (hd : 0 ≤ d) (hs) :
    Tendsto (fun n : ℕ => d * frac m.A (cut (hs.map (slack (d / (n + 1)))))) atTop
      (𝓝 (d * frac m.A (cut hs))) := by
  apply Tendsto.const_mul
  apply Clip.slack_fraction
  · intro i j h; dsimp; gcongr
  · simpa [Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat d).comp (tendsto_add_atTop_nat 1)

lemma Fits.replica {m} {hs} (hf : (m : Meter p ι).Fits (cut hs))
    (hu : (u : Filter ℕ) ≤ atTop) : Replica u m.ori (m.supp (cut hs)) := by
  refine Replica.of_approx fun d hd ε hε => ?_
  obtain ⟨n, hn⟩ := ((m.slack_tendsto hd.le hs).eventually
    (ge_mem_nhds (lt_add_of_le_of_pos (hf.mass_supp hu d) hε))).exists
  have hp : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨_, m.replica_slope hu _ hs, hu ?_, (m.mass_slope hu hp hd.le hs).trans hn⟩
  filter_upwards [eventually_gt_atTop 0] with k hk using m.supp_le_slope hp.le hs hk


/-- Lattice families preserved under restricting triangular coordinates. -/
def Diag (X : ℕ → Mlat p ι) : Prop :=
  ∀ {n f g}, f ∈ X n → (∀ k, m.rep g k = m.rep f k ∨ m.rep g k = 0) → g ∈ X n

lemma diag_supp (S) : m.Diag (m.supp S) := by
  intro n f g hf h k hk
  refine hf k ?_
  rw [Finsupp.mem_support_iff] at *
  rcases h k with e | e
  · rwa [← e]
  · exact (hk e).elim

lemma diag_slope (r hs) : m.Diag (m.slope r hs) := by
  intro n f g hf h
  rw [mem_slope] at *
  intro c hc k
  change m.rep g k ∈ _
  rcases h k with e | e
  · rw [e]
    exact hf c hc k
  · rw [e]
    exact Submodule.zero_mem _

namespace Fits
variable {m} {S : Set (ι → ℝ)}

lemma exists_restrict (hf : m.Fits S) {n} (hn : 0 < n) {f}
    (hc : f ∈ cube p m.ori n) :
    ∃ g ∈ cube p m.ori n,
      (∀ k, m.fr n k ∈ S → m.rep g k = m.rep f k) ∧
      (∀ k, m.fr n k ∉ S → m.rep g k = 0) := by
  classical
  let v := (m.rep f).support.filter (fun k => m.fr n k ∈ S)
  let g := ∑ k ∈ v, m.rep f k • m.T.basis k
  have hg k : m.rep g k = if k ∈ v then m.rep f k else 0 := by
    simp [g, rep, Finsupp.single_apply, Finsupp.finsetSum_apply]

  refine ⟨g, Submodule.sum_mem _ (fun k hk => ?_), fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨hk,hs⟩ := Finset.mem_filter.mp hk
    rw [Tri.basis_apply]
    exact (cube ..).smul_mem ⟨_,m.rep_int hc k⟩ (hf.mono_mem hn k ⟨hf.inside hn hc hk hs,hs⟩)
  · simp [hg, v, hk]; exact Eq.symm
  · simp [hg, v, hk]

lemma split (hf : m.Fits S) {X} (hx : m.Diag X) {n} (hn : 0 < n) :
    cube p m.ori n ⊓ X n =
    (cube p m.ori n ⊓ (X n ⊓ m.supp S n)) ⊔
    (cube p m.ori n ⊓ (X n ⊓ m.supp Sᶜ n)) := by
  apply le_antisymm _ (sup_le (inf_le_inf_left _ inf_le_left) (inf_le_inf_left _ inf_le_left))
  rintro f ⟨hc,h⟩
  obtain ⟨g,hg,he,hz⟩ := hf.exists_restrict hn hc
  have h' : g ∈ X n := hx h fun k =>
    (em _).imp (he k) (hz k)
  refine Submodule.mem_sup.mpr ⟨g, ⟨hg,h',?_⟩, f - g,
    ⟨(cube ..).sub_mem hc hg, (X n).sub_mem h h', ?_⟩, add_sub_cancel ..⟩
  · intro k hk
    by_contra he
    exact Finsupp.mem_support_iff.mp hk (hz k he)
  · intro k hk hs
    simp [he k hs] at hk

end Fits
end Meter
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
