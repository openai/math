module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Witness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Tick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Wax

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Shield
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MovesAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Binary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PaceSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankAdd

/-!
# Toward a movement crossing

Path scene: operate away from the slot reserved for the auxiliary
elliptic masks. Contrast the movements of the A and B masks there.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Hol

open P2 Bead

variable {n : ℕ} {F : Finset (Place ℚ)} {L : Bridge}

lemma gate_nn (F : Finset (Place ℚ)) : 0 ≤ gate F := by
  rw [gate_eq,totalPole]
  simpa using Pole.uniform_le.mpr (tollWidth_nn F)

lemma Funded.le (h : Funded n F L) : L.fee ≤ gate F :=
  h.trans (smul_le_of_le_one_left (gate_nn F)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_D _))))

lemma Funded.le_scale (h : Funded n F L) : L.fee ≤ ((2 : ℝ) / XY.d n) • gate F := by
  refine h.trans (smul_le_smul_of_nonneg_right ?_ (gate_nn F))
  rw [le_div_iff₀ (by exact_mod_cast XY.d_pos n),
    inv_mul_le_iff₀ (pow_pos (D_pos _) _)]
  refine (N_le n).trans ?_
  rw [mul_comm _ (2 : ℝ)]
  gcongr
  exact le_self_pow₀ (one_le_D _) (by decide)

/-- Use slot tag 1 for the path masks. -/
def Funded.torch {C : Context} (h : Funded n F L) (B : Bead C) : B.WickPlay F L :=
  ⟨⟨1⟩,h.le⟩

end BSD.P4.Hol

namespace BSD.P4.XY

open P2 Hol Y P5.Lie Swatch

/-- Replace complex colors with corresponding rounded coordinates. -/
def tokens {α : Type*} (n : ℕ) (v : letter.obj.ι) (x : Cards α ℂ) : Cards α ℤ :=
  fun i => (x i).map (tick n v)

variable {C : Context} {B : Bead C}

/-- Read the movement contrast by an arbitrary B color. Up to a
dark correction in the contrast, this lifts to true Y labels. -/
def Crossing (r : B.Rail 1) {I : Type} (n : I → ℕ) : Prop :=
  ∀ {F : Finset (Place ℚ)} {K : ℕ} {L : I → Bridge} {σ : Bool}
    (h : ∀ i, Funded (n i) F (L i)) {x : ∀ i, Cards ((L i).I σ) ℂ}
    {y : ∀ i, Cards (L i).J ℂ}
    (_ : ∀ i, Glitter (n i) K (L i) σ (x i) (y i)),
    let w i := ((h i).torch B).pair σ
    ∃ δ : I → letter.obj.ι → B.Blend,
      (∀ v, (r.spine dyad).Pace (pc ∘ n) 2 (fun i => δ i v)) ∧
      (∀ v, (r.spine dyad).Dark n 2 (fun i => δ i v)) ∧
      (∀ f : ∀ i, Cards (L i).J ℤ, (r.spine dyad).Base (d ∘ n) 1
          (fun i => (w i).b.ink (f i)) →
        Lift r n 3 (fun i v => (w i).b.ink (f i) *
          ((w i).b.ink (tokens (n i) v (y i)) -
            (w i).a.ink (tokens (n i) v (x i)) + mesh (n i) • δ i v)))

end BSD.P4.XY

end


noncomputable section
namespace BSD.P5.Lie

open Swatch P4.Hol

variable {α Z : Type}

def chip (x : Cards α Z) (z : Z) : Cards α ℤ := by
  classical
  exact fun i => (x i).map (fun w => if z = w then 1 else 0)

open scoped Classical in
lemma chip_apply (x : Cards α Z) (z i γ) :
    chip x z i γ = if z = x i γ then 1 else 0 := rfl

lemma chip_bit (x : Cards α Z) (z) : Bit (chip x z) := by
  intro i γ
  rw [chip_apply]; split <;> simp

namespace Bin

variable
  {M : Type*} [Ring M] [DecidableEq α] [Fintype α] (b : Bin M α)
  (x : Cards α Z) [Fintype Z]

/-- Letters colored with sector motions: assemble using masks. -/
def spray : (Z → Sec M) →+ Sec M where
  toFun D := ∑ z, b.ink (chip x z) * D z
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]

lemma spray_eq (D) :
    b.spray x D = ∑ z, b.ink (chip x z) * D z := rfl

lemma spray_apply (D γ) :
    b.spray x D γ = ∑ i, b.at' i * D (x i γ) γ := by
  simp only [spray_eq, LC.sum_apply, LocallyConstant.mul_apply,
    ink_apply, Finset.sum_mul, chip_apply]
  rw [Finset.sum_comm]
  classical
  simp [ite_smul, ite_mul]

lemma spray_const (h : ∑ i, b.at' i = 1) (a) :
    b.spray x (fun _ => a) = a := by
  ext γ
  rw [spray_apply, ← Finset.sum_mul, h, one_mul]

end Bin
open Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound
variable {p : Nat.Primes} {O : Ops p} [O.Laws] [O.Complete]
  {M : Type*} [Ring M] {s : Log.Shape} {S : Spine O M s}
  [S.Laws] {d : ℕ} {I : Type}

lemma Spine.Cool.spray
    {A Z : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (Z i)] {u : I → ℝ} {b : ∀ i, Bin M (A i)}
    (h : S.Cool 1 (fun i => (b i).dye S))
    (hc : Moderate u (fun i => Fintype.card (Z i)))
    (x : ∀ i, Cards (A i) (Z i))
    {D : ∀ i, Z i → Sec M}
    (hd : S.Pace (fun z : Sigma Z => u z.1) d (fun z => D z.1 z.2)) :
    S.Pace u (1+d) (fun i => (b i).spray (x i) (D i)) := by
  refine Pace.sum_sigma hc ?_
  exact ((h.bit.reindex (fun z : Sigma Z => ⟨z.1,_,chip_bit (x z.1) z.2⟩)).mono
    (.const _ 0)).mul hd

end BSD.P5.Lie

namespace BSD.P4.XY.Ward

open P2 Hol Bead Y P5.Lie Swatch

variable {C : Context}

structure Trial (B : Bead C) (F : Finset (Place ℚ)) (K : ℕ) where
  n : ℕ
  L : Bridge
  σ : Bool
  fee : Funded n F L
  Z : Finset ℂ
  count : Z.card ≤ d (t n)^K
  small : ∀ z : Z, ‖z.val‖ ≤ ((Hol.D n)^4)⁻¹
  x : Cards (L.I σ) Z
  y : Cards L.J Z
  slides (γ : ArchSector) : (L.A σ).Slides L.B γ.emb.toRingHom
    (fun i => (x i γ).val) (fun j => (y j γ).val)
    (Hol.N n) (duration n) ((Hol.D n)^3)⁻¹

namespace Trial
variable {B : Bead C} {F : Finset (Place ℚ)} {K : ℕ}
  (a : Trial B F K) {n₀ : ℕ} {s : Shield B}

abbrev wick := a.fee.torch B
abbrev left := a.wick.a a.σ
abbrev right := a.wick.b
abbrev A := a.left.box B
abbrev E := a.right.box B

def contrast : (ℂ → B.Blend) →+ B.Blend where
  toFun d := a.A.spray a.x (fun z => d z) - a.E.spray a.y (fun z => d z)
  map_zero' := by
    change a.A.spray a.x 0 - a.E.spray a.y 0 = _
    simp
  map_add' d e := by
    change a.A.spray a.x ((fun z : a.Z => d z) + (fun z : a.Z => e z)) -
      a.E.spray a.y ((fun z : a.Z => d z) + (fun z : a.Z => e z)) = _
    rw [map_add, map_add, add_sub_add_comm]

lemma contrast_eq (d) :
    a.contrast d = a.A.spray a.x (fun z => d z) - a.E.spray a.y (fun z => d z) :=
  rfl

lemma contrast_const (c) : a.contrast (fun _ => c) = 0 := by
  rw [contrast_eq, Bin.spray_const _ _ (a.left.box_one B),
    Bin.spray_const _ _ (a.right.box_one B), sub_self]

lemma contrast_center (d : ℂ → B.Blend) (c : B.Blend) :
    a.contrast (fun z => d z - c) = a.contrast d := by
  simp only [show (fun z => d z - c) = d - fun _ => c from rfl]
  rw [map_sub, contrast_const, sub_zero]

lemma flow_spray {I : Type} [Fintype I] [DecidableEq I] (w : Wax F I)
    (x : Cards I a.Z) (d : ℂ → B.Blend) (γ) :
    B.flow ((w.box B).spray x (fun z => d z)) γ =
      ∑ i, C.R.mask B.axis w.s w.T {i} * B.flow (d (x i γ)) γ := by
  rw [flow_apply, Bin.spray_apply, AddSubmonoidClass.coe_finsetSum]
  rfl

/-! ## Final pane estimate -/

open P3

private abbrev rent (n : ℕ) := ((D n)^3)⁻¹

private lemma rent_nn (n : ℕ) : 0 ≤ rent n := by
  have := D_pos n
  unfold rent
  positivity

private lemma fee_le (y : PlaceOver infinity) : a.L.fee y.lab ≤ rent a.n := by
  apply (a.fee y.lab).trans
  rw [Pole.smul_apply]
  exact mul_le_of_le_one_right (rent_nn a.n) (toll_le F y)

private lemma loss_le (y : PlaceOver infinity) :
    rent a.n * N a.n + (a.L.fee y.lab + rent a.n) ≤ 4 / (D a.n)^2 := by
  calc
    _ ≤ rent a.n * (N a.n + 2) := by linarith [a.fee_le y]
    _ ≤ rent a.n * (4 * D a.n) := mul_le_mul_of_nonneg_left
      (by linarith [N_le a.n, one_le_D a.n]) (rent_nn _)
    _ = _ := by have := D_pos a.n; unfold rent; field_simp

lemma tag_ne {u v : PencilSlot} (hu : u.tag = 1) (hv : v.tag = 0) : u ≠ v := by
  rintro rfl; omega

lemma rank (hs : s.Good n₀) (hn : n₀ ≤ a.n)
    (v : letter.obj.ι) (j : ℕ) {g k : ℝ} (le : 2 ≤ k-g) :
    C.R.rankA.raw (B.skim g k (N a.n) (B.flow (a.contrast (s.bit a.n v j)))) ≤
      (4 / C.R.b) / (D a.n)^2 := by
  let q := rent a.n • Pole.atBase infinity
  have cap (y : PlaceOver infinity) : q y.lab = rent a.n := by simp [q]
  let E := (4 / (D a.n)^2) • Pole.atBase infinity
  have hE : 0 ≤ E := smul_nonneg (by positivity) (Pole.atBase_nonneg _)
  have hmve : (pane g (N a.n)).CanMove (a.L.fee + q) (pane k (N a.n)) := by
    refine can_move (fun y => ?_) _
    rw [Pole.add_apply, cap]
    have : rent a.n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_D _))
    linarith [a.fee_le y]
  let L := s.loft a.n
  refine le_trans (C.R.mask_moves B.axis a.wick.pl.slot L.slot (J := L.J)
    (a := airmail (B.flow (a.contrast (s.bit a.n v j))))
    a.wick.pl.fit L.fit (tag_ne rfl L.tag) (a.L.admA a.σ) a.L.admB hmve hE ?_).2 ?_
  · intro y _
    let γ := ArchSector.toPlace.symm y
    let slot (z : a.Z) := s.spot a.n z γ
    have fits (z : a.Z) : (slot z).table.FitsAt y.val (q y.lab) := by
      have h := hs.fits a.n hn z γ
      rw [show ArchSector.toPlace γ = y from ArchSector.toPlace.apply_symm_apply _] at h
      rw [cap]; exact h
    have moves := a.slides γ (hs.marks a.n hn γ _ inferInstance Subtype.val a.small v j)
      (fun i => a.x i γ) (fun j => a.y j γ) (fun _ => rfl) (fun _ => rfl)
    refine ⟨γ.emb.toRingHom, _, _, _, _, rent a.n, (fun z => (over_sector y z).symm),
      ?_, ?_, moves.mono (depth_duration ..) le_rfl, ?_, ?_⟩
    · exact fun i => fits (a.x i γ)
    · exact fun j => fits (a.y j γ)
    · change B.flow _ γ = _
      rw [contrast_eq, map_sub, LocallyConstant.sub_apply, a.flow_spray a.left,
        a.flow_spray a.right]
      rfl
    · rw [pane_depth, cap]
      simpa [E] using a.loss_le y
  · rw [div_right_comm 4, Pole.width_smul, Pole.width_atBase, mul_one]

end Trial

/-! ## Palette cost and digit pace -/

namespace Trial

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

variable {B : Bead C} {F : Finset (Place ℚ)} {K : ℕ} {n₀ : ℕ} {s : Shield B}
  (r : B.Rail 1) (hs : s.Good n₀)
  {I : Type} (a : I → Trial B F K) (hn : ∀ i, n₀ ≤ (a i).n)

abbrev rate (i : I) := (a i).n

lemma counts :
    Moderate (pc ∘ rate a) (fun i => Fintype.card (a i).Z) := by
  refine ((((moderate_d.comp t).mono moderate_t).comp (rate a)).pow K).of_le' fun i => ?_
  rw [Fintype.card_coe, abs_of_nonneg (by positivity)]
  exact_mod_cast (a i).count

lemma pace_contrast (d : I → ℂ → B.Blend)
    (h : (r.spine dyad).Pace (fun z : Σ i, (a i).Z => pc (rate a z.1)) 1
      (fun z => d z.1 z.2)) :
    (r.spine dyad).Pace (pc ∘ rate a) 2 (fun i => (a i).contrast (d i)) :=
  ((r.cool dyad (fun i => (a i).left)).spray (D := fun i z => d i z) (counts a)
    (fun i => (a i).x) h).sub
      ((r.cool dyad (fun i => (a i).right)).spray (D := fun i z => d i z) (counts a)
        (fun i => (a i).y) h)

include hs hn

lemma pace_digit (v : letter.obj.ι) (j : I → ℕ) (c : ℕ) (hc : c ≤ 4) :
    (r.spine dyad).Pace (pc ∘ rate a) 2
      (fun i => c^j i • (a i).contrast (s.bit (rate a i) v (j i))) := by
  let L i := s.bit (rate a i) v (j i)
  let m i := c^j i • (fun z => L i z - L i 0)
  refine (pace_contrast r a m (hs.digit r (fun z : Σ i, (a i).Z => rate a z.1) (fun z => hn z.1)
    (fun _ => v) (fun z => j z.1) (fun z => z.2) hc)).eqn fun i => ?_
  rw [show m i = c^j i • (fun z => L i z - L i 0) from rfl, map_nsmul, contrast_center]

lemma dark_two (v) (j : I → ℕ) :
    (r.spine dyad).Dark (rate a) 2
      (fun i => (2^j i : ℕ) • (a i).contrast (s.bit (rate a i) v (j i))) := by
  refine r.dark dyad ((pace_digit r hs a hn v j 2 (by decide)).mono (poly_pc.comp (rate a)))
    (4/C.R.b) (fun k l le => Eventually.of_forall fun i => ?_)
  have h := pace_digit r hs a hn v j 1 (by decide)
  simp only [one_pow, one_smul] at h
  have skim := r.toll_skims dyad (h.toll le i)
  rw [Rail.slip, map_nsmul, ← natCast_zsmul, B.skim_zsmul skim, natCast_zsmul,
    C.R.rankA_nsmul (by positivity)]
  exact (a i).rank hs (hn i) _ _ (by simpa using r.diff le)

lemma digits (v) :
    let f i := (a i).contrast (s.num (rate a i) v)
    (r.spine dyad).Pace (pc ∘ rate a) 2 f ∧ (r.spine dyad).Dark (rate a) 2 f := by
  let a' (z : I × ℕ) := a z.1
  have hp := pace_digit r hs a' (fun z => hn z.1) v Prod.snd
  have hd := dark_two r hs a' (fun z => hn z.1) v Prod.snd
  have he (n) : s.num n v = ∑ j ∈ Finset.range (g n), (2^j : ℕ) • s.bit n v j := by
    funext z
    rw [Shield.num, Finset.sum_apply]
    rfl
  simp only [he, map_sum, map_nsmul]
  exact ⟨Spine.Pace.two_pow_sum (hp 2 (by decide)) (hp 4 le_rfl) _,
    Spine.Dark.two_pow_sum hd ((hp 4 le_rfl).mono (poly_pc.comp (rate a'))) _⟩

end Trial

/-! ## Commutation and lift -/

variable {B : Bead C} {F : Finset (Place ℚ)} {K : ℕ}

lemma comm_post {α : Type} [DecidableEq α] [Fintype α] (w : Wax F α)
    (hw : w.s.tag = 1) (x) (s : Shield B) (n v z) :
    Commute ((w.box B).ink x) (s.post n v z) := by
  have bit j u : Commute ((w.box B).ink x) (s.bit n v j u) := by
    change _ * _ = _ * _
    ext γ : 1
    rw [LocallyConstant.mul_apply, LocallyConstant.mul_apply, Bin.ink_apply]
    refine Commute.sum_left _ _ _ fun i _ => Commute.smul_left ?_ _
    exact Subtype.ext (C.R.mask_commute B.axis _ _ w.fit (s.loft n).fit
      (Trial.tag_ne hw (s.loft n).tag) w.adm.valid (s.spot n u γ).valid {i} _).eq
  have num u : Commute ((w.box B).ink x) (s.num n v u) :=
    Commute.sum_right _ _ _ fun j _ => (bit j u).smul_right _
  exact (((num z).sub_right (num 0)).smul_right _).add_right (Commute.intCast_right ..)

namespace Trial
variable (r : B.Rail 1) {n₀ : ℕ} {s : Shield B} (hs : s.Good n₀)
  {I : Type} (a : I → Trial B F K) (hn : ∀ i, n₀ ≤ (a i).n)
  (f : ∀ i, Cards (a i).L.J ℤ)
  (hf : (r.spine dyad).Base (d ∘ rate a) 1 (fun i => (a i).E.ink (f i)))

include hs hn hf

lemma lift_spray {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (w : ∀ i, Wax F (A i)) (hw : ∀ i, (w i).s.tag = 1)
    (x : ∀ i, Cards (A i) (a i).Z) :
    Lift r (rate a) 3 (fun i v => (a i).E.ink (f i) *
      ((w i).box B).spray (x i) (fun z => s.post (rate a i) v z)) := by
  let n (z : Σ i, (a i).Z) := rate a z.1
  have chipP : (r.spine dyad).Base (d ∘ n) 1 (fun z =>
      ((w z.1).box B).ink (chip (x z.1) z.2)) :=
    ((r.cool dyad w).bit.reindex (fun z : Σ i, (a i).Z =>
      ⟨z.1,_,chip_bit (x z.1) z.2⟩)).mono (.const _ 0)
  have h := hs.lift r n (fun z => hn z.1) (fun z => z.2) (fun z => (a z.1).small z.2)
  have L := h.mul ((hf.reindex Sigma.fst).mul chipP)
  simp only [Bin.spray_eq, Finset.mul_sum]
  refine Lift.sum_sigma ((counts a).mono (d_poly_pc.comp (rate a))) ?_
  refine L.eqn fun z v => ?_
  rw [← mul_assoc ((a z.1).E.ink _)]
  exact ((comm_post (a z.1).right rfl ..).mul_left
    (comm_post (w z.1) (hw z.1) ..)).symm.eq

lemma lift_contrast :
    Lift r (rate a) 3 (fun i v => (a i).E.ink (f i) *
      -(a i).contrast (s.post (rate a i) v)) := by
  simp only [contrast_eq, neg_sub, mul_sub]
  exact (lift_spray r hs a hn f hf (fun i => (a i).right) (fun _ => rfl)
    (fun i => (a i).y)).sub (lift_spray r hs a hn f hf (fun i => (a i).left)
      (fun _ => rfl) (fun i => (a i).x))

end Trial

/-! ## Returning to tick colors -/

lemma levels {α : Type} [Fintype α] [DecidableEq α] (b : Bin B.steadyRing α)
    {Z : Finset ℂ} (x : Cards α Z) (x' : Cards α ℂ)
    (hx : ∀ i γ, (x i γ).val = x' i γ) (n v) :
    b.spray x (fun z => ↑(tick n v z)) = b.ink (tokens n v x') := by
  ext γ : 1
  rw [Bin.spray_apply, Bin.ink_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx, zsmul_eq_mul']
  rfl

lemma contrast_post (a : Trial B F K) (s : Shield B) (v) :
    -a.contrast (s.post a.n v) =
      -a.contrast (fun z => ↑(tick a.n v z)) +
        mesh a.n • (-a.contrast (s.num a.n v)) := by
  have h : s.post a.n v = mesh a.n • (fun z => s.num a.n v z - s.num a.n v 0) +
    (fun z => (tick a.n v z : B.Blend)) := rfl
  rw [h]
  rw [map_add, map_nsmul, Trial.contrast_center, smul_neg, neg_add_rev]

def subcolor (Z : Finset ℂ) (z : Sec ℂ) (hz : ∀ γ, z γ ∈ Z) : Sec Z :=
  ⟨fun γ => ⟨_,hz γ⟩, (IsLocallyConstant.iff_eventually_eq _).mpr fun γ =>
    (z.isLocallyConstant.eventually_eq γ).mono fun _ he => Subtype.ext he⟩

public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.crossing {C : Context} {B : Bead C} (r : B.Rail 1) :
    ∃ n₀, ∀ {I : Type} (n : I → ℕ), (∀ i, n₀ ≤ n i) → Crossing r n := by
  obtain ⟨n₀,s,hs⟩ := exists_shield B
  refine ⟨n₀, ?_⟩
  intro I n hn F K L σ fee x y move w
  choose Z count small ma mb using fun i => (move i).size
  let a (i : I) : Trial B F K :=
    { n := n i, L := L i, σ := σ, fee := fee i
      Z := Z i, count := count i, small := fun z => small i z.val z.property
      x := fun j => subcolor _ _ (fun γ => ma i γ j)
      y := fun j => subcolor _ _ (fun γ => mb i γ j)
      slides := (move i).slides }
  have h := Trial.digits r hs a hn
  refine ⟨_,fun v => (h v).1.neg,fun v => (h v).2.neg,fun f hf => ?_⟩
  refine (Trial.lift_contrast r hs a hn f hf).eqn ?_
  intro i v
  rw [contrast_post, Trial.contrast_eq]
  rw [levels _ (a i).x (x i) (fun _ _ => rfl), levels _ (a i).y (y i) (fun _ _ => rfl), neg_sub]
  rfl

end BSD.P4.XY.Ward

end
end OAI.NumberTheory.BirchSwinnertonDyer
