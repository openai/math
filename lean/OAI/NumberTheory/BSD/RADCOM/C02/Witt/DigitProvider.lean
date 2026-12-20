module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Coordinates
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Active

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Witt
open Tape OAI.NumberTheory.HeckeWeil.Ent Filter Topology
open Digit.Pos (pull)
open PosLat (Same)

variable {p : Nat.Primes} {M : WeightPlan} {D E : Digit p M} {s t : ℝ}

lemma Mesh.attain {i : ℕ} (m : Mesh p i) (s : ℝ) : Attain p (m.depth s) := by
  let x := lg p * radixExp p s i
  have h : Attain p x := (Attain.log p).mul_nat _
  change Attain p (m.r * x)
  rw [r, add_mul, one_mul, mul_comm (_ / _) x, ← mul_div_assoc]
  exact h.add ((h.mul_nat _).div_nat _)

namespace Digit.Pos

variable (x y : D.Pos)

lemma often_tight :
    ∀ᶠ i in limFilter, ∀ m : Mesh p i, Tight (x.val i m) ⊤ := by
  obtain ⟨_,_,h⟩ := x.valid
  exact h.mono (fun _ hi m => (hi m).2)

lemma at_of (f : D.Raw) (h : D.Valid f) (i : ℕ) (m : Mesh p i) :
    (of f).val i m = f i m := by rw [val_of h]

lemma val_sup (i : ℕ) (m : Mesh p i) :
    (x ⊔ y).val i m = x.val i m ⊓ y.val i m := by
  refine at_of (fun i m => x.val i m ⊓ y.val i m) ?_ i m
  obtain ⟨s,hs,hx⟩ := x.valid
  obtain ⟨t,_,hy⟩ := y.valid
  refine ⟨max s t,hs.trans (le_max_left ..), ?_⟩
  filter_upwards [hx, hy, eventually_depth_mono p (le_max_left s t),
    eventually_depth_mono p (le_max_right s t)] with j h₁ h₂ hs ht k
  have := amb_finite p (D.reg j)
  exact ⟨le_inf
    ((shift_anti (k.attain _) (k.attain _) (hs k)).trans (h₁ k).1)
    ((shift_anti (k.attain _) (k.attain _) (ht k)).trans (h₂ k).1),
    (h₁ k).2.inf (h₂ k).2⟩

lemma val_inf (i : ℕ) (m : Mesh p i) :
    (x ⊓ y).val i m = x.val i m ⊔ y.val i m := by
  refine at_of (fun i m => x.val i m ⊔ y.val i m) ?_ i m
  obtain ⟨s,hs,hx⟩ := x.valid
  refine ⟨s,hs, ?_⟩
  filter_upwards [hx, y.often_tight] with j h₁ h₂ k
  have := amb_finite p (D.reg j)
  exact ⟨(h₁ k).1.trans le_sup_left, (h₁ k).2.sup (h₂ k)⟩

lemma val_shift (hs : 0 ≤ s) (i : ℕ) (m : Mesh p i) :
    (PosLat.shift x s).val i m = shift (x.val i m) (m.depth s) := by
  refine at_of (fun i m => shift (x.val i m) (m.depth s)) ?_ i m
  obtain ⟨t,ht,hx⟩ := x.valid
  refine ⟨s+t,add_nonneg hs ht, ?_⟩
  filter_upwards [hx, eventually_depth_add p hs ht] with j h he k
  refine ⟨?_, (h k).2.shift (D.primary j) (k.attain _)⟩
  rw [he k, shift_add _ (k.attain _) (k.attain _)]
  exact shift_mono (h k).1

lemma val_pull (D : Digit p M) (f : RHom D.reg E.reg)
    (y : E.Pos) (i : ℕ) (m : Mesh p i) :
    (pull D f y).val i m = (y.val i m).comap (ambMap p (f i)) := by
  refine at_of (D := D) (fun i m => (y.val i m).comap (ambMap p (f i))) ?_ i m
  obtain ⟨s,hs,hy⟩ := y.valid
  refine ⟨s,hs, ?_⟩
  filter_upwards [hy] with j h k
  have := amb_finite p (D.reg j)
  refine ⟨shift_le_iff.mpr ?_, (h k).2.comap _⟩
  intro z _
  rw [Submodule.mem_comap, map_smul]
  exact (h k).1 (smul_mem_shift trivial)

lemma val_prod (x : D.Pos) (y : E.Pos) (i : ℕ) (m : Mesh p i) :
    (x.prod y).val i m = prodLat (x.val i m) (y.val i m) := by
  rw [prod, val_sup, val_pull, val_pull]
  rfl

lemma same {x y : D.Pos}
    (h : ∀ᶠ i in limFilter, ∀ m, x.val i m = y.val i m) : Same x y :=
  ⟨(le_iff ..).mpr (h.mono (fun _ hi m => (hi m).ge)),
    (le_iff ..).mpr (h.mono (fun _ hi m => (hi m).le))⟩

/-! ## Ultralimit of lengths -/

lemma denom_pos (M : WeightPlan) (i : ℕ) :
    0 < (n i : ℝ)^2 * M.val i :=
  mul_pos (pow_pos (n_pos_real i) _) (M.pos_real i)

/-- Normalized cost of depth on the whole register at this sample. -/
def charge (D : Digit p M) (s : ℝ) (i : ℕ) : ℝ :=
  Mesh.avg (fun m : Mesh p i => weight p (D.reg i) * m.depth s) /
    ((n i : ℝ)^2 * M.val i)

lemma charge_eq (D : Digit p M) (s : ℝ) (i : ℕ) :
    charge D s i = Mesh.avg (fun m : Mesh p i => m.r) *
      ((radixExp p s i : ℝ) / n i) * M.scale.cost D.reg i := by
  simp only [charge, Mesh.depth, Mesh.avg_const_mul, Mesh.avg_mul_const, weight, Scale.cost]
  apply show ∀ (x a r N w : ℝ), 0 < N → 0 < w →
    x / lg p * (a * (lg p * r)) / (N^2 * w) =
      a * (r / N) * ((N * w)⁻¹ * x) from ?_
  · exact n_pos_real _
  · exact M.pos_real _
  · intro x a r N w hN hw
    have := lg_pos p
    field_simp

lemma tendsto_charge (D : Digit p M) (hs : 0 ≤ s) :
    Tendsto (charge D s) limFilter (𝓝 (s * D.reg.rate)) := by
  have h := (((Mesh.tendsto_avg_r p).mono_left limFilter_le).mul
    (tendsto_radixExp p hs)).mul D.reg.tendsto_rate
  rw [mul_div_cancel₀ _ (lg_pos p).ne'] at h
  exact h.congr (fun i => (charge_eq D s i).symm)

lemma nlen_shift (hs : 0 ≤ s) :
    ∀ᶠ i in limFilter, (PosLat.shift x s).nlen i = x.nlen i + charge D s i := by
  filter_upwards [x.often_tight] with i h
  rw [nlen, nlen, charge, ← add_div, ← Mesh.avg_add]
  congr 2
  funext m
  rw [val_shift x hs]
  exact (h m).sized.shift_eq (D.primary i) (m.attain s)

lemma nlen_bot (i : ℕ) : (⊥ : D.Pos).nlen i = 0 := by
  simp only [nlen, val_bot, colength_top, Mesh.avg_zero, zero_div]

lemma nlen_mono {x y : D.Pos} (h : x ≤ y) :
    ∀ᶠ i in limFilter, x.nlen i ≤ y.nlen i := by
  filter_upwards [(le_iff ..).mp h, y.often_tight] with i hi hy
  exact div_le_div_of_nonneg_right
    (Mesh.avg_mono (fun m => (hy m).sized.colength_le (hi m))) (denom_pos M i).le

lemma bd : ∃ s, 0 ≤ s ∧ x ≤ PosLat.shift ⊥ s := by
  obtain ⟨s,hs,h⟩ := x.valid
  refine ⟨s,hs,(le_iff ..).mpr ?_⟩
  filter_upwards [h] with i hi m
  rw [val_shift _ hs, val_bot]
  exact (hi m).1

lemma tendsto_nlen :
    Tendsto x.nlen limFilter (𝓝 (PosLat.len x)) := by
  obtain ⟨s,hs,h⟩ := x.bd
  let C := s * D.reg.rate + 1
  have hi : Set.Icc 0 C ∈ (Tape.U.map x.nlen : Filter ℝ) := by
    change ∀ᶠ i in limFilter, x.nlen i ∈ Set.Icc 0 C
    filter_upwards [nlen_mono (bot_le (a := x)), nlen_mono h,
      nlen_shift (⊥ : D.Pos) hs, (tendsto_charge D hs).eventually
        (gt_mem_nhds (lt_add_one _))] with i hlo hup he hlt
    rw [nlen_bot] at hlo he
    rw [he, zero_add] at hup
    exact ⟨hlo, hup.trans hlt.le⟩
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr hi)
  exact tendsto_nhds_limUnder ⟨z,hz⟩

lemma len_modular :
    PosLat.len (x ⊓ y) + PosLat.len (x ⊔ y) = PosLat.len x + PosLat.len y := by
  rw [add_comm]
  apply tendsto_nhds_unique ((tendsto_nlen _).add (tendsto_nlen _))
  refine (x.tendsto_nlen.add y.tendsto_nlen).congr' ?_
  filter_upwards [x.often_tight, y.often_tight] with i hx hy
  simp only [nlen, ← add_div, ← Mesh.avg_add]
  congr 2
  funext m
  rw [val_sup, val_inf]
  exact ((hx m).sized.modular (hy m).sized).symm

lemma len_prod (x : D.Pos) (y : E.Pos) :
    PosLat.len (x.prod y) = PosLat.len x + PosLat.len y := by
  apply tendsto_nhds_unique (tendsto_nlen _)
  refine (x.tendsto_nlen.add y.tendsto_nlen).congr' ?_
  filter_upwards [x.often_tight, y.often_tight] with i hx hy
  rw [nlen, nlen, nlen, ← add_div, ← Mesh.avg_add]
  congr 2
  funext m
  rw [val_prod]
  exact ((hx m).sized.prodLat_eq (hy m).sized).symm

lemma laws (D : Digit p M) : PosLat.Laws D.Pos where
  sup_le_iff x y z := by
    simp_rw [le_iff]
    simp only [val_sup, le_inf_iff, forall_and, eventually_and]
  le_inf_iff x y z := by
    simp_rw [le_iff]
    simp only [val_inf, sup_le_iff, forall_and, eventually_and]
  shift_zero x := same (Eventually.of_forall (fun i m => by
    rw [val_shift _ le_rfl, m.depth_zero, shift_zero]))
  shift_shift x s t hs ht := same (by
    filter_upwards [eventually_depth_add p hs ht] with i h m
    rw [val_shift _ ht, val_shift _ hs, val_shift _ (add_nonneg hs ht),
      h, add_comm, shift_add _ (m.attain _) (m.attain _)])
  le_shift x _ hs := (le_iff ..).mpr (Eventually.of_forall (fun i m => by
    rw [val_shift _ hs]
    exact shift_le ..))
  shift_mono h _ hs := by
    rw [le_iff] at h ⊢
    filter_upwards [h] with i hi m
    rw [val_shift _ hs, val_shift _ hs]
    exact shift_mono (hi m)
  shift_inf x y _ hs := same (Eventually.of_forall (fun i m => by
    rw [val_shift _ hs, val_inf, val_inf, val_shift _ hs, val_shift _ hs, shift_sup]))
  bd := bd
  len_bot := tendsto_nhds_unique (tendsto_nlen _)
    (tendsto_const_nhds.congr (fun i => (nlen_bot i).symm))
  len_mono _ _ h := le_of_tendsto_of_tendsto (tendsto_nlen _) (tendsto_nlen _) (nlen_mono h)
  len_inf_add_sup := len_modular
  len_shift x _ hs := tendsto_nhds_unique (tendsto_nlen _)
    ((x.tendsto_nlen.add (tendsto_charge D hs)).congr' ((x.nlen_shift hs).mono
      (fun _ h => h.symm)))

end Digit.Pos

/-! ## Literal pullback identities -/

section

open AddMonoidHom (fst snd)
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

lemma amb_bij (p : Nat.Primes) (f : X ≃+ Y) :
    Function.Bijective (ambMap p f.toAddMonoidHom) := by
  have e : f.symm.toAddMonoidHom.comp f.toAddMonoidHom = AddMonoidHom.id X :=
    AddMonoidHom.ext (fun x => f.symm_apply_apply x)
  have h : Function.LeftInverse (ambMap p f.symm.toAddMonoidHom) (ambMap p f.toAddMonoidHom) :=
    fun x => by rw [← ambMap_comp_apply, e, ambMap_id, LinearMap.id_apply]
  exact ⟨h.injective, ambMap_surj p _ f.surjective⟩

lemma shear {L K : Lat p X} (h : K ≤ L) (g : X × X →+ X × X)
    (hg : ∀ a b, g (a,b) = (a,b+a)) :
    (prodLat K L).comap (ambMap p g) = prodLat K L := by
  have e : (fst X X).comp g = fst X X := by
    apply AddMonoidHom.ext
    rintro ⟨a,b⟩
    rw [AddMonoidHom.comp_apply, hg]
    rfl
  have e' : (snd X X).comp g = snd X X + fst X X := by
    apply AddMonoidHom.ext
    rintro ⟨a,b⟩
    rw [AddMonoidHom.comp_apply, hg]
    rfl
  ext z
  rw [Submodule.mem_comap, mem_prodLat, mem_prodLat, ← ambMap_comp_apply, e,
    ← ambMap_comp_apply, e', ambMap_add, LinearMap.add_apply]
  exact and_congr_right (fun hz => L.add_mem_iff_left (h hz))

lemma twist (L : Lat p X) (K : Lat p Y) (f : X →+ Y) (g : Y × X →+ X × Y)
    (hg : ∀ b a, g (b,a) = (a,b+f a)) :
    (prodLat L K).comap (ambMap p g) ⊓ prodLat K L =
      prodLat K (L ⊓ K.comap (ambMap p f)) := by
  have e : (fst X Y).comp g = snd Y X := by
    apply AddMonoidHom.ext
    rintro ⟨b,a⟩
    rw [AddMonoidHom.comp_apply, hg]
    rfl
  have e' : (snd X Y).comp g = fst Y X + f.comp (snd Y X) := by
    apply AddMonoidHom.ext
    rintro ⟨b,a⟩
    rw [AddMonoidHom.comp_apply, hg]
    rfl
  ext z
  rw [Submodule.mem_inf, Submodule.mem_comap, mem_prodLat, mem_prodLat, mem_prodLat,
    Submodule.mem_inf, Submodule.mem_comap, ← ambMap_comp_apply, e,
    ← ambMap_comp_apply, e', ambMap_add, LinearMap.add_apply, ambMap_comp_apply]
  exact ⟨fun ⟨⟨_,hs⟩,hb,ha⟩ => ⟨hb,ha,(K.add_mem_iff_right hb).mp hs⟩,
    fun ⟨hb,ha,hf⟩ => ⟨⟨ha,K.add_mem hb hf⟩,hb,ha⟩⟩

end

open Digit.Pos

public theorem digitAPI : DigitAPI where
  laws := laws
  tendsto_nlen := tendsto_nlen
  attain_depth := Mesh.attain
  val_sup := val_sup
  val_inf := val_inf
  val_shift x _ hs := val_shift x hs
  val_pull D _ f y := val_pull D f y
  shift_prod x y _ hs := same (Eventually.of_forall (fun i m => by
    rw [val_shift _ hs, val_prod, val_prod, val_shift _ hs, val_shift _ hs]
    exact shift_prodLat))
  len_prod := len_prod
  prod_bot D E := same (Eventually.of_forall (fun i m => by
    rw [val_prod, val_bot, val_bot, val_bot]
    exact prodLat_top))
  shift_pull D E g y _ hs := same (Eventually.of_forall (fun i m => by
    rw [val_shift _ hs, val_pull, val_pull, val_shift _ hs]
    exact shift_comap _ _ (amb_bij _ (g i)) _))
  pull_bot D E f := same (Eventually.of_forall (fun i m => by
    rw [val_pull, val_bot, val_bot]
    exact Submodule.comap_top _))
  pull_shear h g hg := same (by
    filter_upwards [(Digit.Pos.le_iff ..).mp h] with i hi m
    rw [val_pull, val_prod]
    exact shear (hi m) (g i) (hg i))
  twist_sup x y f g hg := same (Eventually.of_forall (fun i m => by
    rw [val_sup, val_pull, val_prod, val_prod, val_prod, val_sup, val_pull]
    exact twist _ _ (f i) (g i) (hg i)))

end OAI.NumberTheory.BSD.RADCOM.Witt
