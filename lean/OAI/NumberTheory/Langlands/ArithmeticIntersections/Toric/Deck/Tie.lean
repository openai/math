module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Tile
public import OAI.NumberTheory.Langlands.Finset.Direct
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-!
# Axis tiles: amplification across field extensions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

open MeasureTheory.Langlands
open Axis First _root_.NumberField
open scoped Ac

open Mixed
variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}
variable {K : GField} (e : F ≤ K)

lemma twist_apply {p : Apple} (hp : p.Over F) (σ : AbsGal ℚ) :
    twist (F.proj σ) p = Apple.galois σ p := by
  exact hp.gal_eq (F.surjective_proj _).choose_spec

lemma twist_res {p : Apple} (hp : p.Over F) (d : K.G) :
    twist (GField.res e d) p = twist d p := by
  obtain ⟨σ,rfl⟩ := K.surjective_proj d
  rw [GField.res_proj, twist_apply hp, twist_apply (hp.mono e)]

lemma twist_mul {p : Apple} (hp : p.Over F) (c d : F.G) :
    twist (c * d) p = twist c (twist d p) := by
  obtain ⟨σ,rfl⟩ := F.surjective_proj c
  obtain ⟨τ,rfl⟩ := F.surjective_proj d
  rw [← map_mul, twist_apply hp, twist_apply (twist_over hp _), twist_apply hp, Apple.galois_mul]

private abbrev φ := RingOfIntegers.mapRingHom (GField.incl e)

private lemma basis {p : Apple} (hp : p.Over F) :
    (p.basis F).map (φ e) = p.basis K := by
  exact hp.incl e

open LinearAlgebra.Langlands.BinaryJet
lemma extend_pad (b l : Vec g) :
    extend e (padIn F a b l) = padIn K a b l := by
  ext n i j : 3
  simp [extend, padIn, ins, kron_apply,pad, apply_ite]

lemma extend_rows (hp : Over F P) (b : Vec g) :
    extend e (Rmat F P a b) = Rmat K P a b := by
  funext n
  change (rows F P a b n).map (φ e) = rows K P a b n
  rw [rows, rows, Matrix.map_mul]
  congr 1
  · exact congrFun (extend_pad e ..) n
  · ext i j : 2
    simp only [T, Matrix.map_apply,kron_apply,map_prod,mat]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← basis e (hp s), ← map_sym]; rfl

private lemma house_incl (x : F) : house (GField.incl e x) = house x := by
  let := (GField.incl e).toAlgebra
  change house (algebraMap F K x) = _
  apply le_antisymm
  · rw [house, pi_norm_le_iff_of_nonneg (house_nonneg _)]
    exact fun σ => norm_embedding_le_house x (σ.comp (algebraMap F K))
  · conv_lhs => rw [house]
    rw [pi_norm_le_iff_of_nonneg (house_nonneg _)]
    intro σ
    change ‖σ x‖ ≤ _
    rw [← ComplexEmbedding.lift_algebraMap_apply K σ x]
    exact norm_embedding_le_house _ _

lemma bound_extend (b : Vec g) (A : Coeff F b a) (u) :
    Bound (extend e A) u ↔ Bound A u := by
  have m (n i j) : house (extend e A n i j : K) = house (A n i j : F) :=
    house_incl e _
  simp only [Bound,m]

variable {e} (D : M.Album e)
abbrev up := ((D.copy (axes a) W).map M.gen).up

lemma up_span {f : Profile F.G} (hf : f.Step) {b : Vec g} (A : Coeff F b a) :
    up D (span M W f A) = span M W (refineSlot e f) (extend e A) := by
  unfold span
  simp_rw [bound_extend,RankHom.map_iSup]
  refine iSup_congr fun V => iSup_congr fun h => ?_
  unfold up slot
  rw [← ((D.row h.2).map _).push, D.refine_slot hf]

def braid (s : Set F.G) (I : Band) (h : ℝ) : Profile F.G :=
  .colored I.lo I.hi s h

variable {s t : Set F.G}
lemma braid_step : (braid s I h).Step :=
  Profile.step_bar _ _ .of_discrete _

lemma braid_one : braid {c} I h = profile c I h := rfl

lemma braid_all : braid (F := F) Set.univ I h = Profile.slab I.lo I.hi h := rfl

lemma braid_union : braid (s ∪ t) I h = braid s I h ⊔ braid t I h := by
  ext z
  simp [braid, Profile.colored, Profile.coe_bar, Set.indicator]
  split_ifs <;> grind [TimeGroup.mem_rect]

lemma braid_mass : (braid s I h).mass = s.ncard * (max h 0 * I.len / F.d) := by
  rw [braid, Profile.colored, Profile.mass_bar, haarProb_real, F.card_G,
    max_eq_left (sub_nonneg.mpr I.lt.le)]
  unfold FBand.len
  ring

def finer (e : F ≤ K) (s : Set F.G) : Set K.G := GField.res e ⁻¹' s

lemma refine_braid (e : F ≤ K) :
    refineSlot e (braid s I h) = braid (finer e s) I h := by
  ext z
  simp [braid,Profile.colored, Profile.coe_bar, Set.indicator,finer]
  rfl

variable [Powered M]
lemma braid_slot : slot M W a (braid s I h) = ⨆ c ∈ s, rect M W a c I h := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty =>
    have m : (braid (F := F) ∅ I h).mass = 0 := by simp [braid_mass]
    simp
    refine (eq_rank bot_le ?_).symm
    rw [slot_rank ⟨braid_step,m.le.trans W.nonneg⟩,m,mul_zero,Sb.rk_bot]
  | insert _ _ ih =>
    rw [Set.insert_eq,braid_union,slot_sup braid_step braid_step,ih,iSup_union,braid_one]
    simp [rect]

lemma push_join {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y : C} (f : Mor X Y) {α : Sort*} (v : α → Sb X) :
    f.push (⨆ i, v i) = ⨆ i, f.push (v i) :=
  GaloisConnection.l_iSup f.gc


lemma braid_span {b : Vec g} (A : Coeff F b a) :
    span M W (braid s I h) A = ⨆ c ∈ s, span M W (profile c I h) A := by
  unfold span
  simp_rw [braid_slot,push_join, rect]
  apply le_antisymm <;> simp only [iSup_le_iff]
  · intro V h c hc
    exact le_iSup₂_of_le c hc (le_iSup₂_of_le V h le_rfl)
  · intro c hc V h
    exact le_iSup₂_of_le V h (le_iSup₂_of_le c hc le_rfl)

lemma up_tile (hp : Over F P) (y : Vec g) :
    up D (tile M W a c I P h y) = ⨆ d ∈ finer e {c}, tile M W a d I P h y := by
  by_cases hy : Pos y
  · simp_rw [tile_eq hy]
    rw [up_span D profile_step,extend_rows e (actual_over hp c),← braid_one,refine_braid,
      braid_span]
    refine iSup_congr fun d => iSup_congr fun hd => ?_
    change GField.res e d = c at hd
    have eq : actual c P = actual d P := funext fun i => by
      rw [← hd]
      exact twist_res e (hp i) d
    rw [eq]
  · simp [tile_empty hy]

lemma up_low (hp : Over F P) (f) :
    up D (low M W a c I P f) = ⨆ d ∈ finer e {c}, low M W a d I P f := by
  simp_rw [low, RankHom.map_iSup, up_tile D hp]
  apply le_antisymm <;> simp only [iSup_le_iff]
  · exact fun y dy u hu d hd => le_iSup₂_of_le d hd (le_iSup₂_of_le y dy (le_iSup₂_of_le u hu le_rfl))
  · exact fun d hd y dy u hu => le_iSup₂_of_le y dy (le_iSup₂_of_le u hu (le_iSup₂_of_le d hd le_rfl))

lemma up_pit (hp : Over F P) (k) :
    up D (pit M W a c I P k h) = ⨆ d ∈ finer e {c}, pit M W a d I P k h :=
  up_low D hp _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First Mixed
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}
variable {s : Finset F.G} {K : GField} {e : F ≤ K}

def Bundle (W : Width g) (s : Finset F.G) (I : Band) (h : ℝ) : Prop :=
  (braid (F := F) s I h).mass ≤ W.w

lemma Bundle_singleton : Bundle W {c} I h ↔ Fits W F I h := by
  rw [Bundle, Finset.coe_singleton, braid_one]
  refine ⟨fun H => ?_, fun H => H.loaded.fits⟩
  rw [profile_mass,div_le_iff₀ (d_pos _)] at H
  exact (mul_le_mul_of_nonneg_right (le_max_left h _) I.len_pos.le).trans H

lemma Bundle.subset (H : Bundle W s I h) {t} (le : t ⊆ s) : Bundle W t I h := by
  simp only [Bundle,braid_mass, Set.ncard_coe_finset] at *
  have := I.len_pos
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card le))
    (by positivity)) H

lemma Bundle.fits (H : Bundle W s I h) (ne : s.Nonempty) : Fits W F I h :=
  let ⟨_, hc⟩ := ne
  Bundle_singleton.mp (H.subset (Finset.singleton_subset_iff.mpr hc))

lemma Bundle.mono (H : Bundle W s I h) {u} (le : u ≤ h) : Bundle W s I u := by
  simp only [Bundle,braid_mass] at *
  have := I.len_pos
  apply le_trans _ H
  gcongr

def fiber (e : F ≤ K) (c : F.G) := (finer e {c}).toFinite.toFinset

@[simp] lemma coe_fiber : (fiber e c : Set K.G) = finer e {c} := by simp [fiber]

@[simp] lemma mem_fiber {d} : d ∈ fiber e c ↔ GField.res e d = c := by simp [fiber,finer]

lemma fiber_nonempty : (fiber e c).Nonempty :=
  let ⟨d,hd⟩ := GField.surjective_res e c
  ⟨d, mem_fiber.mpr hd⟩

lemma braid_fiber : braid (F := K) (fiber e c) I h = refineSlot e (profile c I h) := by
  rw [coe_fiber, ← refine_braid,braid_one]

lemma Bundle_fiber : Bundle W (fiber e c) I h ↔ Fits W F I h := by
  rw [Bundle,braid_fiber, refineSlot_mass]
  rw [← Bundle_singleton (c := c),Bundle, Finset.coe_singleton,braid_one]

variable [Powered M]

lemma rect_group : s.sup (rect M W a · I h) = slot M W a (braid (F := F) s I h) := by
  rw [braid_slot,Finset.sup_eq_iSup]
  rfl

lemma Bundle.rank (H : Bundle W s I h) :
    rk (s.sup (rect M W a · I h)) = s.card * (area a * (max h 0 * I.len)) := by
  rw [rect_group, slot_rank ⟨braid_step,H⟩, braid_mass, Set.ncard_coe_finset]
  have := d_pos F
  field_simp


lemma Bundle.indep (H : Bundle W s I h) : s.SupIndep (rect M W a · I h) := by
  apply Finset.supIndep_of_sum_le_rk_sup (Sb.rk_bot _)
  rw [H.rank, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun c hc => (rect_rank (H.fits ⟨c,hc⟩)).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
