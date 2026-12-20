module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TransferDefs
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Pull
public import OAI.NumberTheory.ShaFiniteness.Flags.Interval

/-!
# Exact transfer of degrees by an embedding up to scaling

Basic operations on `Transfer`, transfer of degree properties and
law on pushed flags. For scalar energy see TransferScalar.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set Filter MeasureTheory

variable {L M N V V' : Type*} [RankLat L] [RankLat M] [RankLat N]
  {d : Deg L V} {e : Deg M V} {c : ℝ} {f : L → M}

lemma Same.transfer [MulAction ℝ V] {e : Deg L V} (h : d.Same e) :
    d.Transfer e 1 id where
  toEmbed := .id
  pos := zero_lt_one
  iff x := (h.iff x).symm
  deg hx := by rw [one_smul, h.eq hx]; rfl
  range := fun {y} _ => ⟨y,rfl⟩

namespace Transfer

section
variable [SMul ℝ V] (h : d.Transfer e c f)
include h

lemma reg {x : L} : d.Reg x → e.Reg (f x) := (h.iff x).mpr

lemma exists_reg {y : M} (hy : e.Reg y) : ∃ x, d.Reg x ∧ f x = y := by
  obtain ⟨x,rfl⟩ := h.range hy
  exact ⟨x, (h.iff x).mp hy, rfl⟩

lemma reg_top : e.Reg ⊤ ↔ d.Reg ⊤ := by rw [← h.top, h.iff]

lemma reg_bot : e.Reg ⊥ ↔ d.Reg ⊥ := by rw [← h.toGrade.bot, h.iff]

lemma comap_same :
    (e.comap f).Same (d.map (c • ·)) where
  iff := h.iff
  eq hx := h.deg ((h.iff _).mp hx)

lemma map_of_smul [SMul ℝ V'] {g : V → V'} (hg : ∀ v, g (c • v) = c • g v) :
    (d.map g).Transfer (e.map g) c f where
  toEmbed := h.toEmbed
  pos := h.pos
  iff := h.iff
  deg hx := (congrArg g (h.deg hx)).trans (hg _)
  range := h.range

lemma restrict {p : L → Prop} {q : M → Prop} (he : ∀ x, q (f x) ↔ p x) :
    (d.restrict p).Transfer (e.restrict q) c f where
  toEmbed := h.toEmbed
  pos := h.pos
  iff x := and_congr (h.iff x) (he x)
  deg hx := h.deg hx.1
  range hy := h.range hy.1

lemma congr {d' e'} (hd : d.Same d') (he : e.Same e') :
    d'.Transfer e' c f where
  toEmbed := h.toEmbed
  pos := h.pos
  iff x := by rw [← he.iff, h.iff, hd.iff]
  deg hx := by
    have hdx := (hd.iff _).mpr hx
    rw [← he.eq (h.reg hdx), h.deg hdx, hd.eq hdx]
  range hy := h.range ((he.iff _).mpr hy)

lemma size_pushF (x : F L) : size (pushF f x) = √c * size x := by
  apply (sq_eq_sq₀ (size_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _))).mp
  rw [h.toGrade.size_pushF_sq, mul_pow, Real.sq_sqrt h.nonneg]

lemma finReg {x : F L} : e.FinReg (pushF f x) ↔ d.FinReg x := by
  have : f ⁻¹' {y | e.Reg y} = {x | d.Reg x} := Set.ext h.iff
  unfold FinReg
  rw [h.toEmbed.simpleOn_pushF_iff h.pos]
  exact iff_of_eq (congrArg (fun D : Set L => SimpleOn D x) this)

lemma exists_finReg {y : F M} (hy : e.FinReg y) :
    ∃ x : F L, d.FinReg x ∧ pushF f x = y := by
  obtain ⟨x,rfl⟩ := (h.toEmbed.mem_range_pushF h.pos).mpr (fun t => h.range (hy.mem t))
  exact ⟨x, h.finReg.mp hy, rfl⟩

end

section
variable [MulAction ℝ V]

lemma refl (d : Deg L V) : d.Transfer d 1 id :=
  Same.transfer ⟨fun _ => .rfl, fun _ => rfl⟩

lemma comap_iso (e : Deg M V) (g : RIso L M) : (e.comap g).Transfer e 1 g where
  toEmbed := g.embed
  pos := zero_lt_one
  iff _ := .rfl
  deg _ := (one_smul ℝ _).symm
  range {_} _ := g.toOrderIso.surjective _

lemma trans {e' : Deg N V} {b : ℝ} {g : M → N} (h : d.Transfer e c f)
    (h' : e.Transfer e' b g) : d.Transfer e' (b*c) (g ∘ f) where
  toEmbed := h'.toEmbed.comp h.toEmbed
  pos := mul_pos h'.pos h.pos
  iff x := (h'.iff _).trans (h.iff _)
  deg hx := by rw [Function.comp_apply, h'.deg (h.reg hx), h.deg hx, mul_smul]
  range hz := by
    obtain ⟨y,hy,rfl⟩ := h'.exists_reg hz
    obtain ⟨x,rfl⟩ := h.range hy
    exact ⟨x,rfl⟩
end

section
variable [AddCommMonoid V] [Module ℝ V] (h : d.Transfer e c f)
include h

lemma map [AddCommMonoid V'] [Module ℝ V'] (g : V →ₗ[ℝ] V') :
    (d.map g).Transfer (e.map g) c f :=
  h.map_of_smul (g.map_smul c)

lemma add {d' e'} (h' : Transfer d' e' c f) :
    (d+d').Transfer (e+e') c f where
  toEmbed := h.toEmbed
  pos := h.pos
  iff x := and_congr (h.iff x) (h'.iff x)
  deg hx := (congrArg₂ (· + ·) (h.deg hx.1) (h'.deg hx.2)).trans (smul_add _ _ _).symm
  range hy := h.range hy.1

lemma plus {g : L → V} {g' : M → V}
    (he : ∀ x, d.Reg x → g' (f x) = c • g x) :
    (d.plus g).Transfer (e.plus g') c f where
  toEmbed := h.toEmbed
  pos := h.pos
  iff := h.iff
  deg hx := (congrArg₂ (· + ·) (h.deg hx) (he _ hx)).trans (smul_add _ _ _).symm
  range := h.range

variable [Preorder V] [PosSMulMono ℝ V]


lemma smul_le_smul {a b : V} : c • a ≤ c • b ↔ a ≤ b := by
  refine ⟨fun h' => ?_, fun h' => smul_le_smul_of_nonneg_left h' h.nonneg⟩
  simpa [h.pos.ne'] using smul_le_smul_of_nonneg_left h' (inv_nonneg.mpr h.nonneg)

lemma law : e.Law ↔ d.Law := by
  constructor
  · intro he
    have hbot := h.reg_bot.mp he.bot
    have hsup {x y} (hx : d.Reg x) (hy : d.Reg y) : d.Reg (x ⊔ y) := by
      rw [← h.iff, h.toEmbed.sup]
      exact he.sup (h.reg hx) (h.reg hy)
    have hinf {x y} (hx : d.Reg x) (hy : d.Reg y) : d.Reg (x ⊓ y) := by
      rw [← h.iff, h.inf]
      exact he.inf (h.reg hx) (h.reg hy)
    refine ⟨hsup, hinf, hbot, ?_, ?_⟩
    · rw [← smul_eq_zero_iff_right h.pos.ne', ← h.deg hbot, h.toGrade.bot, he.deg_bot]
    · intro x y hx hy
      rw [← h.smul_le_smul, smul_add, smul_add,
        ← h.deg hx, ← h.deg hy, ← h.deg (hinf hx hy), ← h.deg (hsup hx hy),
        h.inf, h.toEmbed.sup]
      exact he.supermod (h.reg hx) (h.reg hy)
  · intro hd
    refine ⟨?_, ?_, h.reg_bot.mpr hd.bot, ?_, ?_⟩
    · intro x y hx' hy'
      obtain ⟨_,hx,rfl⟩ := h.exists_reg hx'
      obtain ⟨_,hy,rfl⟩ := h.exists_reg hy'
      rw [← h.toEmbed.sup]; exact h.reg (hd.sup hx hy)
    · intro x y hx' hy'
      obtain ⟨_,hx,rfl⟩ := h.exists_reg hx'
      obtain ⟨_,hy,rfl⟩ := h.exists_reg hy'
      rw [← h.inf]; exact h.reg (hd.inf hx hy)
    · rw [← h.toGrade.bot, h.deg hd.bot, hd.deg_bot, smul_zero]
    · intro x y hx' hy'
      obtain ⟨_,hx,rfl⟩ := h.exists_reg hx'
      obtain ⟨_,hy,rfl⟩ := h.exists_reg hy'
      rw [← h.inf, ← h.toEmbed.sup, h.deg hx, h.deg hy, h.deg (hd.inf hx hy),
        h.deg (hd.sup hx hy), ← smul_add, ← smul_add, h.smul_le_smul]
      exact hd.supermod hx hy

lemma eBase : e.EBase ↔ d.EBase :=
  ⟨fun he => ⟨h.law.mp he.toLaw, h.reg_top.mp he.top⟩,
   fun hd => ⟨h.law.mpr hd.toLaw, h.reg_top.mpr hd.top⟩⟩

lemma eClosed [TopologicalSpace V] [ContinuousConstSMul ℝ V] :
    e.EClosed ↔ d.EClosed := by
  let F : L × V → M × V := Prod.map f (c • ·)
  have hc : Topology.IsClosedEmbedding F :=
    (h.toEmbed.isClosedEmbedding h.pos).prodMap
      (Homeomorph.smulOfNeZero c h.pos.ne').isClosedEmbedding
  have he (x : L × V) : (e.Reg (F x).1 ∧ (F x).2 ≤ e.deg (F x).1) ↔
      (d.Reg x.1 ∧ x.2 ≤ d.deg x.1) := by
    simp only [F, Prod.map_fst, Prod.map_snd, h.iff]
    exact and_congr_right (fun hx => by rw [h.deg hx, h.smul_le_smul])
  have him : {p : M × V | e.Reg p.1 ∧ p.2 ≤ e.deg p.1} =
      F '' {p : L × V | d.Reg p.1 ∧ p.2 ≤ d.deg p.1} := by
    ext ⟨y,v⟩
    constructor
    · intro hp
      obtain ⟨x,hx⟩ := h.range hp.1
      have hz : F (x,c⁻¹ • v) = (y,v) :=
        Prod.ext hx (smul_inv_smul₀ h.pos.ne' _)
      refine ⟨_, (he _).mp ?_, hz⟩
      rw [hz]
      exact hp
    · rintro ⟨x,hx,hxy⟩
      rw [← hxy]; exact (he x).mpr hx
  unfold EClosed
  rw [him, hc.isClosed_iff_image_isClosed]

end

lemma interval [AddCommGroup V] [Module ℝ V] (h : d.Transfer e c f)
    {a b : L} [Fact (a ≤ b)] [Fact (f a ≤ f b)] (ha : d.Reg a) :
    (d.interval a b).Transfer (e.interval (f a) (f b)) c
      (fun x => ⟨f x, h.mono x.2.1, h.mono x.2.2⟩) where
  nonneg := h.nonneg
  top := rfl
  mono := fun _ _ hxy => h.mono hxy
  len_eq x := by
    change len (f x) - len (f a) = c * (len (x:L) - len a)
    rw [h.len_eq, h.len_eq, mul_sub]
  inf x y := Subtype.ext (h.inf x y)
  pos := h.pos
  iff x := h.iff x
  deg {x} hx := by
    change e.deg (f x) - e.deg (f a) = c • (d.deg x - d.deg a)
    rw [h.deg hx, h.deg ha, smul_sub]
  range {y} hy := by
    obtain ⟨x,hx⟩ := h.range hy
    have hi : a ≤ x ∧ x ≤ b := by
      rw [← h.le_iff h.pos, ← h.le_iff h.pos (x := x), hx]
      exact y.2
    exact ⟨⟨x,hi⟩, Subtype.ext hx⟩

section
variable [NormedAddCommGroup V] [NormedSpace ℝ V] (h : d.Transfer e c f)
include h

lemma slab {x : F L} {t : ℝ} (ht : d.Reg ⊤) (hx : d.Reg (cut x t)) :
    e.slab (pushF f x) t = c • d.slab x t := by
  unfold Deg.slab
  rw [h.toPush.cut_pushF, ← h.top, h.deg hx, h.deg ht,
    smul_sub, smul_ite, smul_zero]

lemma fd_of_ae {x : F L} (ht : d.Reg ⊤) (hx : ∀ᵐ t, d.Reg (cut x t)) :
    e.fd (pushF f x) = c • d.fd x := by
  unfold Deg.fd
  rw [← integral_smul]
  exact integral_congr_ae (hx.mono fun _ => h.slab ht)

lemma fd {x : F L} (hx : d.FinReg x) :
    e.fd (pushF f x) = c • d.fd x :=
  h.fd_of_ae hx.top_mem (.of_forall hx.mem)

lemma adm {x : F L} (ht : d.Reg ⊤) :
    e.Adm (pushF f x) ↔ d.Adm x := by
  constructor
  · rintro ⟨hy, hi⟩
    simp only [h.toPush.cut_pushF, h.iff] at hy
    exact ⟨hy,(hi.smul c⁻¹).congr (hy.mono fun t ht' => by
      change c⁻¹ • e.slab _ t = _
      rw [h.slab ht ht', inv_smul_smul₀ h.pos.ne'])⟩
  · intro hx
    exact ⟨by simpa only [h.toPush.cut_pushF, h.iff] using hx.ae,
      (hx.integrable.smul c).congr (hx.ae.mono fun _ h' => (h.slab ht h').symm)⟩

lemma exists_adm {y : F M} (ht : d.Reg ⊤) (hy : e.Adm y) :
    ∃ x, d.Adm x ∧ pushF f x = y := by
  obtain ⟨x,rfl⟩ := h.mem_range_pushF_of_ae h.pos (hy.ae.mono fun t => h.range)
  exact ⟨x,(h.adm ht).mp hy,rfl⟩

variable [One V] [Preorder V] [PosSMulMono ℝ V]

lemma bound (b : ℝ) :
    (∀ y, e.FinReg y → e.fd y ≤ (√c * b * size y) • (1 : V)) ↔
      (∀ x, d.FinReg x → d.fd x ≤ (b * size x) • (1 : V)) := by
  have hb (x : F L) : √c * b * size (pushF f x) = c * (b * size x) := by
    rw [h.size_pushF, mul_mul_mul_comm, ← sq, Real.sq_sqrt h.nonneg]
  constructor
  · intro hy x hx
    have := hy _ (h.finReg.mpr hx)
    rwa [h.fd hx, hb, mul_smul, h.smul_le_smul] at this
  · intro h' y hy
    obtain ⟨x,hx,rfl⟩ := h.exists_finReg hy
    rw [h.fd hx, hb, mul_smul, h.smul_le_smul]
    exact h' _ hx

lemma growth : e.Growth ↔ d.Growth := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b / √c, (h.bound _).mp ?_⟩
    simpa only [mul_div_cancel₀ _ (Real.sqrt_pos.mpr h.pos).ne'] using hb
  · rintro ⟨b,hb⟩
    exact ⟨_, (h.bound b).mpr hb⟩

end

section
variable [AddCommMonoid V] [Module ℝ V] (h : d.Transfer e c f)
include h

lemma pair_indic (x : F L) (a : L) :
    pair (pushF f x) (indic (f a)) = c * pair x (indic a) := by
  rw [← h.toPush.pushF_indic, h.pair_pushF]

lemma charge (x : F L) (a : V) :
    (d.charge x a).Transfer (e.charge (pushF f x) a) c f :=
  h.plus fun y _ => by rw [h.pair_indic, mul_smul]

lemma charges {ι : Type*} [Fintype ι] (x : ι → F L) (a : ι → V) :
    (d.charges x a).Transfer (e.charges (fun i => pushF f (x i)) a) c f :=
  h.plus fun y _ => by simp only [h.pair_indic, mul_smul, Finset.smul_sum]

end
end Transfer
end OAI.NumberTheory.BSD.RADCOM.Deg
