module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.IIDBlock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Pack

/-! # Replica compression -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad


open Info Filter Topology H.Row

/-- A splitting with designated hot and cold coordinates. -/
structure Codec (A : Slot) where
  hot : Slot
  cold : Slot
  key : Reindex A (hot * cold)

namespace Codec

variable {A B : Slot} (c : Codec A)

def cell (i : ℕ) : Cell (A i) :=
  ⟨c.hot i,c.cold i,c.key i⟩

def label (i : ℕ) (x : A i) : c.hot i := (c.key i x).1

def ofCell [Live A] (s : ∀ i, Cell (A i)) : Codec A where
  hot := @Shape.mk _ (fun i => (s i).Hot) (fun _ => Fintype.ofFinite _)
  cold := @Shape.mk _ (fun i => (s i).Cold) (fun _ => Fintype.ofFinite _)
  key i := (s i).eqv

instance [Live A] : Live c.hot := ⟨fun _ => inferInstanceAs (Nonempty (c.cell _).Hot)⟩
instance [Live A] : Live c.cold := ⟨fun _ => inferInstanceAs (Nonempty (c.cell _).Cold)⟩

abbrev pre (e : Reindex B A) : Codec B :=
  ⟨_, _, e.trans c.key⟩

abbrev full (A : Slot) : Codec A := ⟨A,1,(Reindex.unitR _).symm⟩
abbrev empty (A : Slot) : Codec A := ⟨1,A,(Reindex.unitL _).symm⟩

abbrev pair (d : Codec B) : Codec (A * B) :=
  ⟨c.hot * d.hot, c.cold * d.cold, (c.key.mul d.key).trans fun _ => Equiv.prodProdProdComm ..⟩

def trade : Reindex (A * c.cold) (A * c.cold) := fun i => (c.cell i).exchange

lemma trade_key (i) (x) :
    c.key i (c.trade i x).1 = ((c.key i x.1).1, x.2) :=
  (c.key i).apply_symm_apply _

lemma trade_resid (i) (x) : (c.trade i x).2 = (c.key i x.1).2 := rfl

/-- c can asymptotically predict the label of d. -/
def Predicts (p : Place) (d : Codec A) : Prop :=
  Tendsto (fun i => miss (d.label i) (c.label i)) p.u (𝓝 0)

variable {c} {p : Place}

/-- Swap residual on c and fix d outside vanishing error. -/
lemma Predicts.trade [Live A] {d : Codec A} (h : c.Predicts p d) :
    ∃ σ : Reindex (A * c.cold) (A * c.cold),
      (∀ i x, d.label i (σ i x).1 = d.label i x.1) ∧
      Tendsto (fun i => prob (fun x => c.trade i x ≠ σ i x)) p.u (𝓝 0) := by
  choose s hs er using fun i => (c.cell i).exists_exchange_approx (d.label i)
  refine ⟨s,hs,?_⟩
  unfold Predicts at h
  have l := h.const_mul 2
  rw [mul_zero] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun _ => prob_nonneg _) er

end Codec

namespace Place

variable (p : Place)

def copyScale : Scale where
  n i := Nat.card (p.Copy i)
  pos _ := card_pos _
  u := p.u
  grows := by
    simp only [Nat.card_eq_fintype_card]
    exact tendsto_natCast_atTop_atTop.comp p.tendsto_card_copy

lemma tendsto_rate_bits {A : Slot} {r : ℝ}
    (h : Rate p.copyScale (fun i => bits (A i)) r) :
    Tendsto (fun i => p.lam i ^ 2 * bits (A i)) p.u (𝓝 r) := by
  have k := p.tendsto_scale_card_copy
  simp only [← Nat.card_eq_fintype_card] at k
  have l := k.mul h.lim
  rw [one_mul] at l
  apply l.congr
  intro i
  rw [mul_assoc]
  exact congrArg _ (mul_div_cancel₀ _ (p.copyScale.pos i).ne')

end Place

namespace Place
variable (p : Place) {X Y : Type} [Finite X] [Finite Y]
  {L M : Type}

/-- Block observable. -/
def samples (f : X → L) (i) : p.reg X i → p.Copy i → L := block _ f

lemma rate_bits_regCopy (X : Type) [Finite X] :
    Rate p.copyScale (fun i => bits (p.reg X i)) (bits X) :=
  rate_bits_pow p.copyScale p.Copy (fun _ => rfl) _

/-- c is an efficient encoding of f-blocks. -/
def Packs (f : X → L) (c : Codec (p.reg X)) : Prop :=
  Encodes p.copyScale (p.samples f) c.cell (shannon f)

variable [Nonempty X] [Nonempty Y]

lemma exists_packs (f : X → L) : ∃ c, p.Packs f c := by
  obtain ⟨s,hs⟩ := block_pack p.copyScale p.Copy (fun _ => rfl) f
  exact ⟨.ofCell s,hs⟩

def codec (f : X → L) : Codec (p.reg X) := (p.exists_packs f).choose

lemma packs_codec (f : X → L) : p.Packs f (p.codec f) := (p.exists_packs f).choose_spec

lemma packs_full : p.Packs (@id X) (.full _) := by
  rw [Packs, shannon_id]
  exact Encodes.label (p:=(Codec.full (p.reg X)).cell) (p.rate_bits_regCopy X)

lemma packs_empty (a : L) : p.Packs (fun _ : X => a) (.empty _) := by
  refine ⟨?_,rate_shannon_pow p.copyScale p.Copy (fun _ => rfl) _,?_⟩
  · change Rate p.copyScale (fun _ => bits Unit) _
    rw [shannon_const]
    exact Rate.const ..
  · apply tendsto_const_nhds.congr
    intro i
    symm
    exact Determines.miss_zero fun _ _ _ => rfl

variable {p} {f : X → L} {c : Codec (p.reg X)}

omit [Nonempty X] in
lemma Packs.hot (h : p.Packs f c) :
    Rate p.copyScale (fun i => bits (c.hot i)) (shannon f) := h.1

omit [Nonempty X] in
lemma Packs.errors (h : p.Packs f c) :
    Tendsto (fun i => miss (p.samples f i) (c.label i)) p.u (𝓝 0) := h.3

lemma Packs.decoder (h : p.Packs f c) :
    ∃ g : ∀ i, c.hot i → p.Copy i → L,
      Tendsto (fun i => prob (fun x => g i (c.label i x) ≠ p.samples f i x)) p.u (𝓝 0) := by
  choose g hg using fun i => miss_decode (p.samples f i) (c.label i)
  exact ⟨g,h.errors.congr fun i => (hg i).symm⟩

lemma Packs.congr (h : p.Packs f c) {g : X → M}
    (hf : Determines f g) (hg : Determines g f) :
    p.Packs g c := by
  rw [Packs, hg.eq hf]
  exact Encodes.congr h (fun _ => hf.block _) (fun _ => hg.block _)

lemma Packs.pre (h : p.Packs f c) (r : Y ≃ X) :
    p.Packs (fun y => f (r y)) (c.pre (Block.letters p.lam r)) := by
  rw [Packs, shannon_relabel]
  exact Encodes.pre h (Block.letters p.lam r)

lemma Packs.stable (h : p.Packs f c)
    (e : Reindex (p.reg X) (p.reg X))
    (he : ∀ i, Determines (fun x => p.samples f i (e i x)) (p.samples f i)) :
    p.Packs f (c.pre e) := by
  refine ⟨h.hot,h.2,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.errors
    (fun _ => miss_nonneg ..) (fun i => ?_)
  exact ((he i).miss_le _).trans_eq (miss_relabel (e i) (p.samples f i) (c.label i))

lemma Packs.pair (h : p.Packs f c)
    {g : Y → M} {d} (k : p.Packs g d) :
    p.Packs (Prod.map f g) ((c.pair d).pre (Block.join p.lam X Y).symm) := by
  have u := (Encodes.prod h k).pre (Block.join p.lam X Y).symm
  rw [Packs, shannon_prod]
  refine u.congr (fun i x y e => ?_) (fun i x y e => ?_)
  · exact funext fun j => Prod.ext
      (congrFun (congrArg Prod.fst e) j) (congrFun (congrArg Prod.snd e) j)
  · exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun e j))
      (funext fun j => congrArg Prod.snd (congrFun e j))

/-- Common refinement. -/
lemma Packs.join (h : p.Packs f c) {g : X → M} {d} (k : p.Packs g d)
    (det : Determines f g) :
    ∃ j : Codec (p.reg X),
      Rate p.copyScale (fun i => bits (j.hot i)) (shannon f) ∧
      j.Predicts p c ∧ j.Predicts p d := by
  obtain ⟨s,hs⟩ := Encodes.join h k (fun _ => det.block _) (p.rate_bits_regCopy X)
    (fun _ => (rich X).pow _)
  exact ⟨.ofCell s,hs⟩

end Place
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
