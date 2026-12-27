module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Line.Arena
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Remit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flag

/-!
# Certification language for analytic gates

A gate obtained by a certified program admits a leakage bound for suitably
calibrated states (Ad H.4b). The atomic transports use small disks in the arena
and coverings. Analytic costs are per fixed scale, after replica limit and
before the other limits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open Filter Topology H.Row Door RS Common.TruncPath

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one} (b : Batch L t a)

/-- Main permutations only (leaving the external alone). -/
def solo {X : Type*} (e : Equiv.Perm X) : Equiv.Perm (X × X) :=
  Equiv.prodCongr e (Equiv.refl _)

/-- Subtraction shear main → external on labels. Wire matrix source external. -/
def writeShear {ι : Type} [Fintype ι] (T : Tile) (f : Matrix ι ι ℤ) :
    Equiv.Perm (T.mail ι × T.mail ι) :=
  shear (send T.B.width (f.map (Int.castRingHom ℤ_[2])))

variable (T : Tile)

def singleDeck (s : b.J) : Loop t.base →* Equiv.Perm (T.mail b.I) :=
  (deck b T).comp (MonoidHom.mulSingle (fun _ => Loop t.base) s)

/-- Small-hole configuration for moving one seed. -/
structure Pair where
  s : b.J
  K : Subgroup (Loop t.base)
  [normal : K.Normal]
  [finiteIndex : K.FiniteIndex]
  ker : K ≤ (singleDeck b T s).ker
  fill : (Line.arena t.base).Filling K
  kit : Kit (Univ t.base) (Loop t.base) Bool
  σ : ℝ
  small : σ ∈ Set.Ioo (0:ℝ) 1

attribute [instance] Pair.normal Pair.finiteIndex

namespace Pair
variable {b T} (P : Pair b T)

abbrev S := Loop t.base ⧸ P.K

def config : Config P.fill.X (P.S ⊕ P.S) :=
  (P.fill.config P.kit P.small).reindex (Equiv.boolProdEquivSum _).symm.toEmbedding

lemma config_inl (i : P.S) (z : ℂ) : (P.config.hole (.inl i)).map z =
    P.fill.proj (i.out • P.kit.map false (P.σ * z)) := rfl

lemma config_inr (i : P.S) (z : ℂ) : (P.config.hole (.inr i)).map z =
    P.fill.proj (i.out • P.kit.map true (P.σ * z)) := rfl

/-- Bundle frame, local → global. -/
def frame (i : P.S ⊕ P.S) : Reindex (T.bundle b.I) (T.bundle b.I) :=
  T.button (solo (singleDeck b T P.s (Sum.elim id id i).out))

structure Joins (x y : Position b) : Prop where
  left : P.kit.map false 0 = x P.s
  right : P.kit.map true 0 = y P.s
  same : ∀ i, i ≠ P.s → x i = y i

/-- Target mode slot. -/
abbrev modes (M : ℕ → ℕ) : Slot := Shape.of fun i => Fin (M i)

/-- C12 meromorphic remittance, with auxiliary poles bounded independently
of the replica index and allowing small movements of centers. -/
def Sends {j : ℕ} {M : ℕ → ℕ}
    (g : Op (modes M * T.bundle b.I) (T.board b.I j)) : Prop :=
  ∃ (d : P.fill.X → ℕ) (δ : ℕ → P.S ⊕ P.S → ℂ),
    (Function.support d).Finite ∧ Tendsto δ spine.u (𝓝 0) ∧
    ∀ᶠ i in spine.u, Remits (L:=T.q j i) (M:=M i) P.config d (δ i)
      (fun s => P.frame s i) (g i)

end Pair

variable (j : ℕ)

abbrev EndOp := Op (T.board b.I j) (T.board b.I j)

/-- One Cauchy step admitting factorization through a meromorphic remittance. -/
def Leap (σ C : ℝ) (x y : Position b) (g : EndOp b T j) : Prop :=
  ∃ (P : Pair b T) (M : ℕ → ℕ)
    (pre : Op (T.Mode j) (T.Mode j))
    (mid : Op (Pair.modes M * T.bundle b.I) (T.board b.I j))
    (post : Op (T.Mode j) (Pair.modes M)),
    P.σ ≤ σ ∧ P.Joins x y ∧
    (∀ i, 0 < M i) ∧ (∀ᶠ i in spine.u, T.q j i ≤ M i ∧ (M i : ℝ) ≤ C * T.q j i) ∧
    spine.Cost pre (C * (T.k * T.d j)) ∧
    spine.Cost post (C * (T.k * T.d j)) ∧
    spine.Tame mid ∧ P.Sends mid ∧
    (∀ᶠ i in spine.u, g i = ((post ⍟ 1) ◆ mid ◆ (pre ⍟ 1)) i)

/-- Bounded auxiliary Hodge columns. -/
structure Nib (C : ℝ) (f : Matrix b.I b.I ℤ) : Prop where
  flag (j : b.I) : (fun i => (f i j : ℂ)) ∈ b.F (aux b) 0
  bound (i j) : |(f i j : ℝ)| ≤ C

/-- Certified analytic word, at one tile and gate parameter.

The Boolean permits the auxiliary shear letter; `σ` (small) and `C` (large)
are bounds in individual letters. Letters cost 1 in word length (final nat).
The positions are common for all replica indices, while the matrices live at
each such index. -/
inductive Cert (σ C : ℝ) (shears : Bool) :
    Position b → Position b → EndOp b T j → ℕ → Prop where
  | one (x) : Cert σ C shears x x 1 0
  | deck (x) (γ) :
      Cert σ C shears x (γ • x) (T.sticker j (solo (deck b T γ))).mat 1
  | leap {x y g} (h : Leap b T j σ C x y g) :
      Cert σ C shears x y g 1
  | shear (h : shears = true) (f) (hf : Nib b C f) :
      Cert σ C shears (aux b) (aux b) (T.sticker j (writeShear T f)).mat 1
  | trans {x y z f g n m}
      (hf : Cert σ C shears x y f n) (hg : Cert σ C shears y z g m) :
      Cert σ C shears x z (g ◆ f) (n + m)
  | congr {x y f n} {g : EndOp b T j} (hf : Cert σ C shears x y f n)
      (e : ∀ᶠ i in spine.u, g i = f i) :
      Cert σ C shears x y g n

variable {b T j} {σ C σ' C' : ℝ} {x y : Position b} {g : EndOp b T j}

theorem Nib.mono {f} (h : Nib b C f) (hC : C ≤ C') : Nib b C' f :=
  ⟨h.flag, fun i j => (h.bound i j).trans hC⟩

theorem Leap.mono (h : Leap b T j σ C x y g) (hs : σ ≤ σ') (hC : C ≤ C') :
    Leap b T j σ' C' x y g := by
  obtain ⟨P,M,pre,mid,post,hs0,hP,hM,he,hpre,hpost,hm,hR,hg⟩ := h
  have hk : 0 ≤ T.k * T.d j := mul_nonneg T.k_pos'.le (T.d_pos _).le
  refine ⟨P,M,pre,mid,post,hs0.trans hs,hP,hM,?_,
          hpre.mono (by gcongr), hpost.mono (by gcongr),hm,hR,hg⟩
  exact he.mono fun i hi => ⟨hi.1,hi.2.trans (by gcongr)⟩

theorem Cert.mono {sh : Bool} {n : ℕ} (h : Cert b T j σ C sh x y g n)
    (hs : σ ≤ σ') (hC : C ≤ C') : Cert b T j σ' C' sh x y g n := by
  induction h with
  | one => exact .one _
  | deck => exact .deck _ _
  | leap h => exact .leap (h.mono hs hC)
  | shear h _ hf => exact .shear h _ (hf.mono hC)
  | trans _ _ i j => exact i.trans j
  | congr _ e i => exact i.congr e

/-! ## Compact and arc gates -/

variable (b T j)

/-- Compact loop: approximates a shear carrying full information about external high
digits. The image of `s` contains all labels with zero low digits. -/
structure LoopGate (σ C : ℝ) (A : EndOp b T j) : Prop where
  cert : ∃ n : ℕ, n ≤ C ∧ Cert b T j σ C true (aux b) (aux b) A n
  approx : ∃ s : T.mail b.I →+ T.mail b.I,
    (∀ y, (2^(T.l*T.m) : ℕ) • y ∈ s.range) ∧
    ∃ u : ℝ, u < 0 ∧ spine.Cost (A - (T.sticker j (shear s)).mat) u

abbrev EndChange := BasisChange (T.board b.I j) (T.board b.I j)

/-- Arc gate: travels from auxiliary position to arc position. No shear needed. -/
structure ArcGate (σ C : ℝ) (y : Position b) (W : EndChange b T j) : Prop where
  cert : ∃ n : ℕ, n ≤ C ∧ Cert b T j σ C false (aux b) y W.mat n
  cost : spine.Cost W.mat (C * (T.k * T.d j))
  costInv : spine.Cost W.inv (C * (T.k * T.d j))

/-- An evaluated gate `G` approximates a certified analytic product `WA`, after
label permutations on input (any main permutation) and output (the specified move).
`acc` is the requested accuracy (negative cost). -/
def Spells (σ C acc : ℝ) (y : Position b) (p : ℤ) (g : L.G)
    (G : EndOp b T j) : Prop :=
  ∃ (A : EndOp b T j) (W : EndChange b T j) (e : Equiv.Perm (T.mail b.I)),
    LoopGate b T j σ C A ∧ ArcGate b T j σ C y W ∧
      spine.Cost
        (G - (T.sticker j (solo (move b T p g).toEquiv)).inv ◆
          W.mat ◆ A ◆ (T.sticker j (solo e)).mat)
        (-acc)

variable {b T j}

lemma LoopGate.mono {A} (h : LoopGate b T j σ C A) (hs : σ ≤ σ') (hC : C ≤ C') :
    LoopGate b T j σ' C' A := by
  obtain ⟨n,hn,h₁⟩ := h.cert
  exact ⟨⟨n,hn.trans hC,h₁.mono hs hC⟩,h.approx⟩

lemma ArcGate.mono {W} (h : ArcGate b T j σ C y W) (hs : σ ≤ σ') (hC : C ≤ C') :
    ArcGate b T j σ' C' y W := by
  obtain ⟨n,hn,h₁⟩ := h.cert
  have hk : 0 ≤ T.k * T.d j := mul_nonneg T.k_pos'.le (T.d_pos _).le
  exact ⟨⟨n,hn.trans hC,h₁.mono hs hC⟩,h.cost.mono (by gcongr), h.costInv.mono (by gcongr)⟩

lemma Spells.mono {acc acc' p g G} (h : Spells b T j σ C acc y p g G)
    (hs : σ ≤ σ') (hC : C ≤ C') (ha : acc' ≤ acc) :
    Spells b T j σ' C' acc' y p g G := by
  obtain ⟨A,W,e,hA,hW,hG⟩ := h
  exact ⟨A,W,e,hA.mono hs hC,hW.mono hs hC,hG.mono (neg_le_neg ha)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
