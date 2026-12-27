module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.InkCat.Retro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Spool

/-!
# Weighted traversals
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Transfer
open P4 OpenPort Invariant _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log

variable {I J : Type} {C : Context}

variable {P : Probe} [P.Saturated] {W : Lat P}
  {a b a' b' : I → ℝ} {η η' : ℝ} {d : I → Port}

section

variable {X Y Z : I → Ocean W}

/-- Joint waveform at the port and the opens. -/
structure Lustre (a b : I → ℝ) (η : ℝ) (f : ∀ i, Linker (d i) (X i) (Y i)) : Prop where
  port : Wavelet (reach d) (reach d) a b η (fun i => ((beam P).map (f i).port).mat)
  spot : Wavelet (scopes d) (scopes d) (a ∘ Sigma.fst) (b ∘ Sigma.fst) η
    (fun x => ((beam P).map ((f x.1).spot x.2)).mat)

namespace Lustre
variable {f : ∀ i, Linker (d i) (X i) (Y i)}
  {g : ∀ i, Linker (d i) (Y i) (Z i)}

lemma fixed (h : Throb 0 0 f) : Lustre 0 0 0 f :=
  ⟨.fixed h.port.beam, .fixed h.spot.beam⟩

lemma comp (h : Lustre a b η f) (k : Lustre a' b' η' g) (ha : Lin (reach d) a) :
    Lustre (a+a') (b+b') (η+η') (fun i => (f i).comp (g i)) :=
  ⟨(h.port.comp k.port ha.neg.exp).congr (fun _ =>
      congrArg MatSystem.Hom.mat ((beam P).map_comp ..).symm),
    (h.spot.comp k.spot (ha.neg.exp.comp _)).congr (fun _ =>
      congrArg MatSystem.Hom.mat ((beam P).map_comp ..).symm)⟩

lemma pre (h : Lustre 0 0 0 f) (k : Lustre a b η g) :
    Lustre a b η (fun i => (f i).comp (g i)) := by
  simpa only [zero_add] using h.comp k (.const _ 0)

lemma post (h : Lustre a b η f) (k : Lustre 0 0 0 g) (ha : Lin (reach d) a) :
    Lustre a b η (fun i => (f i).comp (g i)) := by
  simpa only [add_zero] using h.comp k ha

end Lustre
end

variable {A A' : Type} [Fintype A] [Fintype A'] {Y : Primary} {m : A → Shades Y} {m' : A' → Shades Y}
  {x y z : I → Braid C}

/-- Traversal through a fixed-time segment. -/
structure Static (n : I → ℝ) (p : ∀ i, Prism Y m (d i) (x i) (y i)) : Prop where
  coeff : Lustre 0 0 0 (fun i => (p i).coeff)
  scalar (a : A) : Lustre 0 0 0 (fun i => (p i).scalar a)
  mint (a : A) : Mint n (fun i => ((p i).scalar a).spot (base (d i)))

/-- Tuned traversal, on [a,b]. -/
structure Tone (n a b : I → ℝ) (η : ℝ) (p : ∀ i, Prism Y m (d i) (x i) (y i)) : Prop where
  lo : Lin (reach d) a
  coeff : Lustre a b η (fun i => (p i).coeff)
  scalar (t) : Lustre a b η (fun i => (p i).scalar t)
  silver (t) : Silver n a b (fun i => ((p i).scalar t).spot (base (d i)))

variable {n : I → ℝ}
  {p : ∀ i, Prism Y m (d i) (x i) (y i)}
  {q : ∀ i, Prism Y m' (d i) (y i) (z i)}

lemma Static.comp (h : Static n p) (k : Static n q) :
    Static n (fun i => (p i).comp (q i)) :=
  ⟨h.coeff.pre k.coeff, fun t => (h.scalar t.1).pre (k.scalar t.2),
   fun t => Mint.comp (h.mint t.1) (k.mint t.2)⟩

namespace Tone

lemma pre (h : Static n p) (k : Tone n a b η q) :
    Tone n a b η (fun i => (p i).comp (q i)) :=
  ⟨k.lo,h.coeff.pre k.coeff,fun t => (h.scalar t.1).pre (k.scalar t.2),
    fun t => .pre (h.mint t.1) (k.silver t.2)⟩

lemma post (h : Tone n a b η p) (k : Static n q) :
    Tone n a b η (fun i => (p i).comp (q i)) :=
  ⟨h.lo,h.coeff.post k.coeff h.lo, fun t => (h.scalar t.1).post (k.scalar t.2) h.lo,
    fun t => (h.silver t.1).post (k.mint t.2)⟩

lemma comp (h : Tone n a b η p) (k : Tone n a' b' η' q) :
    Tone n (a+a') (b+b') (η+η') (fun i => (p i).comp (q i)) :=
  ⟨h.lo.add k.lo,h.coeff.comp k.coeff h.lo,
    fun t => (h.scalar t.1).comp (k.scalar t.2) h.lo, fun t => (h.silver t.1).comp (k.silver t.2)⟩

lemma le (h : Tone n a b η p) : a ≤ b :=
  h.coeff.port.ticks.ab

lemma beam (h : Tone n a b η p) :
    Wavelet (reach d) (reach d) a b η (fun i => (p i).beam.mat) :=
  InkCat.wavelet_U _ h.coeff.port

end Tone

end BSD.P5.Transfer

/-!
# Spool on supported slots
-/

namespace BSD.P5.Transfer
open P4 OpenPort Invariant _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log

variable {I J : Type} {C : Context}

variable {Y : Primary} {d : I → Port} {u : I → ℝ} {x : I → Braid C}

/-- The family of supported slots, statically. -/
abbrev slots (Y : Primary) (d : I → Port) (x : I → Braid C) (i) :=
  ((x i).slot Y (d i)).seq.base

/-- Slot format at working size u (horizon is reach d). -/
structure Sheaf (Y : Primary) (d : I → Port) (u : I → ℝ) (x : I → Braid C) : Prop where
  bright : Bright d u x
  format : Format u (fun i => (slots Y d x i).toShape)

abbrev Sheaf.stream (h : Sheaf Y d u x) : Panel (InkCat C) (tide d h.bright.lin) :=
  .of _ _ h.format

/-- A recording on supported slots. -/
structure Roll (Y : Primary) (d : I → Port) (x : I → Braid C) {u : I → ℝ} (j : Cut u) where
  stock : Sheaf Y d u x
  spool : Spool InkCat.rank stock.stream j

abbrev Roll.reindex {j : Cut u} (p : Roll Y d x j) (e : J → I) :
    Roll Y (d ∘ e) (x ∘ e) (j.reindex e) :=
  ⟨⟨p.stock.bright.comp e,p.stock.format.comp e⟩, p.spool.reindex e⟩

variable {u' : I → ℝ} {j : Cut u} {j' : Cut u'} {x' : I → Braid C}

/-- Target price on the disks. -/
def Priced (p : Roll Y d x j) (q : Roll Y d x' j')
    (a b : I → ℝ)
    (f : ∀ i, (x i).slot Y (d i) ⟶ (x' i).slot Y (d i)) (z : I → ℂ) : Prop :=
  SubQ (reach d)
    (fun i => boost (a i) (b i) (z i) •
      (p.spool.t.atI i ≫ (EntCat.eval (z i)).map (f i) ≫ q.spool.s.atI i).mat () ())

/-- Supply of interoperable recordings, with sharp prices. -/
structure Strategy (C : Context) (Y : Primary) where
  Silken {K : Type} {d : K → Port} {x : K → Braid C} {u : K → ℝ} {j : Cut u} :
    Roll Y d x j → Prop
  reindex {K L : Type} {d : K → Port} {x : K → Braid C} {u : K → ℝ} {j : Cut u}
    {p : Roll Y d x j} (h : Silken p) (e : L → K) :
    Silken (p.reindex e)
  ready {K : Type} {d : K → Port} {x : K → Braid C} {u} (bright : Bright d u x) :
    ∃ H : Cut (reach d), ∀ {L : Type} (e : L → K) {v}, Lin v (u ∘ e) →
      ∀ j : Cut v, (∀ i, H (e i) ≤ j i) → ∃ p : Roll Y (d ∘ e) (x ∘ e) j, Silken p
  sharp {K A : Type} [Fintype A] {m : A → Shades Y} {d : K → Port}
    {x x' : K → Braid C} {u v : K → ℝ} {j : Cut u} {j' : Cut v}
    {p : Roll Y d x j} {q : Roll Y d x' j'}
    (hp : Silken p) (hq : Silken q)
    (hu : Lin (reach d) u) (hv : Lin (reach d) v)
    {f : ∀ i, Prism Y m (d i) (x i) (x' i)} {n a b}
    (tone : Tone n a b 1 f) (hn : Lin (reach d) n)
    (lower : ∀ i, 0.08 * reach d i ≤ a i)
    (upper : ∀ i, b i ≤ 2 * reach d i)
    {z} (hz : Sky d z) :
    Priced p q a b (fun i => (f i).beam) z

end BSD.P5.Transfer

end OAI.NumberTheory.BirchSwinnertonDyer
