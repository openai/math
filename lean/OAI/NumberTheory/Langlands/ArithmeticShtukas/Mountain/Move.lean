module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Levy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Recount
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Alpine

/-!
# Merchant motion

Compatible lots through geometry and mission receipts. Earnings at
target imply earnings at origin for the pulled or billed wages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo Cache Sweep Filter _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {m : S.Records} {n : T.Records} [Serre.Available.{0}]
    {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
    {π : (W.bind R).Reindex V}
    {F : Face} {t : Twin} {o : Thermo t} {b : Beam F}
    {Z E : Type}

abbrev Road.tax (v : Road c U m d V n)
    (x : Award d V n F E) : Award c U m F E :=
  fun k w => x k w ∘ (v.arr F k).obj

abbrev RowAward (d : Crew K T) (π : (W.bind R).Reindex V)
    (n : T.Records) (F : Face) (E : Type) :=
  ∀ i, Award (d.pull (π.piece i)) (R i) (n.pull (π.piece i)) F E

def pooled (x : RowAward d π n F E) (k : Kit) (w : E) :
    (k.crowd d π F n).book.C.Obj → ℂ :=
  (k.crowd d π F n).bup.take (fun i => x i k w)

def Voyage.bill (v : Voyage c U m d π n)
    (x : RowAward d π n F E) : Award c U m F E :=
  fun k w => pooled x k w ∘ (v.arr F k).obj

variable [SeminormedAddCommGroup E] [NormedSpace ℂ E] {A : Set E} {r : ℝ}

lemma Levy.pliant {x : Award c U m F E} (h : Levy b A r x)
    {k j : Kit} (e : k.Edge j) : Pliant A (k.grow j c U F m) (x k) :=
  Pliant.mk (fun _ => (h.allowance j e.tgt).charge) (h.grow e)

section

variable {v : Road c U m d V n}

lemma Levy.tax {x : Award d V n F E} (h : Levy b A r x) (p : v.Runs b) :
    Levy b A r (v.tax x) where
  allowance k hk := (h.allowance k hk).pull (Cargo.displays (p.shows k hk _))
  grow e w hw := Pliant.square ((h.allowance _ e.tgt).charge hw)
    (p.thick _ _ e) (h.grow e w hw)

lemma Merchant.tax [GeneralizedBooleanAlgebra Z] [MintLaw]
    {g : Bids Z c U m} {h : Bids Z d V n}
    {x y} {a : Terms Z E}
    (p : Merchant o d V n h a r x y)
    (l : v.Runs o.X) (j : v.Runs o.Y)
    (e : ∀ τ ∈ a.domain, o.Walk v (g τ) (h τ) τ) :
    Merchant o c U m g a r (v.tax x) (v.tax y) where
  left := p.left.tax l
  right := p.right.tax j
  lot k hk rich := (p.lot k hk rich).step (Z := k.next.X.dial d V o.X n)
    (p.left.pliant hk.toFits.edge) (l.shows _ hk.x) (j.shows _ hk.y)
    (fun τ b => e τ b k hk)

end

namespace Voyage

variable [BUP.Law] {v : Voyage c U m d π n}

structure Travels (v : Voyage c U m d π n) (b : Beam F) : Prop extends v.Runs b where
  pos : b.Positive
  grown : ∀ᶠ i in W.f, ∃ s, (d.pull (π.piece i)).years.Grown (R i) (d.pull (π.piece i)).p
    s F (n.pull (π.piece i))

namespace Travels

variable {x : RowAward d π n F E} (h : v.Travels b)
    (u : ∀ᶠ i in W.f, Levy b A r (x i)) {k j : Kit}
include h u

lemma recounts (hk : k.Fits) :
    Recounts (k.crowd d π F n).bup A (pooled x k) (fun i => x i k) := by
  have := h.ci
  exact Recounts.take ((h.shows k hk).fare UpperHalfPlane.I)
    (u.mono fun i a => a.allowance k hk)

variable [BareLaw] [EnlargeLaw]

lemma grow (e : k.Edge j) : ∀ w ∈ A, ∀ a,
    pooled x k w a = pooled x j w ((k.growBook j d π F n).obj a) := by
  have := h.ci
  intro w hw
  refine (h.recounts u e.src).send (r := 1) (h.recounts u e.tgt)
    ((h.shows k e.src).fare UpperHalfPlane.I) ((h.shows j e.tgt).fare UpperHalfPlane.I)
    ?_ hw (u.mono fun _ l => l.grow e w hw)
  filter_upwards [h.grown] with i s
  exact e.shows h.pos s.choose_spec _

lemma pliant (e : k.Edge j) : Pliant A (k.growBook j d π F n) (pooled x k) :=
  Pliant.mk (fun _ => (h.recounts u e.tgt).charge) (h.grow u e)

lemma levy : Levy b A r (v.bill x) where
  allowance k hk := by
    have := h.ci
    exact ((h.recounts u hk).stipend ((h.shows k hk).fare _)
      (u.mono fun _ l => l.allowance k hk)).pull
      (Cargo.displays ((h.shows k hk).shows _))
  grow e w hw := Pliant.square ((h.recounts u e.tgt).charge hw)
    (h.thick _ _ e) (h.grow u e w hw)

end Travels

end Voyage

theorem Merchant.bill [BUP.Law] [BareLaw] [EnlargeLaw] [GeneralizedBooleanAlgebra Z] [MintLaw]
    {v : Voyage c U m d π n}
    {g : Bids Z c U m} {q : RowBids Z d π n}
    {x : RowAward d π n t.fx E} {y : RowAward d π n t.fy E}
    {a : Terms Z E} {r' : Meter}
    (u : ∀ᶠ i in W.f, Merchant o _ _ _ (q i) a r (x i) (y i))
    (s : ∀ᶠ i in W.f, Kiln o (d.pull (π.piece i)) (R i) (n.pull (π.piece i)) (q i)
      a.grid a.domain r')
    (l : v.Travels o.X) (j : v.Travels o.Y)
    (e : o.Arrives v a.domain g q) :
    Merchant o c U m g a r (v.bill x) (v.bill y) := by
  have := l.ci
  have ul := u.mono fun i p => p.left
  have uj := u.mono fun i p => p.right
  refine ⟨l.levy ul, j.levy uj, fun k hk rich => ?_⟩
  exact CargoLot.returns (u.mono fun i p => p.lot k hk rich)
    (s.mono fun i h => h k hk)
    (l.recounts ul hk.x) (j.recounts uj hk.y)
    (l.pliant ul hk.toFits.edge)
    (l.shows _ hk.x) (j.shows _ hk.y) (e k hk)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
