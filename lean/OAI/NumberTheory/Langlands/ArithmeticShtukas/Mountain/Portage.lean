module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Move
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Corps

/-!
# Portage

Mission receipt for merchant motion from the rows, through a
simultaneous domain of tasks.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo Cache Sweep Probe Filter _root_.CategoryTheory
open scoped Ac

section
open DG
variable {M I : Type} {U : UFrame I} {x y : I → Dial} {C : DGCat.{0}}
  {K : BUP U (fun i => (x i).C)} {L : BUP U (fun i => (y i).C)}
  {d e : Set (Task M)} {v : ∀ i, Parcel M (x i) (y i)} {j : K.cat ⟶ C}
  {X Y : Dial} {u : Parcel M X Y} {f : X.C ⟶ K.cat} {g : Y.C ⟶ L.cat}

lemma Returns.limited (h : Returns d v K L j u f g) (s : e ⊆ d) :
    Returns e v K L j u f g := by
  induction h with
  | scan h => exact .scan (fun τ m => h τ (s m))
  | step x y z f h a _ ih => exact .step x y z f h (fun τ m => a τ (s m)) ih

end
namespace Thermo

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {m : S.Records} {n : T.Records} [Serre.Available.{0}]
    {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
    {π : (W.bind R).Reindex V}
    {t : Twin} {o : Thermo t}
    {Z : Type} [GeneralizedBooleanAlgebra Z] [MintLaw]
    {D : Set (Task Z)} {g : Bids Z c U m}

structure Portage (o : Thermo t) (v : Voyage c U m d π n) (D : Set (Task Z))
    (g : Bids Z c U m) (q : RowBids Z d π n) : Prop where
  x : v.Travels o.X
  y : v.Travels o.Y
  arrives : o.Arrives v D g q

namespace Portage

section
variable {v : Voyage c U m d π n} {q : RowBids Z d π n} (p : o.Portage v D g q)
include p

lemma restrict {D'} (s : D' ⊆ D) : o.Portage v D' g q :=
  ⟨p.x, p.y, fun k hk => (p.arrives k hk).limited s⟩

lemma congr {v'} (x : v.Agree v' t.fx) (y : v.Agree v' t.fy) :
    o.Portage v' D g q where
  x := ⟨p.x.toRuns.congr x, p.x.pos, p.x.grown⟩
  y := ⟨p.y.toRuns.congr y, p.y.pos, p.y.grown⟩
  arrives := p.arrives.congr x y

lemma bill [BUP.Law] [BareLaw] [EnlargeLaw]
    {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {x : RowAward d π n t.fx E} {y : RowAward d π n t.fy E}
    {a : Terms Z E} {r : ℝ} {r' : Meter} (sub : a.domain ⊆ D)
    (u : ∀ᶠ i in W.f, Merchant o _ _ _ (q i) a r (x i) (y i))
    (s : ∀ᶠ i in W.f, Kiln o (d.pull (π.piece i)) (R i) (n.pull (π.piece i)) (q i)
      a.grid a.domain r') :
    Merchant o c U m g a r (v.bill x) (v.bill y) :=
  .bill u s p.x p.y (p.restrict sub).arrives

lemma via {I' : Type} {S' : Theme I'} {U' : UFrame I'} {c' : Crew K S'} {m' : S'.Records}
    {g' : Bids Z c' U' m'} {a : Road c' U' m' c U m}
    (x : a.Runs o.X) (y : a.Runs o.Y)
    (f : ∀ τ ∈ D, o.Walk a (g' τ) (g τ) τ) :
    o.Portage (.via a v) D g' q where
  x := ⟨Voyage.runs_via x p.x.toRuns, p.x.pos, p.x.grown⟩
  y := ⟨Voyage.runs_via y p.y.toRuns, p.y.pos, p.y.grown⟩
  arrives := arrives_via p.x.thick f p.arrives

end

variable [DG.RoofLaw] [PricingAPI] [BearingLaw] {s : ℕ → ℕ} {a : Meter}

lemma land {v : Voyage c U m d π n} {q : RowBids Z d π n}
    (ne : D.Nonempty)
    (h : ∀ τ ∈ D, o.Landing s v (g τ) (fun i => q i τ) τ)
    (ok : a.OK) (y : ∀ τ ∈ D, o.RowRight d π n (fun i => q i τ) τ a) :
    o.Portage v D g q := by
  obtain ⟨_,t⟩ := ne
  have l := h _ t
  exact
    { x := ⟨l.x, l.src.ready.x, l.rows.mono (fun _ r => ⟨_,r.fx⟩)⟩
      y := ⟨l.y, l.src.ready.y, l.rows.mono (fun _ r => ⟨_,r.fy⟩)⟩
      arrives := Thermo.arrives l.x.thick (fun τ v => ((h τ v).earns ok (y τ v)).2) }

variable {G : Face} {z : Ridge T V}
    {b : U.Branch V} {σ : Shift c.years b d.years} {r : Route G z}
    {q : RowBids Z d π z.data}

lemma trek (ne : D.Nonempty)
    (h : ∀ τ ∈ D, ∃ u, o.Trek s σ π r (g τ) u (fun i => q i τ) τ)
    (ok : a.OK) (y : ∀ τ ∈ D, o.RowRight d π z.data (fun i => q i τ) τ a) :
    o.Portage (.parcel σ π r m) D g q := by
  obtain ⟨_,t⟩ := ne
  obtain ⟨_,l⟩ := h _ t
  exact
    { x := ⟨l.x, l.scan.src.ready.x, l.scan.rows.mono (fun _ k => ⟨_,k.fx⟩)⟩
      y := ⟨l.y, l.scan.src.ready.y, l.scan.rows.mono (fun _ k => ⟨_,k.fy⟩)⟩
      arrives := arrives_trek h (fun τ v => ⟨_,ok,y τ v⟩) }

lemma mail {u : Task Z → Stages Z d r} (ne : D.Nonempty)
    (h : ∀ τ ∈ D, o.Trek s σ π r (g τ) (u τ) (fun i => q i τ) τ)
    (ok : a.OK) (y : ∀ τ ∈ D, o.RowRight d π z.data (fun i => q i τ) τ a) :
    ∀ i, o.Portage (.mail d π r i) D (fun τ => u τ i) q := by
  have trail := fun τ t => (h τ t).trail ok (y τ t)
  have one := h _ ne.some_mem
  apply Camp.backward
  · exact land ne (fun τ t => (h τ t).scan) ok y
  · intro i j l p
    rw [Voyage.mail_up l]
    exact p.via (one.up l).x (one.up l).y (fun τ t => (trail τ t).up l)
  · intro i j l p
    rw [Voyage.mail_down l]
    exact p.via (one.down l).x (one.down l).y (fun τ t => (trail τ t).down l)

end Portage
end Thermo
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
