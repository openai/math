module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Sounding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Glint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Shield
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Lens.Live
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Lens.Laws

/-! # A shield at each port -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Double Confluence Filter Bench
open scoped Ac

variable {x : Plan s} {d : Duration} {z : Chart x} {a : x.Flag}

variable {h : x.Helm} {f : z.Fees} {q : Budget}


variable {j : s.Day d}
  {X Y : K} (c : Crack j (q.depth d) x.seed X Y) (p : Combe c)
  {l : z.Live a}
  {Z : (z.port d).C.Obj} (t : l.island d (s.root Y) ⟶ Z)

theorem fender
    (vq : q.Valid)
    (laws : j.Laws (q.depth d))
    (priced : f.Priced h)
    (dock : Dock l f q.k)
    (wind : (z.port d).Wind)
    (hz : (z.port d).price.Ioc (-(1 / 8)) (1 / 8) Z) :
    ∃ tiny : x.Y → s.D.S.Region, (∀ i, s.D.S.Tiny (tiny i)) ∧
      ∀ w : Skitter x j.big,
        w.Fresh p.shore tiny →
        q.k * s.D.W.rank (s.root X) ≤ q.M →
        ∀ a b,
          Energy.Shield (z.port d).price (f.port d) q.M q.α (q.k / d.val * c.flaw)
            (l.cross d (fun _ => c.liveL) a ≫ t)
            (l.cross d (w.tow c.liveG) b ≫ t) := by
  obtain ⟨u, sound⟩ := dock.2 d p.le p.gap
  obtain ⟨tiny, ht, glint⟩ := u.glint t wind c.liveG p.heldG
  refine ⟨tiny, ht, ?_⟩
  intro w hw bound a b
  have pos := mul_pos vq.res.1 d.2
  have le : q.depth d ≤ d := mul_le_of_le_one_left d.2.le vq.res.2.1.le
  have cap : (z.port d).price.Capped (f.port d) 1 :=
    ⟨priced.valid d, zero_le_one, fun X => by simpa using priced.par d X⟩
  refine ⟨cap, fun ω => ?_⟩
  obtain ⟨_, _, left⟩ := u.firm t c.liveL p.heldL
  obtain ⟨_, _, right⟩ := glint w hw b
  rw [← ω.iso cap _ _ left, ← ω.iso cap _ _ right]
  have s := ω.live cap laws sound vq.nn pos le c (u.pose t) hz.2 bound
  have α : q.depth d / d.val = q.α := mul_div_cancel_right₀ _ d.2.ne'
  rw [α] at s
  exact s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
