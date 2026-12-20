module
public import OAI.NumberTheory.EllipticRank.Oscillator.Concert.Support

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

variable {d : ℕˢ} {k l : Keys E} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}

open Stove

variable {I : Obj.{0}} {c : Console E V}

/-- Stabilization guarantee, now for *channels*:
horizontal words are on the invitation list, vertical may be arbitrary
subject to admissibility. When each side is keyed on its own independent
reading, plotters for resulting joint words. -/
def Console.Program (c : Console E V) (invite : ℕˢ → Keys E → Prop) : Prop :=
  ∀ {B C : Obj.{0}} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C},
    WideArrow X → WideArrow Y → hIndep X Y →
    ∀ {d} {a b u v : Keys E},
      Works d a → Works d b → Hears d a X → Hears d b X →
      invite d a → invite d b →
      Works d u → Works d v → Hears d u Y → Hears d v Y →
      Plotter snipS
        (c.word d (jointKeys a u)) (c.word d (jointKeys a v))
        (c.word d (jointKeys b u)) (c.word d (jointKeys b v))

theorem Stove.Plotter.close {g} {a b c d : V.Pt} {a' b' c' d'}
    (p : Plotter g a b c d)
    (aa : a.Near g a') (bb : b.Near g b') (cc : c.Near g c') (dd : d.Near g d')
    (ab : g.Mod (a'.d b').val) (ac : g.Mod (a'.d c').val) :
    Plotter g a' b' c' d' :=
  p.near aa bb cc dd (by rtrop [aa.d bb]) (by rtrop [aa.d cc])

variable {invite : ℕˢ → Keys E → Prop} [Oven V]

theorem Console.Tuned.program {f : I ⟶ᵢ Session E} (t : c.Tuned f)
    (book : ∀ d k, invite d k → ∃ i, f i = wave d leftPen k) :
    c.Program invite := by
  intro B C X Y x y ind d a b u v wa wb ha hb ia ib wu wv hu hv
  obtain ⟨i,e⟩ := book _ _ ia
  obtain ⟨j,z⟩ := book _ _ ib
  have r := t.plot (venue_wide (by brief) x) (venue_wide (by brief) y) (venue_ind ind)
    (i:=i) (k:=j)
    (by rw [e]; exact ha.wave _)
    (by rw [z]; exact hb.wave _)
    (wu.wave (by brief)) (wv.wave (by brief)) (hu.wave rightPen) (hv.wave rightPen)
  rw [e,z] at r
  exact (r.weaken (by trop)).close
    (c.wave_pair wa wu) (c.wave_pair wa wv) (c.wave_pair wb wu) (c.wave_pair wb wv)
    (by trop [c.words_mod (wa.joint wu) (wa.joint wv)])
    (by trop [c.words_mod (wa.joint wu) (wb.joint wu)])

theorem Quarry.program [Forge V] [Compact I] (q : Quarry E V)
    (D : I ⟶ᵢ ℕˢ) (K : I ⟶ᵢ Keys E)
    (wk : ∀ i, Works (D i) (K i))
    (book : ∀ d k, invite d k → ∃ i, D i = d ∧ K i = k) :
    ∃ c : Console E V, c.toQuarry = q ∧ c.Program invite := by
  let f := opack fun i => wave (D i) leftPen (K i)
  have e i : f i = wave (D i) leftPen (K i) := by standardize; rfl
  obtain ⟨c,p,t⟩ := Console.tune q f (fun i => by rw [e]; exact (wk i).wave (by brief))
  refine ⟨c,p,t.program ?_⟩
  intro d k b; obtain ⟨i,rfl,rfl⟩ := book _ _ b
  exact ⟨_,e i⟩
