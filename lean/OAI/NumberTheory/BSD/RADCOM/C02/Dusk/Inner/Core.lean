module

public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Settle
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Legacy

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Inner

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

variable {S : Scene} {F : Frame S} {p : Nat.Primes}
variable {α : Type} [Finite α] [Nonempty α]


open Real (exp)

variable {K : Type} [Field K] {v : K →+* Cp p}
variable {c : Config S K α}

lemma raw_free {r : S.Site} {β : Type} {f : α → β} (h : c.Holds r f) :
    Free (stamp S p r f) (raw v c) := by
  rw [Free, raw, stamp, ← pack_add]
  exact pack_mono (.of_forall fun i => ((Aero.Inner.fin v).raw_hand i.pf h).le)

lemma raw_held {r : S.Site} {β : Type} {f : α → β} (h : c.Holds r f) :
    (Store.root (raw v c)).Held r f := by
  simpa [Store.Held,Store.Has] using (raw_free (v := v) h)

variable (s : Sat (Store.root (raw v c)))

abbrev core (S : Scene) (x : ℝ) : Place (S.core x) S := home rfl

/-- Spectral model and symbol at each horizontal position. -/
def earth (x : ℝ) : World S p α where
  M := s.model (core S x)
  x := s.symbol (core S x)

lemma joint_eval {x y} {z : Word S (Cp p) α}
    (hx : z.All (c.Holds (S.core x))) (hy : z.All (c.Holds (S.core y))) :
    s.Joint (core S x) (core S y) ((earth s x).x.eval z) ((earth s y).x.eval z) := by
  induction z with
  | leaf f =>
    exact ⟨_,s.symbol_reads _ (raw_held hx),s.symbol_reads _ (raw_held hy)⟩
  | add _ _ i j => exact (i hx.1 hy.1).add (j hx.2 hy.2)
  | mul _ _ i j => exact (i hx.1 hy.1).mul (j hx.2 hy.2)
  | cut F _ h _ ih => exact Sat.Joint.proj (homeView F x rfl) (homeView F y rfl) h (ih hx hy)

lemma earth_model (x) : Realizable.{1} (earth s x).N := ⟨_,(earth s x).x,fun _ => rfl⟩

lemma earth_transport {x y} {z : Word S (Cp p) α}
    (hx : z.All (c.Holds (S.core x))) (hy : z.All (c.Holds (S.core y)))
    (F : Frame S) {U} (h : IsCell U) (d : ℝ) (hd : ∀ q ∈ U, (y-x)*q.fst ≤ d) :
    (earth s y).N (z.cut F U h) ≤ exp d * (earth s x).N (z.cut F U h) :=
  Sat.Joint.transport (homeView F x rfl) (homeView F y rfl) h (joint_eval s hx hy)
    (by simpa only [← sub_smul,real_inner_smul_left,F.inner_H])

lemma earth_cell {U} (h : Away U) {f : α → Ainf p} (hf : c.Holds 0 f) {k b}
    (d : W.Deep k b ((earth s 0).proj F U f)) :
    Free (cell F 0 f k U b) (raw v c) := by
  let w := homeView F 0 rfl
  have h' : (Store.root (raw v c)).Held (F.site ((0:ℝ) • F.H)) f := by
    rw [w.here]
    exact raw_held (by simpa using hf)
  have i := (w.has_cell (k:=k) (a:=b) s h).mpr ⟨h',d⟩
  simpa only [Store.Has,Store.root_r,Store.root_val,issue_id,zero_smul] using i

end OAI.NumberTheory.BSD.RADCOM.Dusk.Inner
