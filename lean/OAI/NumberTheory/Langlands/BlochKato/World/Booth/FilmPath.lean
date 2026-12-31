module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Trellis
public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer.FilmStrip
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Track
import OAI.NumberTheory.Langlands.BlochKato.Convolution.Grammar
import OAI.NumberTheory.Langlands.BlochKato.Square.Post.PostNames
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Axis trajectory witnesses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

variable (b : W.Booth T) (i : Bool)

local notation "G" => C.G k
local notation "J" => Chart G Early
local notation "X" => Cut W.fresh.space

abbrev Sky (u : Set Wire) (d : ℝ) (P : J) := P.wire ∉ u ∧ d < P.width

structure FilmPath (u : Set Wire) (d : ℝ) (c : T.Axis) (M : b.F.Model) (v : J → X) :
    Prop where
  near : Local u
  base : Supports u M
  nonneg : 0 ≤ c
  small : T.mass c ≤ d
  glass : Glass i (T.axis i c) M
  cap {P} : Sky u d P → v P ≤ b.spines.axis c P
  eval {P : Square.Post G Early} :
    Sky u d (P.get i) → Sky u 0 (P.get (!i)) →
    b.viewer.FilmStrip P i M.val (v (P.get i))
  gen {P Q} : Sky u d P → Sky u d Q →
    Convolution.Generated W.stage.slots u (P.reindex Subtype.val) (Q.reindex Subtype.val)
      ((v P).map W.fresh.emb.toHom) ((v Q).map W.fresh.emb.toHom)

namespace FilmPath

variable {b i} {u : Set Wire} {d : ℝ} {c : T.Axis} {M N : b.F.Model}
  {v w : Chart (C.G k) Early → Cut W.fresh.space}

omit [HaveMarker] in
theorem post (u' : Local u) (i : Bool) (P : J) (d : ℝ) :
    ∃ Q : Square.Post G Early,
      Q.get i = P ∧ (Q.get (!i)).wire ∉ u ∧ (Q.get (!i)).width = d := by
  obtain ⟨R,e,f⟩ := (u'.insert P.wire).exists_width G Early d
  simp only [Set.mem_insert_iff, not_or] at f
  cases i
  · exact ⟨.pair P R (Ne.symm f.1), rfl, f.2, e⟩
  · exact ⟨.pair R P f.1, rfl, f.2, e⟩

omit [HaveMarker] in
theorem restrict {u' d'} (h : u ⊆ u') (l : d ≤ d') {P : J} (s : Sky u' d' P) :
    Sky u d P := ⟨fun w => s.1 (h w), l.trans_lt s.2⟩

omit [HaveMarker] in
theorem apart {P : Square.Post G Early} (x : (P.get i).wire ∉ u) (y : (P.get (!i)).wire ∉ u)
    (l : Local u) {α : Type*} [MulAction Packet.Sym α] {a : α} (s : Supports u a) :
    Apart P a := by
  refine (P.apart_iff).mpr ⟨_, l, s, Set.disjoint_right.mpr ?_⟩
  rintro _ ⟨j, rfl⟩
  cases i <;> cases j <;> assumption

theorem base_val (s : Supports u M) : Supports u M.val := by
  intro σ h
  rw [← Fam.val_sym, s σ h]
variable (f : b.FilmPath i u d c M v)

include f

theorem width {P : Square.Post G Early} (x : Sky u d (P.get i))
    (y : Sky u 0 (P.get (!i))) : T.D.deg (T.axis i c) ≤ P.w := by
  rw [Surface.deg_axis, width_le_iff i, wp_self, wp_not]
  exact ⟨f.small.trans x.2.le, y.2.le⟩

theorem has {P} (x : Sky u d P) : (W.slots.obj P).Has (v P) := by
  obtain ⟨Q,rfl',y,z⟩ := post f.near i P 1
  subst P
  exact (f.eval x ⟨y, by rw [z]; exact zero_lt_one⟩).has

theorem extend [W.slots.DivisorAlgebra] {u' d' c'}
    (h : u ⊆ u') (l : d ≤ d') (k : c ≤ c') (near : Local u') (small : T.mass c' ≤ d') :
    b.FilmPath i u' d' c' M v where
  near := near
  base := f.base.mono h
  nonneg := f.nonneg.trans k
  small := small
  glass := f.glass.mono ((T.axis i).monotone k) (by simp)
  cap x := (f.cap (restrict h l x)).trans (Slots.Divisor.monotone _ (b.spines.mono k))
  eval x y := f.eval (restrict h l x) (restrict h le_rfl y)
  gen x y := (f.gen (restrict h l x) (restrict h l y)).mono h

variable [b.F.Sound] [AxisAPI]

theorem size {P} (x : Sky u d P) : (W.slots.obj P).size (v P) = -M.charges i := by
  obtain ⟨Q,rfl',y,z⟩ := post f.near i P 1
  subst P
  have j : Sky u 0 (Q.get (!i)) := ⟨y, by rw [z]; exact zero_lt_one⟩
  have h := (f.eval x j).cost b.payload.toSeams
  change Q.w (!i) = 1 at z
  rwa [f.glass.coSlot_eq (f.width x j), z, max_eq_left zero_le_one, mul_one, mul_one, eq_comm] at h

variable (g : b.FilmPath i u d c N w)
include g

theorem inf : b.FilmPath i u d c (M ⊓ N) (v ⊔ w) where
  near := f.near
  base σ h := by
    rw [smul_eq_model_ren, map_inf, ← smul_eq_model_ren, ← smul_eq_model_ren, f.base σ h,
      g.base σ h]
  nonneg := f.nonneg
  small := f.small
  glass := f.glass.inf g.glass
  cap x := sup_le (f.cap x) (g.cap x)
  eval x y := (f.eval x y).inf (g.eval x y)
  gen x y := by simpa only [Pi.sup_apply, Cut.map_sup] using (f.gen x y).sup (g.gen x y)

theorem sup : b.FilmPath i u d c (M ⊔ N) (v ⊓ w) := by
  have s : Supports u (M ⊔ N) := by
    intro σ h
    rw [smul_eq_model_ren, map_sup, ← smul_eq_model_ren, ← smul_eq_model_ren, f.base σ h,
      g.base σ h]
  exact {
    near := f.near
    base := s
    nonneg := f.nonneg
    small := f.small
    glass := f.glass.sup g.glass
    cap x := inf_le_left.trans (f.cap x)
    eval x y := by
      refine ((f.eval x y).sup b.payload.toSeams (g.eval x y)).extend ?_ ?_
        ?_ (f.glass.ell_sup g.glass (f.width x y))
      · exact apart x.1 y.1 f.near (base_val s)
      · exact sup_le (le_sup_left (a := M) (b := N)) (le_sup_right (a := M) (b := N))
      · rw [← Fam.val_free]; exact (f.glass.sup g.glass).upper
    gen x y := by simpa only [Pi.inf_apply, Cut.map_inf] using (f.gen x y).inf (g.gen x y) }

end FilmPath
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
