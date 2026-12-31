module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Pipe
public import OAI.NumberTheory.Langlands.BlochKato.SW.Hue
public import OAI.NumberTheory.Langlands.BlochKato.SW.Mic

/-!
# Port on a reading head

A port realizes a signal and a dual via row and column, scaling for
clearing and effective squared weight; the column shifts exactly
that reading.

Port on a swept head at a bright badge.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {p : Nat.Primes} {w : W.Dot p}

abbrev Scan (W : Wave B) (p : Nat.Primes) (T : Type) [Fintype T] :=
  ∀ z : W.Ω p, Head B T (W.k z.1)

abbrev LineRow (n : ℕ) (T : Type) := Matrix (Sq n) (ReelIx n T) ℂ

variable [Fintype T] [NeZero n]

structure Port (H : Hall B T) (w : W.Dot p) (A : Scan W p T) (c : Cable T)
    (j : Bool) (f : W.Song p) (m : ℕ) (u : ℝ) (U : LineRow n T) : Prop where
  mp : 0 < (m : ℝ)
  pos : 0 < u
  row : ∃ v, H.panel.Row (W.circuit w) (raw B j) v ((m : ℝ) • U) ∧
    ∀ᶠ z in w.f, ∀ x, (A z).get x c = listen f v z x
  col : ∃ v, H.panel.Col (W.circuit w) (raw B j) v ((u/m) • Uᴴ) ∧
    ∀ᶠ z in w.f, ∀ y, (A z).Moves (v z *ᵥ y) (Pi.single c y)

lemma Port.mic {A c j f m u U} (g : Port H w A c j f m u U)
    {t : RayNoise W p (ReelIx n T)} {b}
    (hot : ∀ᶠ z in w.f, ∀ x y,
      (A z).get x c ≠ (A z).get y c → b ≤ t z x y)
    (cold : ∀ᶠ z in w.f, ∀ x y,
      (∀ i, i ≠ some c → (A z).parts.get i x = (A z).parts.get i y) → t z x y ≤ b) :
    Mic H.panel w t b j f m U := by
  obtain ⟨v,r,e⟩ := g.row
  obtain ⟨s,h,k⟩ := g.col
  refine ⟨⟨_,r,fun a ha => ?_⟩, _, _, (div_pos g.pos g.mp).ne', h, fun a ha => ?_⟩
  · filter_upwards [e,hot] with z ez hz x y ne
    rw [← ez, ← ez] at ne
    exact ha.le.trans (hz _ _ ne)
  · filter_upwards [k,cold] with z kz cz x y
    exact le_trans (cz _ _ ((kz y).keep (fun _ he => Pi.single_eq_of_ne he _) x)) ha.le

namespace Visor
section
variable {R : Type} [CommRing R]
  (Y : Visor (Sq n) R) (s : T)

def listenRow := Y.x * socket n (s,false) + Y.y * socket n (s,true)
def shiftCol := plug n (s,false) * Y.a + plug n (s,true) * Y.b

omit [NeZero n] in
lemma shift_out (g : T → Valve (Sq n → R)) (e : g s = Y.valve) (x) :
    (Pipe.line g).run (fun c => socket n c *ᵥ (Y.shiftCol s *ᵥ x)) =
      Pi.single (s,false) x := by
  apply Pipe.both_inj
  intro t
  rw [Pipe.both_line]
  simp only [Pipe.both,Pipe.pair,mulVec_mulVec,shiftCol,Matrix.mul_add,
    ← Matrix.mul_assoc,socket_plug]
  by_cases h : t = s
  · subst t; simp [e,Y.col]
  · simp [h,Valve.zero]

end

end Visor

namespace Badge.Bright

variable {b : Badge H} {k : Key W p} {A : Glass W p} {u D}
    (h : b.Bright w k u D A)
include h

omit [Fintype T] in
lemma signal (z : W.Ω p) :
    (A z).x * H.sample (b.index,false) (W.label b.beam z.1 z.2) =
    blowUp n (b.song k z) := by
  rw [Visor.x,h.ink,h.op]
  simp only [Hall.sample,Bool.false_eq_true,↓reduceIte,Seat.colored,wash,Badge.seat,
    Badge.song,Wave.song]
  rw [blowUp_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Units.inv_mul,one_smul,blowUp_mul]
  rfl

lemma play (z : W.Ω p) (l : T → B.C.A (W.k z.1))
    (g : T → Valve (DrumVec B (W.k z.1)))
    (e : g b.index = (A z).valve)
    (hl : l b.index = W.label b.beam z.1 z.2) (x) :
    (H.sweep l g).get x (b.index,false) =
      listen (b.song k) (fun z => (A z).listenRow b.index) z x := by
  change (Pipe.both b.index ((H.sweep l g).get x)).1 = _
  rw [H.both_sweep,e,Pipe.both,Pipe.pair,Visor.row,H.get_dummy,H.get]
  dsimp only
  rw [hl,mulVec_add,mulVec_mulVec,h.signal,listen,Visor.listenRow,
    add_mulVec,mulVec_mulVec,mulVec_mulVec,add_assoc]

lemma row :
    H.panel.Row (W.circuit w) (raw B b.right) (fun z => (A z).listenRow b.index)
      ((b.m : ℝ) • b.row D) := by
  obtain ⟨X,y,t⟩ := h.wired
  have r (d) := H.socket_row (W.circuit w) (b.index,d)
  refine (((r false).mul y.x).add ((r true).mul y.y)).congr (.of_forall fun _ => rfl) ?_
  rw [Badge.row,Duet.row,smul_add, ← Matrix.smul_mul, ← Matrix.smul_mul,
    ← t.x, ← t.y]
  simp [σ,seat]

lemma col :
    H.panel.Col (W.circuit w) (raw B b.right) (fun z => (A z).shiftCol b.index)
      ((u/b.m) • (b.row D)ᴴ) := by
  obtain ⟨X,y,t⟩ := h.wired
  have r (d) := H.plug_col (W.circuit w) (b.index,d)
  refine (((r false).mul y.a).add ((r true).mul y.b)).congr (.of_forall fun _ => rfl) ?_
  simp only [Badge.row,Duet.row,conjTranspose_add,conjTranspose_mul,adj_socket,smul_add]
  rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← t.a, ← t.b']
  simp [σ,seat]

lemma port (s : H.Sound) (hu : 0 < u)
    (l : ∀ z : W.Ω p, T → B.C.A (W.k z.1))
    (g : ∀ z : W.Ω p, T → Valve (DrumVec B (W.k z.1)))
    (e : ∀ z, g z b.index = (A z).valve)
    (hl : ∀ᶠ z in w.f, l z b.index = W.label b.beam z.1 z.2) :
    Port H w (fun z => H.sweep (l z) (g z)) (b.index,false)
      b.right (b.song k) b.m u (b.row D) := by
  refine ⟨b.m_pos s,hu,⟨_,h.row,hl.mono fun z hz => h.play z _ _ (e z) hz⟩,
    _,h.col,.of_forall fun z x => ?_⟩
  rw [← Visor.shift_out (A z) b.index (g z) (e z)]
  exact (H.moves _ _).post _

end Badge.Bright

end OAI.NumberTheory.Langlands.BlochKato.SW
