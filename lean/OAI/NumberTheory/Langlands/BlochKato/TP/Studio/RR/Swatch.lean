module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Tray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Draws
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Screen

/-!
# Signed slices in pebble lattice; width shift and directedness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K]

variable (K) in
abbrev Thread := Pair →₀ Seam K

def Plain (P : Packets K) (s : Thread K) := ∀ r, s r ∈ P.null

theorem thick (P : Packets K) (s : Thread K) :
    ∃ t, Plain P t ∧ 0 ≤ t ∧ s ≤ t := by
  let f (p : Seam K) := p.weight 0 • P.veil
  refine ⟨s.mapRange f (by simp [f]), fun r => P.null.smul_mem _ P.veil_mem,
    fun r z => ?_, fun r => P.le_veil _⟩
  exact (abs_nonneg _).trans (P.abs_le_veil _ z)

theorem upper_thread (P : Packets K) (s t : Thread K) :
    ∃ u, Plain P u ∧ 0 ≤ u ∧ s ≤ u ∧ t ≤ u := by
  obtain ⟨i,p,n,l⟩ := thick P s
  obtain ⟨j,q,m,r⟩ := thick P t
  exact ⟨i+j, fun x => P.null.add_mem (p x) (q x), add_nonneg n m,
    l.trans (le_add_of_nonneg_right m), r.trans (le_add_of_nonneg_left n)⟩

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem upper_paint (P : Packets K) (d e : Paint K) : ∃ c, P.Null c ∧ d ≤ c ∧ e ≤ c := by
  obtain ⟨s,p,_,l,r⟩ := upper_thread P d.2 e.2
  exact ⟨(d.1 ⊔ e.1,s), p, ⟨le_sup_left,l⟩, ⟨le_sup_right,r⟩⟩

def tint (P : Packets K) : Paint K →+ Box ℝ := (P.bed 0).shift

variable {E : Point} {P : Packets K} {c : Catalog (Profile K) (Pole K)}
  {S T U : Signed P E} {d e : Paint K}

theorem stage_directed (h : S.OK c) : Directed (· ≤ ·) S.stage := by
  rintro ⟨d,hd⟩ ⟨e,he⟩
  obtain ⟨x,n,l,r⟩ := upper_paint P d e
  exact ⟨⟨x,n⟩, h.mono hd n l, h.mono he n r⟩

theorem weight_tint (S : Signed P E) (d) : S.weight d = S.t.lift (tint P d) := rfl

def swatch (h : S.OK c) (d) (hd : P.Null d) : Box (Pole K) → Pebble E S.A :=
  (Tray.fromPlate _ (h.slice hd).toRect).W

theorem price_swatch [Clear E S.A] (h : S.OK c) (hd : P.Null d) :
    Price c (S.weight d) (swatch h d hd) :=
  (Tray.fromPlate _ (h.slice hd).toRect).price (h.slice hd)

theorem Draws.slice {f : S.A → T.A} (k : Draws S.stage T.stage f) (hd : P.Null d) :
    Draws (S.slice d).W (T.slice d).W f :=
  fun B => k ⟨_, hd.add (P.null_rect B)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
