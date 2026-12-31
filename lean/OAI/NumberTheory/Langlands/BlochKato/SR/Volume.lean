module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Loud
import OAI.NumberTheory.Langlands.BlochKato.SR.Quiet
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.BlochKato.SR.Reliable

/-!
# Broadcasting and slope loading
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

lemma divide_mix {X : Type} [MetricSpace X] (D : DegreePair X)
    {α β x s} (ha : 0 < α) (hb : 0 < β)
    (h : (D.mix α β).SlopeLe x s) :
    (D.mix (α/β) 1).SlopeLe x (s/β) where
  mem := h.mem
  nonneg := div_nonneg h.nonneg hb.le
  le {y} hy := by
    have g := h.le hy
    simp only [D.mix_apply ha hb] at g
    simp only [D.mix_apply (div_pos ha hb) zero_lt_one]
    field_simp
    linear_combination g

namespace Arena.Loop.Loud

variable {A : Arena T} {l : A.Loop} (s : l.Loud)
include s


public lemma songs {send : A.Clips a} (st : l.Stereo send) : A.Songs send where
  sees := st.sees
  play o _ _ hq N := by
    let := l.good.rich
    obtain ⟨ch,cv,p⟩ := s.record st o hq N (Padding.none _)
    have h := (s.faithful o hq N (Padding.none _)).taxed
    exact ⟨ch,cv,h.sketch p.toRecoversPair,fun hx =>
      ⟨h.h.hums (p.lifts hx).h,h.v.hums (p.lifts hx).v⟩⟩


public lemma broadcast (zero : ∀ o (a : T.R), A.Guarantees o (0 : Edit T a) 0) :
    A.Broadcast where
  tracks := l.tracks
  songs a := (l.stereo a).imp fun _ => s.songs
  quiet := s.silent
  zero := zero


public theorem loaded (o) {q : Edit T a} (hq : q.Valid) {α β x t}
    (ha : 0 < α) (hb : 0 < β) (ht : ((A.edited o q).mix α β).SlopeLe x t)
    (N extra) :
    let r := A.render o q N extra
    ∃ u, A.Sees x u ∧ Assay.Loaded T.U r.E r.plan (fun i => r.map i (u i)) (α/β)
      (Real.sqrt (t^2 + 2 * r.tax α β) / β) := by
  let := l.good.rich
  intro r
  obtain ⟨_,st⟩ := l.stereo a
  obtain ⟨_,_,p⟩ := s.record st o hq N extra
  have tax := (s.faithful o hq N extra).taxed.mix ha hb
  have sound := l.good.reliable _ hq o N extra
  obtain ⟨u,hu,_,he,hle⟩ := tax.slope ht (p.mix ha hb)
  refine ⟨u, ((l.tracks _).realizes ..).mp hu,
    .of_forall (l.good.sound _), div_pos ha hb, r.flat l.good.toRunning u,
    .of_forall sound.valid, .of_forall (fun i => ⟨T.house i o a, ?_⟩), _, he.div_const _, ?_⟩
  · exact funext fun _ => funext fun _ => (push_refl _).symm
  · filter_upwards [hle] with i hi
    rw [sound.pt]
    exact divide_mix (r.score i) ha hb hi

end Arena.Loop.Loud
end OAI.NumberTheory.Langlands.BlochKato.SR
