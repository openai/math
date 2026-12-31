module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Text
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Heavy
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Sash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Triad

/-!
# Small heavy tests suffice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
  {e f : Seam K} {l h b η : ℝ}

private lemma room : 2*0.06 < Real.log 2 :=
  lt_of_lt_of_le (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num))

lemma centered (he : e.Sash l h b) {r : ℝ} (w : h-l ≤ r*2) (r' : r ≤ 0.06) :
    e.Sash ((l+h)/2-r) ((l+h)/2+r) b :=
  widen he (by linarith) (by linarith) (by linarith [room])

lemma card (he : e.Sash l h b) (w : h-l ≤ 0.12) : Postcard e :=
  ⟨_,_,centered he (by linarith) le_rfl⟩

lemma card_sub (he : Postcard e) (fp : 0 ≤ f) (le : f ≤ e) : Postcard f :=
  let ⟨_,_,s⟩ := he; ⟨_,_,s.subedge fp le⟩

structure Reads (P : Seam K → Prop) : Prop where
  mono {e f : Seam K} : Postcard e → Postcard f → f ≤ e → P e → P f
  split {e a b : Seam K} : Postcard e → 0 ≤ a → a ≤ e → 0 ≤ b → b ≤ e →
    Gap a b → P (e-a) → P (e-b) → P e

variable {P : Seam K → Prop}

private lemma Reads.build (r : Reads P) (hη : 0 < η)
    (sm : ∀ e l h b, Seam.Sash e l h b → h-l ≤ η → P e) (he : Postcard e) : P e :=
  let ⟨_,_,s⟩ := he
  edge_induction _ _ 0.12 hη sm
    (fun _ _ _ _ s w _ _ => r.split (card s w)) s (by linarith)

lemma Reads.short (r : Reads P) (hη : 0 < η)
    (ok : ∀ e, Short η e → P e) (he : Postcard e) : P e := by
  apply r.build (η:=min η 0.06) (lt_min hη (by norm_num)) _ he
  intro f l h b s w
  obtain ⟨w1,w2⟩ := le_min_iff.mp w
  exact ok _ ⟨card s (by linarith),_,w1,_,_,centered s (by linarith [s.lo_hi]) w2⟩

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {m : ℝ}

lemma Heavy.card (he : Heavy m e) : Postcard e :=
  let ⟨_,_,s⟩ := he.narrow; REC.card s (by linarith)

lemma heavy (m : ℝ) : ∃ e : Seam K, Heavy m e := by
  obtain ⟨e,_,s,-,-,leaf⟩ := high_edge K (r:=0.005) (s:=0.01) 0
    (by norm_num) (by norm_num) (by linarith [room]) m 0
  exact ⟨e,⟨_,_,s⟩,leaf⟩

lemma Reads.heavy (r : Reads P)
    (ok : ∀ e, Heavy m e → P e) (he : Postcard e) : P e := by
  apply r.build (η:=0.01) (by norm_num) _ he
  intro f l h b s w
  obtain ⟨g,_,t,plateau,-,leaf⟩ := high_edge K (r:=0.005) (s:=0.01) ((l+h)/2)
    (by norm_num) (by norm_num) (by linarith [room]) m b
  have hg : Heavy m g := ⟨⟨_,_,t⟩,leaf⟩
  exact r.mono hg.card (card s (by linarith)) (below_plateau
    (centered s (by linarith) (by norm_num)) t.nonneg plateau) (ok _ hg)

lemma heavy_triad {m' : ℝ} (he : Heavy m e) (hf : Heavy m' f) :
    ∃ g, Postcard g ∧ Triad e f g := by
  obtain ⟨c,a,s⟩ := he.narrow
  obtain ⟨d,b,t⟩ := hf.narrow
  obtain ⟨g,_,p,plateau,-⟩ := high_edge K (r:=0.02) (d-c)
    (by norm_num) (by norm_num) room 0 (Real.exp (c+0.01)*(a+b))
  refine ⟨g,⟨_,_,p⟩,triad_iff.mpr ?_⟩
  intro u v hu hv
  obtain ⟨_,h⟩ := s.span u hu.ne'
  apply (mul_le_mul (Real.exp_le_exp.mpr h) (add_le_add (s.le u) (t.le v))
    (by positivity) (by positivity)).trans
  apply plateau
  obtain ⟨_,_⟩ := t.span v hv.ne'
  change |-u.1.toAdd + v.1.toAdd - _| ≤ _
  exact abs_le.mpr (by constructor <;> linarith)

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
