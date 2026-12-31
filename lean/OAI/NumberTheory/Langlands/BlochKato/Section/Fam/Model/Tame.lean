module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine
public import OAI.NumberTheory.Langlands.BlochKato.Radar
import OAI.Analysis.Langlands.Age.Support

/-!
# Tame models

Some basic closure facts, using admissibility laws.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {M N P : F.Model} {d e : B.D}

namespace Boxed

theorem free : F.free.Boxed :=
  ⟨0,le_rfl,by rw [map_zero]; exact .zero,.refl _⟩

theorem of_near (hm : M.Boxed) (hd : 0 ≤ d) (hc : (B.age d).Compact)
    (h : Near d M N) : N.Boxed := by
  obtain ⟨e,he,hec,hm⟩ := hm
  refine ⟨_, add_nonneg he hd, by rw [map_add]; exact hec.add hc, ?_⟩
  exact (hm.mono (le_add_of_nonneg_right hd)).trans (h.mono (le_add_of_nonneg_left he))

theorem pair (hm : M.Boxed) (hn : N.Boxed) :
    ∃ d, 0 ≤ d ∧ (B.age d).Compact ∧ Near d F.free M ∧ Near d F.free N := by
  obtain ⟨d,hd,hdc,hm⟩ := hm
  obtain ⟨e,he,hec,hn⟩ := hn
  exact ⟨_, add_nonneg hd he, by rw [map_add]; exact hdc.add hec,
    hm.mono (le_add_of_nonneg_right he), hn.mono (le_add_of_nonneg_left hd)⟩

theorem bound (hm : M.Boxed) (hn : N.Boxed) :
    ∃ d, 0 ≤ d ∧ (B.age d).Compact ∧ M ≤ twist d N ∧ N ≤ twist d M := by
  obtain ⟨d,hd,hc,hm,hn⟩ := hm.pair hn
  obtain ⟨a,ha,h⟩ := (hm.symm.trans hn).bound hd
  exact ⟨_,smul_nonneg ha hd,by rw [map_smul]; exact hc.smul _,h⟩

theorem between (hm : M.Boxed) (hn : N.Boxed) (h : M ≤ P) (k : P ≤ N) :
    P.Boxed := by
  obtain ⟨d,hd,hc,hm,hn⟩ := hm.pair hn
  exact ⟨d,hd,hc,hm.1.trans (.of_le h),(LeOff.of_le k).trans hn.2⟩

theorem sup (hm : M.Boxed) (hn : N.Boxed) : (M ⊔ N).Boxed := by
  obtain ⟨d,hd,hc,hm,hn⟩ := hm.pair hn
  exact ⟨d,hd,hc,by simpa using hm.sup hn hd⟩

theorem inf (hm : M.Boxed) (hn : N.Boxed) : (M ⊓ N).Boxed := by
  obtain ⟨d,hd,hc,hm,hn⟩ := hm.pair hn
  exact ⟨d,hd,hc,by simpa using hm.inf hn hd⟩

theorem glue (hm : M.Boxed) (hn : N.Boxed) (hde : d ⊓ e = 0) (h : Glue d e M N P) :
    P.Boxed := (hm.inf hn).between (hm.sup hn)
  ((Glue.refl _).le h hde inf_le_left inf_le_right)
  (h.le (.refl _) hde le_sup_left le_sup_right)

theorem twist (hm : M.Boxed) (hc : (B.age d).Compact) : (twist d M).Boxed := by
  refine hm.of_near (abs_nonneg d) ?_ (Near.of_bound zero_le_one ?_ ?_)
  · rw [abs,map_sup,map_neg]; exact hc.abs
  · rw [one_smul, le_twist_iff]; exact twist_mono (neg_le.mpr le_sup_right) M
  · rw [one_smul]; exact twist_mono (le_abs_self d) M

end Boxed

namespace Tame

variable (a : F.AdmFacts)
include a

theorem free : F.free.Tame := ⟨a.free, .free⟩

theorem twist (hm : M.Tame) (hc : (B.age d).Compact) : (twist d M).Tame :=
  ⟨a.twist hm.adm _, hm.box.twist hc⟩

theorem sup (hm : M.Tame) (hn : N.Tame) : (M ⊔ N).Tame :=
  ⟨a.sup hm.adm hn.adm, hm.box.sup hn.box⟩

theorem inf (hm : M.Tame) (hn : N.Tame) : (M ⊓ N).Tame :=
  ⟨a.inf hm.adm hn.adm, hm.box.inf hn.box⟩

theorem glue (hm : M.Tame) (hn : N.Tame) (hde : d ⊓ e = 0) (h : Glue d e M N P) :
    P.Tame :=
  ⟨a.glue hm.adm hn.adm hde h, hm.box.glue hn.box hde h⟩

end Tame
end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model
